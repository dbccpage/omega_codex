/-! C03-057, C03-069. Finite path closure, with a direct extension at any proposed value. -/
namespace Recovered.Distances
variable {X K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.IsLinearOrder K]
  [Std.LawfulOrderLT K] [Lean.Grind.OrderedRing K]

structure Pseudo (d : X → X → K) : Prop where
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  nonneg : ∀ x y, 0 ≤ d x y
  tri : ∀ x y z, d x y ≤ d x z + d z y

def Fits (b : X → X → K) (f : X → K) :=
  ∀ x y, f x ≤ f y + b x y ∧ f y ≤ f x + b x y

open Classical in
noncomputable def smaller (a b : K) := if a ≤ b then a else b

open Classical in
noncomputable def start (b : X → X → K) (x y : X) : K :=
  if x = y then 0 else smaller (b x y) (b y x)

noncomputable def via (d : X → X → K) (z x y : X) :=
  smaller (d x y) (d x z + d z y)

noncomputable def close (b : X → X → K) : List X → X → X → K
  | [] => start b
  | z :: zs => via (close b zs) z

structure Stage (b d : X → X → K) (zs : List X) : Prop where
  refl : ∀ x, d x x = 0
  symm : ∀ x y, d x y = d y x
  bounds : ∀ x y, 0 ≤ d x y ∧ d x y ≤ b x y
  tri : ∀ z ∈ zs, ∀ x y, d x y ≤ d x z + d z y
  greatest : ∀ e, Pseudo e → (∀ x y, e x y ≤ b x y) → ∀ x y, e x y ≤ d x y
  keep : ∀ f, Fits b f → ∀ x y, f x ≤ f y + d x y

theorem stage (b : X → X → K) (nn : ∀ x y, 0 ≤ b x y) (zs : List X) :
    Stage b (close b zs) zs := by
  induction zs with
  | nil =>
    rw [close]
    constructor
    · simp [start]
    · intro x y
      unfold start smaller
      grind
    · intro x y
      have := nn x y
      have := nn y x
      unfold start smaller
      grind
    · simp
    · intro e he le x y
      have := he.refl x
      have := he.symm x y
      have := le x y
      have := le y x
      unfold start smaller
      grind
    · intro f hf x y
      have := hf x y
      have := hf y x
      unfold start smaller
      grind
  | cons z zs ih =>
    rw [close]
    generalize close b zs = d at *
    constructor
    · intro x
      have := ih.refl x
      have := ih.bounds x z
      have := ih.bounds z x
      unfold via smaller
      grind
    · intro x y
      rw [via, via, ih.symm x y, ih.symm x z, ih.symm z y]
      congr 1
      grind
    · intro x y
      have := ih.bounds x y
      have := ih.bounds x z
      have := ih.bounds z y
      unfold via smaller
      grind
    · intro t ht x y
      have := ih.bounds t z
      have := ih.bounds z t
      rcases List.mem_cons.mp ht with rfl | tail
      · have := ih.refl t
        unfold via smaller
        grind
      · have := ih.tri t tail x y
        have := ih.tri t tail x z
        have := ih.tri t tail z y
        unfold via smaller
        grind
    · intro e he le x y
      have := ih.greatest e he le x y
      have := ih.greatest e he le x z
      have := ih.greatest e he le z y
      have := he.tri x y z
      unfold via smaller
      grind
    · intro f hf x y
      have := ih.keep f hf x y
      have := ih.keep f hf x z
      have := ih.keep f hf z y
      unfold via smaller
      grind

theorem closure (b : X → X → K) (nn : ∀ x y, 0 ≤ b x y)
    (xs : List X) (all : ∀ x, x ∈ xs) :
    let d := close b xs
    Pseudo d ∧ (∀ x y, d x y ≤ b x y) ∧
    (∀ e, Pseudo e → (∀ x y, e x y ≤ b x y) → ∀ x y, e x y ≤ d x y) ∧
    ∀ f, Fits b f ↔ Fits d f := by
  have h := stage b nn xs
  refine ⟨⟨h.refl, h.symm, fun x y => (h.bounds x y).1,
    fun x y z => h.tri z (all z) x y⟩, fun x y => (h.bounds x y).2, h.greatest, ?_⟩
  intro f
  constructor
  · intro hf x y
    exact ⟨h.keep f hf x y, h.symm y x ▸ h.keep f hf y x⟩
  · intro hf x y
    have := h.bounds x y
    have := hf x y
    grind

theorem least {I : Type} (v : I → K) (xs : List I) (ne : xs ≠ []) :
    ∃ i ∈ xs, ∀ j ∈ xs, v i ≤ v j := by
  induction xs with
  | nil => contradiction
  | cons a l ih =>
    by_cases hl : l = []
    · subst l
      exact ⟨a, by simp, by simp⟩
    obtain ⟨i, hi, best⟩ := ih hl
    by_cases h : v a ≤ v i
    · exact ⟨a, by simp, fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hj
        · grind
        · have := best j hj
          grind⟩
    · exact ⟨i, by simp [hi], fun j hj => by
        rcases List.mem_cons.mp hj with rfl | hj
        · grind
        · exact best j hj⟩

/-- Extend consistent observations by the lower envelope of their upper cones. -/
theorem extend {I : Type} {d : X → X → K} (hd : Pseudo d)
    (xs : List I) (ne : xs ≠ []) (p : I → X) (v : I → K)
    (ok : ∀ i ∈ xs, ∀ j ∈ xs, v i ≤ v j + d (p i) (p j)) :
    ∃ f, Fits d f ∧ ∀ i ∈ xs, f (p i) = v i := by
  have h := fun x => least (fun i => v i + d x (p i)) xs ne
  let i := fun x => Classical.choose (h x)
  let f := fun x => v (i x) + d x (p (i x))
  have best (x) : i x ∈ xs ∧ ∀ j ∈ xs, f x ≤ v j + d x (p j) :=
    Classical.choose_spec (h x)
  have lip (x y) : f x ≤ f y + d x y := by
    have := (best x).2 (i y) (best y).1
    have := hd.tri x (p (i y)) y
    unfold f at *
    grind
  refine ⟨f, fun x y => ⟨lip x y, hd.symm y x ▸ lip y x⟩, ?_⟩
  intro j hj
  have := (best (p j)).2 j hj
  have := hd.refl (p j)
  have := ok j hj _ (best (p j)).1
  unfold f at *
  grind

/-- Membership in every observed interval is sufficient, including both endpoints. -/
theorem prediction {I : Type} {d : X → X → K} (hd : Pseudo d)
    (xs : List I) (p : I → X) (v : I → K)
    (ok : ∀ i ∈ xs, ∀ j ∈ xs, v i ≤ v j + d (p i) (p j)) (x : X) (t : K) :
    (∃ f, Fits d f ∧ (∀ i ∈ xs, f (p i) = v i) ∧ f x = t) ↔
    ∀ i ∈ xs, v i - d x (p i) ≤ t ∧ t ≤ v i + d x (p i) := by
  constructor
  · rintro ⟨f, hf, obs, rfl⟩ i hi
    have := hf x (p i)
    rw [obs i hi] at this
    grind
  · intro interval
    obtain ⟨f, hf, obs⟩ := extend hd (none :: xs.map some) (by simp)
      (fun i => i.elim x p) (fun i => i.elim t v) (by
        intro i hi j hj
        cases i <;> cases j <;> simp at hi hj ⊢
        · have := hd.refl x
          grind
        · exact (interval _ hj).2
        · have := (interval _ hi).1
          rw [hd.symm _ x]
          grind
        · exact ok _ hi _ hj)
    exact ⟨f, hf, fun i hi => obs (some i) (by simp [hi]), obs none (by simp)⟩

end Recovered.Distances
