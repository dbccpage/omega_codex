import Gln.GaussianModel.ArthurParameters.Tower.Matching.EquationsColouring
import Gln.GaussianModel.Ramanujan.Averaging.CubeFaces

namespace ArthurParameters.Tower.Match

open RamanujanBound CategoryTheory Limits Average Descent

attribute [local instance] Abelian.hasFiniteBiproducts

noncomputable section

variable {s n : ℕ} {K : Type} [Field K] {C D : LenCat K} {Ω Γ : Type} [MeasurableSpace Ω] [Group Γ] [MulAction Γ Ω] {𝒞 : Colours Ω}

def Close (M : Average.Corner s → D) (R : ∀ (e : Arrow s) (T), (T ⟶ M e.src) → (T ⟶ M e.tgt) → Prop) (i : Fin s) (η : ℝ) : Prop :=
  ∀ {J W jet src tgt X}, Frame.Faces ⟨M, J, W, jet, src, tgt⟩ X → (∀ e T (w : T ⟶ W e), w ≫ src e = 0 → w ≫ tgt e = 0 → w = 0) →
    (∀ e T x y, (∃ w, w ≫ src e = x ≫ jet _ ∧ w ≫ tgt e = y ≫ jet _) ↔ R e T x y) → ∀ {u v} (f : u ⟶ v), Cube.Step i u v → isoError (X.map f) ≤ η

theorem close_of_accurate {N : Type} {M J : Average.Corner s → D} {j : ∀ c, Fin s → N → (M c ⟶ J c)} {φ i η} (a : Accurate j φ i η) {R : ∀ _ _ _ _, _}
    (eq : ∀ (e : Arrow s) T (x : T ⟶ M e.src) (y : T ⟶ M e.tgt), R e T x y ↔ ∀ n, x ≫ j _ e.dir n ≫ φ _ _ = y ≫ j _ e.dir n) : Close M R i η := by
  classical
  intro J W jet src tgt X h ext rel u v f t
  have face (v : Cube s) : ∃ e, IsFace j φ v.side e ∧ ∀ c : Corners v, e c = (h.fork v).m c := by
    have U := h.universal v
    generalize h.fork v = x at U
    refine ⟨fun c => if m : Face.Has v.side c then x.m ⟨c, m⟩ else 0, ⟨fun i c d e a b => ?_, fun f z => ?_, fun {T} y o => ?_⟩, fun c => dite_eq_left c.2⟩
    · let l : Arrows v := ⟨⟨i, c, d, e⟩, a, b⟩
      simpa [a, b] using (eq ..).1 ((rel ..).1 ⟨_, x.src l, x.tgt l⟩)
    · replace z (c : Corners v) : f ≫ x.m c = 0 := by simpa [c.2] using z c c.2
      exact U.ext (fun c => (z c).trans zero_comp.symm) fun e => (ext e.1 _ _ (by simpa [reassoc_of% z] using f ≫= x.src e)
        (by simpa [reassoc_of% z] using f ≫= x.tgt e)).trans zero_comp.symm
    · choose w a b using fun e : Arrows v => (rel e.1 T (y _) (y _)).2 ((eq ..).2 (o _ _ _ e.1.isEdge e.2.1 e.2.2))
      obtain ⟨f, m, -⟩ := U.lift ⟨fun c => y c, w, a, b⟩
      exact ⟨f, fun c a => by simpa [a] using m ⟨c, a⟩⟩
  obtain ⟨e, b, m⟩ := face u
  obtain ⟨e', b', m'⟩ := face v
  obtain ⟨σ, q⟩ := t.update
  refine a u.side t.zero (fun l n => by simp [t.later l n]) σ e e' _ b (q ▸ b') fun c n => ?_
  rw [m' ⟨c, q ▸ n⟩, h.map_m, ← m]

variable (n C D) in
structure Means (R : Fin s → ℕ) where
  A : Fin s → Bool → Finset (Fin n)
  disjoint (i) : Disjoint (A i true) (A i false)
  card_le (i σ) : (A i σ).card ≤ R i
  mean : Average.Corner s → Mean (Fin s → Fin n) C D
  mem (c a) : (mean c).w a ≠ 0 → ∀ i, a i ∈ A i (c i)

structure Means.Links {R : Fin s → ℕ} (M : Means n C D R) (J : (Fin s → Fin n) → Coloured 𝒞 C) where
  φ (c d) : ((M.mean c).obj fun a => (J a).obj) ⟶ (M.mean d).obj fun a => (J a).obj
  coloured (c d B) : ((M.mean c).map fun a => (J a).e B) ≫ φ c d = φ c d ≫ (M.mean d).map fun a => (J a).e B
  linear {i c d} (f : (Fin s → Fin n) → K) : IsEdge i c d → (∀ a x, f (Function.update a i x) = f a) →
    ((M.mean c).map fun a => f a • 𝟙 (J a).obj) ≫ φ c d = φ c d ≫ (M.mean d).map fun a => f a • 𝟙 (J a).obj

variable (𝒞) in
theorem exists_links [𝒞.Invariant Γ] [𝒞.FiniteEntropy Γ] {p : ℕ} (F : Fld p) [IsHard F.L] (l : ℕ) (S N : Type) [Finite S] [Finite N] (Δ : Finset Γ) (c : ℝ)
    (η : Fin s → (Fin s → ℕ) → ℝ) (pos : ∀ i R, 0 < η i R) (dep : ∀ i R R', (∀ l < i, R l = R' l) → η i R = η i R') :
    ∃ (R : Fin s → ℕ) (n : ℕ), ∀ (ν : Net l) {K : Type} [Field K] {C : LenCat K}, C.Over F → ∀ (J : ν.G → (Fin s → Fin n) → Coloured 𝒞 C)
      (M : S → (Fin s → Fin n) → C) (j : ∀ b a, Fin s → N → ∀ g, M b a ⟶ (J g a).obj), (∀ g a, (J g a).density ≤ c / Fintype.card ν.G) →
      (∀ b a, ν.Gives Δ (c / Fintype.card ν.G) (J · a) fun x : Fin s × N => j b a x.1 x.2) → (∀ b a i m, (∀ x g, ap (j b a i x g) m = 0) → m = 0) →
      ∃ (D : LenCat K) (A : Means n C D R) (L : ∀ g, A.Links (J g)), D.Over F ∧ ∀ b i, Close (fun c => (A.mean c).obj (M b))
        (fun e _ x y => ∀ n g, x ≫ (A.mean _).map (j b · e.dir n g) ≫ (L g).φ _ _ = y ≫ (A.mean _).map (j b · e.dir n g)) i (η i R) := by
  classical
  obtain ⟨R, n, H⟩ := (uniform_colours 𝒞 Γ l).exists_linked F (S × Fin s) N (Net.moves Δ l) (c + c) η pos dep
  refine ⟨R, n, fun ν K _ C ov J M j dens gives inj => ?_⟩
  obtain ⟨D, L, ov, acc⟩ := H ν ov (fun a => ν.sum (J · a)) (M ·.1) (fun b a i x => biproduct.lift (j b.1 a i x))
    (fun a => by linarith [ν.density_sum (dens · a), (ν.sum (J · a)).density_nonneg])
    (fun b a => (gives b.1 a).defined fun m z => inj _ a b.2 m fun x => z (b.2, x))
    fun b a i T f z => ap_ext fun m => (inj _ a i _ fun x => (lift_eq_zero ..).1 (by rw [← ap_comp]; exact (congrArg (ap · m) (z x)).trans (ap_zero _))).trans (ap_zero _).symm
  let π (c g) := (L.mean c).map fun a => biproduct.π (fun g => (J g a).obj) g
  let ι (c g) := (L.mean c).map fun a => biproduct.ι (fun g => (J g a).obj) g
  have split (c g) : ι c g ≫ π c g = 𝟙 _ := by simp [ι, π, ← Mean.map_comp]
  have ex (g c d) : ∃ φ, π c g ≫ φ = L.φ c d ≫ π d g := by
    have this (c) : π c g ≫ ι c g = (L.mean c).map fun a => (ν.sum (J · a)).e (ν.slices.symm fun h => if h = g then ⊤ else ⊥) :=
      (Mean.map_comp ..).symm.trans <| congrArg _ <| funext fun a => biproduct.hom_ext _ _ fun h => by
        obtain rfl | n := eq_or_ne h g
        exacts [by simp [(J h a).rules.top], by simp [n, n.symm, (J h a).rules.bot]]
    have e := L.coloured c d (ν.slices.symm fun h => if h = g then ⊤ else ⊥)
    rw [← this, ← this] at e
    exact ⟨ι c g ≫ L.φ c d ≫ π d g, by rw [reassoc_of% e, split, Category.comp_id]⟩
  choose φ eq using ex
  have comm {g c d} {f : ∀ a, (ν.sum (J · a)).obj ⟶ (ν.sum (J · a)).obj} (h : (L.mean c).map f ≫ L.φ c d = L.φ c d ≫ (L.mean d).map f)
      {f' : ∀ a, (J g a).obj ⟶ (J g a).obj} (w : ∀ a, biproduct.π (fun g => (J g a).obj) g ≫ f' a = f a ≫ biproduct.π (fun g => (J g a).obj) g) :
      (L.mean c).map f' ≫ φ g c d = φ g c d ≫ (L.mean d).map f' := by
    have this (c) : π c g ≫ (L.mean c).map f' = (L.mean c).map f ≫ π c g := (Link.Avg.ofMean (L.mean c)).comm w
    have _ := epi_of_epi_fac (split c g)
    rw [← cancel_epi (π c g), reassoc_of% this, eq, reassoc_of% eq, this, reassoc_of% h]
  refine ⟨D, ⟨L.A, L.disjoint, L.card_le, L.mean, L.mem⟩, fun g => ⟨φ g, fun c d B => comm (L.coloured c d (ν.slices.symm fun _ => B)) (by simp),
    fun f e z => comm (L.linear f e z) (by simp)⟩, ov, fun b i => close_of_accurate (acc (b, i) i) fun e T x y => forall_congr' fun n => ?_⟩
  have part (c g) : ((L.mean c).map fun a => biproduct.lift (j b a e.dir n)) ≫ π c g = (L.mean c).map (j b · e.dir n g) := by simp [π, ← Mean.map_comp]
  have total : ∑ g, π e.tgt g ≫ ι _ g = 𝟙 _ := by
    simp only [π, ι, ← Mean.map_comp]
    refine ((Link.Avg.ofMean (L.mean e.tgt)).map_sum .univ fun g a => biproduct.π (fun g => (J g a).obj) g ≫ biproduct.ι (fun g => (J g a).obj) g).symm.trans ?_
    simp
  have ext (u v : T ⟶ _) : (∀ g, u ≫ π e.tgt g = v ≫ π _ g) ↔ u = v := ⟨fun h => by
    rw [← cancel_mono (𝟙 _), ← total]; simp only [Preadditive.comp_sum, reassoc_of% h], fun h _ => h ▸ rfl⟩
  exact .trans (by simp only [Category.assoc, ← eq, reassoc_of% part, part]) (ext _ _)

end

end ArthurParameters.Tower.Match
