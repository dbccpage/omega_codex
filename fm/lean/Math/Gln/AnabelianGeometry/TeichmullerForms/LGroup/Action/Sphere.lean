import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Birman

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Action
open Function SurfaceGroup

variable {G : Type} [Group G] {n k : ℕ}

def loop (n k : ℕ) : SurfaceGroup 0 n := ((List.ofFn c).take k).prod

@[simp] theorem loop_zero : loop n 0 = 1 := rfl

theorem loop_of_le (h : n ≤ k) : loop n k = 1 := by
  rw [loop, List.take_of_length_le (by simpa)]
  simpa [AnabelianReciprocityLaw.surfaceWord] using relation (g := 0) (n := n)

theorem loop_succ : loop n (k + 1) = loop n k * if h : k < n then c ⟨k, h⟩ else 1 := by
  split_ifs with h
  · rw [loop, List.prod_take_succ _ _ (by simpa), List.getElem_ofFn, loop]
  · rw [loop_of_le (by omega), loop_of_le (by omega), mul_one]

theorem c_eq_loop (i : Fin n) : c i = (loop n i)⁻¹ * loop n (i + 1) := by simp [loop_succ]

theorem loop_ext {f f' : SurfaceGroup 0 n →* G} (h : ∀ k, f (loop n k) = f' (loop n k)) : f = f' :=
  hom_ext (by simp) (by simp) (by simp [c_eq_loop, h])

@[simp] theorem fillLast_loop : fillLast (loop (n + 1) k) = loop n k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [loop_succ, loop_succ, map_mul, ih]
    split_ifs <;> first | omega | simp [*]

theorem exists_hom (n) (H : ℕ → G) (h0 : H 0 = 1) (hn : ∀ k, n ≤ k → H k = 1) :
    ∃ f : SurfaceGroup 0 n →* G, ∀ k, f (loop n k) = H k := by
  have (k : ℕ) : (List.ofFn fun i : Fin k => (H i)⁻¹ * H (i + 1)).prod = H k := by
    induction k with
    | zero => simp [h0]
    | succ k ih => rw [List.ofFn_succ']; simp [ih]
  refine ⟨lift ![] ![] (fun i => (H i)⁻¹ * H (i + 1)) (by simp [AnabelianReciprocityLaw.surfaceWord, this, hn]), fun k => ?_⟩
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    by_cases h : k < n
    · simp [loop_succ, h, ih]
    · rw [loop_of_le (by omega), map_one, hn _ (by omega)]

theorem exists_twist (n j : ℕ) : ∃ S ∈ PureAut 0 n,
    (∀ k ≤ j, S (loop n k) = (loop n j)⁻¹ * loop n k * loop n j) ∧ ∀ k, j ≤ k → S (loop n k) = loop n k := by
  choose f hf using fun γ => exists_hom n (fun k => if k < j then γ⁻¹ * loop n k * γ else loop n k)
    (by simp) fun k hk => by simp [loop_of_le hk]
  let S := (f (loop n j)).toMulEquiv (f (loop n j)⁻¹)
    (loop_ext fun k => by by_cases h : k < j <;> simp [hf, h, mul_assoc])
    (loop_ext fun k => by by_cases h : k < j <;> simp [hf, h, mul_assoc])
  have head (k) (hk : k ≤ j) : S (loop n k) = (loop n j)⁻¹ * loop n k * loop n j := by
    obtain h | h := hk.eq_or_lt <;> simp [S, hf, h]
  have tail (k) (hk : j ≤ k) : S (loop n k) = loop n k := by simp [S, hf, hk.not_gt]
  refine ⟨S, fun i => ?_, head, tail⟩
  rw [c_eq_loop, map_mul, map_inv]
  obtain h | h := le_or_gt j i
  · rw [tail _ h, tail _ (by omega)]
  · exact isConj_iff.2 ⟨(loop n j)⁻¹, by rw [head _ h.le, head _ h]; group⟩

theorem exists_halfTwist (i : Fin n) : ∃ s : MulAut (SurfaceGroup 0 (n + 1)), ∀ k, s (loop _ k) =
    if k = i + 1 then loop _ i * (loop _ (i + 1))⁻¹ * loop _ (i + 2) else loop _ k := by
  choose f hf using fun γ => exists_hom (n + 1) (fun k => if k = i + 1 then γ else loop (n + 1) k)
    (by simp) fun k hk => by simp [loop_of_le hk, show k ≠ i + 1 by omega]
  refine ⟨(f _).toMulEquiv (f (loop _ (i + 2) * (loop _ (i + 1))⁻¹ * loop _ i)) ?_ ?_, hf _⟩ <;>
    exact loop_ext fun k => by by_cases h : k = i + 1 <;> simp [hf, h, mul_assoc]

def halfTwist (i : Fin n) : MulAut (SurfaceGroup 0 (n + 1)) := (exists_halfTwist i).choose

theorem halfTwist_loop (i : Fin n) : ∀ k, halfTwist i (loop _ k) =
    if k = i + 1 then loop _ i * (loop _ (i + 1))⁻¹ * loop _ (i + 2) else loop _ k :=
  (exists_halfTwist i).choose_spec

theorem isConj_halfTwist (i : Fin n) (j) :
    IsConj (c (Equiv.swap i.castSucc i.succ j)) (halfTwist i (c j)) := by
  rw [Equiv.swap_apply_def, isConj_iff]
  split_ifs with h h'
  · exact ⟨1, by simp [h, c_eq_loop, halfTwist_loop, mul_assoc]⟩
  · exact ⟨(c i.succ)⁻¹, by simp [h', c_eq_loop, halfTwist_loop, mul_assoc]⟩
  · exact ⟨1, by simp_all [Fin.ext_iff, c_eq_loop, halfTwist_loop]⟩

def pushedLoops (K : Subgroup (MulAut (SurfaceGroup 0 (n + 1)))) : Subgroup (SurfaceGroup 0 n) where
  carrier := {γ | ∃ f ∈ K, f (c (.last n)) = c (.last n) ∧ ∀ x, fillLast (f x) = γ * fillLast x * γ⁻¹}
  one_mem' := ⟨1, one_mem _, by simp⟩
  mul_mem' := fun ⟨f, hf, h⟩ ⟨f', hf', h'⟩ => ⟨f * f', mul_mem hf hf', by simp [h, h', mul_assoc]⟩
  inv_mem' := fun ⟨f, hf, h⟩ => ⟨f⁻¹, inv_mem hf, f.symm_apply_eq.2 h.1.symm,
    f.surjective.forall.2 (by simp [h, mul_assoc])⟩

variable {K : Subgroup (MulAut (SurfaceGroup 0 (n + 2)))} (inner : ∀ γ, MulAut.conj γ ∈ K)
  (half : ∀ i, halfTwist i ∈ K)
include inner half

theorem c_mem_pushedLoops (i) : c i ∈ pushedLoops (K ⊓ PureAut 0 _) := by
  induction i using Fin.reverseInduction with
  | last =>
    let s := halfTwist (.last n)
    have : fillLast.comp (s * s).toMonoidHom = fillLast := loop_ext fun k => by
      by_cases h : k = n + 1 <;> simp [s, halfTwist_loop, h, loop_of_le]
    refine ⟨MulAut.conj (loop _ n)⁻¹ * (s * s), mul_mem ⟨inner _, fun _ => isConj_iff.2 ⟨_, rfl⟩⟩
      ⟨mul_mem (half _) (half _), fun j => ?_⟩, ?_, fun x => ?_⟩
    · simpa using (isConj_halfTwist (.last n) _).trans (s.toMonoidHom.map_isConj (isConj_halfTwist (.last n) j))
    · simp [s, c_eq_loop, halfTwist_loop, loop_of_le, mul_assoc]
    · simpa [c_eq_loop, loop_of_le] using congr($this x)
  | cast i ih =>
    obtain ⟨f, hf, hc, hx⟩ := ih
    let s := halfTwist i.castSucc
    have fill : ∀ x, halfTwist i (fillLast x) = fillLast (s x) := DFunLike.congr_fun <|
      loop_ext (f := (halfTwist i).toMonoidHom.comp fillLast) (f' := fillLast.comp s.toMonoidHom)
        fun k => by by_cases h : k = i + 1 <;> simp [s, halfTwist_loop, h]
    have last : s (c (.last _)) = c (.last _) := by
      simp [s, c_eq_loop, halfTwist_loop, loop_of_le, i.2.ne']
    refine ⟨s⁻¹ * f * s, ⟨mul_mem (mul_mem (K.inv_mem (half _)) hf.1) (half _), fun j => ?_⟩,
      s.injective (by simp [last, hc]), fun x => (halfTwist i).injective ?_⟩
    · have := isConj_halfTwist i.castSucc j
      simpa [s] using s⁻¹.toMonoidHom.map_isConj (this.symm.trans ((hf.2 _).trans (f.toMonoidHom.map_isConj this)))
    · simp [fill, hx, c_eq_loop, halfTwist_loop, mul_assoc]

theorem braidGroup_le (hn : 2 ≤ n) : BraidGroup 0 ((n + 1).le_add_right 1) ≤ K := by
  rintro f ⟨hf, γ, hγ⟩
  obtain ⟨d, hd⟩ := isConj_iff.1 (hf (.last _)).symm
  obtain ⟨p, hp, hc, hx⟩ :=
    mem_of_generators _ (by simp) (by simp) (c_mem_pushedLoops inner half) (fillLast d * γ)⁻¹
  obtain ⟨k, hk⟩ := eq_conj_of_fill_eq (f := p * MulAut.conj d * f) (by omega)
    (mul_mem (mul_mem hp.2 fun _ => isConj_iff.2 ⟨_, rfl⟩) hf) ((congrArg p hd).trans hc)
    (by simp [hx, hγ, mul_assoc])
  exact (K.mul_mem_cancel_left (mul_mem hp.1 (inner d))).1 (hk ▸ inner _)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Action
