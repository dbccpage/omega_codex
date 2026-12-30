import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.SurfaceGroups.ProfiniteMaps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Cocycles

variable {F R : Type} [Group F] [CommRing R] {g : ℕ} {a b : Fin g → F} {θ : F →* R} {c : F → R}

def IsCocycle (θ : F →* R) (c : F → R) : Prop := ∀ x y, c (x * y) = c x + θ x * c y

def fox (θ : F →* R) (a b : Fin g → F) : Fin g ⊕ Fin g → R :=
  Sum.elim (fun i => 1 - θ (b i)) fun i => -(1 - θ (a i))

theorem prym_lemma2 (θ : F →* R) (a b : Fin g → F) (j : Fin g ⊕ Fin g) :
    fox θ a b j.swap = 1 - θ (Sum.elim a b j) ∨ fox θ a b j.swap = -(1 - θ (Sum.elim a b j)) := by
  cases j
  exacts [.inr rfl, .inl rfl]

theorem prym_lemma8 (u : Fin g ⊕ Fin g → R) :
    ∑ j, fox θ a b j * u j = ∑ i, ((1 - θ (b i)) * u (.inl i) - (1 - θ (a i)) * u (.inr i)) := by
  simp only [Fintype.sum_sum_type, fox, Sum.elim_inl, Sum.elim_inr, neg_mul,
    ← Finset.sum_add_distrib, ← sub_eq_add_neg]

theorem map_commutator (θ : F →* R) (x y : F) : θ (x * y * x⁻¹ * y⁻¹) = 1 :=
  congrArg Units.val (show θ.toHomUnits (x * y * x⁻¹ * y⁻¹) = 1 by simp)

namespace IsCocycle

theorem apply_one (hc : IsCocycle θ c) : c 1 = 0 := by simpa using hc 1 1

theorem apply_commutator (hc : IsCocycle θ c) (x y : F) :
    c (x * y * x⁻¹ * y⁻¹) = (1 - θ y) * c x - (1 - θ x) * c y := by
  have := hc (x * y * x⁻¹ * y⁻¹) (y * x)
  rw [map_commutator, show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by group, hc x, hc y] at this
  linear_combination -this

theorem apply_conj (hc : IsCocycle θ c) (d : F) {x : F} (hx : θ x = 1) :
    c (d * x * d⁻¹) = θ d * c x := by
  rw [← inv_mul_cancel_right (d * x * d⁻¹) x, hc, hc.apply_commutator, map_commutator, hx]
  ring

theorem apply_prod (hc : IsCocycle θ c) {y : Fin g → F} (hy : ∀ i, θ (y i) = 1) :
    c (List.ofFn y).prod = ∑ i, c (y i) := by
  induction g with
  | zero => simp [hc.apply_one]
  | succ g ih => simp [hc _ _, ih, hy, Fin.sum_univ_succ]

theorem relation (hc : IsCocycle θ c) (h : surfaceWord a b Fin.elim0 = 1) :
    ∑ j, fox θ a b j * c (Sum.elim a b j) = 0 := by
  rw [← hc.apply_one, ← h, surfaceWord, List.ofFn_zero, List.prod_nil, mul_one,
    hc.apply_prod fun _ => map_commutator .., prym_lemma8]
  simp only [hc.apply_commutator, Sum.elim_inl, Sum.elim_inr]

end IsCocycle

def affine (t : Rˣ) (v : R) : GL (Fin 2) R :=
  ⟨!![t, v; 0, 1], !![↑t⁻¹, -(↑t⁻¹ * v); 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

theorem affine_one_zero : affine (1 : Rˣ) 0 = 1 := Units.ext Matrix.one_fin_two.symm

theorem affine_mul (t t' : Rˣ) (v v' : R) :
    affine t v * affine t' v' = affine (t * t') (v + t * v') :=
  Units.ext (by simp [affine, add_comm])

theorem affine_commutator (t t' : Rˣ) (v v' : R) :
    affine t v * affine t' v' * (affine t v)⁻¹ * (affine t' v')⁻¹ =
      affine 1 ((1 - t') * v - (1 - t) * v') := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  simp only [affine_mul, one_mul, Units.val_one]
  exact congrArg₂ affine (mul_comm _ _) (by ring)

theorem prod_affine (v : Fin g → R) :
    (List.ofFn fun i => affine 1 (v i)).prod = affine 1 (∑ i, v i) := by
  induction g with
  | zero => simp [affine_one_zero]
  | succ g ih => simp [ih, affine_mul, Fin.sum_univ_succ]

variable [TopologicalSpace F]

theorem presentation_iff {n : ℕ} {y : Fin n → F} :
    IsSurfacePresentation a b y ↔ AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b y := by
  simp only [IsSurfacePresentation, funext_iff]
  rfl

variable [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F] [TopologicalSpace R]

theorem generator_induction (h : IsSurfacePresentation a b Fin.elim0) {P : F → Prop}
    (closed : IsClosed {x | P x}) (one : P 1) (mul : ∀ x y, P x → P y → P (x * y))
    (generator : ∀ j, P (Sum.elim a b j)) (x : F) : P x := by
  have hx : x ∈ closure (Subgroup.closure {x | P x} : Set F) :=
    (Layers.Cusps.topologicalClosure_eq_top h (H := .closure {x | P x})
      (fun i => Subgroup.subset_closure (generator (.inl i)))
      (fun i => Subgroup.subset_closure (generator (.inr i))) (·.elim0)).ge trivial
  rw [← closure_submonoidClosure_eq_closure_subgroupClosure] at hx
  exact closure_minimal
    (fun _ => Submonoid.closure_induction (fun _ h => h) one fun x y _ _ => mul x y) closed hx

theorem IsCocycle.apply_mem (hc : IsCocycle θ c) (h : IsSurfacePresentation a b Fin.elim0)
    (hcont : Continuous c) {P : AddSubgroup R} (hP : IsClosed (P : Set R))
    (hmul : ∀ x, ∀ v ∈ P, θ x * v ∈ P) {s : Fin g ⊕ Fin g}
    (hdiv : ∀ v, (1 - θ (Sum.elim a b s)) * v ∈ P → v ∈ P)
    (hgen : ∀ j ≠ s.swap, c (Sum.elim a b j) ∈ P) : ∀ x, c x ∈ P := by
  refine generator_induction h (hP.preimage hcont) (hc.apply_one ▸ P.zero_mem)
    (fun x y hx hy => hc x y ▸ P.add_mem hx (hmul x _ hy)) fun j => ?_
  obtain hj | rfl := ne_or_eq j s.swap
  · exact hgen j hj
  have hfox (j) {v} (hv : v ∈ P) : fox θ a b j * v ∈ P := by
    cases j <;> simp [fox, sub_mul, P.sub_mem, hv, hmul]
  have := P.zero_mem
  rw [← hc.relation h.1, ← Finset.add_sum_erase _ _ (Finset.mem_univ s.swap),
    P.add_mem_cancel_right (P.sum_mem fun j hj => hfox j (hgen j (Finset.ne_of_mem_erase hj)))]
    at this
  obtain e | e := prym_lemma2 θ a b s <;>
    exact hdiv _ (by simpa only [e, neg_mul, neg_mem_iff] using this)

theorem exists_cocycle [T2Space F] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
    [TotallyDisconnectedSpace R] (h : IsSurfacePresentation a b Fin.elim0) (hθ : Continuous θ)
    {u : Fin g ⊕ Fin g → R} (hu : ∑ j, fox θ a b j * u j = 0) :
    ∃ c, Continuous c ∧ IsCocycle θ c ∧ ∀ j, c (Sum.elim a b j) = u j := by
  have : CompactSpace (Matrix (Fin 2) (Fin 2) R) := Pi.compactSpace
  have : TotallyDisconnectedSpace (Matrix (Fin 2) (Fin 2) R) := Pi.totallyDisconnectedSpace
  have : TotallyDisconnectedSpace (GL (Fin 2) R) :=
    ⟨isTotallyDisconnected_of_image Units.continuous_val.continuousOn Units.val_injective
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  let m (j) := affine (θ.toHomUnits (Sum.elim a b j)) (u j)
  have hm : surfaceWord (m ∘ .inl) (m ∘ .inr) Fin.elim0 = 1 := by
    simp only [surfaceWord, m, Function.comp_apply, affine_commutator, prod_affine, List.ofFn_zero,
      List.prod_nil, mul_one]
    exact (congrArg (affine 1) ((prym_lemma8 u).symm.trans hu)).trans affine_one_zero
  obtain ⟨ψ, hψ, ha, hb, -⟩ := AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups.exists_continuous_hom_of_rel_eq_one (presentation_iff.1 h) hm
  have hgen : ∀ j, ψ (Sum.elim a b j) = m j := Sum.rec ha hb
  have hcont (i j) : Continuous fun x => (ψ x).1 i j := (Units.continuous_val.comp hψ).matrix_elem i j
  have shape : ∀ x, (ψ x).1 0 0 = θ x ∧ (ψ x).1 1 0 = 0 ∧ (ψ x).1 1 1 = 1 :=
    generator_induction h ((isClosed_eq (hcont 0 0) hθ).and
      ((isClosed_eq (hcont 1 0) continuous_const).and (isClosed_eq (hcont 1 1) continuous_const)))
      (by simp) (fun x y hx hy => by simp [Matrix.mul_apply, hx, hy])
      fun j => by simp [hgen, m, affine]
  exact ⟨_, hcont 0 1, fun x y => by simp [Matrix.mul_apply, shape, add_comm],
    fun j => by simp [hgen, m, affine]⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Cocycles
