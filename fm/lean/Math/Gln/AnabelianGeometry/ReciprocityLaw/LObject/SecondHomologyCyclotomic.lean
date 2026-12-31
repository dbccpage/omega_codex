import Gln.AnabelianGeometry.ReciprocityLaw.LObject.SecondHomologyCharacter
import Gln.AnabelianGeometry.ReciprocityLaw.LObject.PuncturedCurve

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
open Function CompletedGroupRing

namespace SecondHomology

variable {K : Type} [Field K] {X' X : Extension K} (φ : Filling X' X) (p : Presentation X') {ℓ : ℕ}
  [Fact ℓ.Prime]

def HasWindingNumber (a : CompletedGroupRing ℓ X'.E) (m : ℤ_[ℓ]) : Prop :=
  ∃ u, p.row ℓ ⬝ᵥ u = a ∧ (∀ k, map ℓ φ.map φ.continuous (u (.inl k)) = 0) ∧
    ∑ i, augmentation ℓ X'.E (u (.inr i)) = m

theorem isClosed_hasWindingNumber : IsClosed {y : CompletedGroupRing ℓ X'.E × ℤ_[ℓ] | HasWindingNumber φ p y.1 y.2} := by
  have := continuous_map (ℓ := ℓ) φ.map φ.continuous
  have := continuous_augmentation (ℓ := ℓ) (G := X'.E)
  have closed : IsClosed {y : (_ → CompletedGroupRing ℓ X'.E) × CompletedGroupRing ℓ X'.E × ℤ_[ℓ] |
      p.row ℓ ⬝ᵥ y.1 = y.2.1 ∧ (fun k => map ℓ φ.map φ.continuous (y.1 (.inl k))) = 0 ∧
        ∑ i, augmentation ℓ X'.E (y.1 (.inr i)) = y.2.2} := by
    refine .and ?_ (.and ?_ ?_) <;> exact isClosed_eq (by fun_prop) (by fun_prop)
  convert isClosedMap_snd_of_compactSpace _ closed
  ext ⟨a, m⟩
  simp [HasWindingNumber, funext_iff]

section
variable {φ p} {a b : CompletedGroupRing ℓ X'.E} {m m' : ℤ_[ℓ]}

theorem HasWindingNumber.add (h : HasWindingNumber φ p a m) (h' : HasWindingNumber φ p b m') : HasWindingNumber φ p (a + b) (m + m') := by
  obtain ⟨u, rfl, hu, rfl⟩ := h
  obtain ⟨v, rfl, hv, rfl⟩ := h'
  exact ⟨u + v, dotProduct_add .., by simp [hu, hv], by simp [Finset.sum_add_distrib]⟩

theorem HasWindingNumber.mul (h : HasWindingNumber φ p a m) (b : CompletedGroupRing ℓ X'.E) :
    HasWindingNumber φ p (a * b) (m * augmentation ℓ X'.E b) := by
  obtain ⟨u, rfl, hu, rfl⟩ := h
  exact ⟨(u · * b), by simp only [dotProduct, Finset.sum_mul, mul_assoc], by simp [hu],
    by simp [Finset.sum_mul]⟩

theorem HasWindingNumber.zpow {y : X'.E} (h : HasWindingNumber φ p (of ℓ y - 1) 1) (k : ℤ) :
    HasWindingNumber φ p (of ℓ (y ^ k) - 1) k := by
  induction k with
  | zero => simpa using h.mul 0
  | succ k ih =>
    convert (ih.mul (of ℓ y)).add h using 1
    · rw [zpow_add_one, map_mul]
      noncomm_ring
    · simp
  | pred k ih =>
    convert (ih.add (h.mul (-1))).mul (of ℓ y⁻¹) using 1
    · simp [zpow_sub_one, sub_mul, ← map_mul]
    · simp [sub_eq_add_neg]

end

theorem map_row_loop (i : Fin p.n) : map ℓ φ.map φ.continuous (p.row ℓ (.inr i)) = 0 := by
  simp [Presentation.row, ← φ.coe_geometric, φ.geometric_loop p.cuspGroups]

variable [NumberField K]

theorem hasWindingNumber_conj (i : Fin p.n) (d : X'.Δ) : HasWindingNumber φ p (of ℓ (d * p.c i * d⁻¹).1 - 1) 1 := by
  obtain ⟨u, hu⟩ := ((foxResolution K X' p ℓ).exact₀ (of ℓ d.1 - 1)).1
    (by simp [MonoidHom.mem_ker.1 d.2])
  have path : HasWindingNumber φ p ((of ℓ d.1 - 1) * p.row ℓ (.inr i)) 0 :=
    ⟨(u · * p.row ℓ (.inr i)), by simp only [← hu, dotProduct, Finset.sum_mul, mul_assoc],
      by simp [map_row_loop], by simp [Presentation.row]⟩
  have loop : HasWindingNumber φ p (p.row ℓ (.inr i)) 1 :=
    ⟨Pi.single (.inr i) 1, by simp, by simp, by simp [Pi.single_apply, apply_ite]⟩
  convert (path.add loop).mul (of ℓ d.1⁻¹) using 1
  · rw [← add_one_mul, sub_add_cancel]
    simp [Presentation.row, mul_sub, sub_mul, ← map_mul]
  · simp

variable {ε : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ} (hε : p.ActsOnCusps ℓ ε) (e : X'.E)
include hε

theorem hasWindingNumber_mul_row (i : Fin p.n) : HasWindingNumber φ p (of ℓ e * p.row ℓ (.inr i)) (ε (X'.proj e)).val := by
  obtain ⟨j, d, h⟩ := hε e i
  have closed := (isClosed_hasWindingNumber φ p).preimage (f := fun y : X'.E × ℤ_[ℓ] => (of ℓ y.1 - 1, y.2))
    ((continuous_of.fst'.sub continuous_const).prodMk continuous_snd)
  have := closed.closure_subset_iff.2 (Set.range_subset_iff.2 fun k => by
    simpa using (hasWindingNumber_conj (ℓ := ℓ) φ p j d).zpow k) h
  replace : HasWindingNumber φ p (of ℓ (e * p.c i * e⁻¹) - 1) (ε (X'.proj e)).val := by simpa using this
  simpa [Presentation.row, mul_sub, sub_mul, ← map_mul] using this.mul (of ℓ e)

theorem exists_lift_filled (hn : p.n ≠ 0) {x D : (Fin p.g ⊕ Fin p.g) ⊕ Fin 0 → CompletedGroupRing ℓ X.E}
    (hx : ∀ k, map ℓ φ.map φ.continuous (p.row ℓ (.inl k)) = x (.inl k))
    (hD : ∀ k, map ℓ φ.map φ.continuous (p.column ℓ (.inl k)) = D (.inl k)) :
    ∃ t, Lifts x D x D (of ℓ (φ.map e)) t ∧ augmentation ℓ X.E t = (ε (X'.proj e)).val := by
  have h := foxResolution K X' p ℓ
  choose u hu using fun k => (h.exact₀ (of ℓ e * p.row ℓ (.inl k))).1 (by simp [map_row h])
  choose v hv support total using hasWindingNumber_mul_row φ p hε e
  obtain ⟨t, ht⟩ := exists_top (U := (Matrix.of (Sum.elim u v)).transpose) (a := of ℓ e) h
    (row_column h) (funext (Sum.rec hu hv))
  refine ⟨map ℓ φ.map φ.continuous t,
    ⟨.fromBlocks (.of fun i k => map ℓ φ.map φ.continuous (u k (.inl i))) 0 0 0, ?_, ?_⟩, ?_⟩
  · refine funext (Sum.forall.2 ⟨fun k => ?_, finZeroElim⟩)
    simpa [Matrix.vecMul, dotProduct, hx, map_row_loop] using
      congrArg (map ℓ φ.map φ.continuous) (hu k)
  · refine funext (Sum.forall.2 ⟨fun k => ?_, finZeroElim⟩)
    simpa [Matrix.mulVec, dotProduct, hD, support] using
      congrArg (map ℓ φ.map φ.continuous) (congrFun ht (.inl k))
  have column (i) : augmentation ℓ X'.E (p.column ℓ i) = if i.isLeft then 0 else 1 :=
    (map_foxDerivative (augmentation ℓ X'.E).toRingHom 1 (by simp) _ _ _ i).trans (foxDerivative_one ..)
  have row (i) : ∑ j, augmentation ℓ X'.E (v j (.inr i)) = augmentation ℓ X'.E t := by
    simpa [Matrix.mulVec, dotProduct, column] using congrArg (augmentation ℓ X'.E) (congrFun ht (.inr i))
  simpa [row, total, hn] using
    Finset.sum_comm (s := .univ) (t := .univ) (f := fun i j => augmentation ℓ X'.E (v j (.inr i)))

theorem top_eq_cusp (φ : Filling X' X) (hn : p.n ≠ 0) (q : Presentation X) (hq : q.n = 0)
    {η : GaloisGroup K →ₜ* ℤ_[ℓ]ˣ} (hη : q.ActsOnTop ℓ η) : η (X'.proj e) = ε (X'.proj e) := by
  have filled := φ.isSurfacePresentation p.cuspGroups p.isPresentation
  have genus : 0 < p.g := Nat.pos_of_ne_zero fun hg => by
    obtain ⟨x, y, hxy⟩ := exists_mul_ne q.isPresentation (by have := q.hyperbolic; omega)
    have dense := Layers.Cusps.topologicalClosure_eq_top (H := ⊥) filled (fun i => (i.cast hg).elim0)
      (fun i => (i.cast hg).elim0) finZeroElim
    obtain rfl : x = 1 := closure_singleton.subset (dense.ge (Subgroup.mem_top x))
    simp at hxy
  have h := foxResolution K X q ℓ
  obtain ⟨x, D, h', hx, hD⟩ : ∃ x D : _ ⊕ Fin 0 → _, IsExact (map ℓ X.proj X.continuous) x D ∧
      (∀ k, map ℓ φ.map φ.continuous (p.row ℓ (.inl k)) = x (.inl k)) ∧
      ∀ k, map ℓ φ.map φ.continuous (p.column ℓ (.inl k)) = D (.inl k) := by
    refine ⟨_, _, LyndonResolution.isExact ℓ (j := X.Δ.subtype) filled genus continuous_subtype_val
      X.Δ.subtype_injective X.continuous X.surjective X.Δ.range_subtype,
      by simp [Presentation.row], fun k => ?_⟩
    rw [Presentation.column, map_foxDerivative _ (((of ℓ).comp X.Δ.subtype).comp φ.geometric) (by simp),
      LyndonResolution.foxDerivative_comp]
    simp [foxDerivative, comp_def, φ.geometric_loop p.cuspGroups]
  obtain ⟨s, hs, value⟩ := exists_lift_filled φ p hε e hn hx hD
  obtain ⟨t, U, h₁, h₂⟩ := exists_lifts h (map_row h) (row_column h) (of ℓ (φ.map e))
  have same : augmentation ℓ X.E t = augmentation ℓ X.E s := Lifts.independent h h'
    (augmentation ℓ X.E).toRingHom (map_column q hq _ (by simp)) ⟨U, h₁, h₂⟩ hs
  ext
  simpa [same, value, φ.proj_map] using congrArg (augmentation ℓ _) (hη _ ⟨U, t, h₁, h₂⟩).symm

end SecondHomology

open SecondHomology in
theorem topCyclotomic (riemann : TypeOfModel) (character : CuspCharacter)
    (cyclotomic : CuspCyclotomic) : TopCyclotomic := by
  intro K _ _ X _ M q ℓ _ η hq hη σ
  obtain ⟨X', ⟨M'⟩, ⟨φ⟩, ⟨I, hI⟩, conj⟩ := exists_filling M
    (q.cuspGroups.trans (Set.eq_empty_of_forall_notMem fun _ ⟨i, _⟩ => (i.cast hq).elim0))
  obtain ⟨x, y, hxy⟩ := φ.geometric_surjective.exists₂.1
    (exists_mul_ne q.isPresentation (by have := q.hyperbolic; omega))
  have hX : X'.IsHyperbolic :=
    ⟨riemann K K X' M' ⟨x, y, ne_of_apply_ne φ.geometric (by simpa using hxy)⟩, conj⟩
  obtain ⟨g, n, hgn, a, b, c, h, hc⟩ := hX.type
  let p : Presentation X' := ⟨g, n, a, b, c, hgn, h, hc⟩
  obtain ⟨i, -⟩ := hc.subset hI
  obtain ⟨ε, hε⟩ := character K X' hX p ℓ i.pos.ne'
  obtain ⟨e, rfl⟩ := X'.surjective σ
  rw [top_eq_cusp p hε e φ i.pos.ne' q hq hη, cyclotomic K X' hX M' p ℓ ε i.pos.ne' hε]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject
