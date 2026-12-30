import Gln.AnabelianGeometry.SectionConjecture.Specialisation.OrdersAndResidueAction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.OneBranchPointSpecialisation
open scoped IntermediateField Classical
open Filter Module

section stab
variable {F L M : Type} [Field F] [Field L] [Field M] [Algebra F L] [Algebra L M] [Algebra F M] [IsScalarTower F L M]

theorem mem_stab {w : ValuationSubring L} {σ : L ≃ₐ[F] L} : σ ∈ stab F w ↔ ∀ x, σ x ∈ w ↔ x ∈ w := Iff.rfl

theorem res_apply [Normal F L] (τ : M ≃ₐ[F] M) (x : L) :
    algebraMap L M (AlgEquiv.restrictNormalHom L τ x) = τ (algebraMap L M x) := AlgEquiv.restrictNormal_commutes τ L x

theorem stab_comap (hB : Basics) [Normal F L] [Normal F M] (w : ValuationSubring M) :
    stab F (w.comap (algebraMap L M)) = (stab F w).map (AlgEquiv.restrictNormalHom L) := by
  ext σ
  constructor
  · intro hσ
    obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M σ
    have := Normal.tower_top_of_normal F L M
    obtain ⟨ρ, hρ⟩ := hB.conj L M w (w.comap (τ : M →+* M)) (by
      ext x
      have := hσ x
      simp only [ValuationSubring.mem_comap, res_apply] at this
      exact this.symm)
    refine ⟨τ * ρ.restrictScalars F, hρ, AlgEquiv.ext fun x => (algebraMap L M).injective ?_⟩
    simp [res_apply]
  · rintro ⟨τ, hτ, rfl⟩ x
    simp only [ValuationSubring.mem_comap, res_apply]
    exact hτ _

theorem stab_conj {w w' : ValuationSubring L} {σ : L ≃ₐ[F] L} (h : ∀ x, σ x ∈ w' ↔ x ∈ w) :
    stab F w' = (stab F w).map (MulAut.conj σ).toMonoidHom := by
  have h' : ∀ x, σ⁻¹ x ∈ w ↔ x ∈ w' := fun x => by rw [← h]; simp
  ext τ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_stab, mem_stab]
  simp only [AlgEquiv.mul_apply, h']
  refine ⟨fun H x => (H _).trans (h x), fun H x => ?_⟩
  obtain ⟨x, rfl⟩ := σ.surjective x
  exact (H x).trans (h x).symm

theorem cusps_eq (hB : Basics) [Normal F L] {η : ValuationSubring F} {c : ValuationSubring L} (hc : c.comap (algebraMap F L) = η) :
    cusps {η} = Set.range fun σ : L ≃ₐ[F] L => (stab F c).map (MulAut.conj σ).toMonoidHom := by
  ext I
  constructor
  · rintro ⟨c', hc', rfl⟩
    obtain ⟨σ, hσ⟩ := hB.conj F L c c' (hc.trans hc'.symm)
    exact ⟨σ, (stab_conj hσ).symm⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨c.comap (σ.symm : L →+* L), ?_, (stab_conj fun x => by simp).symm⟩
    rw [Set.mem_singleton_iff, ← hc]
    ext x
    simp

theorem image_cusps (hB : Basics) {F' L' : Type} [Field F'] [Field L'] [Algebra F' L'] [Normal F L] [Normal F' L']
    (e : (L ≃ₐ[F] L) ≃* (L' ≃ₐ[F'] L')) {η : ValuationSubring F} {c : ValuationSubring L} (hc : c.comap (algebraMap F L) = η)
    {x : ValuationSubring F'} {c' : ValuationSubring L'} (hc' : c'.comap (algebraMap F' L') = x)
    (h : (stab F c).map e.toMonoidHom = stab F' c') : Subgroup.map e.toMonoidHom '' cusps {η} = cusps {x} := by
  rw [cusps_eq hB hc, cusps_eq hB hc', ← Set.range_comp, ← e.surjective.range_comp]
  congr 1
  funext σ
  simp only [Function.comp_apply, ← h, Subgroup.map_map]
  congr 1
  ext τ : 1
  simp

def up (σ : M ≃ₐ[F] M) (h : ∀ x, σ (algebraMap L M x) = algebraMap L M x) : M ≃ₐ[L] M := { σ with commutes' := h }

theorem eq_one_of_stab_eq_bot {w : ValuationSubring M} (hw : stab L w = ⊥) {σ : M ≃ₐ[F] M} (hσ : σ ∈ stab F w)
    (h : ∀ x, σ (algebraMap L M x) = algebraMap L M x) : σ = 1 := by
  have h1 : up σ h ∈ stab L w := hσ
  rw [hw, Subgroup.mem_bot] at h1
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h1 x
end stab

section kummer
variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem root_isAlgebraic {ζ : L} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) : IsAlgebraic k ζ :=
  IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn) (h ▸ isAlgebraic_one)

theorem kummer_fix (hRR : RiemannRochStatement) (hB : Basics) [IsAlgClosed k] [FiniteDimensional F L] [IsGalois F L] (hF : IsCurve k F)
    (w : Place k L) {z : L} {h : F} {n : ℕ} (hn : n ≠ 0) (hz : z ^ n = algebraMap F L h)
    (hd : (n : ℤ) ∣ ord (w.1.comap (algebraMap F L)) h) {σ : L ≃ₐ[F] L} (hσ : σ ∈ stab F w.1) : σ z = z := by
  rcases eq_or_ne z 0 with rfl | h0
  · simp
  obtain ⟨hL, hi⟩ := hB.index k F L hF
  obtain ⟨-, hv, ho⟩ := hi w
  have hw := (hRR k L hL).isDiscreteValuationRingPlace w
  obtain ⟨c, hc⟩ := hd
  obtain ⟨π, hπ, hc'⟩ := exists_ord ((hRR k F hF).isDiscreteValuationRingPlace ⟨_, hv⟩) (-c)
  have hπ' : algebraMap F L π ≠ 0 := by simpa using hπ
  have hu : ord w.1 (algebraMap F L π * z) = 0 := by
    have h1 := ho h
    rw [← hz, ord_pow, hc] at h1
    have h2 : ord w.1 z = ram F w.1 * c := mul_left_cancel₀ (Nat.cast_ne_zero.2 hn : (n : ℤ) ≠ 0) (by rw [h1]; ring)
    rw [ord_mul hπ' h0, ho, hc', h2]; ring
  have h1 := (((hB.galois k F L hF w).2.1 σ).1 hσ).2 _ ((ord_nonneg_iff hw _).1 hu.ge)
  have h2 := mul_mem_nonunits h1 ((ord_nonneg_iff hw (algebraMap F L π * z)⁻¹).1 (by rw [ord_inv, hu]; rfl))
  obtain ⟨a, ha⟩ := hL.const (σ z / z) (root_isAlgebraic hn (by
    rw [div_pow, ← map_pow, hz, σ.commutes, ← hz, div_self (pow_ne_zero _ h0)]))
  have h3 : a - 1 = 0 := const_eq_zero w.2 (by
    convert h2 using 1
    rw [map_sub, ha, map_one, map_mul, σ.commutes]
    field_simp)
  rw [sub_eq_zero.1 h3, map_one] at ha
  exact (div_eq_one_iff_eq h0).1 ha.symm

theorem le_finrank [FiniteDimensional F L] {v : ValuationSubring F} {z : L} {h : F} {n : ℕ} (hz : z ^ n = algebraMap F L h)
    (hv : ord v h = 1) : n ≤ finrank F L := by
  have h1 := congrArg (fun y => ord v (Algebra.norm F y)) hz
  simp only [map_pow, Algebra.norm_algebraMap, ord_pow, hv, mul_one] at h1
  exact Nat.le_of_dvd finrank_pos (Int.natCast_dvd_natCast.1 ⟨_, h1.symm⟩)

theorem adjoin_algebraMap (t : F) : k⟮algebraMap F L t⟯ = k⟮t⟯.map (IsScalarTower.toAlgHom k F L) := by
  rw [IntermediateField.adjoin_map]; simp

theorem finrank_tower (t : F) : finrank k⟮algebraMap F L t⟯ L = finrank k⟮t⟯ F * finrank F L := by
  rw [finrank_mul_finrank, adjoin_algebraMap]
  exact (Algebra.finrank_eq_of_equiv_equiv (k⟮t⟯.equivMap (IsScalarTower.toAlgHom k F L)).toRingEquiv (RingEquiv.refl L)
    (by ext; rfl)).symm

theorem exists_tower [IsAlgClosed k] [CharZero k] [FiniteDimensional F L] [IsGalois F L] (h : F) {n : ℕ} (hn : n ≠ 0) :
    ∃ (F₁ M : Type) (_ : Field F₁) (_ : Field M) (_ : Algebra F F₁) (_ : Algebra F₁ M) (_ : Algebra L M) (_ : Algebra F M)
      (_ : IsScalarTower F F₁ M) (_ : IsScalarTower F L M) (_ : FiniteDimensional F M) (_ : IsGalois F F₁) (_ : IsGalois F M) (z : F₁),
      z ^ n = algebraMap F F₁ h ∧ finrank F F₁ ≤ n ∧ (∀ σ : F₁ ≃ₐ[F] F₁, σ z = z → σ = 1) ∧
      ∀ σ : M ≃ₐ[F] M, (∀ x, σ (algebraMap L M x) = algebraMap L M x) → (∀ x, σ (algebraMap F₁ M x) = algebraMap F₁ M x) → σ = 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  let E := AlgebraicClosure F
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F E h) (Nat.pos_of_ne_zero hn)
  let ι : L →ₐ[F] E := IsAlgClosed.lift
  have hzi : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have : FiniteDimensional F F⟮z⟯ := IntermediateField.adjoin.finiteDimensional hzi
  have : Normal F F⟮z⟯ := by
    rw [IntermediateField.normal_iff_forall_map_le]
    intro σ
    rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.adjoin_simple_le_iff]
    rcases eq_or_ne z 0 with rfl | h0
    · simp
    have h1 : IsAlgebraic k (σ z / z) := root_isAlgebraic hn (by
      rw [div_pow, ← map_pow, hz, σ.commutes, ← hz, div_self (pow_ne_zero _ h0)])
    obtain ⟨a, ha⟩ := h1.isIntegral.mem_range_algebraMap_of_minpoly_splits (K := k) (by simpa using IsAlgClosed.splits _)
    have : σ z = algebraMap F E (algebraMap k F a) * z := by
      rw [← IsScalarTower.algebraMap_apply, ha, div_mul_cancel₀ _ h0]
    rw [this]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self F z)
  have : Normal F ι.fieldRange := Normal.of_algEquiv (AlgEquiv.ofInjectiveField ι)
  have : FiniteDimensional F ι.fieldRange := (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
  let M : IntermediateField F E := ι.fieldRange ⊔ F⟮z⟯
  let i₁ : F⟮z⟯ →ₐ[F] M := IntermediateField.inclusion le_sup_right
  let i₂ : L →ₐ[F] M := ι.codRestrict M.toSubalgebra fun x => (le_sup_left : ι.fieldRange ≤ M) ⟨x, rfl⟩
  let := i₁.toRingHom.toAlgebra
  let := i₂.toRingHom.toAlgebra
  refine ⟨F⟮z⟯, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq fun x => (i₁.commutes x).symm, .of_algebraMap_eq fun x => (i₂.commutes x).symm, inferInstance, {}, {},
    IntermediateField.AdjoinSimple.gen F z, Subtype.ext hz, ?_, fun σ hσ => ?_, fun σ h₁ h₂ => ?_⟩
  · rw [IntermediateField.adjoin.finrank hzi]
    have := minpoly.min F z (Polynomial.monic_X_pow_sub_C h hn) (by simp [hz])
    rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hn)] at this
    exact Polynomial.natDegree_le_iff_degree_le.2 this
  · exact AlgEquiv.coe_toAlgHom_injective ((IntermediateField.adjoin.powerBasis hzi).algHom_ext hσ)
  · have : M ≤ (IntermediateField.fixedField (Subgroup.zpowers σ)).map M.val := by
      have key : ∀ x : M, σ x = x → x.1 ∈ (IntermediateField.fixedField (Subgroup.zpowers σ)).map M.val := fun x hx =>
        ⟨x, (IntermediateField.mem_fixedField_iff _ _).2 fun f hf =>
          (Subgroup.zpowers_le.2 (show σ ∈ MulAction.stabilizer _ x from hx) hf), rfl⟩
      refine sup_le ?_ fun x hx => key _ (h₂ ⟨x, hx⟩)
      rintro _ ⟨x, rfl⟩
      exact key _ (h₁ x)
    ext x : 1
    obtain ⟨y, hy, hyx⟩ := this x.2
    obtain rfl : y = x := Subtype.ext hyx
    exact (IntermediateField.mem_fixedField_iff _ _).1 hy σ (Subgroup.mem_zpowers σ)
end kummer

end SectionsAndComplements.FunctionField₂.OneBranchPointSpecialisation
