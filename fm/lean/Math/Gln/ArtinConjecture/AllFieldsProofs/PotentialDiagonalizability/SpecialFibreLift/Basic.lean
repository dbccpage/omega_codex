import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Filtrations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EmbeddingComponentsPointLift
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem lies_ex {𝒦 E : PadicCoeffField p} (hs : Splits 𝒦 E) (σ : Sg E) : ∃ τ : SgK 𝒦 E, Lies σ τ := by
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits (F := ℚ_[p]) (E := Qp p) (K := Qp p)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) (L := E) σ
  let e := AlgEquiv.ofBijective φ (Algebra.IsAlgebraic.algHom_bijective φ)
  have mem : ∀ b : 𝒦, e.symm (b : Qp p) ∈ E := fun b => hs (e.symm.toAlgHom.comp 𝒦.val) b
  refine ⟨(e.symm.toAlgHom.comp 𝒦.val).codRestrict E.toSubalgebra mem, fun b => ?_⟩
  rw [← hφ]
  exact e.apply_symm_apply (b : Qp p)

theorem lies_uniq {𝒦 E : PadicCoeffField p} {σ : Sg E} {τ τ' : SgK 𝒦 E} (h : Lies σ τ) (h' : Lies σ τ') : τ = τ' :=
  AlgHom.ext fun b => σ.injective ((h b).trans (h' b).symm)

theorem liftLam_card {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {n N : ℕ}
    (st : Fin N → SgK 𝒦 E × ℕ) (σ : Sg E) (l : Fin n) :
    liftLam (lamOfK n st) σ l = (Finset.univ.filter fun i => Lies σ (st i).1 ∧ l.val < (st i).2).card := by
  unfold liftLam
  split_ifs with h
  · unfold lamOfK
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, hl⟩
      exact ⟨e ▸ h.choose_spec, hl⟩
    · rintro ⟨hl', hl⟩
      exact ⟨lies_uniq hl' h.choose_spec, hl⟩
  · symm
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ hi => h ⟨_, hi.1⟩

theorem component_xi_associated (hB : T.BdRPlusProperties p) (hC : T.Cmp p) {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦]
    [FiniteDimensional ℚ_[p] E] (hs : Splits 𝒦 E) (X : DistinguishedElementData 𝒦 E) (σ : Sg E) (τ : SgK 𝒦 E) :
    Associated (cSp hC σ (tensorAinfToDeRham (X.ξ τ))) (if Lies σ τ then aD p (xi p) else 1) := by
  obtain ⟨_, _, hξ⟩ := hB.dom
  obtain ⟨τ0, h0⟩ := lies_ex hs σ
  let F : IntegersTensorAinf E →+* BdRPlus p := (cSp hC σ).comp tensorAinfToDeRham
  have hF1 : F ((1 : OE E) ⊗ₜ xi p) = aD p (xi p) := by
    obtain ⟨f, -, e⟩ := hB.alg
    have h1 : (σ ⟨((1 : OE E) : Qp p), (1 : OE E).2.1⟩ : Qp p) = 1 := by
      have : (⟨((1 : OE E) : Qp p), (1 : OE E).2.1⟩ : E) = 1 := rfl
      rw [this, map_one]
    show cS hC σ (tD ((1 : OE E) ⊗ₜ xi p)) = _
    rw [cS_tmul, h1, ← e, map_one, one_mul]
  have hprod : Associated (∏ t, F (X.ξ t)) (aD p (xi p)) := by
    have := X.prod.map F
    rwa [map_prod, hF1] at this
  have hdvd : aD p (xi p) ∣ F (X.ξ τ0) := by
    have h := (X.ker σ τ0 _ h0 (isTh_cS hB hC σ)).1
    have hk : F (X.ξ τ0) ∈ RingHom.ker (thD p) := h
    rwa [hB.ker, Ideal.mem_span_singleton] at hk
  obtain ⟨c, hc⟩ := hdvd
  have split : ∏ t, F (X.ξ t) = F (X.ξ τ0) * ∏ t ∈ Finset.univ.erase τ0, F (X.ξ t) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
  obtain ⟨u, hu⟩ := hprod
  have hunit : IsUnit (c * ∏ t ∈ Finset.univ.erase τ0, F (X.ξ t)) := by
    refine ⟨Units.mkOfMulEqOne _ u (mul_left_cancel₀ hξ.ne_zero ?_), rfl⟩
    rw [mul_one]
    conv_rhs => rw [← hu]
    rw [split, hc]
    ring
  by_cases hl : Lies σ τ
  · obtain rfl := lies_uniq hl h0
    rw [if_pos hl]
    show Associated (F (X.ξ τ)) _
    rw [hc]
    exact (associated_mul_unit_right _ _ (isUnit_of_mul_isUnit_left hunit)).symm
  · rw [if_neg hl]
    have hne : τ ≠ τ0 := fun e => hl (e ▸ h0)
    refine associated_one_iff_isUnit.2 (isUnit_of_dvd_unit ?_ (isUnit_of_mul_isUnit_right hunit))
    exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)

theorem breuilKisinCoeffSubmodule_alg (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] :
    ∃ A : Subalgebra (OE E) (IntegersTensorAinf E), ∀ r, r ∈ A ↔ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x := by
  have hUn : BreuilKisin.Un B.𝒦 B.x := by
    refine ⟨inferInstance, B.π, ⟨B.unif.1, fun h => ?_, B.unif.2.2.1, B.unif.2.2.2⟩, B.h5.untilt⟩
    have := B.unif.2.1
    rw [h, norm_zero] at this
    exact lt_irrefl _ this
  obtain ⟨S₀, hS₀⟩ := (BreuilKisin.sf' p B.𝒦 B.x hUn).ring 1 one_pos
  rw [pow_one] at hS₀
  exact ⟨BreuilKisin.E.SO E S₀, fun r => by rw [← BreuilKisin.E.SO_eq (E := E) S₀ hS₀]; rfl⟩

end ArtinAllFieldsProofs.EmbeddingComponentsPointLift
