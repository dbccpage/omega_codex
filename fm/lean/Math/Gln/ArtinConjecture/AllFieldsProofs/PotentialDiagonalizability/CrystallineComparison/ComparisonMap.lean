import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.FrobeniusMaxToCrystalline
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open Ideal
open scoped Nat TensorProduct Classical
noncomputable section
namespace ArtinAllFieldsProofs.InvariantBasisComparison
open PadicHodge PadicHodge.W
variable {p : ℕ} [Fact p.Prime]

theorem exPsiM (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : AmaxWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] Acris p,
    (∀ a, G (aM p _ (aR p _ a)) = a ⊗ₜ 1) ∧ (∀ b, G (aM p _ (iR p _ b)) = 1 ⊗ₜ aC (φA b)) ∧
    (∀ g z, G ((mσ _ g).M z) = coeffTensorMap _ (eA (good_σ g)) (G z)) ∧
    ∀ z, G ((mφ p _).M z) = coeffTensorMap _ (eA good_φ) (G z) := by
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  obtain ⟨g0, g0t⟩ : ∃ g0 : AinfWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] Acris p,
      ∀ a b, g0 (aR p _ a * iR p _ b) = a ⊗ₜ aC (φA b) :=
    ⟨(coeffTensorMap (OE E) (aC.comp φA)).toRingHom.comp (eR E).symm.toRingHom, fun a b => by
      simp [← eR_tmul_eq_aR_mul_iR, coeffTensorMap]⟩
  obtain ⟨G, Ga⟩ := ex_M ht g0 fun b hb => by
    obtain ⟨c, hc⟩ := φJ hb
    have := g0t 1 b
    rw [map_one, one_mul, hc] at this
    exact ⟨1 ⊗ₜ c, by rw [this, ← nsmul_eq_mul, ← nsmul_eq_mul, TensorProduct.tmul_smul]⟩
  have a1 : ∀ a, G (aM p _ (aR p _ a)) = a ⊗ₜ 1 := fun a => by
    have := g0t a 1
    rwa [map_one, mul_one, map_one, map_one, ← Ga] at this
  have a2 : ∀ b, G (aM p _ (iR p _ b)) = 1 ⊗ₜ aC (φA b) := fun b => by
    have := g0t 1 b
    rwa [map_one, one_mul, ← Ga] at this
  refine ⟨G, a1, a2, fun g => M_ext E ht (fun _ => haus_dvd _) (G.comp (mσ _ g).M)
    ((coeffTensorMap _ (eA (good_σ g))).toRingHom.comp G) (fun a => ?_) fun b => ?_,
    M_ext E ht (fun _ => haus_dvd _) (G.comp (mφ p _).M)
    ((coeffTensorMap _ (eA good_φ)).toRingHom.comp G) (fun a => ?_) fun b => ?_⟩
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_coeff, a1, a1]; simp [coeffTensorMap, mσ]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_ainf, a2, a2]
    simp [coeffTensorMap, mσ, eA_aC_eq_aC_map, σA_φA]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_coeff, a1, a1]; simp [coeffTensorMap, mφ]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_ainf, a2, a2]
    simp [coeffTensorMap, mφ, eA_aC_eq_aC_map]

theorem exPsiφ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p,
    (∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) ∧ IsUnit (G (tB p _)) ∧
    (∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) ∧
    ∀ z, G ((mφ p _).B z) = coeffTensorMap (Qp p) φB (G z) := by
  obtain ⟨G, a1, a2, a3, a4⟩ := exPsiM E
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 : ∀ g x, o (coeffTensorMap _ (eA (good_σ g)) x) = algClosureTensorMap (σB g) (o x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, σB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  have h2 : ∀ x, o (coeffTensorMap _ (eA good_φ) x) = coeffTensorMap (Qp p) φB (o x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, ho, φB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  obtain ⟨F, hF⟩ : ∃ F : BmaxPlusWithCoefficients p (OE E) →+* Qp p ⊗[ℤ_[p]] Bcris p, ∀ z, F (mB p _ z) = o (G z) :=
    ⟨IsLocalization.Away.lift (p : AmaxWithCoefficients p (OE E)) (g := o.comp G) (by rw [map_natCast]; exact p_unit_T),
      IsLocalization.Away.lift_eq _ _⟩
  refine ⟨F, fun a => (hF (aM p _ (aR p _ a))).trans (by rw [a1, ho, map_one]; rfl), ?_, fun g => RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mσ _ g).B)
      (k := (algClosureTensorMap (σB g)).toRingHom.comp F) (RingHom.ext fun z => ?_)), RingHom.congr_fun
    (IsLocalization.ringHom_ext (Submonoid.powers (p : AmaxWithCoefficients p (OE E))) (j := F.comp (mφ p _).B)
      (k := (coeffTensorMap (Qp p) φB).toRingHom.comp F) (RingHom.ext fun z => ?_))⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, h1]; rfl
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a4, h2]; rfl
end ArtinAllFieldsProofs.InvariantBasisComparison
