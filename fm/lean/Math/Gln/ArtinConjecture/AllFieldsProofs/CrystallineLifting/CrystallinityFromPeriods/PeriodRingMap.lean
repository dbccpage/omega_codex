import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.CrystallinityFromPeriods.Admissibility
set_option autoImplicit false
open PadicHodge PadicHodge.W PadicHodge.G
open scoped TensorProduct
noncomputable section
namespace ArtinAllFieldsProofs.CrystallineAdmissibility
variable {p : ℕ} [Fact p.Prime]

theorem exists_equivariant_map_amax_acris (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : AmaxWithCoefficients p (OE E) →+* OE E ⊗[ℤ_[p]] Acris p,
    (∀ a, G (aM p _ (aR p _ a)) = a ⊗ₜ 1) ∧ (∀ b, G (aM p _ (iR p _ b)) = 1 ⊗ₜ aC (φA b)) ∧
    (∀ g z, G ((mσ _ g).M z) = coeffTensorMap _ (eA (good_σ g)) (G z)) ∧
    ∀ z, G ((mφ p _).M z) = coeffTensorMap _ (eA (good_φ (p := p))) (G z) := by
  obtain ⟨G, a1, a2, a3⟩ := ex_psi E
  refine ⟨G, a1, a2, a3, fun z => ?_⟩
  have := acris_isAdicComplete_span_p (p := p)
  obtain ⟨hc, ht⟩ := isAdicComplete_tensor_and_torsionFree (O := OE E) (acris_eq_zero_of_p_mul_eq_zero₂ (p := p))
  refine M_ext E ht (fun _ => haus_dvd _) (G.comp (mφ p _).M) ((coeffTensorMap _ (eA good_φ)).toRingHom.comp G)
    (fun a => ?_) (fun b => ?_) z
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_coeff, a1, a1]; simp [coeffTensorMap, mφ]
  · rw [RingHom.comp_apply, RingHom.comp_apply, Mor.M_alg, Mor.morphism_map_ainf, a2, a2]
    simp [coeffTensorMap, mφ, eA_aC_eq_aC_map]

theorem exists_equivariant_map_bmax_bcris (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ G : BmaxPlusWithCoefficients p (OE E) →+* BcrisWithClosureCoefficients p,
    (∀ a, G (rB p _ (aR p _ a)) = algebraMap (Qp p) _ a) ∧ IsUnit (G (tB p _)) ∧
    (∀ g z, G ((mσ _ g).B z) = algClosureTensorMap (σB g) (G z)) ∧
    ∀ z, G ((mφ p _).B z) = coeffTensorMap (Qp p) (φB (p := p)) (G z) := by
  obtain ⟨G, a1, a2, a3, a4⟩ := exists_equivariant_map_amax_acris E
  obtain ⟨o, ho⟩ : ∃ o : OE E ⊗[ℤ_[p]] Acris p →+* Qp p ⊗[ℤ_[p]] Bcris p,
      ∀ a b, o (a ⊗ₜ b) = a.1 ⊗ₜ cB b :=
    ⟨(Algebra.TensorProduct.map (OE E).val cB).toRingHom, fun _ _ => rfl⟩
  have h1 : ∀ g x, o (coeffTensorMap _ (eA (good_σ g)) x) = algClosureTensorMap (σB g) (o x) := fun g x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coeffTensorMap, algClosureTensorMap, ho, σB, extendBcris_acrisToBcris]
    | add a b h h' => simp only [map_add, h, h']
  have h2 : ∀ x, o (coeffTensorMap _ (eA (good_φ (p := p))) x) = coeffTensorMap (Qp p) (φB (p := p)) (o x) := fun x => by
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
      (k := (coeffTensorMap (Qp p) (φB (p := p))).toRingHom.comp F) (RingHom.ext fun z => ?_))⟩
  · rw [((t_mu (A := OE E)).map F).isUnit_iff, show F (rB p _ _) = _ from hF (aM p _ _), a2, ho]
    exact (mu_unit (good_φ.mu _ ⟨_, untilt_epsilonRoot_pow_eq_one_and_ne_one.1, fun h => eps_ne (sub_eq_zero.2 h), rfl⟩)).map
      (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := Qp p))
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a3, h1]; rfl
  · simp only [RingHom.comp_apply]
    rw [Mor.B_alg, hF, hF, a4, h2]; rfl

end ArtinAllFieldsProofs.CrystallineAdmissibility
