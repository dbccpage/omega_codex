import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupCount.IntegralMatrices
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.CoreHypotheses
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Matrix Classical Kronecker
open AutomorphyLiftingStatement (Ql)
noncomputable section
namespace ArtinGaloisProofs.UnitaryCountDimensionReduction

section tr
variable {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) {G : Type} [Group G] {κ : Type} [Fintype κ] [DecidableEq κ] {d : ℕ}

def fc (τc : G →* Matrix κ κ ℂ) (Φ : (Fin d → ℂ) → (G → κ → ℂ)) (g : G) : Fin d × κ → ℂ :=
  fun ik => (τc g⁻¹ *ᵥ Φ (Pi.single ik.1 1) g) ik.2

def Tr (τc : G →* Matrix κ κ ℂ) (W : Matrix (Fin d × κ) (Fin d × κ) ℂ) (Φ : (Fin d → ℂ) → (G → κ → ℂ)) (g : G) :
    Fin d × κ → Ql p := fun ik => ι.symm ((W *ᵥ fc τc Φ g) ik)

def τf (τc : G →* Matrix κ κ ℂ) (Λ : G →* Matrix (Fin d) (Fin d) ℂ) : G →* Matrix (Fin d × κ) (Fin d × κ) ℂ where
  toFun g := (Λ g⁻¹)ᵀ ⊗ₖ τc g
  map_one' := by simp
  map_mul' g h := by
    rw [mul_inv_rev, map_mul, Matrix.transpose_mul, map_mul, Matrix.mul_kronecker_mul]

theorem kron_mulVec (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix κ κ ℂ) (v : Fin d × κ → ℂ) (i : Fin d) (k : κ) :
    ((A ⊗ₖ B) *ᵥ v) (i, k) = ∑ i', A i i' * (B *ᵥ fun k' => v (i', k')) k := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun k' _ => by ring

theorem lin_expand {V : Type} [AddCommGroup V] [Module ℂ V] (Φ : (Fin d → ℂ) →ₗ[ℂ] V) (v : Fin d → ℂ) :
    Φ v = ∑ i, v i • Φ (Pi.single i 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Pi.single i (v i) = v i • (Pi.single i 1 : Fin d → ℂ) by
    ext j; by_cases h : j = i <;> simp [h], map_smul]

theorem twistedForm_mul_right (τc : G →* Matrix κ κ ℂ) (Λ : G →* Matrix (Fin d) (Fin d) ℂ) (Φ : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ))
    (u : G) (χ : ℂ) (hu : ∀ v x, Φ v (x * u) = χ • Φ (Λ u *ᵥ v) x) (x : G) :
    τf τc Λ u *ᵥ fc τc Φ (x * u) = χ • fc τc Φ x := by
  ext ⟨i, k⟩
  have h1 : ∀ i', (τc u *ᵥ fun k' => fc τc Φ (x * u) (i', k')) =
      χ • ∑ i'', Λ u i'' i' • fun k' => fc τc Φ x (i'', k') := by
    intro i'
    have e1 : (fun k' => fc τc Φ (x * u) (i', k')) = τc (x * u)⁻¹ *ᵥ Φ (Pi.single i' 1) (x * u) := rfl
    rw [e1, Matrix.mulVec_mulVec, ← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, hu,
      lin_expand Φ (Λ u *ᵥ Pi.single i' 1)]
    simp only [Matrix.mulVec_single_one, Finset.sum_apply, Matrix.mulVec_smul, Matrix.mulVec_sum, Pi.smul_apply]
    rfl
  simp only [τf, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [kron_mulVec]
  simp only [h1, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Matrix.transpose_apply]
  have h2 : ∑ i', Λ u⁻¹ i' i * (χ * ∑ i'', Λ u i'' i' * fc τc Φ x (i'', k)) =
      χ * ∑ i'', (Λ u * Λ u⁻¹) i'' i * fc τc Φ x (i'', k) := by
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i'' _ => Finset.sum_congr rfl fun i' _ => by ring
  rw [h2, ← map_mul, mul_inv_cancel, map_one]
  simp [Matrix.one_apply]

variable (τc : G →* Matrix κ κ ℂ) (W W' : Matrix (Fin d × κ) (Fin d × κ) ℂ)

theorem twistedForm_add (Φ Φ' : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ)) : fc τc ⇑(Φ + Φ') = fc τc Φ + fc τc Φ' := by
  funext g ik; simp [fc, Matrix.mulVec_add]

theorem twistedForm_smul (c : ℂ) (Φ : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ)) : fc τc ⇑(c • Φ) = c • fc τc Φ := by
  funext g ik; simp [fc, Matrix.mulVec_smul]

set_option maxSynthPendingDepth 3 in
attribute [-simp] Bool.cond_eq_ite Nat.factorization_def WithZero.inv_exp le_max_iff lt_max_iff lt_min_iff max_lt_iff min_le_iff min_lt_iff Set.image_insert_eq Function.Embedding.coe_trans iInf_of_isEmpty iSup_of_empty' Submodule.norm_coe Circle.norm_coe Associates.mk_eq_mk_iff_associated Associates.quot_mk_eq_mk Associates.quotient_mk_eq_mk TensorProduct.congr_symm Finsupp.ofSupportFinite_coe ENNReal.edist_eq_top_iff exteriorPower.finrank_eq Rat.padicValuation_cast ContinuousLinearMap.coe_le_coe_iff stdSimplex.add_eq_one List.tfae_cons_of_mem WeakPseudoEMetricSpace.edist_self in
attribute [-simp] AbsoluteValue.comp_apply AlgebraicGeometry.Spec.preimage_inj Associates.quotient_out CategoryTheory.Limits.Pi.lift_π CategoryTheory.Limits.Sigma.desc_ι CategoryTheory.Presieve.singleton_le_iff Circle.nnnorm_coe DoubleCoset.mk_mem_mul DoubleCoset.mk_mul_mem Fin.isEmpty_iff Fin.succAbove_le_iff Fin.succAbove_lt_iff Finset.insert_erase_eq_insert Finsupp.mapDomain_fun_id Homeomorph.smul_def HomologicalComplex.cyclesMap_inv HomologicalComplex.homologyMap_inv HomologicalComplex.opcyclesMap_inv LinearEquiv.congrRight_apply_apply LinearMap.coe_add List.Nodup.getElem_inj List.toFinset_dedup Matrix.GeneralLinearGroup.smul_def MeasureTheory.Measure.dirac_real_apply ModularForm.qExpansion_inj Multiset.esymm_zero MvPowerSeries.inv_pow NormedField.toAbsoluteValue_apply Polynomial.hasseDeriv_map Polynomial.natDegree_add_one Polynomial.natDegree_normalize Polynomial.natDegree_one_add Polynomial.rootSet_map PowerSeries.coeff_intCast_mul PowerSeries.coeff_mul_intCast PowerSeries.coeff_mul_natCast PowerSeries.coeff_mul_ofNat PowerSeries.coeff_natCast_mul PowerSeries.coeff_ofNat_mul QuotientGroup.quotientQuotientEquivQuotient_apply_mk Rat.padicValuation_natCast Real.abs_pi Representation.IntertwiningMap.coe_id Subgroup.map_center_eq ValuationSubring.ofSubring_toSubring WithBot.coe_bot_le WithTop.le_coe_top WithZero.exp_le_one_iff WithZero.exp_lt_one_iff WithZero.one_le_exp_iff WithZero.one_lt_exp_iff enorm_algebraMap' enorm_neg_pow expChar_one_iff expChar_prime_iff exteriorPower.coe_map isLeftRegular_natCast isRegular_natCast isRightRegular_natCast logDeriv_neg mem_lowerBounds_univ mem_upperBounds_univ nnnorm_neg_pow norm_neg_pow DerivedCategory.Q_map_single_map DerivedCategory.singleFunctorsPostcompQIso_hom_hom DerivedCategory.singleFunctorsPostcompQIso_inv_hom in
attribute [local simp] WithZero.exp_neg TensorProduct.congr_symm_tmul Submodule.coe_norm le_sup_iff lt_sup_iff lt_inf_iff sup_lt_iff inf_le_iff inf_lt_iff cond_true cond_false Finset.insert_erase in
set_option synthInstance.maxSize 640 in
theorem Tr_add (Φ Φ' : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ)) : Tr ι τc W ⇑(Φ + Φ') = Tr ι τc W Φ + Tr ι τc W Φ' := by
  funext g ik; simp [Tr, twistedForm_add, Matrix.mulVec_add]

theorem Tr_smul (c : ℂ) (Φ : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ)) : Tr ι τc W ⇑(c • Φ) = ι.symm c • Tr ι τc W Φ := by
  funext g ik; simp only [Tr, Pi.smul_apply, smul_eq_mul]; rw [twistedForm_smul, Pi.smul_apply, Matrix.mulVec_smul,
    Pi.smul_apply, smul_eq_mul, map_mul]

def TransportSemilinearMap : ((Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ)) →ₛₗ[ι.symm.toRingHom] (G → Fin d × κ → Ql p) where
  toFun Φ := Tr ι τc W Φ
  map_add' Φ Φ' := Tr_add ι τc W Φ Φ'
  map_smul' c Φ := Tr_smul ι τc W c Φ

theorem transportSemilinearMap_apply (Φ : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ)) : TransportSemilinearMap ι τc W Φ = Tr ι τc W Φ := rfl

theorem Tr_inj (hW : W' * W = 1) {Φ Φ' : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ)} (h : Tr ι τc W Φ = Tr ι τc W Φ') : Φ = Φ' := by
  have h1 : ∀ g, fc τc Φ g = fc τc Φ' g := by
    intro g
    have : W *ᵥ fc τc Φ g = W *ᵥ fc τc Φ' g := by
      funext ik; have := congrFun (congrFun h g) ik; simpa [Tr] using this
    have := congrArg (W' *ᵥ ·) this
    simpa [Matrix.mulVec_mulVec, hW] using this
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring (funext fun g => ?_)
  have e : ∀ Ψ : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ), Ψ (Pi.single i 1) g = τc g *ᵥ fun k => fc τc Ψ g (i, k) := by
    intro Ψ
    simp only [fc, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  change Φ (Pi.single i 1) g = Φ' (Pi.single i 1) g
  rw [e Φ, e Φ', h1 g]

theorem Tr_left {Γr : Type} [Group Γr] (jr : Γr →* G) (ρ : Γr →* Matrix κ κ ℂ) (hτ : ∀ γ, τc (jr γ) = ρ γ)
    (Φ : (Fin d → ℂ) → (G → κ → ℂ)) (hΦ : ∀ v γ x, Φ v (jr γ * x) = ρ γ *ᵥ Φ v x) (γ : Γr) (x : G) :
    Tr ι τc W Φ (jr γ * x) = Tr ι τc W Φ x := by
  have : fc τc Φ (jr γ * x) = fc τc Φ x := by
    funext ik
    simp only [fc, hΦ, Matrix.mulVec_mulVec, ← hτ, ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  unfold Tr; rw [this]

theorem Tr_right (hW : W' * W = 1) (Λ : G →* Matrix (Fin d) (Fin d) ℂ) (τp : G →* Matrix (Fin d × κ) (Fin d × κ) (Ql p))
    (hτp : ∀ g, (τp g).map ι = W * τf τc Λ g * W') (Φ : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ)) (u : G) (χ : ℂ)
    (hu : ∀ v x, Φ v (x * u) = χ • Φ (Λ u *ᵥ v) x) (x : G) :
    τp u *ᵥ Tr ι τc W Φ (x * u) = ι.symm χ • Tr ι τc W Φ x := by
  funext ik
  apply ι.injective
  have e1 : ι ((τp u *ᵥ Tr ι τc W Φ (x * u)) ik) = ((τp u).map ι *ᵥ (W *ᵥ fc τc Φ (x * u))) ik := by
    simp only [Tr, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, RingEquiv.apply_symm_apply]
  rw [e1, hτp, Matrix.mulVec_mulVec, mul_assoc, mul_assoc, hW, mul_one, ← Matrix.mulVec_mulVec,
    twistedForm_mul_right τc Λ Φ u χ hu x, Matrix.mulVec_smul]
  simp [Tr]

theorem one_of_one (Λ : G →* Matrix (Fin d) (Fin d) ℂ) {g : G} (h : Λ g = 1) : Λ g⁻¹ = 1 := by
  have := map_mul Λ g⁻¹ g
  rw [inv_mul_cancel, map_one, h, mul_one] at this; exact this.symm

theorem fc_sum_translate (Λ : G →* Matrix (Fin d) (Fin d) ℂ) (J : Finset G) (hΛ : ∀ g ∈ J, Λ g = 1)
    (Φ : (Fin d → ℂ) → (G → κ → ℂ)) (x : G) :
    fc τc (fun v y => ∑ g ∈ J, Φ v (y * g)) x = ∑ g ∈ J, τf τc Λ g *ᵥ fc τc Φ (x * g) := by
  funext ⟨i, k⟩
  simp only [fc, Finset.sum_apply, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun g hg => ?_
  simp only [τf, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [one_of_one Λ (hΛ g hg), Matrix.transpose_one, kron_mulVec]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have : (fun k' => fc τc Φ (x * g) (i, k')) = τc (x * g)⁻¹ *ᵥ Φ (Pi.single i 1) (x * g) := rfl
  rw [this, Matrix.mulVec_mulVec, ← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

theorem Tr_op (hW : W' * W = 1) (Λ : G →* Matrix (Fin d) (Fin d) ℂ)
    (τp : G →* Matrix (Fin d × κ) (Fin d × κ) (Ql p)) (hτp : ∀ g, (τp g).map ι = W * τf τc Λ g * W')
    (J : Finset G) (hΛ : ∀ g ∈ J, Λ g = 1) (Φ : (Fin d → ℂ) → (G → κ → ℂ)) (x : G) :
    Tr ι τc W (fun v y => ∑ g ∈ J, Φ v (y * g)) x = ∑ g ∈ J, τp g *ᵥ Tr ι τc W Φ (x * g) := by
  funext ik
  apply ι.injective
  have e1 : ∀ g, ι ((τp g *ᵥ Tr ι τc W Φ (x * g)) ik) = ((τp g).map ι *ᵥ (W *ᵥ fc τc Φ (x * g))) ik := by
    intro g
    simp only [Tr, Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, RingEquiv.apply_symm_apply]
  simp only [Finset.sum_apply, map_sum, e1, hτp]
  simp only [Tr, RingEquiv.apply_symm_apply]
  rw [fc_sum_translate τc Λ J hΛ Φ x, Matrix.mulVec_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun g _ => ?_
  have e2 : W * τf τc Λ g * W' * W = W * τf τc Λ g := by rw [mul_assoc (W * τf τc Λ g), hW, mul_one]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e2]

def Inv (τc : G →* Matrix κ κ ℂ) (W' : Matrix (Fin d × κ) (Fin d × κ) ℂ) (f : G → Fin d × κ → Ql p) :
    (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ) where
  toFun v x := τc x *ᵥ fun k => ∑ i, v i * (W' *ᵥ fun ik => ι (f x ik)) (i, k)
  map_add' v v' := by
    funext x; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ← Matrix.mulVec_add]; rfl
  map_smul' c v := by
    funext x; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]
    rw [← Matrix.mulVec_smul]; rfl

theorem fc_Inv_eq_mulVec (f : G → Fin d × κ → Ql p) (x : G) : fc τc (Inv ι τc W' f) x = W' *ᵥ fun ik => ι (f x ik) := by
  funext ⟨i, k⟩
  simp only [fc, Inv, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one,
    Matrix.one_mulVec]
  simp [Pi.single_apply]

theorem Tr_Inv (hW : W * W' = 1) (f : G → Fin d × κ → Ql p) : Tr ι τc W (Inv ι τc W' f) = f := by
  funext x ik
  simp only [Tr, fc_Inv_eq_mulVec, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec, RingEquiv.symm_apply_apply]

theorem linearMap_eq_of_twistedForm_eq {Φ Φ' : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ)} (h : ∀ g, fc τc Φ g = fc τc Φ' g) : Φ = Φ' := by
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring (funext fun g => ?_)
  have e : ∀ Ψ : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ), Ψ (Pi.single i 1) g = τc g *ᵥ fun k => fc τc Ψ g (i, k) := by
    intro Ψ
    simp only [fc, Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  change Φ (Pi.single i 1) g = Φ' (Pi.single i 1) g
  rw [e Φ, e Φ', h g]

theorem Inv_left {Γr : Type} [Group Γr] (jr : Γr →* G) (ρ : Γr →* Matrix κ κ ℂ) (hτ : ∀ γ, τc (jr γ) = ρ γ)
    (f : G → Fin d × κ → Ql p) (hf : ∀ γ x, f (jr γ * x) = f x) (v : Fin d → ℂ) (γ : Γr) (x : G) :
    Inv ι τc W' f v (jr γ * x) = ρ γ *ᵥ Inv ι τc W' f v x := by
  simp only [Inv, LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, hτ, Matrix.mulVec_mulVec]

theorem Inv_right (hW : W * W' = 1) (hW' : W' * W = 1) (Λ : G →* Matrix (Fin d) (Fin d) ℂ)
    (τp : G →* Matrix (Fin d × κ) (Fin d × κ) (Ql p)) (hτp : ∀ g, (τp g).map ι = W * τf τc Λ g * W')
    (f : G → Fin d × κ → Ql p) (u : G) (χ : ℂ) (hf : ∀ x, τp u *ᵥ f (x * u) = ι.symm χ • f x) (v : Fin d → ℂ) (x : G) :
    Inv ι τc W' f v (x * u) = χ • Inv ι τc W' f (Λ u *ᵥ v) x := by
  set Φ := Inv ι τc W' f
  let Φ₁ : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ) := (LinearMap.funLeft ℂ (κ → ℂ) (· * u)).comp Φ
  let Φ₂ : (Fin d → ℂ) →ₗ[ℂ] (G → κ → ℂ) := χ • Φ.comp (Matrix.toLin' (Λ u))
  have hι : ∀ y, (fun ik => ι (f (y * u) ik)) = χ • ((τp u⁻¹).map ι *ᵥ fun ik => ι (f y ik)) := by
    intro y
    have h1 : f (y * u) = τp u⁻¹ *ᵥ (ι.symm χ • f y) := by
      rw [← hf y, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
    funext ik
    rw [h1, Matrix.mulVec_smul]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, map_mul, map_sum, Matrix.map_apply,
      RingEquiv.apply_symm_apply]
  have hfc : ∀ y, fc τc Φ (y * u) = χ • (τf τc Λ u⁻¹ *ᵥ fc τc Φ y) := by
    intro y
    rw [fc_Inv_eq_mulVec, fc_Inv_eq_mulVec, hι, Matrix.mulVec_smul, hτp, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      show W' * (W * τf τc Λ u⁻¹ * W') = τf τc Λ u⁻¹ * W' by rw [← mul_assoc, ← mul_assoc, hW', one_mul],
      ← Matrix.mulVec_mulVec]
  have h1 : ∀ y, fc τc Φ₁ y = ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ τc u) *ᵥ fc τc Φ (y * u) := by
    intro y; funext ⟨i, k⟩
    rw [kron_mulVec]
    simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have : (fun k' => fc τc Φ (y * u) (i, k')) = τc (y * u)⁻¹ *ᵥ Φ (Pi.single i 1) (y * u) := rfl
    rw [this, Matrix.mulVec_mulVec, ← map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    rfl
  have h2 : ∀ y, fc τc Φ₂ y = χ • (((Λ u)ᵀ ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ fc τc Φ y) := by
    intro y; funext ⟨i, k⟩
    rw [Pi.smul_apply, kron_mulVec]
    simp only [fc, Φ₂, LinearMap.smul_apply, LinearMap.comp_apply, Matrix.toLin'_apply, Matrix.one_mulVec,
      Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul]
    rw [lin_expand Φ (Λ u *ᵥ Pi.single i 1)]
    simp only [Matrix.mulVec_single_one, Finset.sum_apply, Matrix.mulVec_sum, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rfl
  have hk : ((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ τc u) * τf τc Λ u⁻¹ = (Λ u)ᵀ ⊗ₖ (1 : Matrix κ κ ℂ) := by
    simp only [τf, MonoidHom.coe_mk, OneHom.coe_mk, inv_inv]
    rw [← Matrix.mul_kronecker_mul, one_mul, ← map_mul, mul_inv_cancel, map_one]
  have : Φ₁ = Φ₂ := linearMap_eq_of_twistedForm_eq τc fun y => by
    rw [h1, h2, hfc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hk]
  have := congrFun (LinearMap.congr_fun this v) x
  simpa [Φ₁, Φ₂, LinearMap.funLeft] using this

end tr
end ArtinGaloisProofs.UnitaryCountDimensionReduction
