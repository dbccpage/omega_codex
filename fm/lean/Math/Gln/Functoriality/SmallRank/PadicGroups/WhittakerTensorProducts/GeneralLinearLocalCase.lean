import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.MultilinearImages
import Gln.Functoriality.SmallRank.Assembly.AnalyticHypotheses.FourierJacobiUniqueness
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.GeneralLinearBounds
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.Main
section
open NumberField Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open SymplecticTransfer SymplecticTransfer.LB AdelicSymplecticBasics LocalHarmonicAnalysis.Jac
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem gl_jac (hc : Continuous ψ) (hψ : ψ ≠ 1) (𝔣 : Fam n v) : InJac 𝔣 ψ :=
  WhittakerFunctionals.inJac hc hψ (LocalHarmonicAnalysis.GelfandKazhdan.inWhAll F n (fun v => LocalHarmonicAnalysis.inIrrAdm v) (fun v => LocalHarmonicAnalysis.casselmanCriterionGL_holds v) v ψ 𝔣 hc hψ)
theorem gl_adm (𝔣 : Fam n v) : InAdm 𝔣 := (WhittakerFunctionals.sepAdm F n v (LocalHarmonicAnalysis.inIrrAdm v)).2 𝔣
theorem gl_exp (𝔣 : Fam n v) : InExpGL 𝔣 :=
  G2.exponentsGL_of_primitiveLocalInputs ⟨tGeo, WhittakerFunctionals.inBru v n, LocalHarmonicAnalysis.casselmanCriterionGL_holds v, LocalHarmonicAnalysis.inCassL v n, WhittakerFunctionals.gindikinKarpelevichConvergence_holds v n, WhittakerFunctionals.invariantIntegralParabolic_holds v n⟩ (G1.stMod n v)
variable {𝔣 : Fam n v} {Λ : 𝔣.Lam}
def whL (Λ : 𝔣.Lam) (z : 𝔣.Z) : 𝔣.Fn →ₗ[ℂ] (GL (Fin n) (Fv F v) → ℂ) := LinearMap.pi fun a => Λ z ∘ₗ rtL a
theorem whittakerFunction_apply (z : 𝔣.Z) (ξ : 𝔣.Fn) (a) : whL Λ z ξ a = Λ z (rt a ξ) := rfl
theorem whittakerFunction_rightTranslate (z : 𝔣.Z) (ξ : 𝔣.Fn) (g) : whL Λ z (rt g ξ) = rt g (whL Λ z ξ) := funext fun a => by
  simp only [whittakerFunction_apply, rightTranslate_rightTranslate]; rfl
theorem whittakerFunction_mem_whittakerModel (hΛ : 𝔣.Jac ψ Λ) {z ξ} (h : ξ ∈ 𝔣.InducedFamilySpace z) : whL Λ z ξ ∈ 𝔣.FamilyWhittakerModel ψ z :=
  Submodule.subset_span ⟨Λ z, (hΛ.1 z).1, ξ, h, rfl⟩
theorem whittakerModel_functional_unique (hΛ : 𝔣.Jac ψ Λ) (z : 𝔣.Z) (L : (GL (Fin n) (Fv F v) → ℂ) →ₗ[ℂ] ℂ)
    (hL : ∀ u, UniT u → ∀ W ∈ 𝔣.FamilyWhittakerModel ψ z, L (rt u W) = ψ (supA u.val) * L W) :
    ∃ c : ℂ, ∀ W ∈ 𝔣.FamilyWhittakerModel ψ z, L W = c * W 1 := by
  obtain ⟨c, hc⟩ := (hΛ.1 z).2.2 (L ∘ₗ whL Λ z) fun u hu ξ hξ => by
    simp only [LinearMap.comp_apply, whittakerFunction_rightTranslate]; exact hL u hu _ (whittakerFunction_mem_whittakerModel hΛ hξ)
  refine ⟨c, fun W hW => ?_⟩
  obtain ⟨ξ, hξ, rfl⟩ := WhittakerFunctionals.exists_eq_jacquet_of_mem_whittakerModel hΛ hW
  have := hc ξ hξ
  simp only [LinearMap.comp_apply] at this
  rw [show (fun a => Λ z (rt a ξ)) = whL Λ z ξ from rfl, this, whittakerFunction_apply, rightTranslate_one₃]
theorem pi_smooth (z : 𝔣.Z) : Smooth (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep := fun ξ => by
  have : FSmooth ξ.1 := Fam.smooth_of_mem_inducedFamilySpace ξ.2
  unfold FSmooth at this
  convert this using 2; ext h; simp [Subtype.ext_iff]
theorem smooth_whittakerModel (z : 𝔣.Z) : Smooth (𝔣.rInv_whittakerModel (ψ := ψ) z).rep := fun W => by
  have : FSmooth W.1 := Fam.fSmooth_of_mem_whittakerModel W.2
  unfold FSmooth at this
  convert this using 2; ext h; simp [Subtype.ext_iff]
def whS (hΛ : 𝔣.Jac ψ Λ) (z : 𝔣.Z) : 𝔣.InducedFamilySpace z →ₗ[ℂ] 𝔣.FamilyWhittakerModel ψ z :=
  (whL Λ z ∘ₗ (𝔣.InducedFamilySpace z).subtype).codRestrict _ fun ξ => whittakerFunction_mem_whittakerModel hΛ ξ.2
theorem finiteDimensional_fixed_whittakerModel (hΛ : 𝔣.Jac ψ Λ) (z : 𝔣.Z) {m : ℕ} (hm : 0 < m) :
    FiniteDimensional ℂ (fx (𝔣.rInv_whittakerModel (ψ := ψ) z).rep (PrincipalCongruenceSubgroupGL v (Fin n) m)) := by
  have := Pi_adm (gl_adm 𝔣) z hm
  refine Submodule.finiteDimensional_of_le (S₂ := (fx (𝔣.isRightInvariantSpace_inducedFamilySpace z).rep (PrincipalCongruenceSubgroupGL v (Fin n) m)).map (whS hΛ z)) ?_
  intro W hW
  obtain ⟨ξ, hξ, e⟩ := WhittakerFunctionals.exists_eq_jacquet_of_mem_whittakerModel hΛ W.2
  have eW : W = whS hΛ z ⟨ξ, hξ⟩ := Subtype.ext e
  refine ⟨ej (pi_smooth z) (principalCongruenceSubgroupGL_compact m) ⟨ξ, hξ⟩, ej_mem_fx _ _ _, ?_⟩
  rw [← averaging_comm_equivariant_map (pi_smooth z) (smooth_whittakerModel z) (principalCongruenceSubgroupGL_compact m) (whS hΛ z), ← eW, ej_eq_self_of_mem_fx _ _ hW]
  intro h x; exact Subtype.ext (whittakerFunction_rightTranslate z x.1 h)
end UnitaryLift.Fl
end
end
section
open NumberField Filter Topology Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Fl
open SymplecticTransfer SymplecticTransfer.LB SymplecticTransfer.LA AdelicSymplecticBasics LocalHarmonicAnalysis.Jac LocalFactorsTheory
theorem laurent_comp {σ σ' : Type} [Fintype σ] [Fintype σ'] {q : ℝ} (hq : 1 < q) (e : σ → σ')
    {F : (σ → ℂ) → ℂ} (hF : Laurent q F) : Laurent q fun z : σ' → ℂ => F fun i => z (e i) := by
  obtain ⟨P, N, h⟩ := hF
  have h1 : Laurent q fun z : σ' → ℂ => MvPolynomial.eval (powerPoint q z) (MvPolynomial.rename e P) := Laurent.poly _
  have h2 : Laurent q fun z : σ' → ℂ => (∏ i, (powerPoint q z (e i))⁻¹) ^ N :=
    (SymplecticTransfer.LC.laurent_finset_prod₂ Finset.univ fun i _ => Laurent.inv_var hq (e i)).pow N
  convert h1.mul h2 using 1
  funext z
  have hz : ∀ i, powerPoint q z (e i) ≠ 0 := fun i => by
    simp only [powerPoint]; exact Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast (zero_lt_one.trans hq).ne'))
  rw [MvPolynomial.eval_rename, show (powerPoint q z ∘ e) = powerPoint q fun i => z (e i) from rfl, ← h, mul_assoc, ← mul_pow,
    ← Finset.prod_mul_distrib]
  simp only [powerPoint] at hz ⊢
  simp [hz]
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {𝔣 : Fam n v} {Λ : 𝔣.Lam}
theorem flat_rightTranslate_of_integral {ξ : 𝔣.Z → 𝔣.Fn} (h : 𝔣.Flat ξ) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) : 𝔣.Flat fun z => rt k (ξ z) :=
  ⟨fun z => 𝔣.isRightInvariantSpace_inducedFamilySpace z k _ (h.1 z), fun z z' k' hk' => h.2 z z' _ (mul_mem hk' hk)⟩
theorem flat_tr' {ξ : 𝔣.Z → 𝔣.Fn} (h : 𝔣.Flat ξ) (a) :
    ∃ (m : ℕ) (ρ : Fin m → 𝔣.Z → ℂ) (η : Fin m → 𝔣.Z → 𝔣.Fn),
      (∀ l, LocalFactorsTheory.Laurent (qv v) (ρ l) ∧ 𝔣.Flat (η l) ∧
        ∀ z (s : ℂ), ρ l (fun i => z i + s) = ((‖a.val.det‖ : ℝ) : ℂ) ^ s * ρ l z) ∧
      ∀ z, rt a (ξ z) = ∑ l, ρ l z • η l z := by
  classical
  have hf := finite_image_ee_of_isCompact (β := 𝔣.β) (integralGLSubgroup_compact.image (continuous_mul_const a))
  let T := hf.toFinset
  let d : GL (Fin n) (Fv F v) → Fin 𝔣.β.r → ℤ := fun g => ee 𝔣.β (g * a) - ee 𝔣.β g
  have dQ : ∀ l p g, 𝔣.β.HasLeviComponent l p → d (p * g) = d g := fun l p g hp => by
    simp only [d, mul_assoc, ee_mul_eq_add_of_inQ hp]; abel
  have dT : ∀ g, d g ∈ T := fun g => by
    obtain ⟨l, p, k, hk, hp, rfl⟩ := exists_parabolic_mul_integral 𝔣.β g
    rw [dQ l p k hp]
    simp only [d, ee_eq_zero_of_mem_integralGL hk, sub_zero, T, Set.Finite.mem_toFinset]
    exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩
  have ds : FSmooth d := by
    refine smooth_of_eventually_rightTranslate_eq ?_
    filter_upwards [IsOpen.mem_nhds (fSmooth_ee.rt a) (rightTranslate_one₃ _), IsOpen.mem_nhds fSmooth_ee (rightTranslate_one₃ _)]
      with j x y
    ext1 g
    exact congrArg₂ (· - ·) (congrFun x g) (congrFun y g)
  refine ⟨T.card, fun l => mono v (T.equivFin.symm l).1, fun l z g => mono v (ee 𝔣.β (g * 1)) (z - 0) •
    ((if d g = (T.equivFin.symm l).1 then (1 : ℂ) else 0) • rt a (ξ 0) g), fun l => ⟨mono_laurent _,
      flat_ext (smul_mem_Pi (w := 0) (𝔣.isRightInvariantSpace_inducedFamilySpace 0 a _ (h.1 0))
        (ds.comp fun e => if e = (T.equivFin.symm l).1 then (1 : ℂ) else 0)
        (fun l p g hp => by simp [dQ l p g hp]) (by simp)) (one_mem _), fun z s => ?_⟩, fun z => ?_⟩
  · obtain ⟨_, ⟨k, hk, rfl⟩, e⟩ := (Set.Finite.mem_toFinset hf).1 (T.equivFin.symm l).2
    dsimp only
    rw [show (fun i => z i + s) = z + fun _ => s from rfl, mono_add', ← e, monomial_blockExponent_const, mul_comm]
    congr 2
    rw [Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup hk, one_mul]
  · ext1 g
    simp only [Finset.sum_apply, Pi.smul_apply, mul_one, sub_zero]
    rw [← split_sum T (dT g), rightTranslate_apply₂, rightTranslate_apply₂, flat_eq h 0]
    simp [d]
theorem whittakerFunction_flat_add_const (hΛ : 𝔣.Jac ψ Λ) {ξ : 𝔣.Z → 𝔣.Fn} (h : 𝔣.Flat ξ) (z : 𝔣.Z) (s : ℂ) (a) :
    whL Λ (fun i => z i + s) (ξ fun i => z i + s) a = ((‖a.val.det‖ : ℝ) : ℂ) ^ s * whL Λ z (ξ z) a := by
  have e : rt a (ξ fun i => z i + s) = ((‖a.val.det‖ : ℝ) : ℂ) ^ s •
      fun g => ((‖g.val.det‖ : ℝ) : ℂ) ^ s • rt a (ξ z) g := funext fun g => by
    simp only [rightTranslate_apply₂, flat_line h, Pi.smul_apply, smul_smul, Units.val_mul, det_mul, norm_mul,
      Complex.ofReal_mul]
    rw [Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_comm]
  rw [whittakerFunction_apply, whittakerFunction_apply, e, map_smul, hΛ.2.2 z s _ (𝔣.isRightInvariantSpace_inducedFamilySpace z a _ (h.1 z)), smul_eq_mul]
theorem exists_flat_of_mem_whittakerModel (hΛ : 𝔣.Jac ψ Λ) {z₀ : 𝔣.Z} {W} (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z₀) :
    ∃ ξ, 𝔣.Flat ξ ∧ W = whL Λ z₀ (ξ z₀) := by
  obtain ⟨η, hη, rfl⟩ := WhittakerFunctionals.exists_eq_jacquet_of_mem_whittakerModel hΛ hW
  refine ⟨_, flat_ext hη (one_mem _), funext fun a => ?_⟩
  simp only [whittakerFunction_apply, mul_one, sub_self, mono_zero', one_smul]
end UnitaryLift.Fl
end
end
