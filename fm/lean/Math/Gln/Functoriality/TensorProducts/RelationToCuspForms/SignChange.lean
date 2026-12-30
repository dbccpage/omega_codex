import Gln.Functoriality.TensorProducts.RelationToCuspForms.Statement
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ConvolvedKernels
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FontaineMazurTheory.Z
namespace AlternatingSignChange
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory.GodementSections
open RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters (eG eG_mul_self_eq_one alternatingSignMatrix_val conj_uni superdiagonalSum_conj_alternatingSign conj_apply dg_mul_self_eq_one)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
def fl : Fn 𝕜 n →ₗ[ℂ] Fn 𝕜 n := LinearMap.funLeft ℂ ℂ fun g => eG 𝕜 n * g
theorem fl_apply₂ (W : Fn 𝕜 n) (g) : fl W g = W (eG 𝕜 n * g) := rfl
theorem signFlip_signFlip (W : Fn 𝕜 n) : fl (fl W) = W := funext fun g => by rw [fl_apply₂, fl_apply₂, ← mul_assoc, eG_mul_self_eq_one, one_mul]
theorem ee (u g : G 𝕜 n) : eG 𝕜 n * (u * g) = eG 𝕜 n * u * eG 𝕜 n * (eG 𝕜 n * g) := by
  rw [mul_assoc (_ * u), ← mul_assoc (eG 𝕜 n) (eG 𝕜 n), eG_mul_self_eq_one, one_mul, mul_assoc]
theorem ps_neg (b : Bool) (x : 𝕜) : ps b (-x) = ps (!b) x := by
  cases b <;> simp [ps]
theorem nd (a : Fin n) : ‖RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.dg 𝕜 n a‖ = 1 := by simp [RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.dg]
theorem gg_eG_mul (β : ℝ) (N : ℕ) (g : G 𝕜 n) : gg β N (eG 𝕜 n * g) = gg β N g := by
  have : ∀ a, dI (eG 𝕜 n * g) a = dI g a := fun a => by
    rw [LocalHarmonicAnalysis.Lr.L.dI_blockTriangular_mul LocalHarmonicAnalysis.Lr.ext (by rw [alternatingSignMatrix_val]; exact blockTriangular_diagonal _), alternatingSignMatrix_val, diagonal_apply_eq, nd, one_mul]
  simp only [gg, this]
theorem sec_e {χ : Fin n → 𝕜 → ℂ} {f : Fn 𝕜 n} (h : IsLowerBorelSection χ f) : ∃ c : ℂ, fl f = c • f :=
  ⟨_, funext fun g => h.2 _ g (by rw [alternatingSignMatrix_val, diagonal_transpose]; exact blockTriangular_diagonal _)⟩
theorem section_signFlip {χ : Fin n → 𝕜 → ℂ} {f : Fn 𝕜 n} (h : IsLowerBorelSection χ f) : IsLowerBorelSection χ (fl f) := by
  obtain ⟨c, e⟩ := sec_e h
  rw [e]
  exact ⟨h.1.const_smul c, fun b g hb => by simp only [Pi.smul_apply, smul_eq_mul, h.2 b g hb]; ring⟩
def sg (p : NP n) : 𝕜 := RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.dg 𝕜 n p.1.1 * RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.dg 𝕜 n p.1.2
theorem signEntry_ne_zero (p : NP n) : (sg p : 𝕜) ≠ 0 := by simp [sg, RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.dg]
theorem eG_mul_uN_mul_eG (Y : NP n → 𝕜) : eG 𝕜 n * uN Y * eG 𝕜 n = uN fun p => sg p * Y p := Units.ext (Matrix.ext fun a c => by
  rw [conj_apply, ArchimedeanWhittakerTheory.GaugeIntegrability₃.val_uN_eq_uMat, ArchimedeanWhittakerTheory.GaugeIntegrability₃.val_uN_eq_uMat]
  simp only [ArchimedeanWhittakerTheory.GaugeIntegrability₃.uMat, of_apply]
  split_ifs with h e
  · simp only [sg]; ring
  · subst e; rw [mul_one, dg_mul_self_eq_one]
  · simp)
theorem integral_comp_sign_mul (F : (NP n → 𝕜) → ℂ) : ∫ Y : NP n → 𝕜, F (fun p => sg p * Y p) = ∫ Y, F Y := by
  let e : (NP n → 𝕜) ≃ᵐ (NP n → 𝕜) := MeasurableEquiv.piCongrRight fun p => (Homeomorph.mulLeft₀ (sg p) (signEntry_ne_zero p)).toMeasurableEquiv
  have : MeasurePreserving e := measurePreserving_pi (fun _ : NP n => (volume : Measure 𝕜)) (fun _ => volume) (f := fun p (x : 𝕜) => sg p * x) fun p => by
    have : (sg p : 𝕜) = (-1) ^ (p.1.1.val + p.1.2.val) := by rw [sg, pow_add]; rfl
    rcases neg_one_pow_eq_or 𝕜 (p.1.1.val + p.1.2.val) with q | q
    · simp only [this, q, one_mul]; exact MeasurePreserving.id _
    · simp only [this, q, neg_mul, one_mul]; exact Measure.measurePreserving_neg _
  exact this.integral_comp' F
theorem signFlip_jacquetIntegral (b : Bool) (f : Fn 𝕜 n) : fl (LowerBorelJacquetIntegral b f) = LowerBorelJacquetIntegral (!b) (fl f) := funext fun g => by
  rw [fl_apply₂, LowerBorelJacquetIntegral, LowerBorelJacquetIntegral, ← integral_comp_sign_mul]
  refine integral_congr_ae (.of_forall fun Y => ?_)
  simp only [← eG_mul_uN_mul_eG, superdiagonalSum_conj_alternatingSign, ps_neg, fl_apply₂, ee (uN Y) g]
theorem pairFamily_fl {C : CF 𝕜} {b p d} {f V : ℂ → Fn 𝕜 n} (h : WhittakerPairFamily₂ C b p d f V) : WhittakerPairFamily₂ C (!b) p d (fun τ => fl (f τ)) fun τ => fl (V τ) := by
  have c : Continuous fun q : ℂ × G 𝕜 n => (q.1, eG 𝕜 n * q.2) := by fun_prop
  refine ⟨fun τ => section_signFlip (h.sec τ), h.fc.comp c, fun g => h.fh _, ⟨fun τ u hu g => ?_, h.fam.cont.comp c, fun S hS => ?_⟩, fun g => h.vh _, ?_⟩
  · rw [fl_apply₂, ee, h.fam.ne τ _ (conj_uni hu), superdiagonalSum_conj_alternatingSign, ps_neg, fl_apply₂]
  · obtain ⟨β, b0, H⟩ := h.fam.bd S hS
    exact ⟨β, b0, fun N => (H N).imp fun B hB y hy g => gg_eG_mul β N g ▸ hB y hy _⟩
  · obtain ⟨τ₀, H⟩ := h.jac
    exact ⟨τ₀, fun τ hτ => by rw [H τ hτ, signFlip_jacquetIntegral]⟩
def PairFamilySignChange : ((ℂ → Fn 𝕜 n) × (ℂ → Fn 𝕜 n)) →ₗ[ℂ] ((ℂ → Fn 𝕜 n) × (ℂ → Fn 𝕜 n)) := (fl.compLeft ℂ).prodMap (fl.compLeft ℂ)
theorem FL_involutive (φ : (ℂ → Fn 𝕜 n) × (ℂ → Fn 𝕜 n)) : PairFamilySignChange (PairFamilySignChange φ) = φ := Prod.ext (funext fun τ => signFlip_signFlip _) (funext fun τ => signFlip_signFlip _)
variable {C : CF 𝕜} {b : Bool} {p : Fin n → PP C} {d : Fin n → ℝ} {𝒞 : Submodule ℂ ((ℂ → Fn 𝕜 n) × (ℂ → Fn 𝕜 n))} {lam : Fn 𝕜 n → G 𝕜 n → ℂ}
theorem Lk_comap_FL (h : LocalRelationHypotheses C (!b) p d 𝒞 lam) : LocalRelationHypotheses C b p d (𝒞.comap PairFamilySignChange) fun V => lam (fl V) := by
  refine ⟨h.anti, fun φ m => ⟨?_, (h.pf _ m).2⟩, fun φ m φ' m' c x => ?_, ?_, fun D hD D0 => ?_⟩
  · have := pairFamily_fl (h.pf _ m).1
    rw [Bool.not_not] at this
    exact (congrArg (fun ψ => WhittakerPairFamily₂ C b p d ψ.1 ψ.2) (FL_involutive φ)).mp this
  · rw [map_add, map_smul]; exact h.lin _ m _ m' c x
  · obtain ⟨φ, m, e⟩ := h.one
    exact ⟨PairFamilySignChange φ, by rw [Submodule.mem_comap, FL_involutive]; exact m, by
      show lam (fl (fl (φ.2 0))) 1 ≠ 0
      rwa [signFlip_signFlip]⟩
  · obtain ⟨φ, m, e⟩ := h.nz D hD D0
    refine ⟨PairFamilySignChange φ, by rw [Submodule.mem_comap, FL_involutive]; exact m, ?_⟩
    obtain ⟨c, hc⟩ := sec_e ((h.pf _ m).1.sec 0)
    have c0 : c ≠ 0 := fun z => e (by
      rw [← signFlip_signFlip (φ.1 0), hc, z, zero_smul, map_zero]; simp)
    show ∫ k : MaximalCompactGL 𝕜 n, D k * fl (φ.1 0) k ∂hm _ ≠ 0
    simp only [hc, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, integral_const_mul]
    exact mul_ne_zero c0 e
theorem LkO_fl_of_comap_FL {W} (h : LkO (𝒞.comap PairFamilySignChange) (fun V => lam (fl V)) W) : LkO 𝒞 lam (fl W) := by
  obtain ⟨φ, m, κ, a, b, e, rfl⟩ := h
  refine ⟨PairFamilySignChange φ, m, κ, a, b, e, funext fun g => ?_⟩
  show ∫ x, κ x * φ.2 0 (eG 𝕜 n * g * x) ∂μG 𝕜 n = ∫ x, κ x * φ.2 0 (eG 𝕜 n * (g * x)) ∂μG 𝕜 n
  simp only [mul_assoc]
end AlternatingSignChange
open AlternatingSignChange in
theorem signChangeOfCuspFormRelation_holds : SignChangeOfCuspFormRelation := by
  intro h K _ _ n π CR eR CC eC hn u hR hC
  obtain ⟨e, l, k, c, h1, h2, h3, h4, h5, h6, H⟩ := h K n π CR eR CC eC hn u hR hC
  refine ⟨e, l, k, c, h1, h2, h3, h4, h5, h6, fun dR 𝒞R lamR dC 𝒞C lamC a b => ?_⟩
  obtain ⟨W, W', x, y, z⟩ := H dR _ _ dC _ _ (fun v => Lk_comap_FL (b := false) (a v)) fun v => Lk_comap_FL (b := false) (b v)
  refine ⟨fun v => fl (W v), fun v => fl (W' v), fun v => LkO_fl_of_comap_FL (x v), fun v => LkO_fl_of_comap_FL (y v), ?_⟩
  have e1 : ∀ w, (ArchimedeanWhittakerTheory.R.eI K n).1 w = RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.eG ℝ n := fun w => Units.ext (UnitaryWhittaker.ArchimedeanZetaAssembly.eI1 w)
  have e2 : ∀ w, (ArchimedeanWhittakerTheory.R.eI K n).2 w = RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters.eG ℂ n := fun w => Units.ext (UnitaryWhittaker.ArchimedeanZetaAssembly.eI2 w)
  convert CyclicBaseChange.I.ConvolvedKernels.fac_e z using 1
  funext g
  simp only [archimedeanPureTensor, fl_apply₂, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, e1, e2]
end FontaineMazurTheory.Z
