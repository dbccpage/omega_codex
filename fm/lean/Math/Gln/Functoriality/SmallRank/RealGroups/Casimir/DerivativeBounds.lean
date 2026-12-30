import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.Analysis.SpectralTheory.CompactOperatorFiniteness
section
open Set Filter Topology Function Matrix
open scoped ComplexConjugate InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero continuous_expG lD expG_val)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {H : Type} [Group H] [TopologicalSpace H] (E : URep H)
  (j : GL (Fin n) 𝕜 →* H) (A : URep (GL (Fin n) 𝕜)) {r : ℕ} (ι : Fin r → A.E →L[ℂ] E.E)
def SumOfImages₃ (w : Fin r → KFiniteVectorSpace A) : E.E := ∑ i, ι i (w i).1
variable {E j A ι}
theorem hasDerivAt_sum_images (hι : ∀ i g y, ι i (A.ρ g y) = E.ρ (j g) (ι i y)) (X : Mx 𝕜 n) (w : Fin r → KFiniteVectorSpace A) (s : ℝ) :
    HasDerivAt (fun t => E.ρ (j (matrixExpGL X t)) (SumOfImages₃ E A ι w))
      (E.ρ (j (matrixExpGL X s)) (SumOfImages₃ E A ι fun i => DL A X (w i))) s := by
  have h : HasDerivAt (fun t => ∑ i, ι i (A.ρ (matrixExpGL X t) (w i).1)) (∑ i, ι i (A.ρ (matrixExpGL X s) (DL A X (w i)).1)) s :=
    HasDerivAt.fun_sum fun i _ => ((ι i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_rho_expG A X (w i) s)
  simpa only [SumOfImages₃, map_sum, hι] using h
theorem e0 (X : Mx 𝕜 n) (y : E.E) : E.ρ (j (matrixExpGL X 0)) y = y := by
  rw [expG_zero, map_one, map_one]; rfl
theorem hasDerivAt_sum_images_zero (hι : ∀ i g y, ι i (A.ρ g y) = E.ρ (j g) (ι i y)) (X : Mx 𝕜 n) (w : Fin r → KFiniteVectorSpace A) :
    HasDerivAt (fun t => E.ρ (j (matrixExpGL X t)) (SumOfImages₃ E A ι w)) (SumOfImages₃ E A ι fun i => DL A X (w i)) 0 := by
  simpa only [e0] using hasDerivAt_sum_images (E := E) (j := j) hι X w 0
theorem inner_sum_images_skew_adjoint (hι : ∀ i g y, ι i (A.ρ g y) = E.ρ (j g) (ι i y)) (X : Mx 𝕜 n) (w w' : Fin r → KFiniteVectorSpace A) :
    ⟪SumOfImages₃ E A ι (fun i => DL A X (w' i)), SumOfImages₃ E A ι w⟫_ℂ = -⟪SumOfImages₃ E A ι w', SumOfImages₃ E A ι fun i => DL A X (w i)⟫_ℂ := by
  have := (hasDerivAt_sum_images_zero (E := E) (j := j) hι X w').inner ℂ (hasDerivAt_sum_images_zero (E := E) (j := j) hι X w)
  simp only [LinearIsometryEquiv.inner_map_map] at this
  have u := this.unique (hasDerivAt_const _ _)
  simp only [e0] at u
  rw [add_comm] at u
  exact eq_neg_of_add_eq_zero_left u
theorem near_X (hι : ∀ i g y, ι i (A.ρ g y) = E.ρ (j g) (ι i y)) {J : Type} [Fintype J] (b : J → Mx 𝕜 n)
    (l : J → Mx 𝕜 n →ₗ[ℝ] ℝ) (hb : ∀ X, X = ∑ q, l q X • b q) {c : ℂ}
    (hc : ∀ u : KFiniteVectorSpace A, ∑ q, DL A (b q) (DL A (b q)ᴴ u) = c • u) {κ : ℝ} (hκ : 0 ≤ κ) (w : Fin r → KFiniteVectorSpace A)
    (hK : ∀ q z, HasDerivAt (fun t => E.ρ (j (matrixExpGL (b q - (b q)ᴴ) t)) (SumOfImages₃ E A ι w)) z 0 → ‖z‖ ≤ κ * ‖SumOfImages₃ E A ι w‖) (X : Mx 𝕜 n) :
    ‖E.ρ (j (matrixExpGL X 1)) (SumOfImages₃ E A ι w) - SumOfImages₃ E A ι w‖ ≤
      (∑ q, |l q X|) * ((Fintype.card J * κ ^ 2 + 2 * ‖c‖ + 1) * ‖SumOfImages₃ E A ι w‖) := by
  set x := SumOfImages₃ E A ι w with hx
  let p : J → E.E := fun q => SumOfImages₃ E A ι fun i => DL A (b q) (w i)
  let p' : J → E.E := fun q => SumOfImages₃ E A ι fun i => DL A (b q)ᴴ (w i)
  have h1 : ∀ q, ‖p q - p' q‖ ≤ κ * ‖x‖ := fun q => hK q _ (by
    have := hasDerivAt_sum_images_zero (E := E) (j := j) hι (b q - (b q)ᴴ) w
    convert this using 1
    simp [p, p', SumOfImages₃, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib])
  have h2 : ⟪c • x, x⟫_ℂ = -∑ q, ⟪p' q, p q⟫_ℂ := by
    have e : c • x = ∑ q, SumOfImages₃ E A ι (fun i => DL A (b q) (DL A (b q)ᴴ (w i))) := by
      simp only [SumOfImages₃, hx, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← map_smul, ← Submodule.coe_smul, ← hc (w i), Submodule.coe_sum, map_sum]
    rw [e, sum_inner, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun q _ => inner_sum_images_skew_adjoint hι (b q) w _
  have h3 : |∑ q, RCLike.re ⟪p' q, p q⟫_ℂ| ≤ ‖c‖ * ‖x‖ ^ 2 := by
    have : ∑ q, RCLike.re ⟪p' q, p q⟫_ℂ = -RCLike.re ⟪c • x, x⟫_ℂ := by rw [h2]; simp
    rw [this, abs_neg]
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq ?_)
    rw [norm_smul]; ring
  have h4 : ∑ q, (‖p q‖ ^ 2 + ‖p' q‖ ^ 2) ≤ (Fintype.card J * κ ^ 2 + 2 * ‖c‖) * ‖x‖ ^ 2 := by
    rw [sum_norm_sq_add_eq_sum_norm_sub_sq_add p p']
    have a : ∑ q, ‖p q - p' q‖ ^ 2 ≤ Fintype.card J * (κ * ‖x‖) ^ 2 := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun q => ‖p q - p' q‖ ^ 2) ((κ * ‖x‖) ^ 2)
        fun q _ => pow_le_pow_left₀ (norm_nonneg _) (h1 q) 2
      simpa [Finset.card_univ] using this
    nlinarith [(abs_le.1 h3).2]
  set Q : ℝ := Fintype.card J * κ ^ 2 + 2 * ‖c‖ + 1 with hQ
  have Q1 : 1 ≤ Q := by
    have a := norm_nonneg c
    have b : (0 : ℝ) ≤ Fintype.card J * κ ^ 2 := by positivity
    rw [hQ]; linarith
  have h5 : ∀ q, ‖p q‖ ≤ Q * ‖x‖ := fun q => by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    have a := (Finset.single_le_sum (f := fun q => ‖p q‖ ^ 2 + ‖p' q‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ q))
    have b1 : ‖p q‖ ^ 2 ≤ ‖p q‖ ^ 2 + ‖p' q‖ ^ 2 := by nlinarith [sq_nonneg ‖p' q‖]
    have b2 : (Q - 1) * ‖x‖ ^ 2 ≤ (Q * ‖x‖) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg ‖x‖]
    have : (Fintype.card J * κ ^ 2 + 2 * ‖c‖) = Q - 1 := by rw [hQ]; ring
    rw [this] at h4
    linarith
  have hP : SumOfImages₃ E A ι (fun i => DL A X (w i)) = ∑ q, l q X • p q := by
    have : ∀ u : KFiniteVectorSpace A, DL A X u = ∑ q, l q X • DL A (b q) u := fun u => by
      conv_lhs => rw [hb X]
      simp [map_sum, LinearMap.sum_apply, LinearMap.smul_apply]
    have t : ∀ i, ι i (DL A X (w i)).1 = ∑ q, l q X • ι i (DL A (b q) (w i)).1 := fun i => by
      rw [this, Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Submodule.coe_smul_of_tower, ContinuousLinearMap.map_smul_of_tower]
    simp only [SumOfImages₃, p, t, Finset.smul_sum]
    rw [Finset.sum_comm]
  have bP : ‖SumOfImages₃ E A ι (fun i => DL A X (w i))‖ ≤ (∑ q, |l q X|) * (Q * ‖x‖) := by
    rw [hP, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h5 q) (abs_nonneg _)
  have := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => E.ρ (j (matrixExpGL X t)) x)
    (f' := fun s => E.ρ (j (matrixExpGL X s)) (SumOfImages₃ E A ι fun i => DL A X (w i))) (C := (∑ q, |l q X|) * (Q * ‖x‖))
    (fun s _ => (hasDerivAt_sum_images hι X w s).hasDerivWithinAt) (fun s _ => by simpa only [LinearIsometryEquiv.norm_map] using bP)
  simpa only [e0] using this
open scoped Matrix.Norms.Operator in
theorem exp_map : map NormedSpace.exp (𝓝 (0 : Matrix (Fin n) (Fin n) 𝕜)) = 𝓝 1 := by
  have := (hasStrictFDerivAt_exp_zero (𝕂 := 𝕜) (𝔸 := Matrix (Fin n) (Fin n) 𝕜)).map_nhds_eq_of_surj
    (LinearMap.range_eq_top.2 fun x => ⟨x, rfl⟩)
  rw [NormedSpace.exp_zero] at this
  exact this
theorem exp_nhds {P : Matrix (Fin n) (Fin n) 𝕜 → Prop} (h : ∀ᶠ X in 𝓝 0, P X) :
    ∀ᶠ g in 𝓝 (1 : GL (Fin n) 𝕜), ∃ X, P X ∧ g = matrixExpGL X 1 := by
  have := image_mem_map (m := NormedSpace.exp) h
  rw [exp_map] at this
  filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds (x := (1 : GL (Fin n) 𝕜)) this] with g ⟨X, a, b⟩
  exact ⟨X, a, Units.ext (by simp [expG_val, b])⟩
theorem near_g {J : Type} [Fintype J] (b : J → Mx 𝕜 n) (l : J → Mx 𝕜 n →ₗ[ℝ] ℝ) (hb : ∀ X, X = ∑ q, l q X • b q)
    (Cb κ ε : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) : ∃ U ∈ 𝓝 (1 : GL (Fin n) 𝕜), ∀ (E : URep H) (j : GL (Fin n) 𝕜 →* H)
      (A : URep (GL (Fin n) 𝕜)) {r : ℕ} (ι : Fin r → A.E →L[ℂ] E.E) (c : ℂ) (w : Fin r → KFiniteVectorSpace A), ‖c‖ ≤ Cb →
      (∀ i g y, ι i (A.ρ g y) = E.ρ (j g) (ι i y)) → (∀ u : KFiniteVectorSpace A, ∑ q, DL A (b q) (DL A (b q)ᴴ u) = c • u) →
      (∀ q z, HasDerivAt (fun t => E.ρ (j (matrixExpGL (b q - (b q)ᴴ) t)) (SumOfImages₃ E A ι w)) z 0 → ‖z‖ ≤ κ * ‖SumOfImages₃ E A ι w‖) →
      ∀ g ∈ U, ‖E.ρ (j g) (SumOfImages₃ E A ι w) - SumOfImages₃ E A ι w‖ ≤ ε * ‖SumOfImages₃ E A ι w‖ := by
  set Q : ℝ := Fintype.card J * κ ^ 2 + 2 * Cb + 1
  have hc : Continuous fun X : Mx 𝕜 n => (∑ q, |l q X|) * Q :=
    (continuous_finset_sum _ fun q _ => (LinearMap.continuous_of_finiteDimensional (l q)).abs).mul continuous_const
  have ev : ∀ᶠ X in 𝓝 (0 : Mx 𝕜 n), (∑ q, |l q X|) * Q < ε := (hc.tendsto 0).eventually (gt_mem_nhds (by simpa using hε))
  refine ⟨_, exp_nhds ev, fun E j A r ι c w c1 hι hcc hK g ⟨X, a, e⟩ => ?_⟩
  subst e
  refine (near_X hι b l hb hcc hκ w hK X).trans ?_
  have L0 : 0 ≤ ∑ q, |l q X| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have : (Fintype.card J * κ ^ 2 + 2 * ‖c‖ + 1) ≤ Q := by simp only [Q]; linarith
  calc _ ≤ (∑ q, |l q X|) * (Q * ‖SumOfImages₃ E A ι w‖) := by gcongr
    _ = ((∑ q, |l q X|) * Q) * ‖SumOfImages₃ E A ι w‖ := by ring
    _ ≤ _ := by gcongr
end TwistedTraceFormula.S.CasimirFiniteness
end
end
section
open Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.S.CasimirFiniteness
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.HarishChandraAdmissibility AutomorphicRepresentationsGL LocalHarmonicAnalysis.GlobalFlathSymplectic ContinuousLinearMap
open AutomorphicRepresentationsGL.Loc (mem_adelicMaximalCompact isCompact_adelicMaximalCompact₄ Kf mem_Kf cp isCompact_unitaryMaximalCompact expG_add expG_zero continuous_expG lD)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (D : Dat π) {𝕜 : Type} [RCLike 𝕜]
set_option synthInstance.maxHeartbeats 200000 in
include D in
set_option maxHeartbeats 4000000 in
theorem archH (T : Tp K n) (j0 : GL (Fin n) 𝕜 →* NumberFieldFlath.ArchimedeanGeneralLinear K n) (p : NumberFieldFlath.ArchimedeanGeneralLinear K n →* GL (Fin n) 𝕜) (cj : Continuous j0)
    (cp : Continuous p) (pj : ∀ a, p (j0 a) = a) (cm : ∀ a b, p b = 1 → j0 a * b = b * j0 a)
    (k1 : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j0 k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n) (k2 : ∀ k ∈ NumberFieldFlath.ArchimedeanMaximalCompactGL K n, p k ∈ UnitaryMaximalCompact 𝕜 (Fin n)) {e : ℝ}
    (he : ∀ g, tG ((j0 g, 1) : AutomorphicRepresentationsGL.GA K (Fin n)) = e * Real.log ‖g.val.det‖) :
    ∃ (A : URep (GL (Fin n) 𝕜)) (a0 : A.E), a0 ≠ 0 ∧
      Ch (fun g => Complex.exp (D.s * tG ((MonoidHom.inl _ _).comp j0 g))) ∧
      (∀ x, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x → ∃ (r : ℕ) (ι : Fin r → A.E →L[ℂ] D.E.E) (v : Fin r → KFiniteVectorSpace A),
        (∀ i g y, ι i (A.ρ g y) = D.E.ρ ((MonoidHom.inl _ _).comp j0 g) (ι i y)) ∧ x = ∑ i, ι i (v i).1) ∧
      IsIrreducibleAdmissibleLieKModule (LinearMap.range (cf A (fun g => Complex.exp (D.s * tG ((MonoidHom.inl _ _).comp j0 g))) a0)) ∧
      π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap ((MonoidHom.inl _ _).comp j0)
        (LinearMap.range (cf A (fun g => Complex.exp (D.s * tG ((MonoidHom.inl _ _).comp j0 g))) a0)) π.1 T ∧
        (∀ f ∈ LinearMap.range (cf A (fun g => Complex.exp (D.s * tG ((MonoidHom.inl _ _).comp j0 g))) a0), T f ∈ π.fin) ∧
        φ ∈ (LinearMap.range (cf A (fun g => Complex.exp (D.s * tG ((MonoidHom.inl _ _).comp j0 g))) a0)).map T} := by
  set j : GL (Fin n) 𝕜 →* AutomorphicRepresentationsGL.GA K (Fin n) := (MonoidHom.inl _ _).comp j0 with hj
  have jK : ∀ k ∈ UnitaryMaximalCompact 𝕜 (Fin n), j k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n := fun k hk => mem_KA'.2 ⟨k1 k hk, one_mem _⟩
  obtain ⟨A, hA⟩ : ∃ A : URep (GL (Fin n) 𝕜), BoundedIntertwiners A (ur D.E) j ≠ ⊥ := by
    obtain ⟨E, ip, hE, P⟩ := D.pk (NumberFieldFlath.flI T)
    obtain ⟨B, S, b, s1, s2, -⟩ := factor (NumberFieldFlath.archimedeanMatrixGroup K n).cpt (adm_of (NumberFieldFlath.archimedeanMatrixGroup K n)) E j0 cj _ isCompact_unitaryMaximalCompact (NumberFieldFlath.ArchimedeanMaximalCompactGL K n ⊓ p.ker)
      ((NumberFieldFlath.archimedeanMatrixGroup K n).cpt.inter_right (isClosed_singleton.preimage cp)) (fun a b => cm a b.1 b.2.2) fun k hk =>
        ⟨p k, k2 k hk, (j0 (p k))⁻¹ * k, Subgroup.mem_inf.2 ⟨mul_mem (inv_mem (k1 _ (k2 k hk))) hk,
          by simp [MonoidHom.mem_ker, pj]⟩, by simp⟩
    obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 hE
    refine ⟨B, (Submodule.ne_bot_iff _).2 ⟨y ∘L S, fun g u => (congrArg y (s1 g u)).trans (hy.1 _ _), fun z => ?_⟩⟩
    have := P.inner_eq ⟨y, hy⟩ ⟨y, hy⟩ (S b) (S b)
    rw [show y (S b) = 0 from DFunLike.congr_fun z b, inner_zero_left, eq_comm, mul_eq_zero, inner_self_eq_zero] at this
    refine s2 (this.resolve_left fun h => ?_)
    simpa [h] using P.pd.1 ⟨y, hy⟩ fun e => y0 (congrArg Subtype.val e)
  let C : Subgroup (AutomorphicRepresentationsGL.GA K (Fin n)) := (p.comp (MonoidHom.fst _ _)).ker
  have dec : ∀ k : AutomorphicRepresentationsGL.GA K (Fin n), (j (p k.1))⁻¹ * k ∈ C := fun k => by simp [C, hj, MonoidHom.mem_ker, pj]
  have cmm : ∀ a (b : C), j a * b.1 = b.1 * j a := fun a b => Prod.ext (cm a b.1.1 b.2) (by simp [hj])
  obtain ⟨B, Φ, h1, h2⟩ := multiplicitySpaceIrreducible_holds _ C j C.subtype ⟨(Continuous.prodMk_left 1).comp cj, continuous_subtype_val, cmm,
    fun k => ⟨p k.1, ⟨_, dec k⟩, by simp⟩⟩ D.E A hA
  let χ : GL (Fin n) 𝕜 → ℂ := fun g => Complex.exp (D.s * tG (j g))
  have hχ : Ch χ := ⟨⟨fun x => Complex.exp (D.s * (e * Real.log ‖(of x).det‖ : ℝ)), fun x hx =>
      (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_const.mul
        ((Loc.contDiff_det_matrixOf.contDiffAt.norm 𝕜 hx).log (norm_ne_zero_iff.2 hx))))).cexp.contDiffWithinAt,
      fun g => congrArg (fun t : ℝ => Complex.exp (D.s * t)) (he g)⟩,
    fun a b => by simp only [χ, map_mul, logNormDet_mul, ← Complex.exp_add]; push_cast; ring_nf,
    fun k hk => by simp [χ, tG_eq_zero_of_mem_KA (jK k hk)]⟩
  have := A.nontriv
  obtain ⟨a0, ha⟩ := exists_ne (0 : A.E)
  obtain ⟨s, hs⟩ := (cf A χ a0).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (matrixCoefficient_injective A hχ ha))
  have hs' : ∀ u, s (cf A χ a0 u) = u := DFunLike.congr_fun hs
  have dcp : ∀ x, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) x → ∃ (r : ℕ) (c : Fin r → B.E) (v : Fin r → KFiniteVectorSpace A),
      (∀ i, IsKFiniteVector₂ (ur B) {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n} (c i)) ∧ x = ∑ i, (Φ (c i)).1 (v i).1 := fun x kx => by
    set U := Submodule.span ℂ ((fun k => D.E.ρ k x) '' AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n)
    have : FiniteDimensional ℂ U := kx
    let L : U →ₗ[ℂ] (UnitaryMaximalCompact 𝕜 (Fin n) → ℂ) := LinearMap.pi fun k => (innerₛₗ ℂ (D.E.ρ (j k) x)) ∘ₗ U.subtype
    obtain ⟨W, fd, hW⟩ := exists_finiteDimensional_of_inner_mem (generalLinearMatrixGroup₂ 𝕜 n) A (LinearMap.range L)
    let W0 := Submodule.span ℂ (Set.range fun b => adjoint (Φ b).1 x)
    have ad : ∀ b g y, adjoint (Φ b).1 (D.E.ρ (j g) y) = A.ρ g (adjoint (Φ b).1 y) := fun b g => adj_tw _ _ _ ((Φ b).2 g)
    have : FiniteDimensional ℂ W0 := Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 (by
      rintro _ ⟨b, rfl⟩
      refine hW _ fun y => ⟨U.orthogonalProjectionOnto ((Φ b).1 y), funext fun k => ?_⟩
      show ⟪_, U.starProjection _⟫_ℂ = _
      rw [← ad, adjoint_inner_left, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (show D.E.ρ (j k) x ∈ U from Submodule.subset_span ⟨_, jK _ k.2, rfl⟩)]))
    have WV : W0 ≤ KFiniteVectorSpace A := Submodule.span_le.2 (by
      rintro _ ⟨b, rfl⟩
      exact kx.map (π' := ur A) (adjoint (Φ b).1).toLinearMap fun k hk => ⟨_, jK k hk, (ad b k x).symm⟩)
    let u := stdOrthonormalBasis ℂ W0
    have nm : ∀ b (a : A.E), ‖(Φ b).1 a‖ = ‖a‖ * ‖b‖ := fun b a => by
      have := congrArg norm (h2 b b a a)
      simp only [inner_self_eq_norm_sq_to_K, norm_mul, norm_pow, norm_algebraMap', norm_norm] at this
      rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero, this]; ring
    let β : A.E → B.E →L[ℂ] D.E.E := fun a => LinearMap.mkContinuous
      { toFun := fun b => (Φ b).1 a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp } ‖a‖ fun b => (nm b a).le
    have ex : x = ∑ i, (Φ (adjoint (β (u i).1) x)).1 (u i).1 := by
      obtain ⟨S, hS, S0⟩ := (Submodule.ne_bot_iff _).1 hA
      obtain ⟨a, ha⟩ := DFunLike.ne_iff.1 S0
      refine sub_eq_zero.1 (total D.E {y | ∃ b a, y = (Φ b).1 a} ?_ ⟨Φ.symm ⟨S, hS⟩, a, by simp⟩ ha ?_)
      · rintro g _ ⟨b, a, rfl⟩
        refine Submodule.subset_span ⟨B.ρ ⟨_, dec g⟩ b, A.ρ (p g.1) a, ?_⟩
        rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
      · rintro _ ⟨b, a, rfl⟩
        have := congrArg (fun y : W0 => ⟪a, y.1⟫_ℂ) (u.sum_repr' ⟨_, Submodule.subset_span ⟨b, rfl⟩⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul, inner_sum, inner_smul_right, Submodule.coe_inner,
          adjoint_inner_right] at this
        rw [inner_sub_right, inner_sum, ← this, sub_eq_zero]
        exact Finset.sum_congr rfl fun i _ => by rw [h2, adjoint_inner_right]; rfl
    refine ⟨_, fun i => adjoint (β (u i).1) x, fun i => ⟨_, WV (u i).2⟩, fun i => ?_, ex⟩
    exact kx.map (π' := ur B) (adjoint (β (u i).1)).toLinearMap
      fun k hk => ⟨k.1, hk, (adj_tw (β (u i).1) (B.ρ k) (D.E.ρ k.1) (fun b => h1 k b _) _).symm⟩
  refine ⟨A, a0, ha, hχ, fun x kx => ?_, irrGK_range_coefficient A hχ ha, fun φ hφ => ?_⟩
  · obtain ⟨r, c, v, -, e⟩ := dcp x kx
    exact ⟨r, fun i => (Φ (c i)).1, v, fun i => (Φ (c i)).2, e⟩
  have kx := (D.fin_iff ⟨φ, hφ.1⟩).1 hφ
  have eφ := D.rp_i_eq_self ⟨φ, hφ.1⟩
  generalize D.i ⟨φ, hφ.1⟩ = x at kx eφ
  obtain ⟨r, c0, v0, kc0, ex⟩ := dcp x kx
  rw [show φ = ∑ i, (D.rp ((Φ (c0 i)).1 (v0 i).1)).1 by
    rw [← Submodule.coe_sum, ← map_sum, ← ex, eφ]]
  refine Submodule.sum_mem _ fun i _ => Submodule.subset_span ?_
  have kc := kc0 i
  generalize c0 i = c at kc
  have kf : ∀ v : KFiniteVectorSpace A, IsKFiniteVector₂ (ur D.E) (AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n) ((Φ c).1 v.1) := fun v => by
    set Z := Submodule.span ℂ ((fun k => B.ρ k c) '' {b | b.1 ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K n})
    have : FiniteDimensional ℂ Z := kc
    have : FiniteDimensional ℂ (sp A v.1) := v.2
    let b2 : Z →ₗ[ℂ] sp A v.1 →ₗ[ℂ] D.E.E := LinearMap.mk₂ ℂ (fun b a => (Φ b.1).1 a.1) (fun _ _ _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) fun _ _ _ => by simp
    refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range (TensorProduct.lift b2)) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, hk, rfl⟩
    have m := k2 _ (mem_KA'.1 hk).1
    refine ⟨(⟨_, Submodule.subset_span ⟨⟨_, dec k⟩, mul_mem (inv_mem (jK _ m)) hk, rfl⟩⟩ : Z) ⊗ₜ
      ⟨_, kSpan_invariant A _ _ m _ (mem_kSpan_self A _)⟩, ?_⟩
    show (Φ (B.ρ _ c)).1 (A.ρ _ v.1) = D.E.ρ k _
    rw [(Φ _).2, h1, ← (ur D.E).mul]; simp
  let T' : (GL (Fin n) 𝕜 → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) :=
    π.1.subtype ∘ₗ D.rp ∘ₗ (Φ c).1.toLinearMap ∘ₗ (KFiniteVectorSpace A).subtype ∘ₗ s
  have eT : ∀ v, T' (cf A χ a0 v) = (D.rp ((Φ c).1 v.1)).1 := fun v => by simp [T', hs']
  have eI : ∀ v : KFiniteVectorSpace A, D.i (D.rp ((Φ c).1 v.1)) = (Φ c).1 v.1 := fun v => D.inclusion_representative_of_kFinite T (kf v)
  have hι : ∀ g y, (Φ c).1 (A.ρ g y) = D.E.ρ (j g) ((Φ c).1 y) := (Φ c).2
  clear_value T'
  generalize (Φ c).1 = ι at eT eI hι kf
  refine ⟨T', ?_, ?_, _, ⟨v0 i, rfl⟩, eT _⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨by rw [eT]; exact (D.rp _).2, fun k hk => ?_, fun X g => ?_⟩
    · rw [rt_cf_eq_cf_kV A hχ a0 hk, eT, eT]
      refine congrArg Subtype.val (D.inj (a₂ := ⟨_, π.rinv _ _ (D.rp (ι v.1)).2⟩) ?_)
      exact (eI _).trans ((hι k v.1).trans ((congrArg _ (eI v).symm).trans (D.i_K (jK k hk) _).symm))
    · rw [show lieDerivativeAlong _ X _ = _ from lD_cf_eq_cf_DL_add A hχ a0 X v, eT, eT]
      refine D.hasDerivAt_pointwise (γ := fun t => j (matrixExpGL X t)) (((Continuous.prodMk_left 1).comp cj).comp (continuous_expG X))
        (by simp [expG_zero]) (fun t => ?_) g
      rw [eI, eI]
      exact der A hχ ι (fun g => D.E.ρ (j g)) hι X v t
  · rintro _ ⟨v, rfl⟩
    rw [eT]
    exact (D.fin_iff _).2 ((eI v).symm ▸ kf v)
end TwistedTraceFormula.S.CasimirFiniteness
end
end
