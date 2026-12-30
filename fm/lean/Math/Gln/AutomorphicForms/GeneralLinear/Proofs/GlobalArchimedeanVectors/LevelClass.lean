import Gln.AutomorphicForms.GeneralLinear.Proofs.GlobalArchimedeanVectors.ClassData
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.InnerProductTranslation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelberg.EqualRankEulerFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.Proofs₂.L_c69

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ}

theorem fourierCoeff_twist (b : ConverseTheoremPreliminaries.St_base) (c : k) (u : ℝ) (φ : G k n → ℂ) (j : ℕ) : coF c (tw u φ) j = tw u (coF c φ j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    simp only [coF]
    rw [ih]
    simp only [ClassicalMaassForms.tw, step, avg]
    rw [← integral_mul_const]
    congr 1
    funext x
    rw [LogDeterminantNearIdentity.log_norm_det_unipotent_mul b.mat b.ln _ g ((b.mat _ n).col _ x x).1.1]
    ring

theorem co_tw (b : ConverseTheoremPreliminaries.St_base) (hE : St_Etw) (u : ℝ) (φ : G k n → ℂ) (g : G k n) : ‖co 1 0 (tw u φ) g‖ = ‖co 1 0 φ g‖ := by
  unfold co
  rw [fourierCoeff_twist b, (hE k n u _).2.1]

theorem innerProduct_twist (u : ℝ) (φ ψ : G k n → ℂ) : ip (tw u φ) (tw u ψ) = ip φ ψ := by
  unfold ip ClassicalMaassForms.tw
  congr 1
  funext g
  have : exp (u * lnd g * I) * conj (exp (u * lnd g * I)) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  rw [map_mul]
  linear_combination (φ g * conj (ψ g)) * this

theorem cl_tw (hE : St_Etw) (u : ℝ) (h : 0 < n) (φ : G k n → ℂ) (hφ hφ') (w : G k n → ℂ) (hw : InCuspidalClass ⟨n, h, φ, hφ⟩ w) : InCuspidalClass ⟨n, h, tw u φ, hφ'⟩ (tw u w) := by
  obtain ⟨c, s, M, hM, hL⟩ := hw
  exact ⟨(hE k n u w).2.2.2.1 c, Filter.Eventually.mono s fun v ⟨a, a1, a2⟩ => ⟨_, (hE k n u φ).2.2.2.2.2.2 v a a1, (hE k n u w).2.2.2.2.2.2 v a a2⟩, M, hM,
    (hE k n u w).2.2.2.2.2.1 M hL⟩

omit [AdeleTopologyProperties k] in
theorem unS (hunS : GammaMultiplicativity.ExistsUnramifiedOutsideSuperset) (b : ConverseTheoremPreliminaries.St_base) (T : Finset (Pl k)) : ∃ S : Finset (Pl k), T ⊆ S ∧ WhittakerRays.IsUnramifiedCharacterOff (1 : k) S := by
  obtain ⟨D₀, hD₀⟩ := b.dif k
  have h1 : {u : Pl k | ¬ ‖pv u D₀.val‖ ≤ 1}.Finite := (b.bas k).ae D₀.val
  obtain ⟨S, c₀, hS₀, hU, _⟩ := hunS k (T ∪ h1.toFinset)
  refine ⟨S, Finset.subset_union_left.trans hS₀, one_ne_zero, fun D hD u hu => ?_⟩
  have m1 : ‖pv u D₀.val‖ ≤ 1 := by
    by_contra hn
    exact hu (Finset.mem_coe.2 (hS₀ (Finset.mem_union_right _ (h1.mem_toFinset.2 hn))))
  have m2 : ‖pv u (D₀⁻¹).val‖ ≤ 1 := hD₀.2.1 u
  have m3 : ‖pv u D₀.val‖ * ‖pv u (D₀⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, norm_one]
  have m4 : ‖pv u D₀.val‖ = 1 := by
    have p1 := norm_nonneg (pv u D₀.val)
    have p2 := norm_nonneg (pv u (D₀⁻¹).val)
    nlinarith
  rw [map_one, map_one, norm_one, ← hU.2 D hD u hu, hU.2 D₀ hD₀ u hu, m4]

omit [AdeleTopologyProperties k] in
theorem right_invariant_maximalCompact_of_level (b : ConverseTheoremPreliminaries.St_base) {S : Set (Pl k)} {M : (Ad k)ˣ} (hM : IsModulus₂ S M) {w : G k n → ℂ} (h : Lev Set.univ M w) {u : Pl k} (hu : u ∉ S) :
    ∀ x ∈ KO u n, ∀ g, w (g * finitePlaceEmbedding u x) = w g := fun x hx g => by
  have C := b.cmp k n
  refine h _ g ⟨by rw [(C.jF u x).1]; simp, fun v hv => absurd trivial hv, fun v => ?_⟩
  by_cases e : v = u
  · subst e
    rw [(C.jF v x).2.1, hM.2.2 v hu]
    refine ⟨hx, fun i j => ?_⟩
    rw [Matrix.sub_apply, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((C.ko v x).1 hx i j).1 ?_)
    rw [norm_neg, Matrix.one_apply]
    split_ifs <;> simp
  · rw [(C.jF u x).2.2 v e]
    exact ⟨one_mem _, fun i j => by simp⟩

theorem data (b : ConverseTheoremPreliminaries.St_base) (hunS : GammaMultiplicativity.ExistsUnramifiedOutsideSuperset) (hprep : RankinSelbergIntegrals.ExistsPreparedData) (hdat : AdelicAnalysis.TrivialExtensionDatumExists) (hsp : ArchimedeanConverse.SphericalSatakeParametersAgree) (wa : AdelicAnalysis.CharacterWeakApproximation) (f : Form k) (hf : Eigen f) (hZ : IsPositiveScalarInvariant f.φ) :
    ∃ (S : Finset (Pl k)) (a : Sys k) (η : (Ad k)ˣ →* ℂ) (M : (Ad k)ˣ) (w₀ : AdelicBoundedContinuous k f.n), WhittakerRays.IsUnramifiedCharacterOff (1 : k) S ∧ satakeSystemTheory.Cusp S a ∧ IsChar η ∧ IsModulus₂ S M ∧ In η S a w₀ ∧ Lev Set.univ M w₀ ∧
      co 1 0 w₀ 1 ≠ 0 ∧ (∀ x, η (zr k x) = 1) ∧ (∀ w : AdelicBoundedContinuous k f.n, In η S a w → Lev Set.univ M w → w ≠ 0 → InCuspidalClass f w) ∧ ∀ w, InCuspidalClass f w → Lev Set.univ M w → In η S a w := by
  have hfin : {u : Pl k | ¬ ∃ a, Sat u f.φ a}.Finite := hf
  obtain ⟨S, hS, hUn⟩ := unS hunS b hfin.toFinset
  have : ∀ u, ∃ a, u ∉ S → Sat u f.φ a := fun u => by
    by_cases hu : u ∈ S
    · exact ⟨0, fun h => absurd hu h⟩
    · exact (by_contra fun e => hu (hS (hfin.mem_toFinset.2 e)) : ∃ a, Sat u f.φ a).imp fun a h _ => h
  choose a ha using this
  obtain ⟨X, hXι, -, -⟩ := hdat k
  obtain ⟨D, hD⟩ := b.dif k
  obtain ⟨η, M, w₀, hP, h0, -⟩ := hprep k k X f S a 1 D 1 one_ne_zero hD (parUp_self ha) (by rw [placesOver_self₂]; exact RankinSelbergEisensteinIntegral.base_of_different_of_unramified D hD _ hUn)
  have hIn := hP.mem
  have hL := hP.lev
  rw [placesOver_self₂] at hIn
  rw [unitsMap_eq_id X.toExt hXι] at hL
  rw [LogDeterminantNearIdentity.dg1] at h0
  have cl : ∀ w : AdelicBoundedContinuous k f.n, In η S a w → Lev Set.univ M w → w ≠ 0 → InCuspidalClass f w := fun w h1 h2 h3 =>
    ⟨(b.cusp k f.n w).2 w.continuous h1.1 (fun z => ⟨_, h1.2.1 z⟩) ⟨_, w.norm_coe_le_norm⟩ fun e => h3 (DFunLike.coe_injective e),
      S.eventually_cofinite_notMem.mono fun v hv => ⟨a v, ha v hv, h1.2.2 v hv⟩, M, isModulus_univ hP.md, h2⟩
  have c0 : InCuspidalClass f w₀ := cl w₀ hIn hL fun e => h0 (by rw [e, RankinSelbergWhittakerCutoff.co_zero (b.co1 k f.n 1)]; rfl)
  obtain ⟨ηf, f1, f2, f3⟩ := (b.chr k).1 f
  have same : ∀ χ : G k f.n → ℂ, InCuspidalClass f χ → ∀ z g, χ (blockScalarDiagonal f.n z * g) = ηf z * χ g := fun χ hχ => by
    obtain ⟨hc, hs, -⟩ := hχ
    obtain ⟨η, h1, h2, h3⟩ := (b.chr k).1 ⟨f.n, f.pos, χ, hc⟩
    rw [← InnerProductTranslation.char_eq wa h1 f1 (Filter.Eventually.mono hs fun v ⟨a, a1, a2⟩ => ⟨a.prod, (h3 v a a2).2, (h3 v a a2).1, (f3 v a a1).1⟩)]
    exact h2
  have e : η = ηf := by
    obtain ⟨g, hg⟩ := Function.ne_iff.1 c0.1.ne
    ext z
    exact mul_right_cancel₀ hg ((hIn.2.1 z g).symm.trans (same _ c0 z g))
  refine ⟨S, a, η, M, w₀, hUn, ⟨f, ha⟩, hP.ch, hP.md, hIn, hL, h0, fun x => ?_, cl, fun w hw hl => ⟨(b.cusp k f.n w).1 hw.1, e ▸ same w hw, fun u hu => ?_⟩⟩
  · obtain ⟨g, hg⟩ := Function.ne_iff.1 f.cusp.ne
    rw [e]
    exact mul_right_cancel₀ hg (((f2 _ g).symm.trans (hZ x g)).trans (one_mul _).symm)
  · obtain ⟨β, -, hβ⟩ := hsp k u f
    have s1 := hβ w hw (right_invariant_maximalCompact_of_level b hP.md hl hu)
    have s2 := hβ w₀ c0 (right_invariant_maximalCompact_of_level b hP.md hL hu)
    have s3 := hIn.2.2 u hu
    obtain ⟨g₀, hg⟩ := Function.ne_iff.1 c0.1.ne
    refine ⟨s3.1, s1.2.1, fun ϖ hϖ i hi g => ?_⟩
    rw [s1.2.2 ϖ hϖ i hi g, mul_right_cancel₀ hg ((s2.2.2 ϖ hϖ i hi g₀).symm.trans (s3.2.2 ϖ hϖ i hi g₀))]

end GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_pkg
