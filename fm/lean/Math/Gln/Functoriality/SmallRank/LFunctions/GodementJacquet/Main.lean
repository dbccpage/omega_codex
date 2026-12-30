import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.NonvanishingStatements
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.LocalKernels
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.FiniteTestData
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.StabilityStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.FiniteTestFunction
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.DualIntegral
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.PrimalIntegral
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.MatrixLebesgueMeasure
section
open NumberField Filter Topology Set
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open E5 C4
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
theorem concluding_statement : EntireFunctionalEquationCriterion := by
  intro a b f g Q iG iG' ε M ι E Λ Λ' x₁ x₂ da db df dg dQ dG dG' dε dM dE dΛ dΛ' f0 h1 h2 h3 i
  have := dE i
  have := dΛ i
  have := dΛ' i
  have e1 := ext_lR (f := fun s => iG s * Q s * E i s) (g := fun s => f s * Λ i s) (by fun_prop) (by fun_prop)
    (ev_lR.2 ⟨x₁, h1 i⟩)
  have e2 := ext_lR (f := fun s => iG' (-s) * Q (-s) * E i (-s)) (g := fun s => g (1 - -s) * M (-s) * Λ' i (-s))
    (by fun_prop) (by fun_prop) (ev_lR.2 ⟨-x₂, fun s hs => h2 i _ (by simp only [Complex.neg_re]; linarith)⟩)
  have k : (fun s => iG' s * a s * ε s * Λ i s - iG s * b s * M s * Λ' i s) = 0 := by_contra fun z =>
    mul_ne (by fun_prop) df z f0 (funext fun s => by
      have p := congrFun e1 s
      have q := congrFun e2 (-s)
      simp only [neg_neg, Pi.mul_apply, Pi.zero_apply] at p q ⊢
      linear_combination (-iG' s * a s * ε s) * p + iG s * a s * ε s * q - iG s * M s * Λ' i s * h3 s)
  exact fun s => sub_eq_zero.1 (congrFun k s)
theorem eulerProductNonvanishing_holds : EulerProductNonvanishing := by
  intro k _ P S C n m α β h1 h2
  obtain ⟨E, hE⟩ := euler (P := P) (S := S) (α := α) (β := β) (C := 2 * C) (fun v => by
    by_cases e : v ∈ S
    · simp [h1 v e]
    · simp [(h2 v e).1, rankinSelbergEulerPolynomial, Polynomial.eval_prod]) fun v hv => ⟨(h2 v hv).1, fun i j => by
      rw [norm_mul, two_mul, Real.rpow_add (SymplecticTransfer.residueCard_pos₃ v)]
      exact mul_le_mul ((h2 v hv).2.1 i) ((h2 v hv).2.2 j) (norm_nonneg _) (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ v) _).le⟩
  obtain ⟨x, -, e⟩ := hE
  exact ⟨x, fun s hs a ha => ha.unique (e s hs).2.2 ▸ inv_ne_zero (e s hs).1⟩
end RankinSelbergTheory.GodementJacquetArchimedean
end
end
section
open NumberField Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open SymplecticTransfer AutomorphicRepresentationsGL RankinSelbergTheory.E5 C4
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
theorem gam_uniq {K : Type} [Field K] [NumberField K] {n m : ℕ} {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} (D : Dat π π')
    (hn : 0 < n) (hm : 0 < m) {a b a₁ b₁} (G : GammaFactorFunctionalEquation π π' a b) (G₁ : GammaFactorFunctionalEquation π π' a₁ b₁) (s) : a₁ s * b s = a s * b₁ s := by
  obtain ⟨P, Pd, ε, J⟩ := exJ D hn hm
  obtain ⟨⟨E, c1⟩, Ed, c2⟩ := D.ep hn hm J
  obtain ⟨da, db, -, -, G⟩ := G
  obtain ⟨da₁, db₁, -, -, G₁⟩ := G₁
  obtain ⟨f, g, Q, df, dg, dQ, Q0, lf, lg, e⟩ := G P Pd ε J
  obtain ⟨f₁, g₁, Q₁, df₁, dg₁, dQ₁, Q1, lf₁, lg₁, e₁⟩ := G₁ P Pd ε J
  have u1 := ext_lR (df.mul dQ₁) (df₁.mul dQ) (((eventually_eq_of_isFinitePart c1 lf).and (eventually_eq_of_isFinitePart c1 lf₁)).mono fun s z => by
    simp only [Pi.mul_apply, z.1, z.2]; ring)
  have u2 := ext_lR (dg.mul (refl_d dQ₁)) (dg₁.mul (refl_d dQ)) (((eventually_eq_of_isFinitePart c2 lg).and (eventually_eq_of_isFinitePart c2 lg₁)).mono fun s z => by
    simp only [Pi.mul_apply, z.1, z.2]; ring)
  have f0 : f₁ ≠ 0 := ne_of_fr (((fr_ne dQ₁ Q1).and_eventually ((eventually_eq_of_isFinitePart c1 lf₁).and c1.ne)).mono fun s z => by
    rw [z.2.1]; exact mul_ne_zero z.1 (inv_ne_zero z.2.2))
  have k : (fun s => a₁ s * b s - a s * b₁ s) = 0 := by_contra fun z =>
    mul_ne (by fun_prop) (df₁.mul dQ) z (mul_ne df₁ dQ f0 Q0) (funext fun s => by
      have p := congrFun u1 s
      have q := congrFun u2 (1 - s)
      simp only [Pi.mul_apply, sub_sub_cancel, Pi.zero_apply] at p q ⊢
      linear_combination (-a₁ s * b s) * p + a₁ s * Q₁ s * e s + a₁ s * a s * (∏ᶠ v, ε v s) * q - a s * Q s * e₁ s)
  exact sub_eq_zero.1 (congrFun k s)
theorem differentiable_iR₂ (e : ℕ) : Differentiable ℂ (iR e) := Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)
theorem differentiable_iC_int (l : ℤ) : Differentiable ℂ (iC l) := by
  have : iC l = fun s => (Complex.Gammaℝ (s + (l.natAbs : ℂ) / 2))⁻¹ * (Complex.Gammaℝ (s + (l.natAbs : ℂ) / 2 + 1))⁻¹ :=
    funext fun s => by rw [iC, ← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
  rw [this]
  exact (Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)).mul
    (Complex.differentiable_Gammaℝ_inv.comp ((differentiable_id.add_const _).add_const _))
theorem entire_cancel_of_proportional {a₀ a b b₀ X Y : ℂ → ℂ} {κ : ℂ} (d0 : Differentiable ℂ a₀) (d1 : Differentiable ℂ a) (d2 : Differentiable ℂ b)
    (d3 : Differentiable ℂ X) (d4 : Differentiable ℂ Y) (n0 : a₀ ≠ 0) (h : ∀ s, a₀ s * X s = κ * b₀ s * Y s)
    (r : ∀ s, a₀ s * b s = a s * b₀ s) (s) : a s * X s = κ * b s * Y s :=
  sub_eq_zero.1 (congrFun (show (fun s => a s * X s - κ * b s * Y s) = 0 from by_contra fun z =>
    mul_ne d0 (by fun_prop) n0 z (funext fun s => by
      simp only [Pi.mul_apply, Pi.zero_apply]; linear_combination a s * h s - κ * Y s * r s)) s)
theorem gj0 (H : GodementJacquetDeepTwist) : GodementJacquetGammaFactor := by
  intro k _ n π χ e u l z e' u' l' z' a b hn hu hχ I I' G
  have F := Main.facEx
  obtain ⟨c, rfl⟩ := exists_hecke χ
  obtain ⟨D⟩ := exDat F HeckeEigenvalueBound.crude_holds₂ hn one_pos hu hχ
  obtain ⟨φ, m1, sc, φ1⟩ := CuspFormTwists.ex_sc F HeckeEigenvalueBound.crude_holds₂ hn hu
  obtain ⟨U, Uo, Uf⟩ := sc.lev
  obtain ⟨C, hC⟩ := sc.bd 0
  obtain ⟨S₁, M, hM⟩ := LevelSatakeConductor.level k n U Uo
  choose N₀ hN using fun v => LocalMatrixFourier.gammaFactorStability_holds k v n (π.loc v) hn (D.g v).good (D.g v).gen
  obtain ⟨v₀⟩ : Nonempty (Pl k) := inferInstance
  obtain ⟨S, η, hS, -, t, ηu, ηc⟩ := LocalMatrixFourier.exEta k (insert v₀ (D.S ∪ S₁)) fun v => max (N₀ v) (max (2 * M + 2) (localCharacterConductorExponent v (c.loc v) + 1))
  have s1 : ∀ v ∉ S, v ∉ D.S := fun v h z => h (hS (by simp [z]))
  have lc : ∀ v, (c.hmul η).loc v = c.loc v * η.loc v := fun v => MonoidHom.ext fun x => by
    simp [Hecke.loc_apply, Hecke.hmul]
  have cd : ∀ v ∈ S, localCharacterConductorExponent v ((c.hmul η).loc v) = localCharacterConductorExponent v (η.loc v) := fun v hv => by
    rw [lc, LevelSatakeConductor.condMul k v _ _ (c.loc_cont v) (by have := ηc v hv; omega)]
  have ur : ∀ v ∉ S, ∀ x : (Fv k v)ˣ, ‖(x : Fv k v)‖ = 1 → (c.hmul η).loc v x = 1 := fun v hv x hx => by
    rw [lc, MonoidHom.mul_apply, ηu v hv x hx, (((LocalCoefficients.BaseChangeRankOne.one_loc c v).hecke (c.loc_cont v) _).1 (D.h' v (s1 v hv))).1 x hx, one_mul]
  have un : ∀ x, ‖((c.hmul η).χ x : ℂ)‖ = 1 := fun x => by
    simp [Hecke.hmul, c.unitary_iff.1 hχ x, η.unitary_iff.1 (CuspFormTwists.unit_triv t) x]
  obtain ⟨P, Pd, ε, J, j1, j2⟩ := twistedJPSSLocalFactorData_of_factors_exist F k n π (c.hmul η) S D.α hn hu (fun v hv => ⟨D.h v (s1 v hv), ur v hv, D.u v (s1 v hv)⟩)
    fun v hv ρ P Pd ε => hN v _ ρ P Pd ε (Hecke.loc_cont _ v) (by rw [cd v hv]; exact (le_max_left _ _).trans (ηc v hv))
  obtain ⟨a₀, b₀, fe⟩ := Main.fe k n 1 π c.cusp hn one_pos hu hχ
  have G₀ := fe π c.cusp hu hχ (WhittakerModels.same_self _) (WhittakerModels.same_self _)
  have G₁ := fe π (c.hmul η).cusp hu ((Hecke.unitary_iff _).2 un) (WhittakerModels.same_self _)
    (Hecke.cusp_tw c η ▸ CuspFormTwists.same_tw (WhittakerModels.same_self _) t)
  obtain ⟨Cα, hα⟩ := HeckeEigenvalueBound.crude_holds₂ k n π hu
  have q1 : ∀ v : Pl k, 1 ≤ qv v ^ |Cα| := fun v => Real.one_le_rpow (one_lt_residueCard₇ v).le (abs_nonneg _)
  have q2 : ∀ v : Pl k, qv v ^ Cα ≤ qv v ^ |Cα| := fun v => Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le (le_abs_self _)
  have lv : ∀ y : GF k n, inJ S (fun v => (localCharacterConductorExponent v (η.loc v) + 1) / 2) y → ∀ v, Loc.cp v y ∈ IntegralGLSubgroup v (Fin n) :=
    fun y hy v => by
      by_cases p : v ∈ S
      · have := ηc v p
        exact principalCongruenceSubgroupGL_le₄ _ ((mem_principalCongruenceSubgroupGL_pos (show 0 < (localCharacterConductorExponent v (η.loc v) + 1) / 2 by omega)).2 fun a b => by
          simpa [Matrix.sub_apply] using hy.1 v p a b)
      · exact hy.2 v p
  obtain ⟨κ, κ0, h⟩ := H k n π (c.hmul η) _ _ _ _ S (fun v => (localCharacterConductorExponent v (η.loc v) + 1) / 2) φ C D.α Cα P Pd ε a₀ b₀ hn
    ⟨v₀, hS (by simp)⟩ hu un (CuspFormTwists.ind_tw I (indTw k c η _ _ _ _ t I')) (fun v hv => by
      have := ηc v hv
      rw [cd v hv]; omega) ur (fun v hv => D.u v (s1 v hv)) m1 sc.cont (A1.RightDerivativesBounded.norm hC) φ1
    (fun y hy g => Uf y (hM y (fun v hv i j => (hy.1 v (hS (by simp [hv])) i j).trans (LocalMatrixFourier.inv_qv_pow_le_inv_qv_pow_of_le v (by
      have := ηc v (hS (by simp [hv])); beta_reduce; omega))) fun v _ => lv y hy v) g) (fun v hv => D.h v (s1 v hv))
    (fun v hv i => hα v _ (D.h v (s1 v hv)) i) J j1 j2 G₁
    (eulerProductNonvanishing_holds k P S |Cα| n 1 D.α _ (fun v hv => (j2 v hv).1) fun v hv => ⟨(j1 v hv).1,
      fun i => (hα v _ (D.h v (s1 v hv)) i).1.trans (q2 v), fun _ => by rw [Hecke.loc_apply, un]; exact q1 v⟩)
  have := differentiable_iR₂
  have := differentiable_iC_int
  exact ⟨κ, κ0, entire_cancel_of_proportional G₀.1 G.1 G.2.1 (by fun_prop) (by fun_prop) G₀.2.2.1 h (gam_uniq D hn one_pos (gam_iff.1 G) (gam_iff.1 G₀))⟩
end RankinSelbergTheory.GodementJacquetArchimedean
end
end
section
open NumberField Matrix Filter Topology Finset MeasureTheory
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GodementJacquetArchimedean
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL RankinSelbergTheory.SphericalWhittaker RankinSelbergTheory.GodementJacquetGlobal RankinSelbergTheory.E5
open LocalHarmonicAnalysis.NumberFieldFlath (cA)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open LocalHarmonicAnalysis.Lr.Z (Mt PP un)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem det_ev (v : Pl K) {x : AdelicRowVector K (Fin n × Fin n)} (h : (of fun a b => x (a, b)).det = 0) :
    (of fun a b => ev v (fin x (a, b))).det = 0 :=
  ((RingHom.map_det ((ev v).comp (RingHom.snd _ _)) (of fun a b => x (a, b))).symm.trans (by rw [h, map_zero]) :)
theorem setOf_inJ_mem_nhds_one {S : Finset (Pl K)} {m : Pl K → ℕ} (hm : ∀ v ∈ S, 1 ≤ m v) : {y : GF K n | inJ S m y} ∈ 𝓝 1 := by
  filter_upwards [LocalHarmonicAnalysis.NumberFieldFlath.Kf_open.mem_nhds (one_mem _), (eventually_all_finset S).2 fun v _ =>
    ((principalCongruenceSubgroupGL_open (m v)).preimage (Loc.continuous_localComponent₂ v)).mem_nhds (by simp)] with y a b
  exact ⟨fun v hv i j => by simpa [Matrix.sub_apply] using (mem_principalCongruenceSubgroupGL_pos (hm v hv)).1 (b v hv) i j, fun v _ => Loc.mem_Kf.1 a v⟩
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 80000 in
theorem godementJacquetDeepTwist_holds : GodementJacquetDeepTwist := by
  intro k _ n π ω ee uu ll zz S m φ C α Cα P Pd ε a₀ b₀ hn hS hu hω1 hI hSm hωu hψ hφ hφc hC hφ1 hJ hα hCα hJF hP hPS hGam hNZ
  classical
  let _ : MeasurableSpace (GF k n) := borel _
  have : BorelSpace (GF k n) := ⟨rfl⟩
  set μ : Measure (G k n) := Measure.haar with hμ
  set μf : Measure (GF k n) := Measure.haar with hμf
  obtain ⟨c, c0, hc⟩ := GodementJacquetTestFunction₂.haarDec k n μ μf inferInstance inferInstance
  have hm : ∀ v ∈ S, 1 ≤ m v := fun v hv => (hSm v hv).1
  set φω : G k n → ℂ := fun g => φ g * ω.χ (adelicDet g) with hφω
  have φωm : φω ∈ (π.tw ω).1 := RankinSelbergTheory.CuspFormTwists.tw_mem π ω hφ
  have φωc : Continuous φω := hφc.mul (Units.continuous_val.comp (ω.cont.comp AutomorphicRepresentationsGL.continuous_adelicDet))
  have φωb : ∀ g, ‖φω g‖ ≤ C := fun g => by rw [hφω, norm_mul, hω1, mul_one]; exact hC g
  have huω : (π.tw ω).Unitary := hu.tw (ω.unitary_of (hω1 _))
  obtain ⟨εA, σA, εA0, hA⟩ := archRep k n (π.tw ω) ee uu ll zz hn huω hI
  obtain ⟨cΦ, cΦ0, hGP⟩ := globPhi' k n
  have hω1' : ∀ v ∉ S, ‖(ω.loc v (unif v) : ℂ)‖ = 1 := fun v _ => by rw [Hecke.loc_apply]; exact hω1 _
  have hK : ∀ v ∉ S, ∀ x ∈ IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v x) φ = φ := fun v hv x hx => funext fun g => by
    have := hJ (finitePlaceEmbeddingGL v x).2 ⟨fun v' hv' => by
      rw [Loc.localComponent_finiteEmbedding_of_ne₂ (show v' ≠ v from fun e => hv (e ▸ hv'))]; intro a b; have := residueCard_pos₃ v'; simp; positivity,
      fun v' hv' => by
        by_cases e : v' = v
        · subst e; rw [Loc.cp_jF_snd]; exact hx
        · rw [Loc.localComponent_finiteEmbedding_of_ne₂ e]; exact one_mem _⟩ g
    show φ (g * finitePlaceEmbeddingGL v x) = φ g
    rw [show finitePlaceEmbeddingGL v x = ((1 : ArchimedeanGL₃ k n), (finitePlaceEmbeddingGL v x).2) from Prod.ext (Loc.finiteEmbedding_fst v x) rfl]; exact this
  obtain ⟨σP, hσP⟩ := primal_euler integralCosetSumBound_holds hn hφ hφc hC ω S m hm hωu hω1' hK α hα (Cα := Cα) (fun v hv i => (hCα v hv i).1) (μ := μ)
  obtain ⟨σD, hσD⟩ := dual_euler integralCosetSumBound_holds hatSupp hn hφ hφc hC ω S m hm hωu hω1' hK α hα (Cα := Cα) (fun v hv i => (hCα v hv i).2) (μ := μ)
  obtain ⟨da, db, a0ne, obj49, hG⟩ := hGam
  obtain ⟨fL, gL, QL, dfL, dgL, dQL, QL0, ⟨x0f, hLf⟩, ⟨x0g, hLg⟩, hfg⟩ := hG P Pd ε hJF
  have au : Au φω := ⟨φωc, fun γ g => by
    simp only [hφω, π.rat hφ, AutomorphicRepresentationsGL.adelicDet_mul, AutomorphicRepresentationsGL.adelicDet_rational, map_mul, ω.triv, one_mul]⟩
  have : SigmaCompactSpace (GF k n) := by
    first | exact sigmaCompactSpace_of_locallyCompact_secondCountable | infer_instance
  have : SigmaFinite μf := Measure.IsHaarMeasure.sigmaFinite μf
  have : SigmaFinite (E5.μI (K := k) (n := n)) := Measure.IsAddHaarMeasure.sigmaFinite _
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨σ₀, z1, z2, z3⟩ : ∃ σ₀ : ℝ, σP < σ₀ ∧ σD < σ₀ ∧ |σA| + n + 1 < σ₀ := ⟨max (max σP σD) (|σA| + n + 1) + 1,
    by linarith [le_max_left (max σP σD) (|σA| + n + 1), le_max_left σP σD],
    by linarith [le_max_left (max σP σD) (|σA| + n + 1), le_max_right σP σD], by linarith [le_max_right (max σP σD) (|σA| + n + 1)]⟩
  have z4 := le_abs_self σA
  have z5 := abs_nonneg σA
  have key : ∀ (PQ : (AutomorphicRepresentationsGL.RP k → PP Unit n) × (CP k → PP Bool n)), ∃ (E : ℂ → ℂ) (A : ℂ → ArchimedeanMatrixSpace k n → ℂ),
      Differentiable ℂ E ∧ (∀ x, Differentiable ℂ fun s => A s x) ∧ (∀ s, Integrable (A s) E5.μI) ∧
      (∀ s₀ : ℂ, ∃ B : ArchimedeanMatrixSpace k n → ℝ, Integrable B E5.μI ∧ ∀ᶠ s in 𝓝 s₀, ∀ x, ‖A s x‖ ≤ B x) ∧
      (∀ y, ∀ s : ℂ, σA < s.re → ∫ x, ArchimedeanPrimalKernel PQ.1 PQ.2 s x * φω (eI x y) ∂E5.μI = ArchimedeanPrincipalSeriesGammaFactor ee uu ll zz s * ∫ x, A s x * φω (eI x y) ∂E5.μI) ∧
      (∀ s : ℂ, max (σ₀ + 1) x0f < s.re → QL s * E (s + ((n : ℂ) - 1) / 2) =
        fL s * (c * (μf {y | inJ S m y}).toReal * (ArchimedeanPrincipalSeriesGammaFactor ee uu ll zz s * ∫ x, A s x * φω (eI x 1) ∂E5.μI))) ∧
      (∀ s : ℂ, s.re < min (-σ₀) (1 - x0g) → QL s * E (s + ((n : ℂ) - 1) / 2) =
        gL (1 - s) * (cΦ * c * (∏ v ∈ S, (qv v : ℂ) ^ (((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ) * (((n : ℂ) + 1) / 2 - s))) *
          (εA * ArchimedeanPrincipalSeriesGammaFactor ee (fun w i => -uu w i) ll (fun w i => -zz w i) (1 - s) *
            ∫ y, wd ω S m y * ∫ x, A s x * φω (eI x (starGL y)) ∂E5.μI ∂μf))) := by
    rintro ⟨P', Q⟩
    obtain ⟨A, hAd, hAi, hAb, hZP, hZPd, hAid⟩ := hA P' Q
    have hArch := hAid φω φωm C φωb
    set Φ := Φg ω S m P' Q with hΦ
    have loc : ∀ v ∈ S, IsLocallyConstant (Φv ω m v) ∧ HasCompactSupport (Φv ω m v) := fun v hv =>
      _root_.RankinSelbergTheory.GodementJacquetArchimedean.detCharCongruenceIndicator_lc (n := n) (hm v hv) (Hecke.loc_cont ω v)
    obtain ⟨hSB, hFT⟩ := hGP P' Q S (Φv ω m) loc hψ
    obtain ⟨v₀, hv₀⟩ := hS
    have sing1 : Sing Φ := fun x hx => mul_eq_zero_of_right _ (mul_eq_zero_of_left (Finset.prod_eq_zero hv₀
      (if_neg fun z => (det_ne_zero_and_norm_det_eq_one_of_isCongruentOneMatrix (hm v₀ hv₀) z).1 (det_ev v₀ hx))) _)
    have sing2 : Sing (FT Φ) := fun x hx => (hFT x).trans (mul_eq_zero_of_right _ (mul_eq_zero_of_left (Finset.prod_eq_zero hv₀
      (by_contra fun z => (LocalMatrixFourier.deepCharacterFourierSupport_holds k v₀ n _ _ hn (hm v₀ hv₀) (ω.loc_cont v₀) (hSm v₀ hv₀).2.1 (hSm v₀ hv₀).2.2 _ z).1
        (det_ev v₀ hx))) _))
    have pb := fun (t : ℂ) (ht : σ₀ ≤ t.re) => primalBase k n μ μf c inferInstance inferInstance c0 hc ω S m P' Q t φ C hω1 hm hφc
      hC hJ (hZP _ (by simp; linarith))
    have pe := fun (t : ℂ) (ht : σ₀ ≤ t.re) => hσP P' Q t (z1.trans_le ht) (primalKernelsMeasurable_holds k n ω S m P' Q t).1 (primalKernelsMeasurable_holds k n ω S m P' Q t).2
      (pb t ht).1
    have db := fun (s : ℂ) (hs : s.re < -σA) => dualBase k n μ μf c inferInstance inferInstance c0 hc ω S m P' Q s cΦ φ C hn hω1 hSm
      hφc hC (hZPd s hs)
    have de := fun (s : ℂ) (hs : σ₀ ≤ (((n : ℂ) + 1) / 2 - s).re) => hσD P' Q cΦ (FT Φ) hFT _ (z2.trans_le hs)
      (measKd k n ω P' Q cΦ _ _ hSB.2.1).1 (measKd k n ω P' Q cΦ _ _ hSB.2.1).2 (db s (by simp at hs; linarith)).1
    have js := jsub_holds k n μ inferInstance (FT Φ) φ ω hSB.2.1 hφc fun γ g => π.rat hφ γ g
    obtain ⟨E, dE, hE1, hE2⟩ := global_functional_equation (μ := μ) (σ₀ := σ₀) hSB sing1 sing2 au
      (fun σ hσ => ((pe σ hσ).1.mul_bdd hφc.aestronglyMeasurable (.of_forall hC)).congr (.of_forall fun g => by
        simp only [hφω, Φg, Complex.ofReal_cpow (RankinSelbergTheory.ad_pos g).le]; ring))
      fun σ hσ => js.2 σ C hC hω1 (by simpa only [sub_sub_cancel] using (de (((n : ℂ) + 1) / 2 - σ) (by simpa using hσ)).1)
    refine ⟨E, A, dE, hAd, hAi, hAb, fun y s hs => (hArch y).1 s hs, fun s hs => ?_, fun s hs => ?_⟩
    · have ⟨s1, s2⟩ := max_lt_iff.1 hs
      have ht : σ₀ ≤ (s + ((n : ℂ) - 1) / 2).re := by simp; linarith
      obtain ⟨a, p, e⟩ := hLf s s2
      have l := tendsto_nhds_unique (pe _ ht).2 ((tend_part p (fun v hv => by simp [(hPS v hv).1])
        fun v hv => by rw [Lv_eq_inv_eval_eulP, (hP v hv).1]).mul_const _)
      rw [(pb _ ht).2, add_sub_cancel_right, (hArch 1).1 s (by linarith)] at l
      rw [← hE1 _ ht, e, mul_assoc, ← l]
      exact congrArg _ (integral_congr_ae (.of_forall fun g => by simp only [hφω, Φg]; ring))
    · have ⟨s1, s2⟩ := lt_min_iff.1 hs
      have ht : σ₀ ≤ (((n : ℂ) + 1) / 2 - s).re := by simp; linarith
      obtain ⟨a, p, e⟩ := hLg (1 - s) (by simp; linarith)
      have l := tendsto_nhds_unique (de _ ht).2 ((tend_part p (fun v hv => by simp [(hPS v hv).2.1])
        fun v hv => by rw [(hP v hv).2.1, Units.val_inv_eq_inv_val, Lv_inv_rev_eq_inv_eval_eulP_inv]).mul_const _)
      have r := fun y => (hArch y).2 s (by linarith)
      simp only [hφω] at r
      rw [(db s (by linarith)).2, ← js.1] at l
      simp only [r, mul_left_comm (wd ω S m _), integral_const_mul] at l
      rw [show s + ((n : ℂ) - 1) / 2 = n - (((n : ℂ) + 1) / 2 - s) by ring, ← hE2 _ ht, e]
      simp only [sub_sub_cancel, mul_assoc (QL s)]
      exact congrArg _ l
  choose E A dE dA iA bA aP k1 k2 using key
  choose! cε hε using fun v hv => (hPS v hv).2.2
  obtain ⟨N, hN⟩ : ∃ N : Pl k → ℂ, ∀ v, ((((n : ℤ) * (localCharacterConductorExponent v (ω.loc v) + additiveConductorExponent v) : ℤ)) : ℂ) = N v := ⟨_, fun _ => rfl⟩
  simp only [hN] at hε k2
  let R : ℂ → ℂ := fun s => ∏ v ∈ S, (qv v : ℂ) ^ (-(N v * s))
  have q0 : ∀ v : Pl k, (qv v : ℂ) ≠ 0 := fun v => LocalHarmonicAnalysis.MirabolicRankinSelberg.qc0
  have dR : Differentiable ℂ R := Differentiable.fun_finsetProd fun v _ => Differentiable.const_cpow (by fun_prop) (.inl (q0 v))
  have R0 : ∀ s, R s ≠ 0 := fun s => Finset.prod_ne_zero_iff.2 fun v _ => by simp [q0]
  have eε : ∀ s, ∏ᶠ v, ε v s = (∏ v ∈ S, cε v) * R s := fun s => by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by_contra fun z => hv (by simp [(hP v z).2.2]),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v hv => hε v hv s
  have eM : ∀ s, ∏ v ∈ S, (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2 - s)) = (∏ v ∈ S, (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2))) * R s :=
    fun s => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun v _ => by rw [← Complex.cpow_add _ _ (q0 v)]; congr 1; ring
  have f0 : fL ≠ 0 := by
    obtain ⟨x, hx⟩ := hNZ
    exact C4.ne_of_fr (((C4.fr_ne dQL QL0).and_eventually (ev_lR.2 ⟨max x x0f, fun s hs => max_lt_iff.1 hs⟩)).mono fun s z => by
      obtain ⟨a, p, e⟩ := hLf s z.2.2
      rw [e]; exact mul_ne_zero z.1 (hx s z.2.1 a p))
  have ε0 : ∏ v ∈ S, cε v ≠ 0 := fun z => C4.mul_ne dfL db f0 obj49 (funext fun s => by simpa [eε, z] using hfg s)
  obtain ⟨B, b0, b1, b2⟩ : ∃ B : ℝ, 0 ≤ B ∧ (∀ w i, |(uu w i).re| ≤ B) ∧ ∀ w i, |(zz w i).re| ≤ B := by
    obtain ⟨B1, h1⟩ := (Set.finite_range fun p : AutomorphicRepresentationsGL.RP k × Fin n => |(uu p.1 p.2).re|).bddAbove
    obtain ⟨B2, h2⟩ := (Set.finite_range fun p : CP k × Fin n => |(zz p.1 p.2).re|).bddAbove
    exact ⟨max 0 (max B1 B2), le_max_left _ _, fun w i => le_max_of_le_right (le_max_of_le_left (h1 ⟨(w, i), rfl⟩)),
      fun w i => le_max_of_le_right (le_max_of_le_right (h2 ⟨(w, i), rfl⟩))⟩
  have g1 : ∀ s : ℂ, B < s.re → ArchimedeanPrincipalSeriesGammaFactor ee uu ll zz s * iGam ee uu ll zz s = 1 := fun s hs => GamI_iGam _ _ _ _ s
    (fun w i => by have := abs_le.1 (b1 w i); simp; linarith) fun w i => by have := abs_le.1 (b2 w i); simp; linarith
  have g2 : ∀ s : ℂ, B < s.re → ArchimedeanPrincipalSeriesGammaFactor ee (fun w i => -uu w i) ll (fun w i => -zz w i) s *
      iGam ee (fun w i => -uu w i) ll (fun w i => -zz w i) s = 1 := fun s hs => GamI_iGam _ _ _ _ s
    (fun w i => by have := abs_le.1 (b1 w i); simp; linarith) fun w i => by have := abs_le.1 (b2 w i); simp; linarith
  have cs : Continuous fun y : GF k n => ((1, starGL y) : G k n) := continuous_const.prodMk starGL_cont
  have iw : Integrable (wd (n := n) ω S m) μf := (w0_int μf hn hSm).mul_bdd (c := 1) (Units.continuous_coe_inv.comp (ω.cont.comp
    (continuous_const.prodMk (SymplecticTransfer.continuous_generalLinearGroup_det.comp starGL_cont)))).aestronglyMeasurable (.of_forall fun y => by simp [hω1])
  have ey : ∀ (x : ArchimedeanMatrixSpace k n) (y : GF k n), eI x y = eI x 1 * (1, y) := fun x y => by simp [eI]
  have mψ : Measurable fun p : ArchimedeanMatrixSpace k n × GF k n => φω (eI p.1 (starGL p.2)) := by
    simp only [ey _ (starGL _)]
    exact φωc.measurable.comp (((measurable_eI_left 1).comp measurable_fst).mul (cs.measurable.comp measurable_snd))
  have dG := diff_iGam ee uu ll zz
  have dG' := C4.refl_d (diff_iGam ee (fun w i => -uu w i) ll fun w i => -zz w i)
  obtain ⟨V, hV⟩ : ∃ V : ℂ, V = c * (μf {y | inJ S m y}).toReal := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℂ, M = cΦ * c * (∏ v ∈ S, (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2))) * εA := ⟨_, rfl⟩
  have V0 : V ≠ 0 := hV ▸ mul_ne_zero (by exact_mod_cast c0.ne') (by
    exact_mod_cast (ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μf (setOf_inJ_mem_nhds_one hm)).ne' (isCompact_setOf_inJ hm).measure_lt_top.ne).ne')
  have En := concluding_statement a₀ b₀ fL gL QL _ _ (fun s => (∏ v ∈ S, cε v) * R s) (fun s => M * R s) _
    (fun i s => E i (s + ((n : ℂ) - 1) / 2)) (fun i s => V * ∫ x, A i s x * φω (eI x 1) ∂E5.μI)
    (fun i s => ∫ y, wd ω S m y * ∫ x, A i s x * φω (eI x (starGL y)) ∂E5.μI ∂μf) (max B (max (σ₀ + 1) x0f))
    (min (1 - B) (min (-σ₀) (1 - x0g))) da db dfL dgL dQL dG dG' (dR.const_mul _) (dR.const_mul _)
    (fun i => (dE i).comp (differentiable_id.add_const _))
    (fun i => Differentiable.const_mul (by
      simpa using holo _ Unit E5.μI (Measure.dirac ()) (A i) (dA i) (fun s => (iA i s).1) (bA i) (fun _ => 1) (fun x _ => φω (eI x 1))
        C (integrable_const _) (φωc.measurable.comp ((measurable_eI_left 1).comp measurable_fst)) fun _ _ => φωb _) _)
    (fun i => holo _ _ E5.μI μf (A i) (dA i) (fun s => (iA i s).1) (bA i) _ (fun x y => φω (eI x (starGL y))) C iw mψ
      fun _ _ => φωb _) f0
    (fun i s hs => by
      have ⟨s1, s2⟩ := max_lt_iff.1 hs
      rw [mul_assoc, k1 i s s2, ← hV]
      linear_combination (fL s * V * ∫ x, A i s x * φω (eI x 1) ∂E5.μI) * g1 s s1)
    (fun i s hs => by
      have ⟨s1, s2⟩ := lt_min_iff.1 hs
      rw [mul_assoc, k2 i s s2, eM, hM]
      linear_combination (gL (1 - s) * (cΦ * c * (∏ v ∈ S, (qv v : ℂ) ^ (N v * (((n : ℂ) + 1) / 2))) * εA * R s) *
        ∫ y, wd ω S m y * ∫ x, A i s x * φω (eI x (starGL y)) ∂E5.μI ∂μf) * g2 (1 - s) (by simp; linarith))
    (fun s => by rw [hfg, eε])
  let ψ : G k n → ℂ := fun g => ∫ y, wd ω S m y * φω (g * (1, starGL y)) ∂μf
  have ψb : ∀ g, ‖ψ g‖ ≤ ∫ y, ‖wd ω S m y‖ * C ∂μf := fun g => norm_integral_le_of_norm_le (iw.norm.mul_const C)
    (.of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (φωb _) (norm_nonneg _))
  have ψc : Continuous ψ := continuous_of_dominated (bound := fun y => ‖wd ω S m y‖ * C)
    (fun g => iw.1.mul (φωc.comp (continuous_const.mul cs)).aestronglyMeasurable)
    (fun g => .of_forall fun y => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (φωb _) (norm_nonneg _)) (iw.norm.mul_const C)
    (.of_forall fun y => continuous_const.mul (φωc.comp (continuous_id.mul continuous_const)))
  have fin : ∀ s : ℂ, σ₀ < s.re → iGam ee (fun w i => -uu w i) ll (fun w i => -zz w i) (1 - s) * a₀ s * ((∏ v ∈ S, cε v) * V * φω 1) =
      iGam ee uu ll zz s * b₀ s * (M * ψ 1) := fun s hs => by
    generalize ha : iGam ee (fun w i => -uu w i) ll (fun w i => -zz w i) (1 - s) * a₀ s * ((∏ v ∈ S, cε v) * V) = p
    generalize hb : iGam ee uu ll zz s * b₀ s * M = q
    have := sep_one (measurable_eI_left 1) (s := s) (by linarith) (ψ := fun g => p * φω g - q * ψ g) (by fun_prop)
      (C := ‖p‖ * C + ‖q‖ * ∫ y, ‖wd ω S m y‖ * C ∂μf) (fun g => (norm_sub_le _ _).trans (by
        rw [norm_mul p, norm_mul q]; gcongr; exacts [φωb g, ψb g])) fun P' Q => by
      obtain ⟨-, -, -, -, iZ, -⟩ := hA P' Q
      have iZ := iZ s (by linarith)
      have j1 : Integrable (fun x => ArchimedeanPrimalKernel P' Q s x * φω (eI x 1)) E5.μI := iZ.mul_bdd (φωc.measurable.comp (measurable_eI_left 1)).aestronglyMeasurable (.of_forall fun x => φωb _)
      have j2 : Integrable (fun x => ArchimedeanPrimalKernel P' Q s x * ψ (eI x 1)) E5.μI := iZ.mul_bdd (ψc.measurable.comp (measurable_eI_left 1)).aestronglyMeasurable (.of_forall fun x => ψb _)
      have fu : ∫ x, ArchimedeanPrimalKernel P' Q s x * ψ (eI x 1) ∂E5.μI = ∫ y, wd ω S m y * ∫ x, ArchimedeanPrimalKernel P' Q s x * φω (eI x (starGL y)) ∂E5.μI ∂μf := by
        simp only [ψ, ← integral_const_mul, ← ey]
        rw [integral_integral_swap (((iZ.mul_prod iw).mul_bdd mψ.aestronglyMeasurable (.of_forall fun p => φωb _)).congr
          (.of_forall fun p => mul_assoc _ _ _))]
        simp only [mul_left_comm (ArchimedeanPrimalKernel P' Q s _)]
      simp only [mul_sub, mul_left_comm (ArchimedeanPrimalKernel P' Q s _)]
      rw [integral_sub (j1.const_mul p) (j2.const_mul q), integral_const_mul, integral_const_mul, fu]
      simp only [aP (P', Q) _ s (by linarith), mul_left_comm (wd ω S m _), integral_const_mul]
      refine mul_left_cancel₀ (R0 s) ?_
      rw [← ha, ← hb]
      linear_combination ArchimedeanPrincipalSeriesGammaFactor ee uu ll zz s * En (P', Q) s
    rw [← ha, ← hb] at this
    linear_combination this
  have all := congrFun (C4.ext_lR ((dG'.mul da).mul_const _) ((dG.mul db).mul_const _) (ev_lR.2 ⟨σ₀, fin⟩))
  have u0 : (∏ v ∈ S, cε v) * V * φω 1 ≠ 0 := mul_ne_zero (mul_ne_zero ε0 V0) (mul_ne_zero hφ1 (Units.ne_zero _))
  refine ⟨M * ψ 1 / ((∏ v ∈ S, cε v) * V * φω 1), div_ne_zero (fun z => C4.mul_ne dG' da (fun e => ?_) a0ne (funext fun s => ?_)) u0,
    fun s => ?_⟩
  · have := g2 (B + 1 : ℝ) (by simp)
    rw [show iGam ee (fun w i => -uu w i) ll (fun w i => -zz w i) (B + 1 : ℝ) = 0 by
      simpa only [sub_sub_cancel, Pi.zero_apply] using congrFun e (1 - (B + 1 : ℝ)), mul_zero] at this
    exact zero_ne_one this
  · have := all s
    simp only [Pi.mul_apply, z, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_right u0
  · have := all s
    simp only [Pi.mul_apply, iGam, ← sub_eq_add_neg] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff u0]
    linear_combination this
theorem godementJacquetGammaFactor_holds : GodementJacquetGammaFactor := gj0 godementJacquetDeepTwist_holds
end RankinSelbergTheory.GodementJacquetArchimedean
end
end
