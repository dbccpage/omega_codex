import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertTestFunctions.Bounds
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertTestFunctions.WhittakerFunction
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertTestFunctions.SymplecticFixedLine
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.Measurable
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalFamily.Main
noncomputable section
namespace ArtinSoluble.X.OutI
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
open scoped Classical
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QL G) {N : ℕ}
open ArtinGalois.AW (grp)

def Families : Prop := ∀ (k : Type) [Field k] [NumberField k] (w : RamanujanSelberg.Pl k) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) (N : ℕ), 0 < N →
  ∀ t : GL (Fin N) (LocalCorrespondence.lf w).K, IsDiagonalNormalizingAddChar w D.ψ t →
  ∀ (Ω : Type) [MeasurableSpace Ω] (e : Ω → Fin N → ℂ), ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.SymMeas e → (∀ o i, ‖e o i‖ = 1) →
  ∃ (τ : Ω → LocalCorrespondence.Irr (LocalCorrespondence.lf w) N) (W : Ω → (LocalCorrespondence.lf w).G N → ℂ),
    (∀ o, IsTranslatedSphericalWhittaker w D.ψ t (e o) (W o) ∧ ∀ μ, W o (cocharacterDiagonal D μ) = casselmanShalikaValue₂ w μ (e o)) ∧ (∀ o, W o 1 = 1) ∧
    (∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ o, (r (LocalCorrespondence.lf w) N (τ o)).IsTemperedParameter) ∧ (∀ o, W o ∈ (τ o).Wh D.ψ) ∧
    (∀ o, ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums (τ o) fun m => ∑ i, e o i ^ m) ∧
    (∀ (r : ℕ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (s : ℂ), Measurable fun o => rankinSelbergGamma D (τ o) σ s) ∧ GaugeW D W

theorem mem_maximalCompact_of_entryBound {x : LocalCorrespondence.LF} {g : x.G N} (h : Bd g.val 1) (hd : ‖g.val.det‖ = 1) : g ∈ RamanujanSelberg.KO x.v N := by
  have h' : Bd g⁻¹.val 1 := by rw [coe_units_inv]; exact h.inv.mono (by rw [hd, inv_one])
  exact (SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL g).2 (Subgroup.subset_closure ⟨h, h'⟩)

theorem conj_nhds (x : LocalCorrespondence.LF) (t : x.G N) : ∃ V ∈ nhds (1 : Matrix (Fin N) (Fin N) x.K), ∀ h : x.G N, h.val ∈ V →
    ∃ u ∈ RamanujanSelberg.KO x.v N, h = t * u * t⁻¹ := by
  have : Filter.Tendsto (fun h => t⁻¹.val * h * t.val) (nhds 1) (nhds 1) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).tendsto' _ _ (by rw [id, mul_one, t.inv_mul])
  refine ⟨_, this.eventually (eventually_congruent_one_nhds x N 0), fun h hh => ⟨t⁻¹ * h * t, ?_, by group⟩⟩
  have e : IsPrincipalCongruent (x := x) (t⁻¹ * h * t).val 0 := by rw [Units.val_mul, Units.val_mul]; exact hh
  exact mem_maximalCompact_of_entryBound (x := x) e.1 e.2.1

def Val (t : Q.x.G N) (c : ℂ) : Prop := ∀ μ : Fin N → ℤ,
  c * Q.InertWhittakerOfTestFunction (b0 Q) (cocharacterDiagonal Q.Dx μ * t) = if Antitone μ then ArtinGalois.AutomorphicAnalyticInputs.dl Q.w (1 / 2) μ else 0

variable {ι : Type} [Fintype ι]
theorem whittakerTransform_combination (a : ι → ℂ) (x : ι → Q.x.G N) (g : Q.x.G N) :
    Q.InertWhittakerOfTestFunction (comb Q a x) g = ∑ i, a i * Q.InertWhittakerOfTestFunction (b0 Q) (g * x i) := by
  simp only [QL.InertWhittakerOfTestFunction, ← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => (whittakerTransform_integrable Q (b0_test Q) _).const_mul _]
  simp only [comb, Finset.sum_mul, ← ArtinGaloisProofs.InertUnramifiedVector.act_mul, Units.val_mul, mul_assoc]

theorem whittakerTransform_right (g : Q.x.G N) {h : Q.x.G N} (hh : h ∈ RamanujanSelberg.KO Q.w N) : Q.InertWhittakerOfTestFunction (b0 Q) (g * h) = Q.InertWhittakerOfTestFunction (b0 Q) g := by
  unfold QL.InertWhittakerOfTestFunction
  congr 1; funext b
  rw [Units.val_mul, ← mul_assoc, ArtinGaloisProofs.InertUnramifiedVector.act_mul, b0_act Q _ (entryBound_of_mem_maximalCompact hh) (norm_det_of_mem_maximalCompact₃ hh)]

theorem mean_b0 {t : Q.x.G N} {c : ℂ} (ht : t.val.IsDiag) (hv : Val Q t c) {Ω : Type} [MeasurableSpace Ω] {m : Measure Ω}
    {e : Ω → Fin N → ℂ} (he : ∀ l, Antitone l → ∫ o, SymplecticTransfer.schur l (e o) ∂m = 1) {W : Ω → Q.x.G N → ℂ}
    (hW : ∀ o, IsTranslatedSphericalWhittaker Q.w Q.Dx.ψ t (e o) (W o) ∧ ∀ μ, W o (cocharacterDiagonal Q.Dx μ) = casselmanShalikaValue₂ Q.w μ (e o)) (g : Q.x.G N) :
    Integrable (fun o => W o g) m ∧ ∫ o, W o g ∂m = c * Q.InertWhittakerOfTestFunction (b0 Q) (g * t) := by
  obtain ⟨u, μ, h, hu, h1, hh, rfl⟩ := ArtinGaloisProofs.CasselmanShalikaMeasurability.decomp Q.Dx t ht g
  have e1 : u * cocharacterDiagonal Q.Dx μ * (t * h * t⁻¹) * t = u * (cocharacterDiagonal Q.Dx μ * t) * h := by group
  rw [e1, whittakerTransform_right Q _ hh, whittakerTransform_left Q (b0_test Q) u _ hu h1, mul_left_comm c, hv μ]
  simp only [(hW _).1.2.1 _ h hh, (hW _).1.1 u _ hu h1, (hW _).2, casselmanShalikaValue₂]
  by_cases hμ : Antitone μ
  · simp only [if_pos hμ, integral_const_mul, he μ hμ, mul_one, and_true]
    exact ((Integrable.of_integral_ne_zero (ne_zero_of_eq_one (he μ hμ))).const_mul _).const_mul _
  · simp [hμ]

set_option maxHeartbeats 800000 in
theorem exists_fam (hF : Families) (hWe : ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic) {n : ℕ} (hn : 1 ≤ n) {sp : Prop} (hsp : ¬ sp)
    (m : Measure (grp n sp)) [IsProbabilityMeasure m] [m.IsMulLeftInvariant] {t : Q.x.G (2 * n + 1)} {c : ℂ}
    (ht : IsDiagonalNormalizingAddChar Q.w Q.Dx.ψ t) (hv : Val Q t c) (a : ι → ℂ) (g : ι → Q.x.G (2 * n + 1)) (ν)
    (hT : Q.Test 1 (comb Q (fun i => a i * c) fun i => t * g i))
    (hE : ∀ (e : Fin (2 * n + 1) → ℂ) f, (∀ b, e b ≠ 0) → (∀ g y, hkLoc Q.w g f y = ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ Q.w e g * f y) →
      ∀ y, ∑ i, a i * f (y * g i) = symMono sp e e ν * f y) :
    ∃ E : ArtinGalois.EllipticWhittakerLocal.Fam Q (2 * n) (comb Q (fun i => a i * c) fun i => t * g i), IsUniformInertFamily E ∧
      ∃ p : E.Ω → grp n sp, Measurable p ∧ E.μ.map p = m ∧ ∀ o, E.f o = locMono n sp 1 ν (p o) ∧
        ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace := by
  have : BorelSpace (grp n sp) := ⟨rfl⟩
  have := ArtinGaloisProofs.A6Grp.cpt n sp
  choose e e1 e2 e3 using ArtinGaloisProofs.MeasurableParameterFamily.eig n sp 1
  have hs := ArtinGaloisProofs.MeasurableParameterFamily.symMeas_grp n sp 1 e e2
  simp only [Circle.coe_one, one_smul] at e2 e3
  obtain ⟨τ, W, hW, h1, htemp, hwh, hunr, descentField2, hga⟩ := hF k Q.w Q.Dx _ (by omega) t ht _ e hs e1
  have h0 := mean_b0 Q ht.1 hv (fun l hl => integral_schur hWe hn hsp m e e1 e2 e3 hl) hW
  have key : ∀ o y, locMono n sp 1 ν o * W o y = ∑ i, a i * W o (y * t * g i * t⁻¹) := fun o y => by
    rw [hE (e o) _ (fun b h => by simpa [h] using e1 o b) (hW o).1.2.2, mul_inv_cancel_right]
    simp only [locMono, symMono, xLoc, if_neg hsp, e3, ite_self]
  have hc : Continuous (locMono n sp 1 ν) := by
    unfold locMono xLoc Finsupp.prod
    simp only [if_neg hsp]
    fun_prop
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (.of_compactSpace _)
  refine ⟨{
    Ω := grp n sp, μ := m, prob := ‹_›, τ := τ, temp := htemp, W := W, wh := hwh, one := h1, level := ?_
    meas := ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySymmMeasurable.uMeasSt_holds k Q.w Q.Dx _ (by omega) _ t ht _ e hs W hW
    gmeas := descentField2, f := locMono n sp 1 ν, fmeas := ⟨hc.measurable, C, hC⟩, integ := fun y => ?_, mean := fun y => ?_ }, ?_⟩
  · obtain ⟨V, hV, hΦ⟩ := hT.2.1
    obtain ⟨U, hU, hk⟩ := conj_nhds Q.x t
    refine ⟨_, Filter.inter_mem hV hU, fun o y h hh => ⟨?_, fun s => hΦ s _ hh.1⟩⟩
    obtain ⟨u, hu, rfl⟩ := hk h hh.2
    exact (hW o).1.2.1 y u hu
  · simp only [key]
    exact integrable_finsetSum _ fun i _ => (h0 _).1.const_mul _
  · simp only [key]
    rw [integral_finsetSum _ fun i _ => (h0 _).1.const_mul _, whittakerTransform_combination]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, (h0 _).2, inv_mul_cancel_right, mul_assoc, mul_assoc]
  · exact ⟨.inl hga, id, measurable_id, Measure.map_id, fun o => ⟨rfl, by simpa only [e3, id] using hunr o⟩⟩

end ArtinSoluble.X.OutI
