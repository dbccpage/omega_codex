import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.ShellIntegrals
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureExistence.SigmaAtP
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.EulerProductConvergence
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.DeligneTate
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.HeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GammaFactors.Shift
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.FourierTransform
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.GL1ZetaIntegral
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.TateZetaComparison.StandardCharacter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicHeckeCharacter

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

noncomputable section

open ArtinSoluble ArtinSoluble.Z Filter Topology ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.Tate
open ArtinAllFieldsProofs.Z.X (quasiCharacterFun)

namespace ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.Loc

theorem eventually_norm_zz_lt_one {K : Type} [Field K] [NumberField K] {w : ArtinAllFieldsProofs.Z.FinitePlaceType K} (c : (w.adicCompletion K)ˣ →* ℂˣ) (ϖ : w.adicCompletion K) :
    ∀ᶠ s in ArtinAllFieldsProofs.Z.far, ‖uniformizerFactor c ϖ s‖ < 1 := by
  refine Tendsto.eventually_lt_const zero_lt_one (l := ArtinAllFieldsProofs.Z.far) ?_
  have : Tendsto (fun s : ℂ => (ArtinAllFieldsProofs.Z.nrm K w : ℂ) ^ (-s)) ArtinAllFieldsProofs.Z.far (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [ArtinAllFieldsLemmas.TateLocalAboveP.norm_pow w]
    exact Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp tendsto_comap).const_mul_atBot (ArtinAllFieldsLemmas.TateLocalAboveP.log_pos w))
  simpa [uniformizerFactor] using ((this.const_mul (quasiCharacterFun c ϖ)).norm)

theorem loc_lc {K : Type} [Field K] [NumberField K] (η : AutomorphicRepresentationsGL.Hecke K) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) : IsLocallyConstant (η.loc w) :=
  ArtinAllFieldsLemmas.GammaFactorShift.locConst (η.loc_cont w)

theorem tendsto_far_add (r : ℝ) : Tendsto (fun s : ℂ => s + r) ArtinAllFieldsProofs.Z.far ArtinAllFieldsProofs.Z.far := by
  simpa using ArtinAllFieldsLemmas.GammaFactorShift.tendsto_far (-r)

theorem gamma_eq {π : Form} {η : AutomorphicRepresentationsGL.Hecke π.K} {k : (π.K →+* ℂ) → ℤ} (h : π.IsHecke η k) (w : RamanujanSelberg.Pl π.K) :
    ∀ᶠ s in ArtinAllFieldsProofs.Z.far, π.gamma w s = ArtinAllFieldsProofs.Z.gamma w (quasiCharacterFun (η.loc w)) s := by
  obtain ⟨a, ε, r, V, V', Φ, ψ, hL, hdet, hdual, hdeg, hψ, heq⟩ := ArtinAllFieldsProofs.Z.G.heckeGammaLocalLanglands_holds π η k h w
  have gT := ArtinAllFieldsProofs.Z.G.hGammaTate_holds ArtinAllFieldsProofs.Z.G.tateHat_holds ArtinAllFieldsProofs.Z.G.tateZeta_holds ArtinAllFieldsProofs.Z.G.psiStd_holds ArtinAllFieldsProofs.Z.X.headTateFE_holds
  have e2 := gT π.K w a ε r hL ((Form.FC.unit η π.x).loc w) ((Form.FC.unit η π.x).loc_cont w) π.f.n h.rank V V' Φ ψ hdet hdual hdeg hψ
  have e3 := ArtinAllFieldsProofs.Z.G.gammaShift_holds π.K η π.x w
  filter_upwards [(tendsto_far_add π.x).eventually e2, e3] with s a2 a3
  rw [heq s, ← a3]
  exact a2.symm

theorem exists_psi_cond {K : Type} [Field K] [NumberField K] (w : ArtinAllFieldsProofs.Z.FinitePlaceType K) :
    ∃ d : ℤ, (∀ x ∈ ArtinAllFieldsLemmas.TateLocalFunctionalEquation.B w d, ArtinAllFieldsProofs.Z.localAdditiveCharacter w x = 1) ∧
      ∃ x ∈ ArtinAllFieldsLemmas.TateLocalFunctionalEquation.B w (d - 1), ArtinAllFieldsProofs.Z.localAdditiveCharacter w x ≠ 1 :=
  ArtinAllFieldsLemmas.TateLocalFunctionalEquation.exists_cond w

variable {π : Form} {η : AutomorphicRepresentationsGL.Hecke π.K} {k : (π.K →+* ℂ) → ℤ}

theorem image_primeOf (v : QPlace) : π.pl '' primeOf π.G v = {π.pl v} :=
  Set.eq_singleton_iff_unique_mem.2
    ⟨⟨v, PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 rfl, rfl⟩, Set.forall_mem_image.2 fun _ m => (PartialLFunctionIdentity.place_eq_iff_exists_smul₃.2 m).symm⟩

theorem subset_of_stable {S : Set QPlace} (hS : IsFinitePlaceSet π.G S) {v : QPlace} (hv : v ∈ S) : primeOf π.G v ⊆ S := by
  rintro _ ⟨g, hg, rfl⟩
  exact hS.stable g hg v hv

theorem isFinPl_sdiff {G : Subgroup GQ} {S : Set QPlace} (hS : IsFinitePlaceSet G S) (v : QPlace) : IsFinitePlaceSet G (S \ primeOf G v) where
  stable := fun g hg u hu => by
    refine ⟨hS.stable g hg u hu.1, fun ⟨a, ha, e⟩ => hu.2 ⟨g⁻¹ * a, mul_mem (inv_mem hg) ha, ?_⟩⟩
    rw [mul_smul, e, inv_smul_smul]
  finite := hS.finite.subset (Set.image_mono Set.sdiff_subset)

variable (h : π.IsHecke η k) (v : QPlace)

include h in
theorem combine {S T : Set QPlace} (hS : IsFinitePlaceSet π.G S) (hT : IsFinitePlaceSet π.G T) (sub : T ⊆ S) (hv : v ∈ T)
    {M : ℤ} (hM1 : 1 ≤ M) (hM : ∀ y ∈ ArtinAllFieldsLemmas.TateLocalFunctionalEquation.B (π.pl v) M, quasiCharacterFun (η.loc (π.pl v)) (1 + y) = 1) {d : ℤ}
    (hd : ∀ x ∈ ArtinAllFieldsLemmas.TateLocalFunctionalEquation.B (π.pl v) d, ArtinAllFieldsProofs.Z.localAdditiveCharacter (π.pl v) x = 1)
    (hd' : ∃ x ∈ ArtinAllFieldsLemmas.TateLocalFunctionalEquation.B (π.pl v) (d - 1), ArtinAllFieldsProofs.Z.localAdditiveCharacter (π.pl v) x ≠ 1)
    {ϖ : (π.pl v).adicCompletion π.K} (hϖ : Valued.v ϖ = WithZero.exp (-1 : ℤ))
    (hϖ' : ‖ϖ‖ = ((LocalCorrespondence.lf (π.pl v)).q : ℝ)⁻¹) {FA FB : ℂ → ℂ}
    (hA : π.IsBracket S (T \ primeOf π.G v) FA) (dB : Differentiable ℂ FB)
    (hB : J0 (η.loc (π.pl v)) ≠ 0 → π.IsBracket (S \ primeOf π.G v) (T \ primeOf π.G v) FB) :
    π.IsBracket S T fun s => ArtinAllFieldsLemmas.TateLocalFunctionalEquation.sd (π.pl v) *
      ((∑ n ∈ Finset.Ico (d - M) d, uniformizerFactor (η.loc (π.pl v)) ϖ s ^ n * J (η.loc (π.pl v)) ϖ n) * FA s +
        J0 (η.loc (π.pl v)) * uniformizerFactor (η.loc (π.pl v)) ϖ s ^ d * FB s) := by
  have ϖ0 : ϖ ≠ 0 := fun h => WithZero.exp_ne_zero ((hϖ.symm.trans (by rw [h, map_zero])) : WithZero.exp (-1 : ℤ) = 0)
  set c := η.loc (π.pl v) with hc
  have q0 : (ArtinAllFieldsProofs.Z.nrm π.K (π.pl v) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (by have := ArtinAllFieldsLemmas.TateLocalAboveP.one_lt_nrm (π.pl v); omega)
  have qe : (LocalCorrespondence.lf (π.pl v)).q = ArtinAllFieldsProofs.Z.nrm π.K (π.pl v) := PartialLFunctionIdentity.q_eq π _
  have dz : Differentiable ℂ (uniformizerFactor c ϖ) := (differentiable_neg.const_cpow (.inl q0)).const_mul _
  have z0 : ∀ s, uniformizerFactor c ϖ s ≠ 0 := fun s => mul_ne_zero (cfun_ne_zero₂ ϖ0) (by simp [q0])
  have dA : Differentiable ℂ FA := hA.1
  refine ⟨?_, ?_⟩
  · refine ((Differentiable.mul ?_ dA).add ((((dz.zpow (.inl z0)).const_mul _)).mul dB)).const_mul _
    exact Differentiable.fun_sum fun n _ => (dz.zpow (.inl z0)).mul_const _
  obtain ⟨-, cA, bA⟩ := hA
  have hvO : v ∈ primeOf π.G v := ⟨1, π.G.one_mem, one_smul _ _⟩
  have eS : S \ primeOf π.G v ∪ primeOf π.G v = S := Set.sdiff_union_of_subset (subset_of_stable hS (sub hv))
  have rel : J0 c ≠ 0 → ∀ s, FA s = (1 - uniformizerFactor c ϖ s) * FB s := by
    intro j0 s
    have hu : η.Unr (π.pl v) := by
      intro u hu
      by_contra ne
      refine j0 (J0_ramified (c := c) hM1 hM (u := (u : (π.pl v).adicCompletion π.K)) ?_ ?_)
      · exact le_antisymm (Valued.toNormedField.norm_le_one_iff.1 hu.le) (Valued.toNormedField.one_le_norm_iff.1 hu.ge)
      · simpa [quasiCharacterFun, hc] using ne
    have ee := h.euler_unr hu (ϖ := Units.mk0 ϖ ϖ0) hϖ'
    have z : (π.euler (π.pl v)).coeff 0 = 1 := by simp [ee]
    have := PartialLFunctionIdentity.isBracket_insert (hB j0) (isFinPl_sdiff hS v) (fun m => m.2 hvO) z
    rw [eS] at this
    rw [← PartialLFunctionIdentity.bracket_eq ⟨dA, cA, bA⟩, PartialLFunctionIdentity.bracket_eq this, ee]
    simp [uniformizerFactor, quasiCharacterFun, hc, ϖ0, qe]
  have ev := ((gamma_eq h (π.pl v)).and (tate hM1 hM hd hd' hϖ (loc_lc η _)))
  have ev2 : ∀ᶠ s in ArtinAllFieldsProofs.Z.far, ‖uniformizerFactor c ϖ s‖ < 1 := eventually_norm_zz_lt_one _ _
  obtain ⟨c₁, hc₁⟩ := eventually_atTop.1 (eventually_comap.1 ((ev.and ev2)))
  refine ⟨max c₁ cA, fun s hs => ?_⟩
  obtain ⟨⟨g1, g2⟩, g3⟩ := hc₁ s.re (max_lt_iff.1 hs).1.le s rfl
  obtain ⟨L, hL, eA⟩ := bA s (max_lt_iff.1 hs).2
  refine ⟨L, hL, ?_⟩
  have eT : π.pl '' T = insert (π.pl v) (π.pl '' (T \ primeOf π.G v)) := by
    rw [Set.insert_eq, ← image_primeOf v, ← Set.image_union, Set.union_sdiff_cancel (subset_of_stable hT hv)]
  have nv : π.pl v ∉ π.pl '' (T \ primeOf π.G v) := fun ⟨u, hu, e⟩ => hu.2 (PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 e.symm)
  rw [eT, finprod_mem_insert _ nv ((C.Zeta.finite_place_image (F := π.K) hT.finite).subset (Set.image_mono Set.sdiff_subset)), g1, g2,
    mul_left_comm L, ← eA]
  by_cases j0 : J0 c = 0
  · simp only [j0, mul_zero, zero_mul, add_zero]; ring
  · have ne : 1 - uniformizerFactor c ϖ s ≠ 0 := fun e => by rw [← sub_eq_zero.1 e, norm_one] at g3; exact lt_irrefl _ g3
    rw [rel j0 s]
    field_simp
    try simp only [rel j0 s]
    try ring

end ArtinAllFieldsLemmas.KatzMeasureSigmaExistence.Loc
