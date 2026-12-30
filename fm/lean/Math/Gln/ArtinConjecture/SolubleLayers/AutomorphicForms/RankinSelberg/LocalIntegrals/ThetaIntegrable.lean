import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.IntegrabilityFiniteVolume
import Gln.ArtinConjecture.GaloisFields.TraceFormula.KernelUnfolding.Assembly
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.FiniteCovolume
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.Integrability.Majorant
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.LocalIntegrals.Integrability.RationalOrbit
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
open NumberField MeasureTheory Set
open scoped ENNReal Classical
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
namespace ArtinSoluble.X.A12
namespace Int
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open RamanujanSelberg.AdelicModelIsomorphism (e)
open ArtinGalois.KA (entrywiseNorm)
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ} [NeZero N]

open RankinSelbergTheory RankinSelbergTheory.D in
theorem exists_vol {F : Type} [Field F] [NumberField F] (ν : Measure (RankinSelbergTheory.G F N)) [ν.IsHaarMeasure] {D} (fd : RankinSelbergTheory.IsRationalFundamentalDomain N ν D) :
    ∃ V < (⊤ : ℝ≥0∞), ∀ a > (0 : ℝ), ν ({h | RankinSelbergTheory.ad h ^ 2 * a ∈ Icc 1 2} ∩ D) ≤ V := by
  refine ⟨_, FinVol.measure_slab_lt_top one_lt_two ν fd, fun a pos => ?_⟩
  obtain ⟨z, c, rfl⟩ : ∃ z : RankinSelbergTheory.G F N, (∀ x, z * x = x * z) ∧ RankinSelbergTheory.ad z ^ 2 = a := ⟨AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI (Real.log √a / nd F (Fin N))), AutomorphicRepresentationsGL.adelicScalar_comm _, by
    rw [RankinSelbergTheory.ad_a, mul_div_cancel₀ _ archimedeanDimension_pos.ne', Real.exp_log (by positivity), Real.sq_sqrt pos.le]⟩
  have ct : Continuous (RankinSelbergTheory.ad : RankinSelbergTheory.G F N → ℝ) := RankinSelbergTheory.ad_cont
  rw [inter_comm D, ← measure_central fd (isClosed_Icc.preimage ct).measurableSet (fun γ x => by
    obtain ⟨t, e⟩ := Norm.mem_ΓR.1 γ.2
    rw [mem_preimage, ← e, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_rat, one_mul]; rfl) c]
  refine measure_mono (inter_subset_inter_left _ fun h (m : _ ∈ Icc _ _) => ?_)
  rw [mul_comm, ← mul_pow, ← RankinSelbergTheory.ad_mul] at m
  have := RankinSelbergTheory.ad_pos (z * h)
  exact ⟨by nlinarith [m.1], by nlinarith [m.2]⟩

theorem unfold {F : Type} [Field F] [NumberField F] {ι : RankinSelbergTheory.G F N →* RamanujanSelberg.G k N} (emb : Topology.IsClosedEmbedding ι) (r : ι.range = ConjugationFixedSubgroup g N)
    (rat : (RankinSelbergTheory.ΓR F N N).map ι = RationalGeneralLinear k N ⊓ ConjugationFixedSubgroup g N) (ad : ∀ h, RankinSelbergTheory.ad (e (ι h)) = RankinSelbergTheory.ad h ^ 2) {cl : RationalGeneralLinear k N → g.RationalSymmetricSpaceModCenter N} (hcl : ∀ η γ, g.bar η.1 = η.1 → cl (η * γ) = cl γ)
    {f : RamanujanSelberg.G k N → ℝ} (l : L1 f) {U} (hU : U ∈ nhds (1 : RamanujanSelberg.G k N)) (M : ℝ) (Φ : g.RationalSymmetricSpaceModCenter N → RamanujanSelberg.G k N → ℂ)
    (h : ∀ x q, Φ q x ≠ 0 → ∃ γ y, cl γ = q ∧ g.act 1 (γ.1 * x) = g.act 1 y ∧ ∀ u ∈ U, ‖Φ q x‖ ≤ M * f (u * y)) :
    ∫⁻ x in (g.Z N).D ∩ determinantSlab₂, ∑' q, ‖Φ q x‖ₑ ∂(g.Z N).μ < ⊤ := by
  have : BorelSpace (RamanujanSelberg.G k N) := ⟨rfl⟩
  have := (g.Z N).h
  have := (e (K := k) (n := N)).toHomeomorph.secondCountableTopology
  have := (e (K := k) (n := N)).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : Countable (RationalGeneralLinear k N) := ArtinGaloisProofs.MeanTestUnfolding.countable_GQ
  obtain ⟨ν, _⟩ : ∃ ν : Measure (RankinSelbergTheory.G F N), ν.IsHaarMeasure := ⟨.haar, inferInstance⟩
  obtain ⟨D, fd⟩ := RankinSelbergTheory.L2.exists_FD N ν
  obtain ⟨V, fin, vol⟩ := exists_vol ν fd
  obtain ⟨c, fin', low⟩ := exists_lower ν emb.continuous hU
  have sl : (determinantSlab₂ : Set (RamanujanSelberg.G k N)) = (RankinSelbergTheory.ad ∘ e) ⁻¹' Icc 1 2 := Set.ext fun x => iff_of_eq (congrArg (· ∈ Icc 1 2) (Per.ConjugationFixedPoints.ab_eq x))
  have m (η : RankinSelbergTheory.ΓR F N N) := rat.le ⟨η.1, η.2, rfl⟩
  refine (unfold_le (A := determinantSlab₂) (V := V) (g.Z N).fd fd emb.continuous emb.injective (m · |>.1) ?_ (fun γ x => ?_) (fun y => ?_) cl (fun η γ => hcl _ γ (m η).2)
    (f := fun y => c * .ofReal (M * f y)) ((l.1.const_mul M).measurable.ennreal_ofReal.const_mul c) (fun q x => ‖Φ q x‖ₑ) fun x q ne => ?_).trans_lt (ENNReal.mul_lt_top ?_ fin)
  · rw [sl]; exact (isClosed_Icc.preimage (RankinSelbergTheory.ad_cont.comp e.continuous)).measurableSet
  · exact iff_of_eq (congrArg (· ∈ Icc 1 2) (ArtinGaloisProofs.MeanTestUnfolding.absDet_rational_mul k N _ γ.2 x))
  · refine le_trans (measure_mono (inter_subset_inter_left _ fun h m => ?_)) (vol _ (RankinSelbergTheory.ad_pos (e y)))
    rwa [sl, mem_preimage, mem_preimage, Function.comp_apply, map_mul e, RankinSelbergTheory.ad_mul, ad] at m
  · obtain ⟨γ, y, a, b, le⟩ := h x q (enorm_ne_zero.1 ne)
    exact ⟨γ, a, low (fun y => .ofReal (M * f y)) _ _ y (r.ge ((act_eq_iff g _ _).1 b)) fun u m => (ofReal_norm _).ge.trans (ENNReal.ofReal_le_ofReal (le u m))⟩
  · rw [lintegral_const_mul' _ _ fin'.ne]; exact ENNReal.mul_lt_top fin' ((l.2 _).const_mul M).lintegral_lt_top

theorem arch_le {l κ κ₀} {Φ : RamanujanSelberg.G k N → ℂ} (h : ArtinGalois.SliceCentralCharacter.Arch l κ Φ) (le : κ₀ ≤ κ) : ∃ M ≥ (0 : ℝ), ∀ s, g.InAdelicSymmetricSpace s → ‖Φ s‖ ≤ M * ∏ w, (entrywiseNorm (cI w s) ^ κ₀)⁻¹ := by
  obtain ⟨x, φ, _, e, h⟩ := h
  choose C hC using fun w => (h w).2.2.2.2 0
  refine ⟨‖x‖ * ∏ w, |C w|, by positivity, fun s hs => ?_⟩
  rw [e, norm_mul, norm_prod, mul_assoc, ← Finset.prod_mul_distrib]
  gcongr with w
  have a : cI w s * (cI w s).map star = 1 := map_mul_map_star_eq_one (DefiniteUnitaryTraceFormula.co_conj g.hc ⟨w, IsTotallyComplex.isComplex w⟩) hs
  have o := ArtinGaloisProofs.ThetaRegularity.one_le_mnorm_of_mul_map_star_eq_one (NeZero.pos N) _ a
  refine le_trans ?_ (mul_le_mul (le_abs_self _) (inv_anti₀ (by positivity) (pow_le_pow_right₀ o le)) (by positivity) (abs_nonneg _))
  simpa using hC w _ a

variable (N) in
theorem theta_lt_top : ∃ κ₀, ∀ κ ≥ κ₀, ∀ {l B L y} {Φa Φf : RamanujanSelberg.G k N → ℂ}, ArtinGalois.SliceCentralCharacter.Arch l κ Φa → Size g Φf B L y →
    ∫⁻ x in (g.Z N).D ∩ determinantSlab₂, ∑' s : g.RationalSymmetricSpaceModCenter N, ‖(Φa * Φf) (g.act s.out.1.1 x)‖ₑ ∂(g.Z N).μ < ⊤ := by
  refine (major g.hc (NeZero.pos N)).imp fun κ₀ maj κ le _ B L _ Φa Φf ar sz => ?_
  obtain ⟨E⟩ := CyclicBaseChange.embAll (maximalRealSubfield k) k (Algebra.IsQuadraticExtension.finrank_eq_two _ _)
  obtain ⟨ι, hι, emb, r, rat⟩ := Per.ConjugationFixedPoints.exists_inc g E N
  obtain ⟨cl, hcl, orb⟩ := exists_class g N
  obtain ⟨C, cp, cen⟩ := exists_centre g.hc sz.pos
  obtain ⟨f, l, U, hU, maj⟩ := maj C cp
  obtain ⟨M, pos, hM⟩ := arch_le g ar le
  refine unfold g emb r rat (fun h => by rw [hι, RankinSelbergTheory.AsC.ad_ι]) hcl l hU (|B| * M) _ fun x q ne => ?_
  have hs := mem_symmetricSpace_act g q.out.2 x
  obtain ⟨z, hz, int⟩ := sz.supp _ hs (right_ne_zero_of_mul ne)
  obtain ⟨ζ, one, mem⟩ := cen z hz
  obtain ⟨γ, a, b⟩ := orb q ζ one
  obtain ⟨y, hy, le⟩ := maj (g.act 1 (γ.1 * x)) (ArtinGaloisProofs.MeanTestUnfolding.inS_act_one g (conj_conj g) _) fun i j => by
    rw [b]; exact mem _ fun w => by rw [← ArtinGaloisProofs.ThetaRegularity.localComponent_scalar_mul_entry]; exact int w i j
  refine ⟨γ, y, a, hy, fun u m => ?_⟩
  rw [mul_comm Φa, mul_assoc]
  refine norm_mul_le_of_le ((sz.sup _ hs).trans (le_abs_self B)) ((hM _ hs).trans (mul_le_mul_of_nonneg_left ?_ pos))
  simp only [← mnorm_eq one (b x)]; exact le u m
end Int

theorem PhiIntB_holds : ArtinGalois.AutomorphicHeckeAnalysis.PiB.PhiIntB := by
  rintro - - - - k _ _ k' L K _ _ hS T gc - g n O -
  refine (Int.theta_lt_top g (2 * n + 1)).imp fun κ₀ h κ le Tw _ S i => ?_
  obtain ⟨C, hC⟩ := S.size
  obtain ⟨Lv, -, sz⟩ := hC i 0 fun p m => (Finset.notMem_empty p m).elim
  exact h κ le S.arch sz

end ArtinSoluble.X.A12
