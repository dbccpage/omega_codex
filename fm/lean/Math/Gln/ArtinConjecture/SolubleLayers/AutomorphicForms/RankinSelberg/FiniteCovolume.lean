import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.VanishingComponents
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.FixedPoints
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.PeterssonNorm.WhittakerCoefficients
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.AdeleRing

open NumberField MeasureTheory Set
set_option synthInstance.maxHeartbeats 100000

namespace ArtinSoluble.X.A12
open Norm

theorem FinVol.measure_slab_lt_top {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {b : ℝ} (hb : 1 < b) (μ : Measure (RankinSelbergTheory.G K n)) [μ.IsHaarMeasure]
    {D} (fd : RankinSelbergTheory.IsRationalFundamentalDomain n μ D) : μ (D ∩ RankinSelbergTheory.ad ⁻¹' Icc 1 b) < ⊤ := by
  obtain ⟨E, -, hE⟩ := RankinSelbergTheory.L2.exists_fd (AutomorphicRepresentationsGL.Γ1 K (Fin n))
  obtain ⟨c, pos, h⟩ := Per.ConjugationFixedPoints.exists_slab_integral_eq_of_width hb μ fd .haar (hE _)
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n .haar E inferInstance (hE _)).1.ne
  have ne := IsFundamentalDomain.measure_ne_zero (NeZero.ne _) (hE .haar)
  have := h 1 (fun _ _ => rfl) fun _ _ => rfl
  have ct : Continuous (RankinSelbergTheory.ad : RankinSelbergTheory.G K n → ℝ) := RankinSelbergTheory.ad_cont
  rw [setIntegral_indicator (isClosed_Icc.preimage ct).measurableSet] at this
  exact lt_top_iff_ne_top.2 fun t => by simp [Measure.real, t, pos.ne', ENNReal.toReal_eq_zero_iff, fin, ne] at this

open RamanujanSelberg.AdelicModelIsomorphism (e) in
theorem FinVol_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mt.FinVol := fun _ k _ _ g N => by
  have := (g.Z N).h
  obtain rfl | _ := eq_zero_or_neZero N
  · exact Set.subsingleton_of_subsingleton.isCompact.measure_lt_top
  obtain ⟨f, hf⟩ : ∃ f : RamanujanSelberg.G k N ≃ₜ* RankinSelbergTheory.G k N, ∀ x, f x = e x := ⟨e, fun _ => rfl⟩
  obtain ⟨fd, -⟩ := fd_map f (Γ' := RankinSelbergTheory.ΓR k N N) (fun x => hf x ▸ mem_ΓR.trans (e_mem_rat x)) (g.Z N).fd
  refine ((measure_mono fun x m => ?_).trans (Measure.le_map_apply (map_continuous f).aemeasurable _)).trans_lt (FinVol.measure_slab_lt_top one_lt_two _ fd)
  exact ⟨⟨x, m.1, rfl⟩, by rw [mem_preimage, hf, ← Per.ConjugationFixedPoints.ab_eq]; exact m.2⟩

end ArtinSoluble.X.A12
