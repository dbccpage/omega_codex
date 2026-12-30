import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.BesselSupport
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerCompleteness
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan
noncomputable section
namespace UnitaryTraceComparison
theorem tSph : SphericalVectorMultiplicityOne := fun _ k _ n w ρ g => by
  refine ⟨admissible_of_smooth_irreducible_GL w ρ.π g.1 g.2, fun y y' h0 h h' => ?_⟩
  obtain ⟨𝒱, i, T, sj, e⟩ := Ja.exists_fn (n := n) (v := w) g.1 g.2
  have T0 : T ≠ 0 := fun z => i.2.1 ((Submodule.eq_bot_iff _).2 fun f hf => by
    obtain ⟨x, hx⟩ := sj ⟨f, hf⟩
    rw [z] at hx
    exact (congrArg Subtype.val hx).symm)
  have inj := e.inj g.2 T0
  have fx : ∀ y, (∀ u ∈ IntegralGLSubgroup w (Fin n), ρ.π u y = y) → ∀ u ∈ IntegralGLSubgroup w (Fin n), rt u (T y).1 = (T y).1 :=
    fun y h u hu => (congrArg Subtype.val (e u y trivial)).symm.trans (by rw [h u hu])
  obtain ⟨c, hc⟩ := sph_line' SymplecticTransfer.integralGLSubgroup_open isContinuousAntiInvolution_transpose transpose_mem_integralGL transpose_mem_doubleCoset i (T y).2 (T y').2
    (fun z => h0 (inj ((Subtype.ext z).trans (map_zero T).symm))) (fx y h) (fx y' h')
  exact ⟨c, inj (by rw [map_smul]; exact Subtype.ext hc)⟩
end UnitaryTraceComparison
