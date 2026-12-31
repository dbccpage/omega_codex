import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertHeckeOperators
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.SphericalVectors
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.GelfandKazhdan
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace UQ
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {N : ℕ} {w : Pl k}
set_option synthInstance.maxHeartbeats 400000 in
theorem sph_line (ρ : Rp (GLv (Fin N) w)) (g : ρ.Good) (y y' : ρ.Y) (h0 : y ≠ 0) (h : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ρ.π u y = y)
    (h' : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ρ.π u y' = y') : ∃ a : ℂ, y' = a • y := by
  obtain ⟨𝒱, i, T, sj, e⟩ := LocalHarmonicAnalysis.Ja.exists_fn (n := N) (v := w) g.1 g.2
  have T0 : T ≠ 0 := fun z => i.2.1 ((Submodule.eq_bot_iff _).2 fun f hf => by
    obtain ⟨x, hx⟩ := sj ⟨f, hf⟩
    rw [z] at hx
    exact (congrArg Subtype.val hx).symm)
  have inj := e.inj g.2 T0
  have fx : ∀ y, (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), ρ.π u y = y) → ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin N), SymplecticTransfer.rt u (T y).1 = (T y).1 :=
    fun y h u hu => (congrArg Subtype.val (e u y trivial)).symm.trans (by rw [h u hu])
  obtain ⟨c, hc⟩ := LocalHarmonicAnalysis.GelfandKazhdan.sph_line' SymplecticTransfer.integralGLSubgroup_open LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset i (T y).2 (T y').2
    (fun z => h0 (inj ((Subtype.ext z).trans (map_zero T).symm))) (fx y h) (fx y' h')
  exact ⟨c, inj (by rw [map_smul]; exact Subtype.ext hc)⟩
theorem sph_le_one (ρ : Rp (GLv (Fin N) w)) (g : ρ.Good) : Module.finrank ℂ (fx ρ (SymplecticTransfer.IntegralGLSubgroup w (Fin N))) ≤ 1 := by
  by_cases h : ∃ y : ρ.Y, y ≠ 0 ∧ y ∈ fx ρ (SymplecticTransfer.IntegralGLSubgroup w (Fin N))
  · obtain ⟨y, y0, hy⟩ := h
    refine finrank_le_one (⟨y, hy⟩ : fx ρ (SymplecticTransfer.IntegralGLSubgroup w (Fin N))) fun x => ?_
    obtain ⟨c, hc⟩ := sph_line ρ g y x.1 y0 ((InertHeckeOperators.mem_fixedVectors_iff₄ ρ).1 hy) ((InertHeckeOperators.mem_fixedVectors_iff₄ ρ).1 x.2)
    exact ⟨c, Subtype.ext hc.symm⟩
  · have : Subsingleton (fx ρ (SymplecticTransfer.IntegralGLSubgroup w (Fin N))) := ⟨fun a b => by
      have ha : a.1 = 0 := by_contra fun c => h ⟨_, c, a.2⟩
      have hb : b.1 = 0 := by_contra fun c => h ⟨_, c, b.2⟩
      exact Subtype.ext (ha.trans hb.symm)⟩
    rw [Module.finrank_zero_of_subsingleton]; omega
end UQ
end UnitaryBaseChange
