import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.Descent
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.MultiplicityOne
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V cP Split)
open DefiniteUnitaryGroup (Hyp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
namespace DefiniteUnitaryForms₃
theorem soft2 : TameTaylorWilesSystems.HyperspecialFrameExists := by
  intro E _ _ B _ _ _ _ _ N C S A unr ho h1 D
  obtain ⟨n, rfl⟩ := ho
  obtain rfl : C = UnitaryLift.cA E := adConj_unique _ _
  obtain ⟨F, Z, ff, -⟩ := frameEx E n B D.central D.dim unr S D.spl D.div D.split
  refine ⟨F, fun w hc => ?_⟩
  have hw' : w ∉ S := fun h => (D.spl w h).1 hc
  have hO := F.O_spl _ hw'
  refine ⟨F.ψ _ hw', fun x hx => ?_, fun g => ?_⟩
  · have h2 : ∀ u, AutomorphyLiftingStatement.conjPlace E w = u → DefiniteUnitaryGroup.pr B u (DefiniteUnitaryGroup.dag B (DefiniteUnitaryGroup.adc (UnitaryLift.cA E)) x) ∈ F.O u := fun u e =>
      e ▸ F.stab _ x (by rw [← SetLike.mem_coe, hO]; exact hx)
    rw [← hO]; exact h2 _ hc
  · constructor
    · rintro ⟨hk, hg⟩
      refine ⟨hg, ?_⟩
      rw [← hO]
      exact (ff.mem_K g).1 hk w
    · rintro ⟨hg, ho⟩
      refine ⟨(ff.mem_K g).2 fun u => ?_, hg⟩
      by_cases e : u = w
      · subst e
        rw [← SetLike.mem_coe, hO]; exact ho
      · have h3 : DefiniteUnitaryGroup.prG (UnitaryLift.cA E) u g = 1 := by
          have := Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hg u) ⟨e, fun e' => e (e'.trans hc)⟩
          exact this
        rw [h3]; exact (F.O u).one_mem
theorem final (H : Hy) : UnitaryBaseChangeAscent ∧ UnitaryBaseChangeDescent ∧ Mult1U := ⟨definiteUnitary_ascent_of_hypotheses H, definiteUnitary_descent_of_hypotheses H (TameTaylorWilesSystems.localJacquetLanglands_of_type soft2), mult1u H⟩
end DefiniteUnitaryForms₃
end UnitaryBaseChange
