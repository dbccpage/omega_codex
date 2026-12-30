import Gln.Functoriality.SmallRank.Adeles.AlgebrasWithInvolution.LocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.AdelicConjugationUnique
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.ExistenceClauses
open DefiniteUnitaryGroup AutomorphyLiftingStatement
namespace UnitaryBaseChange
theorem exists_hyperspecial_frame_inert : TameTaylorWilesSystems.HyperspecialFrameExists := by
  intro E _ _ B _ _ _ _ _ N C S A hU hO h1 D
  obtain ⟨n, rfl⟩ := hO
  obtain rfl := DefiniteUnitaryForms₃.adConj_unique (UnitaryLift.cA E) C
  obtain ⟨F, -, H, -⟩ := frameEx E n B D.central D.dim hU S D.spl D.div D.split
  refine ⟨F, fun w hw => ?_⟩
  have nS : w ∉ S := fun h => (D.spl w h).1 hw
  have e : ∀ x, x ∈ ordOf B (F.ψ w nS) ↔ x ∈ F.O w := fun x => by rw [← F.O_spl w nS]; rfl
  refine ⟨F.ψ w nS, fun x hx => ?_, fun g => ⟨fun h => ⟨h.2, (e _).2 ((H.mem_K g).1 h.1 w)⟩, fun h => ⟨(H.mem_K g).2 fun u => ?_, h.1⟩⟩⟩
  · have := F.stab w x ((e _).1 hx)
    rw [hw] at this
    exact (e _).2 this
  · by_cases a : u = w
    · subst a; exact (e _).1 h.2
    · have := h.1
      simp only [LocalUnitarySubgroup₂, Subgroup.mem_iInf, MonoidHom.mem_ker] at this
      rw [this u ⟨a, by rwa [hw]⟩]; exact one_mem _
end UnitaryBaseChange
