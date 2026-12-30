import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodData.ComponentEigenvectors
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.RankOneHeckeRestriction
open DworkFamily.St (Fld Qb AbsGaloisRat Rep Ql)
open LocalCorrespondence (lf)

theorem t_ex {F : Fld} [NumberField F] {p : ℕ} [Fact p.Prime] (w : RamanujanSelberg.Pl F) (hp : (p : 𝓞 F) ∉ w.asIdeal) :
    ∃ t : (lf w).W → Ql p, (∀ a b, LocalCorrespondence.LF.deg a = 0 → LocalCorrespondence.LF.deg b = 0 → t (a * b) = t a + t b) ∧
      ContinuousOn t {a | LocalCorrespondence.LF.deg a = 0} ∧ ∃ a, LocalCorrespondence.LF.deg a = 0 ∧ t a ≠ 0 := by
  obtain ⟨P, hP, hv⟩ := RegularReciprocity.WeilDeligneComparison₂.exists_over' w
  let pt : WeilDeligneTheory.Pt := ⟨F, inferInstance, w, P, hP, hv.symm⟩
  obtain ⟨M, hM, -⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (lf w) pt (RegularReciprocity.WeilDeligneComparison₂.adicCompletionEquivOfEq (rfl : w = w)) (RegularReciprocity.WeilDeligneComparison₂.transport_of_place_eq rfl)
  let r : AutomorphyLiftingStatement.Rep 1 (AutomorphyLiftingStatement.Ol p) := fun _ => 1
  have hr : AutomorphyLiftingStatement.IsRep (CharactersWithLocalConditions.Gal pt.k) r := by
    refine ⟨?_, ?_⟩
    · intro a _ b _
      simp [r]
    · exact (continuousOn_const (α := CharactersWithLocalConditions.G) (c := (1 : Matrix (Fin 1) (Fin 1) (AutomorphyLiftingStatement.Ql p)))).congr
        fun g _ => by simp [r, AutomorphyLiftingStatement.gen]
  have hW := RegularReciprocity.WeilDeligneComparison₂.wdEx p 1 pt r hr (RegularReciprocity.WeilDeligneComparison₂.not_mem_P hv hp)
  obtain ⟨t, -, hT0, -⟩ := PhiModuleTheory.N.MonodromyExponentialRank.exists_exp pt _ ⟨_, hW⟩
  have hT : WeilDeligneTheory.IsTameInertiaHom M.pt.k M.pt.P t := by rw [hM]; exact hT0
  have hDg := RegularReciprocity.WeilDeligneComparison₂.inertiaEqDegreeZero_holds M.pt
  have hII : ∀ b : (lf w).W, LocalCorrespondence.LF.deg b = 0 → (M.θ b : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup M.pt.k M.pt.P := fun b hb =>
    ((hDg _).2 (M.θ b).2).1 (by rw [M.deg b]; exact hb)
  refine ⟨fun b => t (M.θ b), ?_, ?_, ?_⟩
  · intro b c hb hc
    show t ((M.θ (b * c) : CharactersWithLocalConditions.G)) = t (M.θ b) + t (M.θ c)
    rw [map_mul, Subgroup.coe_mul]
    exact hT.1 _ (hII b hb) _ (hII c hc)
  · exact hT.2.1.comp (RegularReciprocity.WeilDeligneComparison₂.thC _ M) fun b hb => hII b hb
  · obtain ⟨a0, ha0, hne⟩ := hT.2.2
    refine ⟨M.θ.symm ⟨a0, (hDg a0).1 ha0⟩, ?_, ?_⟩
    · rw [← M.deg, MulEquiv.apply_symm_apply]
      exact ((hDg a0).2 ((hDg a0).1 ha0)).2 ha0
    · show t (M.θ (M.θ.symm ⟨a0, _⟩) : CharactersWithLocalConditions.G) ≠ 0
      rw [MulEquiv.apply_symm_apply]
      exact hne
end ArtinGaloisProofs.RankOneHeckeRestriction
