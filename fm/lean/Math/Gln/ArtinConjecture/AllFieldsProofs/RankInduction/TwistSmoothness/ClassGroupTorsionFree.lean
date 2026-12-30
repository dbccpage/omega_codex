import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CharacterLiftTorsion.TorsionFree
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CharacterLiftTorsion.Lift
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwistSpaceSmoothness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

def old (S : D.K.Lev) (X : Finset D.K.Prime) : Subgroup S.LevelClassGroup :=
  (Subgroup.closure {c | ∃ v : D.K.Prime, (Wild v ∨ v ∈ X) ∧ ∃ g ∈ Dec v, S.toCl g = c}).topologicalClosure

theorem torsionFree (A : D.Cls) (X : Finset D.K.Prime) : ∀ᶠ S in far A, IsMulTorsionFree (S.LevelClassGroup ⧸ old S X) := by
  filter_upwards [ArtinAllFieldsProofs.CharacterLiftTorsionFree.eventually_lift A X] with S hS
  have : IsClosed ((old S X : Subgroup S.LevelClassGroup) : Set S.LevelClassGroup) := Subgroup.isClosed_topologicalClosure _
  refine ArtinAllFieldsProofs.CharacterLiftTorsionFree.torsionFree_of_lift (p := p) fun χ => ?_
  let η : D.K.G → ZMod p := fun g => (χ (QuotientGroup.mk (S.toCl g))).toAdd
  have hη : η ∈ S.homs (ZMod p) := S.mem_homs_iff.2 ⟨χ.comp (QuotientGroup.mk' _), fun g => rfl⟩
  have hold : ∀ v : D.K.Prime, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, η g = 0 := by
    intro v hv g hg
    have m : S.toCl g ∈ old S X := Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨v, hv, g, hg, rfl⟩)
    have e : (QuotientGroup.mk (S.toCl g) : S.LevelClassGroup ⧸ old S X) = 1 := (QuotientGroup.eq_one_iff _).2 m
    simp only [η, e, map_one, toAdd_one]
  obtain ⟨ζ, hζ, hbar, hz⟩ := hS η hη hold
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hζ
  have fc : Continuous f := IsFiniteZpModule.continuous f
  have hk : (f.ker : Set S.LevelClassGroup) = f ⁻¹' {1} := by ext; simp
  have hle : old S X ≤ f.ker := by
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (hk ▸ isClosed_singleton.preimage fc)
    rintro _ ⟨v, hv, g, hg, rfl⟩
    have e : Multiplicative.toAdd (f (S.toCl g)) = 0 := (hf g).symm.trans (hz v hv g hg)
    exact MonoidHom.mem_ker.2 (congrArg Multiplicative.ofAdd e)
  refine ⟨QuotientGroup.lift (old S X) f hle, fun x => ?_⟩
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ c
  rw [QuotientGroup.lift_mk, ← hf g]
  exact congrFun hbar g

end ArtinAllFieldsProofs.TwistSpaceSmoothness
