import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Towers

noncomputable section

namespace PadicSections
namespace G

open B

def ClosureIsoMapsTower : Prop :=
  ∀ (k L A A' : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Field A']
    [Algebra L A'] (l : ℕ) (S : Set (HPlace k L)) (e : A ≃ₐ[L] A'),
    (twT k L A l S).map e.toAlgHom = twT k L A' l S

def AutGroupKrullHomeomorphOfAlgEquiv : Prop :=
  ∀ (L E E' : Type) [Field L] [Field E] [Algebra L E] [Field E'] [Algebra L E'] (f : E ≃ₐ[L] E'),
    Continuous (AlgEquiv.autCongr f) ∧ Continuous (AlgEquiv.autCongr f).symm

theorem closureIsoMapsTower_holds : ClosureIsoMapsTower := by
  intro k L A A' _ _ _ _ _ _ _ l S e
  have hk : CompatibleAutomorphismTransport.Compat (RingEquiv.refl k) (RingEquiv.refl L) := fun _ => rfl
  have hL : CompatibleAutomorphismTransport.Compat (RingEquiv.refl L) e.toRingEquiv := fun x => e.commutes x
  have hS : TowerTransport₂.PlaceSetsCorrespond (RingEquiv.refl L) S S :=
    ⟨fun V hV => ⟨V, hV, fun _ => Iff.rfl⟩, fun V hV => ⟨V, hV, fun _ => Iff.rfl⟩⟩
  rw [← TowerTransport₂.unramifiedTower_transport_eq hk hL l hS]
  ext y
  rw [IntermediateField.mem_map, CompatibleAutomorphismTransport.mem_ifPre]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ _
    rw [AlgEquiv.symm_apply_apply]; exact hx
  · intro hy
    exact ⟨e.symm y, hy, e.apply_symm_apply y⟩

private theorem continuous_autCongr₃ {L E E' : Type} [Field L] [Field E] [Algebra L E] [Field E']
    [Algebra L E'] (f : E ≃ₐ[L] E') : Continuous (AlgEquiv.autCongr f) := by
  apply continuous_of_continuousAt_one (AlgEquiv.autCongr f)
  rw [continuousAt_def]
  intro s hs
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨K, hK, hKs⟩ := hs
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨K.map f.symm.toAlgHom,
    LinearEquiv.finiteDimensional (IntermediateField.equivMap K f.symm.toAlgHom).toLinearEquiv, ?_⟩
  intro σ hσ
  apply hKs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro x hx
  have h1 := hσ (f.symm x) ⟨x, hx, rfl⟩
  simp [AlgEquiv.autCongr_apply, h1]

theorem autGroup_krull_homeomorph_of_algEquiv : AutGroupKrullHomeomorphOfAlgEquiv := by
  intro L E E' _ _ _ _ _ f
  refine ⟨continuous_autCongr₃ f, ?_⟩
  rw [AlgEquiv.autCongr_symm]
  exact continuous_autCongr₃ f.symm

end G
end PadicSections
