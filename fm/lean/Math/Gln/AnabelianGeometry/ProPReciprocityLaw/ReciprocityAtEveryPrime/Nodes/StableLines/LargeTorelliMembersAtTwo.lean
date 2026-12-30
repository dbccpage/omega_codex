import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.StableLines.PowerCommutatorsSpanMatrices
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.BigMonodromyAtTwo

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
open Filter Forms.Rigidity
open AnabelianReciprocityLaw.DeRham (AxSenTate)

attribute [local instance] Descent.Levels.compactSpace_openSubgroup

theorem eventually_isLargeAt [RiemannExistence] {g : ℕ} {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] (tate : AxSenTate 2) (Y : Curve 2 (PadicAlgCl 2) P) (hg : 2 ≤ g)
    (hP : IsProSurfaceGroup 2 g P) : ∀ᶠ V : OpenNormalSubgroup P in atBot, ∃ θ : Character 2 V.toSubgroup,
      IsOpen (θ.ker : Set V.toSubgroup) ∧ θ ≠ 1 ∧ IsLargeAt (Y.restrict V.toOpenSubgroup) θ := by
  have h : ∀ᶠ V : OpenNormalSubgroup P in atBot, ∃ g, Two.HasDichotomy g (Y.restrict V.toOpenSubgroup) :=
    (Density.eventually_isDeep Y hg hP).mono fun _ ⟨g', deep⟩ =>
      ⟨g', Two.hasDichotomy tate deep (by have := deep.six_le; have := deep.dvd; omega)⟩
  obtain ⟨W, ⟨ψ, hψ, ne, moves⟩, _, hW⟩ := ((Two.someMemberMoves tate hP Y (Two.cartan 2) hg).and_eventually h).exists
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (W.isOpen.isOpenMap_subtype_val _ hψ) ⟨1, ψ.ker.one_mem, rfl⟩
  filter_upwards [h, eventually_le_atBot W, eventually_le_atBot N] with V ⟨_, hV⟩ le le'
  obtain ⟨θ, hθ, ne, -, gram⟩ := (Two.isGaloisCover_inclusion Y le).bigAtCharacter hW hV hψ ne moves
    fun y => (Subtype.val_injective.mem_set_image (a := Subgroup.inclusion le y) (s := ψ.ker)).1 (hN (le' y.2))
  exact ⟨θ, hθ, ne, isLargeAt_of_hasGram hV.isDeep hθ ne gram⟩

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.Lines
