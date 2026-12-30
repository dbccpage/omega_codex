import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RigidLayers.LargeLevel
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.TopologicalGenerators
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AllClosedFields
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.CountableClosedFields
noncomputable section
open Classical PadicSections.B
namespace PadicSections.G.FunctionFieldLanglands.FiniteGenerationTower
theorem gen {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] (l : ℕ) [hl : Fact l.Prime]
    (hP : CgProL l G) (ho : IsOpen (FrattiniFrame.frattiniSeries₂ G l 1 : Set G)) : ∃ (d : ℕ) (x : Fin d → G), Dense ((Subgroup.closure (Set.range x) : Subgroup G) : Set G) := by
  have := (FrattiniFrame.frattiniSeries₂ G l 1).quotient_finite_of_isOpen ho
  let t : G →* (⊤ : Subgroup G) := (MonoidHom.id G).codRestrict ⊤ fun _ => trivial
  have ht : Continuous t := continuous_id.subtype_mk _
  have hp : ∀ z : Multiplicative (ZMod l), z ^ l = 1 := fun z => by
    apply Multiplicative.toAdd.injective; simp
  have hk : ∀ f : openKerCharacters l (⊤ : Subgroup G), FrattiniFrame.frattiniSeries₂ G l 1 ≤ (f.1.comp t).ker := fun f => by
    refine Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal ?_) (Subgroup.isClosed_of_isOpen _ (IsOpen.preimage ht f.2))
    rintro _ (⟨y, -, rfl⟩ | ⟨a, -, c, -, rfl⟩)
    · change (f.1.comp t) _ = 1; rw [map_pow, hp]
    · change (f.1.comp t) _ = 1; simp only [map_mul, map_inv]; rw [mul_right_comm _ _ _⁻¹]; simp
  have : Finite (openKerCharacters l (⊤ : Subgroup G)) := by
    refine Finite.of_injective (fun f (q : G ⧸ FrattiniFrame.frattiniSeries₂ G l 1) => QuotientGroup.lift _ _ (hk f) q) fun f f' e => Subtype.ext (MonoidHom.ext fun g => ?_)
    exact congrFun e (QuotientGroup.mk g.1)
  have h : IsPGroup l (openKerCharacters l (⊤ : Subgroup G)) := fun f => ⟨1, Subtype.ext (MonoidHom.ext fun g => by rw [pow_one]; exact hp _)⟩
  obtain ⟨d, hd⟩ := h.exists_card_eq
  exact ⟨d, cgTopGen_holds l G d hl.out hP hd⟩
theorem tw {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [IsAlgClosed k] [IsAlgClosed A] [Algebra.IsAlgebraic L A] (l p : ℕ) [hl : Fact l.Prime]
    (hp : p.Prime) [CharP k p] (hlp : l ≠ p) (hL : IsFunField k L) (S : Set (HPlace k L)) (hS : S.Finite)
    {H : Type} [Group H] [TopologicalSpace H] [CompactSpace H] (π : H →* (A ≃ₐ[L] A)) (hc : Continuous π) (hs : Function.Surjective π) :
    ∃ X : Set H, X.Finite ∧ ∀ K : Subgroup H, IsClosed (K : Set H) → X ⊆ K → (∀ h, (∀ t ∈ twT k L A l S, π h t = t) → h ∈ K) → ∀ h, h ∈ K := by
  have := (compact_totallyDisconnected_towerGroup k L A l S).1
  have := (compact_totallyDisconnected_towerGroup k L A l S).2
  have := isGalois_proLTower k L A l S
  have : IsAlgClosure L A := ⟨inferInstance, inferInstance⟩
  obtain ⟨d, x, hx⟩ := gen l (fun N a b => towerGroup_open_normal_index_eq_pow k L A l S hl.out N a b) (MarkedCurveModel.isOpen_frattini_towerGaloisGroup (A := A) inferInstance inferInstance inferInstance hL hp inferInstance hl.out hlp
    (PicardTorsionClosedField.picAll PicardCountableClosedField.picAny) hS 1)
  let φ : H →* towerGaloisGroup₂ k L A l S := (AlgEquiv.restrictNormalHom (twT k L A l S)).comp π
  have hφ : Continuous φ := (InfiniteGalois.restrictNormalHom_continuous _).comp hc
  have hφs : Function.Surjective φ := (AlgEquiv.restrictNormalHom_surjective A).comp hs
  choose y hy using fun i => hφs (x i)
  refine ⟨Set.range y, Set.finite_range y, fun K hK hX hk h => ?_⟩
  have : T2Space (towerGaloisGroup₂ k L A l S) := krullTopology_t2
  have h1 : IsClosed (K.map φ : Set (towerGaloisGroup₂ k L A l S)) := (hK.isCompact.image hφ).isClosed
  have h2 : Subgroup.closure (Set.range x) ≤ K.map φ := (Subgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact ⟨y i, hX ⟨i, rfl⟩, hy i⟩)
  obtain ⟨g, hg, e⟩ := closure_minimal h2 h1 (hx (φ h))
  have h3 : π (g⁻¹ * h) ∈ (AlgEquiv.restrictNormalHom (F := L) (K₁ := A) (twT k L A l S)).ker := by
    change φ _ = 1; rw [map_mul, map_inv, e, inv_mul_cancel]
  rw [IntermediateField.restrictNormalHom_ker, IntermediateField.mem_fixingSubgroup_iff] at h3
  simpa using K.mul_mem hg (hk _ h3)
end PadicSections.G.FunctionFieldLanglands.FiniteGenerationTower
