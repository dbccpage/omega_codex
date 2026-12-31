import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.GysinSequence
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.ModTwoClasses.Coboundaries

namespace PadicSections
namespace G
namespace QuotientCocycleDescent

open CharactersAndValuations (Z2 ModTwoCharacters IsLocallyConstantTwoCocycle IsLocallyConstantCoboundary₂ cup dd)
open ModTwoCoboundaries

theorem totallyDisconnectedSpace_quotient_of_isClosed₂ {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (I : Subgroup H) [I.Normal] (hI : IsClosed (I : Set H)) :
    TotallyDisconnectedSpace (H ⧸ I) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one]
  ext x
  refine ⟨fun hx => ?_, fun hx => by rw [Set.mem_singleton_iff.1 hx]; exact mem_connectedComponent⟩
  rw [Set.mem_singleton_iff]
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  by_contra hne
  have hhI : h ∉ I := fun hh => hne ((QuotientGroup.eq_one_iff h).2 hh)
  have hs := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨I, hI⟩ : ClosedSubgroup H)
  have : h ∉ sInf {N : Subgroup H | IsOpen (N : Set H) ∧ I ≤ N} := by
    intro hm; apply hhI
    have : h ∈ ((⟨I, hI⟩ : ClosedSubgroup H) : Subgroup H) := by rw [hs]; exact hm
    exact this
  rw [Subgroup.mem_sInf] at this
  push Not at this
  obtain ⟨N, ⟨hNo, hIN⟩, hhN⟩ := this
  let U : Subgroup (H ⧸ I) := N.map (QuotientGroup.mk' I)
  have hUo : IsOpen (U : Set (H ⧸ I)) := by
    rw [Subgroup.coe_map]; exact QuotientGroup.isOpenMap_coe _ hNo
  have hUc : IsClopen (U : Set (H ⧸ I)) := ⟨Subgroup.isClosed_of_isOpen U hUo, hUo⟩
  have hsub := hUc.connectedComponent_subset (Subgroup.one_mem U)
  obtain ⟨n, hn, hnh⟩ := hsub hx
  apply hhN
  have hq : n⁻¹ * h ∈ I := QuotientGroup.eq.1 hnh
  have := N.mul_mem hn (hIN hq)
  simpa using this

theorem lc_desc {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (p : X → Y)
    (hs : Function.Surjective p) (ho : IsOpenMap p) {f : X → Z2} (hf : IsLocallyConstant f)
    (hc : ∀ x y, p x = p y → f x = f y) :
    IsLocallyConstant (fun y => f (Function.surjInv hs y)) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro z
  have : (fun y => f (Function.surjInv hs y)) ⁻¹' {z} = p '' (f ⁻¹' {z}) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · intro hy; exact ⟨_, hy, Function.surjInv_eq hs y⟩
    · rintro ⟨x, hx, rfl⟩
      rw [← hx]; exact hc _ _ (Function.surjInv_eq hs _)
  rw [this]
  exact ho _ (hf.isOpen_fiber z)

theorem hc_desc {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (φ : A →* B) (hs : Function.Surjective φ) (ho : IsOpenMap φ) {α : A → Z2} (hα : α ∈ ModTwoCharacters A)
    (hc : ∀ x y, φ x = φ y → α x = α y) : ∃ β ∈ ModTwoCharacters B, ∀ x, α x = β (φ x) := by
  rw [mem_hc_iff] at hα
  refine ⟨fun y => α (Function.surjInv hs y), ?_, fun x => hc _ _ (Function.surjInv_eq hs _).symm⟩
  rw [mem_hc_iff]
  refine ⟨lc_desc φ hs ho hα.1 hc, fun y y' => ?_⟩
  rw [← hα.2]
  apply hc
  rw [map_mul, Function.surjInv_eq hs, Function.surjInv_eq hs, Function.surjInv_eq hs]

theorem exists_cocycle_descent {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
    (φ : A →* B) (hs : Function.Surjective φ) (ho : IsOpenMap φ) {κ : A → A → Z2} (hκ : IsLocallyConstantTwoCocycle A κ)
    (hc : ∀ g g' h h', φ g = φ g' → φ h = φ h' → κ g h = κ g' h') :
    ∃ κ' : B → B → Z2, IsLocallyConstantTwoCocycle B κ' ∧ ∀ g h, κ g h = κ' (φ g) (φ h) := by
  let s := Function.surjInv hs
  have hs' : ∀ y, φ (s y) = y := Function.surjInv_eq hs
  refine ⟨fun y y' => κ (s y) (s y'), ⟨?_, fun y y' y'' => ?_⟩, fun g h => hc _ _ _ _ (hs' _).symm (hs' _).symm⟩
  · have hps : Function.Surjective (Prod.map φ φ) := hs.prodMap hs
    have hpo : IsOpenMap (Prod.map φ φ) := ho.prodMap ho
    have h1 := lc_desc (Prod.map φ φ) hps hpo hκ.1
      (fun x y hxy => hc _ _ _ _ (congrArg Prod.fst hxy) (congrArg Prod.snd hxy))
    have e : (Function.uncurry fun y y' => κ (s y) (s y')) =
        fun q => Function.uncurry κ (Function.surjInv hps q) := by
      funext q
      have hq := Function.surjInv_eq hps q
      exact hc _ _ _ _ ((hs' _).trans (congrArg Prod.fst hq).symm) ((hs' _).trans (congrArg Prod.snd hq).symm)
    rw [e]; exact h1
  · have := hκ.2 (s y) (s y') (s y'')
    have e1 : κ (s y) (s (y' * y'')) = κ (s y) (s y' * s y'') :=
      hc _ _ _ _ rfl (by rw [hs', map_mul, hs', hs'])
    have e2 : κ (s (y * y')) (s y'') = κ (s y * s y') (s y'') :=
      hc _ _ _ _ (by rw [hs', map_mul, hs', hs']) rfl
    simp only
    rw [e1, e2]; exact this

end QuotientCocycleDescent
end G
end PadicSections
