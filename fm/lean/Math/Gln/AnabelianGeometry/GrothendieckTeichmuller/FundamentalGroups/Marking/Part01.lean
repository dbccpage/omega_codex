import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.Marking.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
open Polynomial

theorem exists_bijective_factor_of_ker_eq {G H : Type} [Group G] [TopologicalSpace G] [CompactSpace G] [Group H]
    [TopologicalSpace H] [T2Space H] (p q : G →ₜ* H) (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hk : ∀ a, p a = 1 ↔ q a = 1) :
    ∃ α : H →ₜ* H, Function.Bijective α ∧ ∀ a, q a = α (p a) := by
  have e : ∀ a b, p a = p b ↔ q a = q b := fun a b => by
    have := hk (a * b⁻¹)
    rwa [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_one] at this
  obtain ⟨s, hs⟩ := hp.hasRightInverse
  have k : ∀ a, q (s (p a)) = q a := fun a => (e _ _).1 (hs _)
  have hc : Continuous p := p.continuous_toFun
  have hQ : Topology.IsQuotientMap p := hc.isClosedMap.isQuotientMap hc hp
  have c : Continuous (fun w => q (s w)) := by
    rw [hQ.continuous_iff]
    have : (fun w => q (s w)) ∘ p = q := funext k
    rw [this]
    exact q.continuous_toFun
  refine ⟨⟨MonoidHom.mk' (fun w => q (s w)) fun u v => ?_, c⟩, ⟨fun u v h => ?_, fun w => ?_⟩,
    fun a => (k a).symm⟩
  · obtain ⟨a, rfl⟩ := hp u
    obtain ⟨b, rfl⟩ := hp v
    rw [← map_mul p, k, k, k, map_mul]
  · have h' : p (s u) = p (s v) := (e _ _).2 h
    rwa [hs, hs] at h'
  · obtain ⟨a, rfl⟩ := hq w
    exact ⟨p a, k a⟩

theorem mk_l1 : l1 := fun T j π π' h h' => by
  haveI : CompactSpace GeometricGaloisGroup₂ := T.1
  refine exists_bijective_factor_of_ker_eq π π' h.onto h'.onto fun a => ?_
  have e : a ∈ π.toMonoidHom.ker ↔ a ∈ π'.toMonoidHom.ker := by rw [h.ker, h'.ker]
  exact e

end PadicSections.GrothendieckTeichmullerTheory.MarkingUniqueness
