import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.Statement
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.FiniteLevel
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.InverseLimit.FiniteCrossedHomomorphisms

namespace PadicSections
namespace G

theorem inverseLimitCuspRealization_holds : InverseLimitCuspRealization := by
  intro ι D P A _ _ _ _ _ _ _ _ _ π cp L hG hπ hP hlev v
  have hdisc : ∀ a, DiscreteTopology (L.X a) := fun a => ⟨rfl⟩
  have := L.top
  obtain ⟨hid, hcomp⟩ := hG
  let S : ∀ a, Set (P → L.X a) := fun a => {f | Continuous f ∧ IsCrossedHomThrough π f ∧
    ∀ i, ∃ m, f (cp i) - L.p a (v i) = π (cp i) • m - m}
  obtain ⟨F, hF, hFc⟩ := CrossedHomFiniteness.sec (fun a => P → L.X a)
    (fun a b h f g => L.t a b h (f g))
    (fun a h f => funext fun g => hid a h (f g))
    (fun a b c hab hbc f => funext fun g => hcomp a b c hab hbc (f g)) S
    (fun a => (CrossedHomFiniteness.fin_cross π hP).subset (fun f hf => ⟨hf.1, hf.2.1⟩))
    (fun a => by
      obtain ⟨b, h, H⟩ := hlev a
      obtain ⟨f, hf, hc, hm⟩ := H (fun i => L.p b (v i))
      refine ⟨f, hf, hc, fun i => ?_⟩
      obtain ⟨m, hm⟩ := hm i
      exact ⟨m, by rw [← L.t_p a b h]; exact hm⟩)
    (fun a b h f hf => by
      obtain ⟨hf, hc, hm⟩ := hf
      refine ⟨continuous_of_discreteTopology.comp hf,
        CrossedHomLevelTransfer.cross π (L.t a b h) (L.t_smul a b h) hc, fun i => ?_⟩
      obtain ⟨m, hm⟩ := hm i
      refine ⟨L.t a b h m, ?_⟩
      show L.t a b h (f (cp i)) - L.p a (v i) = π (cp i) • L.t a b h m - L.t a b h m
      rw [← L.t_p a b h, ← map_sub, hm, map_sub, L.t_smul])
  have hFc' : ∀ g, ∀ a b (h : a ≤ b), L.t a b h (F b g) = F a g :=
    fun g a b h => congrFun (hFc a b h) g
  choose fA hfA using fun g => L.lim (fun a => F a g) (hFc' g)
  refine ⟨fA, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro g0
    have key : Filter.Tendsto (fun g => fA g - fA g0) (nhds g0) (nhds 0) := by
      rw [L.nhds0.tendsto_right_iff]
      intro a _
      have ho : IsOpen (F a ⁻¹' {F a g0}) :=
        (hF a).1.isOpen_preimage {F a g0} (isOpen_discrete _)
      filter_upwards [ho.mem_nhds (Set.mem_preimage.2 rfl)] with g hg
      have hg' : F a g = F a g0 := hg
      show L.p a (fA g - fA g0) = 0
      rw [map_sub, hfA, hfA, hg', sub_self]
    have h2 := key.add_const (fA g0)
    have h3 : Filter.Tendsto fA (nhds g0) (nhds (fA g0)) := by simpa using h2
    exact h3
  · intro g h
    apply sub_eq_zero.1
    apply L.sep
    intro a
    rw [map_sub, map_add, L.p_smul, hfA, hfA, hfA, (hF a).2.1 g h, sub_self]
  · intro i
    obtain ⟨x, hxS, hxc⟩ := CrossedHomFiniteness.sec (fun a => L.X a) (fun a b h y => L.t a b h y) hid hcomp
      (fun a => {m | L.p a (fA (cp i) - v i) = π (cp i) • m - m}) (fun a => Set.toFinite _)
      (fun a => by
        obtain ⟨m, hm⟩ := (hF a).2.2 i
        refine ⟨m, ?_⟩
        show L.p a (fA (cp i) - v i) = π (cp i) • m - m
        rw [map_sub, hfA]; exact hm)
      (fun a b h y hy => by
        have hy' : L.p b (fA (cp i) - v i) = π (cp i) • y - y := hy
        show L.p a (fA (cp i) - v i) = π (cp i) • L.t a b h y - L.t a b h y
        rw [← L.t_p a b h, hy', map_sub, L.t_smul])
    obtain ⟨m, hm⟩ := L.lim x hxc
    refine ⟨m, ?_⟩
    apply sub_eq_zero.1
    apply L.sep
    intro a
    have h1 : L.p a (fA (cp i) - v i) = π (cp i) • x a - x a := hxS a
    rw [map_sub, h1, map_sub, L.p_smul, hm, sub_self]

end G
end PadicSections
