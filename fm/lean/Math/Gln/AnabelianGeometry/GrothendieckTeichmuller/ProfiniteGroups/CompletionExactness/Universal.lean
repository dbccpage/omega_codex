import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem p1_uni (hz : ProfinitePowerFacts) (hzh : ProfiniteIntegerProduct) : CompletionFact := by
  intro P _ _ _ m hm
  obtain ⟨k, hk⟩ := hm
  obtain ⟨hzhc1, hzhc2, hzhc3, -⟩ := hzh
  set u : ProfiniteInt₃ := lp (zi 1) m with hu
  have hZ := fun g : ProfiniteInt₃ => hz ProfiniteInt₃ ProfiniteInt₃ g
  have hP := fun g : P => hz P P g
  have hku : zp k u = zi 1 := by rw [← (hZ k).2.2.2.2.2.2.2.2.1 m]; exact hk
  have huk : zp u k = zi 1 := by rw [hzhc2]; exact hku
  have hlp : ∀ g : P, lp g m = zp g u := fun g => (hP g).2.2.2.2.2.2.2.2.1 m
  have hone : ∀ g : P, zp g (zi 1) = g := fun g => by rw [(hP g).1 1, zpow_one]
  have hassoc : ∀ (g : P) (a b : ProfiniteInt₃), zp (zp g a) b = zp g (zp a b) :=
    fun g a b => (hP g).2.2.2.2.2.2.1 a b
  have hrange : ∀ g : P, Set.range (zp g) = (cl {g} : Set P) :=
    fun g => (hP g).2.2.2.2.2.2.2.1
  have left : ∀ g : P, zp (lp g m) k = g := fun g => by
    rw [hlp, hassoc, huk, hone]
  have right : ∀ g : P, lp (zp g k) m = g := fun g => by
    rw [hlp, hassoc, hku, hone]
  have sub : ∀ x y : P, x ∈ Set.range (zp y) → (cl {x} : Set P) ⊆ cl {y} := by
    rintro x y ⟨a, rfl⟩ z hzx
    rw [← hrange] at hzx ⊢
    obtain ⟨b, rfl⟩ := hzx
    exact ⟨zp a b, (hassoc y a b).symm⟩
  refine ⟨⟨fun a b hab => ?_, fun g => ⟨zp g k, right g⟩⟩, fun g => ?_⟩
  · have := congrArg (fun x => zp x k) hab
    simpa only [left] using this
  · apply SetLike.coe_injective
    apply Set.Subset.antisymm
    · exact sub _ _ ⟨u, (hlp g).symm⟩
    · exact sub _ _ ⟨k, left g⟩

end P1
end PadicSections.GrothendieckTeichmullerTheory
