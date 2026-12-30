import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.DivisorPushforward
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ZarhinJacobians.PrimaryComponentMap

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties

theorem exists_primaryComponent_addEquiv {G H J : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup J] (l : ℕ)
    [Fact l.Prime] (ρ : G →+ H) (κ : J →+ H) (hκ : Function.Injective κ)
    (hA : ∀ x ∈ AddCommGroup.primaryComponent G l, ∃ y, κ y = ρ x)
    (hB : ∀ y ∈ AddCommGroup.primaryComponent J l, ∃ x ∈ AddCommGroup.primaryComponent G l, κ y = ρ x)
    (hC : ∀ x ∈ AddCommGroup.primaryComponent G l, ρ x = 0 → x = 0) :
    ∃ τ : AddCommGroup.primaryComponent G l ≃+ AddCommGroup.primaryComponent J l,
      ∀ x, κ (τ x : J) = ρ (x : G) := by
  have hmem : ∀ x : AddCommGroup.primaryComponent G l,
      Classical.choose (hA x x.2) ∈ AddCommGroup.primaryComponent J l := by
    intro x
    obtain ⟨m, hm⟩ := torsion_exists_pow_smul_eq_zero_of_mem_primaryComponent l (x : G) x.2
    refine mem_primaryComponent_of_pow_smul_eq_zero l _ m (hκ ?_)
    rw [map_nsmul, Classical.choose_spec (hA x x.2), ← map_nsmul, hm, map_zero, map_zero]
  let τf : AddCommGroup.primaryComponent G l →+ AddCommGroup.primaryComponent J l :=
    { toFun := fun x => ⟨_, hmem x⟩
      map_zero' := by
        apply Subtype.ext
        apply hκ
        rw [Classical.choose_spec (hA _ (0 : AddCommGroup.primaryComponent G l).2)]
        simp
      map_add' := fun x y => by
        apply Subtype.ext
        apply hκ
        show κ (Classical.choose (hA _ (x + y).2)) =
          κ (Classical.choose (hA _ x.2) + Classical.choose (hA _ y.2))
        rw [map_add, Classical.choose_spec (hA _ (x + y).2), Classical.choose_spec (hA _ x.2),
          Classical.choose_spec (hA _ y.2), AddSubgroup.coe_add, map_add] }
  have hspec : ∀ x, κ (τf x : J) = ρ (x : G) := fun x => Classical.choose_spec (hA x x.2)
  have hinj : Function.Injective τf := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply Subtype.ext
    apply hC x x.2
    rw [← hspec, hx]
    simp
  have hsurj : Function.Surjective τf := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hB y y.2
    refine ⟨⟨x, hx⟩, Subtype.ext (hκ ?_)⟩
    rw [hspec]
    exact hxy.symm
  exact ⟨AddEquiv.ofBijective τf ⟨hinj, hsurj⟩, hspec⟩

end PadicSections.G.ZarhinThetaJacobians
