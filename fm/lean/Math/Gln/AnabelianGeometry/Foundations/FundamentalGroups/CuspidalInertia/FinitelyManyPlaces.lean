import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FromClosedness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.FiniteRamification
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.RanksAtLimit
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspFibres
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.StabilizerIsInertia
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspConjugation

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem exists_finite_twStab_le_of_not_twOverSet (hb : twBase k L A l) (N₀ : Subgroup (towerGaloisGroup₂ k L A l S)) (hN₀n : N₀.Normal)
    (hN₀o : IsOpen (N₀ : Set (towerGaloisGroup₂ k L A l S))) :
    ∃ F : Set (HPlace k L), F.Finite ∧
      ∀ W : towerPlace k L A l S, ¬ twOverSet k L F _ W.1 → twStab W ≤ N₀ := by
  have hAlg : Algebra.IsAlgebraic L A := hb.2.2.2.1
  have hG : IsGalois L (twT k L A l S) := (galois_towerGroup_isProL k L A l S hb).1
  have hfd : FiniteDimensional L (IntermediateField.fixedField N₀) := finiteDimensional_fixedField_of_isOpen₂ N₀ hN₀o
  have hfix : (IntermediateField.fixedField N₀).fixingSubgroup = N₀ :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N₀, N₀.isClosed_of_isOpen hN₀o⟩
  have hGE : IsGalois L (IntermediateField.fixedField N₀) :=
    (InfiniteGalois.normal_iff_isGalois _).1 (by rw [hfix]; exact hN₀n)
  obtain ⟨F, hF, hun⟩ := finiteRamification_holds k L (twT k L A l S) hb.1 hb.2.1
    (IntermediateField.fixedField N₀) hfd hGE
  refine ⟨F, hF, fun W hW τ hτ => ?_⟩
  have hW'top : W.1.comap (algebraMap (IntermediateField.fixedField N₀) (twT k L A l S)) ≠ ⊤ :=
    ptCuspB_res_ne_top hAlg N₀ W
  have hk : ∀ c : k, algebraMap L (IntermediateField.fixedField N₀) (algebraMap k L c) ∈
      W.1.comap (algebraMap (IntermediateField.fixedField N₀) (twT k L A l S)) :=
    fun c => W.2.2 c
  have hov : ¬ twOverSet k L F (IntermediateField.fixedField N₀)
      (W.1.comap (algebraMap (IntermediateField.fixedField N₀) (twT k L A l S))) := by
    rintro ⟨V, hV, hVe⟩
    refine hW ⟨V, hV, ?_⟩
    rw [← hVe]
    ext x
    exact Iff.rfl
  have hI := hun _ hW'top hk hov
  have hτI : τ ∈ galoisInertiaSet L (twT k L A l S) W.1 := by
    rw [← stabilizerEqInertia_holds k L A l S hb W]; exact hτ
  let ρ := τ.restrictNormal (IntermediateField.fixedField N₀)
  have hρ : ∀ y : IntermediateField.fixedField N₀,
      ((ρ y : IntermediateField.fixedField N₀) : twT k L A l S) = τ y :=
    fun y => AlgEquiv.restrictNormal_commutes τ _ y
  have hρI : ρ ∈ galoisInertiaSet L (IntermediateField.fixedField N₀)
      (W.1.comap (algebraMap (IntermediateField.fixedField N₀) (twT k L A l S))) := by
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · show ((ρ a : IntermediateField.fixedField N₀) : twT k L A l S) ∈ W.1 ↔
        (a : twT k L A l S) ∈ W.1
      rw [hρ]; exact hτI.1 a
    · rw [valuation_comap_lt_one_iff₁₆]
      have e : algebraMap (IntermediateField.fixedField N₀) (twT k L A l S) (ρ a - a) =
          τ a - a := by
        rw [map_sub]
        exact congrArg (· - _) (hρ a)
      rw [e]
      exact hτI.2 a ha
  rw [hI, Set.mem_singleton_iff] at hρI
  apply mem_open_subgroup_of_fixes_fixedField₂ hG N₀ hN₀o τ
  intro y hy
  have := hρ ⟨y, hy⟩
  rw [hρI] at this
  exact this.symm

end G
end PadicSections

end
