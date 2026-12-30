import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WildInertia.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.WildInertia.WildIsProP
import Gln.AnabelianGeometry.Foundations.Curves.MobiusCoordinate.Frobenius

noncomputable section

namespace PadicSections
namespace G

open scoped Topology

theorem fixes_intermediateField_of_fixes_finBasis {K L : Type} [Field K] [Field L] [Algebra K L]
    (S : IntermediateField K L) [FiniteDimensional K S] (σ : L ≃ₐ[K] L)
    (h : ∀ i, σ ((Module.finBasis K S i : S) : L) = (Module.finBasis K S i : L)) :
    ∀ x ∈ S, σ x = x := by
  intro x hx
  set b := Module.finBasis K S
  have hs := b.sum_repr ⟨x, hx⟩
  have hx' : x = ∑ i, (b.repr ⟨x, hx⟩ i) • ((b i : S) : L) := by
    have := congrArg (fun y : S => (y : L)) hs
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at this
    exact this.symm
  rw [hx', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, h i]

theorem algEquiv_pow_apply_eq_of_apply_eq {K L : Type} [Field K] [Field L] [Algebra K L] (σ : L ≃ₐ[K] L) (x : L)
    (h : σ x = x) (k : ℕ) : (σ ^ k) x = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, h, ih]

theorem wildInertia_pow_prime_pow_mem_nhds (p : ℕ) (hp : p.Prime) (F : Type) [Field F] [Finite F] [CharP F p]
    (w : ValuationSubring (HE.Cl (RatFunc F))) (hw : w ≠ ⊤) (g : HE.GK (RatFunc F))
    (hg : IsWildInertia g w) (U : Set (HE.GK (RatFunc F))) (hU : U ∈ 𝓝 (1 : HE.GK (RatFunc F))) :
    ∃ n : ℕ, g ^ (p ^ n) ∈ U := by
  have hS : IsFiniteFunctionFieldSetting p F (RatFunc F) (HE.Cl (RatFunc F)) :=
    ⟨hp, inferInstance, inferInstance, ratFunc_isFunField F, inferInstance⟩
  have hW : IsWildInertiaElement w (g : GaloisClosureAutGroup (RatFunc F) (HE.Cl (RatFunc F))) := by
    refine ⟨⟨?_, hg.1.2⟩, hg.2⟩
    ext a
    change g.symm a ∈ w ↔ a ∈ w
    have := hg.1.1 (g.symm a)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have hpro := wildInertiaIsProP_holds p F (RatFunc F) (HE.Cl (RatFunc F)) hS w hw g hW
  obtain ⟨S, hfin, hSU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  choose n hn using fun i => hpro ((Module.finBasis (RatFunc F) S i : S) : HE.Cl (RatFunc F))
  refine ⟨∑ i, n i, hSU ?_⟩
  change _ ∈ S.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  apply fixes_intermediateField_of_fixes_finBasis S
  intro i
  have hle : n i ≤ ∑ j, n j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [← Nat.add_sub_cancel' hle, pow_add, pow_mul]
  exact algEquiv_pow_apply_eq_of_apply_eq _ _ (hn i) _

end G
end PadicSections
