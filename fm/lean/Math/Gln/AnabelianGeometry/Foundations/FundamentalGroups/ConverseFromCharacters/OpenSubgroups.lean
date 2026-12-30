import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConverseFromCharacters.GaloisActionOnPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.FrobeniusRootsOfUnity

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusConjugationOpen

open CapD GenusZeroPrimeToP ConverseFromCharacters GaloisActionOnPlaces₂

variable {K : Type} [Field K]

theorem fr_conj {p n : ℕ} {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : HE.Fr p g u n)
    (s : HE.GK K) : HE.Fr p (s * g * s⁻¹) (HE.act s u) n := by
  have key : ∀ a, (s * g * s⁻¹) a = s (g (s.symm a)) := fun a => rfl
  refine ⟨h.1, fun a => ?_, fun a ha => ?_⟩
  · rw [mem_act, mem_act, key, AlgEquiv.symm_apply_apply, h.2.1]
  · change (u.comap (s.symm : HE.Cl K →+* HE.Cl K)).valuation _ < 1
    rw [comap_valuation_lt_one_iff_map]
    change u.valuation (s.symm ((s * g * s⁻¹) a - a ^ (p ^ n))) < 1
    rw [map_sub, map_pow, key, AlgEquiv.symm_apply_apply]
    exact h.2.2 _ ha

theorem fr_inert_mul {p n : ℕ} {g f : HE.GK K} {u : ValuationSubring (HE.Cl K)}
    (hg : HE.InertAt g u) (hf : HE.Fr p f u n) : HE.Fr p (g * f) u n := by
  refine ⟨hf.1, fun a => ?_, fun a ha => ?_⟩
  · rw [AlgEquiv.mul_apply, hg.1, hf.2.1]
  · rw [AlgEquiv.mul_apply]
    have hfa : f a ∈ u := (hf.2.1 a).2 ha
    have e1 := hg.2 (f a) hfa
    have e2 := hf.2.2 a ha
    have : g (f a) - a ^ (p ^ n) = (g (f a) - f a) + (f a - a ^ (p ^ n)) := by ring
    rw [this]
    exact Valuation.map_add_lt _ e1 e2

theorem gm_normal {m : ℕ} (s : HE.GK K) {g : HE.GK K} (hg : g ∈ RootsOfUnityFixingSubgroup (K := K) m) :
    s * g * s⁻¹ ∈ RootsOfUnityFixingSubgroup (K := K) m := by
  rw [mem_gm] at hg ⊢
  intro z hz
  have hz' : (s.symm z) ^ m = 1 := by rw [← map_pow, hz, map_one]
  change s (g (s.symm z)) = z
  rw [hg _ hz', AlgEquiv.apply_symm_apply]

theorem gm_mono {m h : ℕ} {g : HE.GK K} (hg : g ∈ RootsOfUnityFixingSubgroup (K := K) (m * h)) : g ∈ RootsOfUnityFixingSubgroup (K := K) m := by
  rw [mem_gm] at hg ⊢
  intro z hz
  exact hg z (by rw [pow_mul, hz, one_pow])

theorem roots_finite {m : ℕ} (hm : 1 ≤ m) : {z : HE.Cl K | z ^ m = 1}.Finite := by
  classical
  refine (Polynomial.nthRoots m (1 : HE.Cl K)).toFinset.finite_toSet.subset ?_
  intro z hz
  simp only [Finset.mem_coe, Multiset.mem_toFinset]
  exact (Polynomial.mem_nthRoots (by omega)).2 hz

theorem gm_isOpen {m : ℕ} (hm : 1 ≤ m) : IsOpen (RootsOfUnityFixingSubgroup (K := K) m : Set (HE.GK K)) := by
  haveI : Finite {z : HE.Cl K | z ^ m = 1} := (roots_finite hm).to_subtype
  haveI : FiniteDimensional K (IntermediateField.adjoin K {z : HE.Cl K | z ^ m = 1}) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  exact IntermediateField.fixingSubgroup_isOpen _

theorem top_gm_isOpen {m : ℕ} (hm : 1 ≤ m) :
    IsOpen (((⊤ : Subgroup (HE.GK K)) ⊓ RootsOfUnityFixingSubgroup (K := K) m : Subgroup (HE.GK K)) : Set (HE.GK K)) := by
  rw [top_inf_eq]; exact gm_isOpen hm

end FrobeniusConjugationOpen
end G
end PadicSections
