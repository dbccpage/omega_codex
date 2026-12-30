import Gln.AnabelianGeometry.Foundations.LinearAlgebra.SemilinearStableRank.Statements

namespace PadicSections
namespace G

private theorem iInf_range_pow_eq_stablePartSet (k : Type) [Field k] {V : Type} [AddCommGroup V] [Module k V]
    (T : V →+ V) (s : ℕ) (ph : V →+ V) (Al : V →ₗ[k] V) (hs : 1 ≤ s) (hb : Function.Bijective ph)
    (hc : ∀ v, T (ph v) = ph (T v)) (hA : ∀ v, Al v = T^[s] (ph v)) :
    ((⨅ n : ℕ, LinearMap.range (Al ^ n) : Submodule k V) : Set V) = stablePartSet T := by
  have hcomm : Function.Commute ((⇑T)^[s]) ⇑ph := (show Function.Commute ⇑T ⇑ph from hc).iterate_left s
  have hAf : (⇑Al) = (⇑T)^[s] ∘ ⇑ph := funext hA
  have hit : ∀ n : ℕ, ⇑(Al ^ n) = (⇑T)^[s * n] ∘ (⇑ph)^[n] := by
    intro n
    rw [Module.End.coe_pow, hAf, hcomm.comp_iterate, Function.iterate_mul]
  have hrange : ∀ n : ℕ, Set.range ⇑(Al ^ n) = Set.range ((⇑T)^[s * n]) := by
    intro n
    rw [hit, Set.range_comp, (hb.iterate n).surjective.range_eq, Set.image_univ]
  ext v
  rw [SetLike.mem_coe, Submodule.mem_iInf]
  simp only [stablePartSet, Set.mem_iInter]
  constructor
  · intro h i
    have : v ∈ Set.range ((⇑T)^[s * i]) := by rw [← hrange]; exact h i
    obtain ⟨u, hu⟩ := this
    refine ⟨(⇑T)^[s * i - i] u, ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (Nat.le_mul_of_pos_left i hs)]
    exact hu
  · intro h n
    have : v ∈ Set.range ⇑(Al ^ n) := by rw [hrange]; exact h (s * n)
    exact this

theorem stableRank_char : ∀ (k : Type) [Field k] (σ : RingAut k)
  (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (T : V →+ V),
  (∀ (c : k) (v : V), T (c • v) = σ c • T v) →
  (∀ (s : ℕ) (ph : V →+ V) (b : Module.Basis (Fin (Module.finrank k V)) k V) (Al : V →ₗ[k] V),
      1 ≤ s → Function.Bijective ph → (∀ (c : k) v, ph (c • v) = (σ⁻¹ ^ s) c • ph v) → (∀ v, T (ph v) = ph (T v)) →
      (∀ v, Al v = T^[s] (ph v)) →
      (LinearMap.toMatrix b b Al).charpolyRev.natDegree = stableRank k T) := by
  intro k _ σ V _ _ _ T _ s ph b Al hs hb _ hc hA
  rw [← Matrix.reverse_charpoly, LinearMap.charpoly_toMatrix, Polynomial.reverse_natDegree,
    LinearMap.charpoly_natDegree, ← LinearMap.finrank_maxGenEigenspace_zero_eq]
  have hVW : IsCompl (Module.End.maxGenEigenspace Al 0) (⨅ n : ℕ, LinearMap.range (Al ^ n)) := by
    have hV : Module.End.maxGenEigenspace Al 0 = ⨆ (n : ℕ), LinearMap.ker (Al ^ n) := by
      simp [← Module.End.iSup_genEigenspace_eq, Module.End.genEigenspace_nat]
    rw [hV]
    exact LinearMap.isCompl_iSup_ker_pow_iInf_range_pow Al
  rw [← Submodule.finrank_add_eq_of_isCompl hVW, Nat.add_sub_cancel_left, stableRank,
    ← iInf_range_pow_eq_stablePartSet k T s ph Al hs hb hc hA, Submodule.span_eq]

end G
end PadicSections
