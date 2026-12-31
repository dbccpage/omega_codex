import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.MaximalUnramifiedCompletion
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Family
set_option autoImplicit false
open Filter Topology ArtinGalois.Fam
noncomputable section
namespace ArtinGaloisProofs.TeichmuellerExpansion
open DworkFamily.St (Ql)
open ArtinGaloisProofs.F8R_O

variable {B : Base}

theorem teichmuller_mem_wittRing {t : ℂ_[B.p]} (ht : IsTeichmuellerElement B.p t) : t ∈ ArtinSoluble.Z.WittSubring B.p := by
  rcases ht with rfl | ⟨m, hm, h⟩
  · exact zero_mem _
  · exact Subring.le_topologicalClosure _
      (Subring.subset_closure ⟨m, (Nat.Prime.coprime_iff_not_dvd B.fp.out).1 hm.symm, h⟩)

theorem isT_mem_Obr (O : Subring (Ql B.p)) {t : ℂ_[B.p]} (ht : IsTeichmuellerElement B.p t) : t ∈ Obr O := by
  rcases ht with rfl | ⟨m, hm, h⟩
  · exact zero_mem _
  · exact Subring.le_topologicalClosure _ (Subring.subset_closure (.inr ⟨m, hm, h⟩))

theorem twistedNorm_le {t : ℂ_[B.p]} (ht : IsTeichmuellerElement B.p t) : ‖t‖ ≤ 1 := by
  by_cases h0 : t = 0
  · simp [h0]
  · exact (ht.norm_eq B.fp.out h0).le

theorem norm_prime_padicComplex₁₉ : ‖(B.p : ℂ_[B.p])‖ = (B.p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap (Ql B.p) ℂ_[B.p]), norm_aC, norm_p]

theorem norm_prime_padicComplex_lt_one₅ : ‖(B.p : ℂ_[B.p])‖ < 1 := by
  rw [norm_prime_padicComplex₁₉]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast B.fp.out.one_lt)

variable {R : Subring ℂ_[B.p]} {π : ℂ_[B.p]}

theorem step (h : Good R π) (hT : ∀ t, IsTeichmuellerElement B.p t → t ∈ R) {y : ℂ_[B.p]} (hy : y ∈ R) :
    ∃ t z, IsTeichmuellerElement B.p t ∧ z ∈ R ∧ y = t + π * z := by
  obtain ⟨t, ht, hlt⟩ := ball_teich (h.le_one y hy)
  refine ⟨t, (y - t) / π, ht, h.div _ (sub_mem hy (hT t ht)) hlt, ?_⟩
  have := h.ne
  field_simp
  ring

theorem exists_teichmuller_expansion_truncated (h : Good R π) (hT : ∀ t, IsTeichmuellerElement B.p t → t ∈ R) (n : ℕ) {y : ℂ_[B.p]} (hy : y ∈ R) :
    ∃ c : ℕ → ℂ_[B.p], (∀ i, IsTeichmuellerElement B.p (c i)) ∧
      ∃ z ∈ R, y = ∑ i ∈ Finset.range n, c i * π ^ i + π ^ n * z := by
  induction n with
  | zero => exact ⟨fun _ => 0, fun _ => .inl rfl, y, hy, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, z, hz, e⟩ := ih
    obtain ⟨t, z', ht, hz', e'⟩ := step h hT hz
    refine ⟨Function.update c n t, fun i => ?_, z', hz', ?_⟩
    · by_cases hi : i = n
      · subst hi; simpa using ht
      · simpa [hi] using hc i
    · have hs : ∀ i ∈ Finset.range n, Function.update c n t i * π ^ i = c i * π ^ i := by
        intro i hi; rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
      rw [Finset.sum_range_succ, Finset.sum_congr rfl hs, Function.update_self, e, e']
      ring

theorem exists_e (h : Good R π) (hpR : (B.p : ℂ_[B.p]) ∈ R) :
    ∃ e : ℕ, ∃ u ∈ R, π ^ e = B.p * u := by
  have := h.isDiscreteValuationRing_of_good
  have hx0 : (⟨(B.p : ℂ_[B.p]), hpR⟩ : R) ≠ 0 := by
    intro e
    have := congrArg Subtype.val e
    simp [B.fp.out.ne_zero] at this
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 h.irreducible
  refine ⟨n, ((u : R) : ℂ_[B.p]), (u : R).2, ?_⟩
  have := congrArg Subtype.val hu
  simpa using this.symm

end ArtinGaloisProofs.TeichmuellerExpansion
