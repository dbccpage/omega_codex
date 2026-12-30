import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PsiOnFractions

noncomputable section

namespace PadicSections
namespace G
namespace PsiOnFractions

open Polynomial PadicSections.G.StableImageTrace PadicSections.G.PsiSemilinearData

variable {R : Type} [CommRing R] {Y : Finset R}

theorem contract_natDegree_le (Q : ℕ) (hQ : 0 < Q) (h : R[X]) (D : ℕ) (hD : h.natDegree ≤ D) :
    (contract Q h).natDegree ≤ D / Q := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_contract hQ.ne']
  apply coeff_eq_zero_of_natDegree_lt
  have : D / Q < m := by exact_mod_cast hm
  rw [Nat.div_lt_iff_lt_mul hQ] at this
  omega

theorem mem_fn_of (k : ℕ) (h : R[X]) (hd : h.natDegree ≤ PoleFiltrationDimension Y k) : Phi Y k h ∈ PoleOrderFiltrationStep R Y k := by
  rw [fn_eq]
  refine Submodule.mem_map_of_mem ?_
  rw [mem_degreeLT]
  refine (degree_le_natDegree).trans_lt ?_
  exact_mod_cast Nat.lt_succ_of_le hd

theorem exists_of_mem_fn (k : ℕ) (x : A0 R Y) (hx : x ∈ PoleOrderFiltrationStep R Y k) :
    ∃ g : R[X], g.natDegree ≤ PoleFiltrationDimension Y k ∧ x = Phi Y k g := by
  rw [fn_eq, Submodule.mem_map] at hx
  obtain ⟨g, hg, rfl⟩ := hx
  refine ⟨g, ?_, rfl⟩
  rw [mem_degreeLT] at hg
  by_cases h0 : g = 0
  · simp [h0]
  · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h0).2 hg)

theorem phi_shift (k j : ℕ) (g : R[X]) : Phi Y k g = Phi Y (k + j) (VanishingPolyWithZero Y ^ j * g) := by
  rw [phi_apply, phi_apply, map_mul, map_pow, pow_add]
  have hw : wA Y * algebraMap R[X] (A0 R Y) (VanishingPolyWithZero Y) = 1 := by rw [mul_comm]; exact e_mul_w Y
  have : wA Y ^ j * algebraMap R[X] (A0 R Y) (VanishingPolyWithZero Y) ^ j = 1 := by rw [← mul_pow, hw, one_pow]
  linear_combination (-(algebraMap R[X] (A0 R Y) g * wA Y ^ k)) * this

theorem fn_mono (k j : ℕ) : PoleOrderFiltrationStep R Y k ≤ PoleOrderFiltrationStep R Y (k + j) := by
  intro x hx
  obtain ⟨g, hg, rfl⟩ := exists_of_mem_fn k x hx
  rw [phi_shift k j]
  apply mem_fn_of
  refine (natDegree_mul_le).trans ?_
  have h1 : (VanishingPolyWithZero Y ^ j).natDegree ≤ j * (Y.card + 1) :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_Ep_le_card_add_one Y))
  simp only [PoleFiltrationDimension] at hg ⊢
  nlinarith

theorem stab (p f κ : ℕ) (hp : p.Prime) (hκ : (p : R) ^ κ = 0)
    (hY : ∀ a ∈ Y, a ^ (p ^ f) = a) (N s s' K' : ℕ) (hs : s + s' = p ^ κ)
    (c g : R[X]) (hg : g.natDegree ≤ PoleFiltrationDimension Y (N + s'))
    (hdeg : s * (Y.card + 1) +
      (c.natDegree + K' * (Y.card + 1) + (N + s') * (Y.card + 2)) / p ^ f ≤ N * (Y.card + 2)) :
    Phi Y (N + s') (contract (p ^ f) (c * VanishingPolyWithZero Y ^ (p ^ f * p ^ κ + K') * g)) ∈ PoleOrderFiltrationStep R Y N := by
  have hQ : 0 < p ^ f := pow_pos hp.pos _
  have h1 : c * VanishingPolyWithZero Y ^ (p ^ f * p ^ κ + K') * g =
      (c * VanishingPolyWithZero Y ^ K' * g) * expand R (p ^ f) (VanishingPolyWithZero Y ^ p ^ κ) := by
    rw [map_pow, vanishingPolyWithZero_key p f κ hp hκ Y hY, pow_add]; ring
  rw [h1, contract_mul_expand hQ.ne', ← hs]
  have h2 : Phi Y (N + s') (contract (p ^ f) (c * VanishingPolyWithZero Y ^ K' * g) * VanishingPolyWithZero Y ^ (s + s')) =
      Phi Y N (VanishingPolyWithZero Y ^ s * contract (p ^ f) (c * VanishingPolyWithZero Y ^ K' * g)) := by
    rw [phi_shift N s', pow_add]; ring_nf
  rw [h2]
  apply mem_fn_of
  refine (natDegree_mul_le).trans ?_
  have h3 : (VanishingPolyWithZero Y ^ s).natDegree ≤ s * (Y.card + 1) :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_Ep_le_card_add_one Y))
  have h4 : (c * VanishingPolyWithZero Y ^ K' * g).natDegree ≤ c.natDegree + K' * (Y.card + 1) + (N + s') * (Y.card + 2) := by
    refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans (add_le_add le_rfl ?_)) hg)
    exact (natDegree_pow_le).trans (Nat.mul_le_mul_left _ (natDegree_Ep_le_card_add_one Y))
  have h5 := contract_natDegree_le (p ^ f) hQ _ _ h4
  simp only [PoleFiltrationDimension]
  omega

end PsiOnFractions
end G
end PadicSections
