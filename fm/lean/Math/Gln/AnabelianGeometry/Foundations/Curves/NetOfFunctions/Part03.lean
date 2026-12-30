import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.Part02
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.PartialDerivativeDegree
import Gln.AnabelianGeometry.Foundations.Curves.NetOfFunctions.AlgebraicDependence

namespace PadicSections
namespace G
open PadicSections.B MvPolynomial

theorem adjoin_dual_coords_eq_top {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] (p : ℕ)
    [hp : Fact p.Prime] [CharP k p] (hF : IsFunField k F) (δ : Derivation k F F) (y g : F)
    (hδ : δ y = 1) (hc : δ (δ g) ≠ 0) (hb : IntermediateField.adjoin k ({y, g} : Set F) = ⊤) :
    IntermediateField.adjoin k ({δ g, g - y * δ g} : Set F) = ⊤ := by
  classical
  set u := δ g with hu
  set v := g - y * u with hv
  set K := IntermediateField.adjoin k ({u, v} : Set F) with hK
  let x : Fin 2 → F := ![u, v]
  have huK : u ∈ K := IntermediateField.subset_adjoin k _ (Set.mem_insert _ _)
  have hvK : v ∈ K := IntermediateField.subset_adjoin k _ (Set.mem_insert_of_mem _ rfl)
  have hxK : ∀ i, x i ∈ K := by
    intro i; fin_cases i
    · exact huK
    · exact hvK
  have hδv : δ v = -y * δ u := by
    rw [hv, map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hδ, ← hu]; ring
  have hex : ∃ n, ∃ P : MvPolynomial (Fin 2) k, P ≠ 0 ∧ aeval x P = 0 ∧ P.totalDegree = n := by
    obtain ⟨P, h1, h2⟩ := exists_aeval_eq_zero_of_isFunField hF x
    exact ⟨_, P, h1, h2, rfl⟩
  obtain ⟨P, hP0, hPx, hPd⟩ := Nat.find_spec hex
  have hmin : ∀ R : MvPolynomial (Fin 2) k, R ≠ 0 → aeval x R = 0 → Nat.find hex ≤ R.totalDegree :=
    fun R h1 h2 => Nat.find_min' hex ⟨R, h1, h2, rfl⟩
  have hch := derivation_aeval_eq_sum_pderiv₃ δ x P
  rw [hPx, map_zero, Fin.sum_univ_two] at hch
  have hx0 : x 0 = u := rfl
  have hx1 : x 1 = v := rfl
  rw [hx0, hx1, hδv] at hch
  have key : aeval x (pderiv 0 P) = y * aeval x (pderiv 1 P) := by
    have : (aeval x (pderiv 0 P) - y * aeval x (pderiv 1 P)) * δ u = 0 := by
      linear_combination -hch
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hc)
  have hyK : y ∈ K := by
    by_cases h1 : aeval x (pderiv 1 P) = 0
    · exfalso
      have h0 : aeval x (pderiv 0 P) = 0 := by rw [key, h1, mul_zero]
      have hpd : ∀ i, pderiv i P = 0 := by
        intro i
        by_contra hne
        have hlt := totalDegree_pderiv_lt₂ P i hne
        have hle := hmin _ hne (by fin_cases i; exacts [h0, h1])
        omega
      obtain ⟨Q, hQ⟩ := exists_eq_pow_char_of_pderiv_eq_zero p P hpd
      have hpn : p ≠ 0 := hp.out.ne_zero
      have hQ0 : Q ≠ 0 := by
        rintro rfl; exact hP0 (by rw [hQ, zero_pow hpn])
      have hQx : aeval x Q = 0 := by
        rw [hQ, map_pow] at hPx; exact (pow_eq_zero_iff hpn).1 hPx
      have hdeg := totalDegree_pow_eq_mul Q hQ0 p
      have hPpos : 0 < P.totalDegree := by
        by_contra hz
        have hz' : P.totalDegree = 0 := by omega
        rw [CompatibilityTheory.MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hz'
        rw [hz', aeval_C] at hPx
        have hc0 : coeff 0 P = 0 := (algebraMap k F).injective (by rw [hPx, map_zero])
        exact hP0 (by rw [hz', hc0, map_zero])
      have hle := hmin Q hQ0 hQx
      rw [← hQ] at hdeg
      have hp2 := hp.out.two_le
      have hd0 : 0 < Q.totalDegree := by
        rcases Nat.eq_zero_or_pos Q.totalDegree with h | h
        · rw [h, mul_zero] at hdeg; omega
        · exact h
      nlinarith
    · have : y = aeval x (pderiv 0 P) / aeval x (pderiv 1 P) := by
        rw [key, mul_div_cancel_right₀ _ h1]
      rw [this]
      exact K.div_mem (aeval_mem_intermediateField₆ K x hxK _) (aeval_mem_intermediateField₆ K x hxK _)
  have hgK : g ∈ K := by
    have : g = v + y * u := by rw [hv]; ring
    rw [this]; exact K.add_mem hvK (K.mul_mem hyK huK)
  rw [eq_top_iff, ← hb, IntermediateField.adjoin_le_iff]
  intro z hz
  rcases hz with rfl | hz
  · exact hyK
  · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact hgK

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem dualCoordsGenerateField_of_netGeneratesField (p : ℕ) (hb : NetGeneratesField k F p) : DualCoordsGenerateField k F p := by
  intro y g Z B0 W δ H hG hδ
  obtain ⟨hFF, hk, hch, hp, -⟩ := id H
  have := Fact.mk hp
  exact adjoin_dual_coords_eq_top p hFF δ y g hδ (secondDerivNeZero_holds p y g Z B0 W δ H hG hδ) (hb y g Z B0 W H hG)

end G
end PadicSections
