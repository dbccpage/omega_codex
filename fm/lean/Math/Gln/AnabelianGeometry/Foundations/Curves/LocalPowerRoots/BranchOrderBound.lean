import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.CompositeUnit
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val)

section
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem adjoin_simple_inv_eq₄ (x : L) : K⟮x⁻¹⟯ = K⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K x)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K x⁻¹)))

theorem adjoin_simple_affine_eq (x : L) {c : K} (d : K) (hc : c ≠ 0) :
    K⟮algebraMap K L c * (x - algebraMap K L d)⟯ = K⟮x⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.2 (mul_mem (IntermediateField.algebraMap_mem _ c)
      (sub_mem (mem_adjoin_simple_self K x) (IntermediateField.algebraMap_mem _ d)))
  · apply adjoin_simple_le_iff.2
    have hy := mem_adjoin_simple_self K (algebraMap K L c * (x - algebraMap K L d))
    have hc' : algebraMap K L c ≠ 0 := (_root_.map_ne_zero _).2 hc
    have : x = algebraMap K L c⁻¹ * (algebraMap K L c * (x - algebraMap K L d)) + algebraMap K L d := by
      rw [map_inv₀]; field_simp; ring
    have hmem := add_mem (mul_mem (IntermediateField.algebraMap_mem _ c⁻¹) hy)
      (IntermediateField.algebraMap_mem K⟮algebraMap K L c * (x - algebraMap K L d)⟯ d)
    rwa [← this] at hmem

theorem transcendental_inv_of_transcendental {x : L} (hx : Transcendental K x) : Transcendental K x⁻¹ := by
  intro h; apply hx
  have : IsAlgebraic K (x⁻¹)⁻¹ := h.inv
  simpa using this

theorem order_eq_zero_of_finrank_lt (W : ValuationSubring L) (hK : ∀ c : K, algebraMap K L c ∈ W) {π u y : L}
    (hπ1 : W.valuation π < 1) (hπ0 : W.valuation π ≠ 0) (hu : Transcendental K u)
    [FiniteDimensional K⟮u⟯ L] {p N : ℕ} (hp : p.Prime) {n m j : ℤ}
    (hun : W.valuation u = W.valuation π ^ n) (hym : W.valuation y = W.valuation π ^ ((p : ℤ) * m))
    (hrel : W.valuation y ^ N = W.valuation u ^ j) (hpj : ¬ (p : ℤ) ∣ j)
    (hlt : Module.finrank K⟮u⟯ L < p) : n = 0 := by
  have h1 : (p : ℤ) * m * N = n * j := by
    rw [hym, hun, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hrel
    exact zpow_right_injective₀ (zero_lt_iff.2 hπ0) hπ1.ne hrel
  have hdiv : (p : ℤ) ∣ n := by
    have h2 : (p : ℤ) ∣ n * j := ⟨m * N, by rw [← h1]; ring⟩
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2).resolve_right hpj
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  rw [Int.natAbs_natCast]
  refine lt_of_le_of_lt ?_ hlt
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [Int.natAbs_natCast]
    exact le_finrank_of_valuation_eq_pow W hK hu hπ1 hπ0 (by rw [hun, zpow_natCast])
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    have hu' := transcendental_inv_of_transcendental hu
    have he := adjoin_simple_inv_eq₄ (K := K) u
    have : FiniteDimensional K⟮u⁻¹⟯ L := by rw [he]; infer_instance
    have := le_finrank_of_valuation_eq_pow W hK hu' hπ1 hπ0 (m := k) (by rw [map_inv₀, hun, zpow_neg, zpow_natCast, inv_inv])
    rwa [he] at this


theorem order_eq_zero_of_order_lt (W : ValuationSubring L) {π u y : L}
    (hπ1 : W.valuation π < 1) (hπ0 : W.valuation π ≠ 0) {p N : ℕ} (hp : p.Prime) {n m j : ℤ}
    (hun : W.valuation u = W.valuation π ^ n) (hym : W.valuation y = W.valuation π ^ ((p : ℤ) * m))
    (hrel : W.valuation y ^ N = W.valuation u ^ j) (hpj : ¬ (p : ℤ) ∣ j)
    (hb : ∀ k : ℕ, (W.valuation u = W.valuation π ^ k ∨ W.valuation u⁻¹ = W.valuation π ^ k) → k < p) :
    n = 0 := by
  have h1 : (p : ℤ) * m * N = n * j := by
    rw [hym, hun, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at hrel
    exact zpow_right_injective₀ (zero_lt_iff.2 hπ0) hπ1.ne hrel
  have hdiv : (p : ℤ) ∣ n := by
    have h2 : (p : ℤ) ∣ n * j := ⟨m * N, by rw [← h1]; ring⟩
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h2).resolve_right hpj
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv
  rw [Int.natAbs_natCast]
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [Int.natAbs_natCast]; exact hb k (Or.inl (by rw [hun, zpow_natCast]))
  · rw [Int.natAbs_neg, Int.natAbs_natCast]
    exact hb k (Or.inr (by rw [map_inv₀, hun, zpow_neg, zpow_natCast, inv_inv]))

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} (M : GaussModel b F)

theorem red_inv_of_mem {i : Fin M.n} {a : F} (ha : a ∈ M.V i) (ha' : a⁻¹ ∈ M.V i) (h0 : a ≠ 0) :
    M.red i a⁻¹ = (M.red i a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← red_mul_of_mem₃ M ha ha', mul_inv_cancel₀ h0, gaussModel_red_one₂]

theorem transcendental_of_transcendental_red₂ {i : Fin M.n} {a : F} (ha : a ∈ M.V i) (htr : Transcendental κ (M.red i a)) :
    Transcendental Ω a := by
  intro halg
  obtain ⟨c, rfl⟩ := M.ff.1.2.2 a halg
  have hc := (algebraMap_mem_V_iff₂ M i c).1 ha
  apply htr
  rw [show c = ((⟨c, hc⟩ : b.O) : Ω) from rfl, red_algebraMap_const]
  exact isAlgebraic_algebraMap _

theorem branch_order_le_finrank {i : Fin M.n} {a : F} (ha : a ∈ M.V i) (ha' : a⁻¹ ∈ M.V i) (h0 : a ≠ 0)
    (htr : Transcendental κ (M.red i a)) [FiniteDimensional Ω⟮a⟯ F] (W : HPlace κ (M.Fb i))
    {π : M.Fb i} (hπ1 : W.1.valuation π < 1) (hπ0 : W.1.valuation π ≠ 0) (k : ℕ)
    (hk : W.1.valuation (M.red i a) = W.1.valuation π ^ k ∨
      W.1.valuation (M.red i a)⁻¹ = W.1.valuation π ^ k) : k ≤ Module.finrank Ω⟮a⟯ F := by
  have hta := transcendental_of_transcendental_red₂ M ha htr
  rcases hk with hk | hk
  · have hi := linearIndependent_pow_of_valuation_eq_pow W.1 W.2.1 htr hπ1 hπ0 hk
    simpa using residue_degree_le_finrank_adjoin M i ha hta htr _ hi
  · have hri := red_inv_of_mem M ha ha' h0
    have htr' : Transcendental κ (M.red i a⁻¹) := by rw [hri]; exact transcendental_inv_of_transcendental htr
    have hi := linearIndependent_pow_of_valuation_eq_pow W.1 W.2.1 htr' hπ1 hπ0 (by rw [hri]; exact hk)
    have he := adjoin_simple_inv_eq₄ (K := Ω) a
    have : FiniteDimensional Ω⟮a⁻¹⟯ F := by rw [he]; infer_instance
    have := residue_degree_le_finrank_adjoin M i ha' (transcendental_inv_of_transcendental hta) htr' _ hi
    rw [he] at this; simpa using this

end
end PadicSections.G.LocalCurveModels
