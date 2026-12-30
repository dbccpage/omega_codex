import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Anticanonical.Derivatives
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Family
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Relations

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical
open Matrix

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n]

theorem norm_elim_le_iff {a b : n → ℚ_[p]} {c : ℝ} (hc : 0 ≤ c) : ‖Sum.elim b (-a)‖ ≤ c ↔ ‖a‖ ≤ c ∧ ‖b‖ ≤ c := by
  simp [pi_norm_le_iff_of_nonneg hc, and_comm]

variable [DecidableEq n] {R : Type} [CommRing R] [IsDomain R] [Algebra ℚ R] [Countable R] {ψ : ℚ_[p] → R}
  {θ : (n ⊕ n → ℚ_[p]) → R} (h : IsThetaFamily ψ θ)
include h

theorem withChar_add (a b : n → ℚ_[p]) {l m : n → ℚ_[p]} (hl : ‖l‖ ≤ 1) (hm : ‖m‖ ≤ 1) :
    withChar ψ θ (a + l) (b + m) = ψ (a ⬝ᵥ m) * withChar ψ θ a b := by
  rw [withChar, neg_add, Sum.elim_add_add, h.add_integral _ ((norm_elim_le_iff zero_le_one).2 ⟨hl, hm⟩), withChar]
  simp only [← mul_assoc, ← h.char_add]
  congr 2
  simp only [pairing, splitForm, dotProduct, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.neg_apply]; ring

theorem isTower_withChar : IsTower ψ fun k => withChar ψ ((descend ψ)^[k] θ) := by
  have h0 : ψ 0 = 1 := h.char_eq_one_iff.2 (by simp)
  refine ⟨fun k a b m hm => ?_, fun k a b m hm => ?_, fun k a b => ?_⟩
  · simpa [h0] using withChar_add (h.iterate_descend k) a b (m := 0) hm (by simp)
  · simpa using withChar_add (h.iterate_descend k) a b (l := 0) (by simp) hm
  · have eq : a ⬝ᵥ b / 2 + splitForm (Sum.elim b (-a)) / 2 = 0 := by simp [splitForm, dotProduct, mul_comm, neg_div]
    rw [Function.iterate_succ_apply', withChar, descend, ← mul_assoc, ← h.char_add, eq, h0, one_mul]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, sub_neg_eq_add]
    rfl

theorem schroeterDefect_withChar (a b a' b') :
    schroeterDefect (withChar ψ θ) (withChar ψ (descend ψ θ) ^ p ^ 2) a b a' b' = 0 := by
  obtain ⟨x, hx⟩ := exists_injective_complex R
  refine sub_eq_zero.2 (hx ?_)
  simp only [convolve, map_sum, map_mul, Pi.pow_apply, map_pow, apply_withChar, comp_descend]
  exact (h x).schroeter a b a' b'

theorem exists_isTangent {K : Type} [NormedField K] (x : R →+* K) (v : MulRingSeminorm R) (hx : ∀ f, ‖x f‖ = v f)
    (hv : v p = (p : ℝ)⁻¹) (ι : K →+* ℂ) (D : Derivation ℚ R R) : ∃ χ, IsTangent χ
      (fun k a b => x (withChar ψ ((descend ψ)^[k] θ) a b)) fun k a b => x (D (withChar ψ ((descend ψ)^[k] θ) a b)) := by
  have one (t) : x (ψ t) = 1 ↔ ‖t‖ ≤ 1 := by
    obtain ⟨_, _, -, ⟨ν, -, hν⟩, -⟩ := h (ι.comp x)
    simp only [Function.comp_apply, RingHom.comp_apply] at hν
    rw [← map_eq_one_iff ι ι.injective, hν]
    simp [stdChar_eq_one_iff]
  refine ⟨⟨fun t => x (ψ t), (one 0).2 (by simp), by simp [h.char_add]⟩, by rw [← hv, ← hx, map_natCast], one,
    fun t => (hx _).trans (h.seminorm_char v t), (isTower_withChar h).map x.toAddMonoidHom (by simp),
    (isTower_withChar h).map (x.toAddMonoidHom.comp D.toAddMonoidHom) (by simp [h.derivation_char]),
    fun k => ?_, fun k => ?_⟩ <;> ext a b a' b' <;> simp only [Function.iterate_succ_apply']
  · simpa [schroeterDefect, convolve] using congrArg x (schroeterDefect_withChar (h.iterate_descend k) a b a' b')
  · have eq := congrArg (fun f => x (D f)) (schroeterDefect_withChar (h.iterate_descend k) a b a' b')
    simp only [map_zero] at eq
    refine Eq.trans ?_ eq
    simp only [Pi.add_apply, schroeterDefect, convolve, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [powDeriv, Pi.pow_apply, map_sub, D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, map_add, map_mul,
      map_pow, map_natCast, Nat.cast_pow]
    ring

theorem wronskian_le {v : MulRingSeminorm R} (hv : IsNonarchimedean v) (hvp : v p = (p : ℝ)⁻¹) {N c M : ℝ} {k : ℕ}
    (hN0 : 0 < N) (hN : ∀ w, v (θ w) ≤ N) {a b : n → ℚ_[p]}
    (start : (radius p 3)⁻¹ ≤ (v (withChar ψ ((descend ψ)^[3] θ) ((p : ℚ_[p]) ^ 2 • a) (divide 2 b)) / N) ^ p ^ 2)
    (hc : p ^ 2 ≤ c) (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) (D : Derivation ℚ R R)
    (hM : ∀ w, ‖w‖ ≤ p ^ k * (p * c) → v (D (θ w)) ≤ M) {y z : n ⊕ n → ℚ_[p]} (hy : ‖y‖ ≤ c) (hz : ‖z‖ ≤ c) :
    v (θ z * D (θ y) - θ y * D (θ z)) ≤ N * (p ^ 6 * M / (p ^ 2) ^ k) := by
  obtain ⟨K, _, _, x, ι, hx⟩ : ∃ (K : Type) (_ : NormedField K) (_ : IsUltrametricDist K) (x : R →+* K) (_ : K →+* ℂ),
      ∀ f, ‖x f‖ = v f := by
    obtain ⟨K, _, x, ι, w, hw, hx⟩ := exists_residueField v hv
    let _ := w.toNormedField
    exact ⟨K, w.toNormedField, IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hw, x, ι, hx⟩
  obtain ⟨χ, hχ⟩ := exists_isTangent h x v hx hvp ι D
  have hc0 := (norm_nonneg _).trans ha
  obtain ⟨μ, hμ⟩ := hχ.expansion (k := k) (M := M) hN0
    (fun a b => by simpa [hx, withChar, h.seminorm_char] using hN _) (by rwa [hx]) hc ha hb
    ⟨0, fun a b ha hb => by
      simpa [hx, withChar, h.seminorm_char, h.derivation_char] using
        hM _ ((norm_elim_le_iff (by positivity)).2 ⟨ha, by simpa using hb⟩)⟩
  have term {y} (hy : ‖y‖ ≤ c) (z) : ‖x (θ z) * (x (D (θ y)) - μ * x (θ y))‖ ≤ N * (p ^ 6 * M / (p ^ 2) ^ k) := by
    obtain ⟨a, b, rfl⟩ : ∃ a b : n → ℚ_[p], y = Sum.elim b (-a) := ⟨-(y ∘ .inr), y ∘ .inl, by simp⟩
    obtain ⟨ha, hb⟩ := (norm_elim_le_iff (by positivity)).1
      (hy.trans (le_mul_of_one_le_left hc0 (Nat.one_le_cast.2 hp.out.pos)))
    refine norm_mul_le_of_le ((hx _).trans_le (hN z)) ?_
    simpa [withChar, h.derivation_char, mul_left_comm μ, ← mul_sub, hx, h.seminorm_char] using hμ a b ha (by simpa)
  rw [← hx]
  refine le_of_eq_of_le (congrArg norm ?_) (norm_add_le_of_both (term hy z) ((norm_neg _).trans_le (term hz y)))
  simp only [map_sub, map_mul]
  ring

end MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical
