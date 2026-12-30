import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.DegreeCharacters
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfF
theorem psi {K R κ : Type} [Field K] [CommRing R] [Nontrivial R] [Fintype κ] [Nonempty κ] (y : κ → Kˣ) (b : κ → R)
    (hb : ∀ k, IsUnit (b k)) (hy : ∀ k k', IsOfFinOrder (y k / y k') → k = k') (c : ℕ) (hc : 1 ≤ c)
    (D : Kˣ →₀ R) (hD : D = ∑ k, Finsupp.single (y k ^ c) (b k)) :
    D ≠ 0 ∧ ∀ x ∈ D.support, IsUnit (D x) ∧ ∀ x' ∈ D.support, IsOfFinOrder (x / x') → x = x' := by
  have h1 : ∀ k k', IsOfFinOrder (y k ^ c / y k' ^ c) → k = k' := fun k k' h =>
    hy k k' (by rw [← div_pow] at h; exact h.of_pow (by omega))
  have h2 : ∀ k, D (y k ^ c) = b k := fun k => by
    rw [hD, Finsupp.finsetSum_apply, Finset.sum_eq_single k (fun k' _ h => Finsupp.single_eq_of_ne
      fun e => h (h1 _ _ (by rw [e]; simp))) (by simp), Finsupp.single_eq_same]
  have h3 : ∀ x ∈ D.support, ∃ k, x = y k ^ c := fun x hx => by
    by_contra! h
    rw [Finsupp.mem_support_iff, hD, Finsupp.finsetSum_apply] at hx
    exact hx (Finset.sum_eq_zero fun k _ => Finsupp.single_eq_of_ne (h k))
  refine ⟨fun h => ?_, fun x hx => ?_⟩
  · obtain ⟨k⟩ := ‹Nonempty κ›
    exact (hb k).ne_zero (by rw [← h2, h]; rfl)
  · obtain ⟨k, rfl⟩ := h3 x hx
    refine ⟨h2 k ▸ hb k, fun x' hx' h => ?_⟩
    obtain ⟨k', rfl⟩ := h3 x' hx'
    rw [h1 _ _ h]

theorem finsupp_sum_single_mul {K R κ X : Type} [Field K] [CommRing R] (s : Finset κ) (w : κ → X) (b : κ → R) (f : R →+* K) (θ : X → K) :
    ((∑ k ∈ s, Finsupp.single (w k) (b k)).sum fun x c => f c * θ x) = ∑ k ∈ s, f (b k) * θ (w k) := by
  rw [← Finsupp.sum_finsetSum_index (by simp) (by simp [add_mul])]
  simp

theorem root {p : ℕ} [Fact p.Prime] (x : (PadicAlgCl p)ˣ) (hx : ‖x.1‖ = 1) (c : ℕ) (hc : 1 ≤ c) :
    ∃ v : (PadicAlgCl p)ˣ, ‖v.1‖ = 1 ∧ v ^ c = x := by
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq x.1 hc
  have : ‖v‖ = 1 := by
    rw [← hv, norm_pow] at hx
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp hx
  exact ⟨Units.mk0 v (by rintro rfl; simp at this), this, Units.ext hv⟩

theorem exists_powerSum_quotient (hdiv : SymmetricFunctionAlgebra.Div) {p : ℕ} [Fact p.Prime] (Z : Subring (PadicAlgCl p)) {κ ι : Type} [Fintype κ] [Nonempty κ] [Fintype ι]
    (y : κ → (PadicAlgCl p)ˣ) (b : κ → Z) (hb : ∀ k, IsUnit (b k)) (hy : ∀ k k', IsOfFinOrder (y k / y k') → k = k')
    (w : ι → (PadicAlgCl p)ˣ) (a : ι → Z) (ny : ∀ k, ‖(y k).1‖ = 1) (nw : ∀ i, ‖(w i).1‖ = 1) (c d : ℕ) (hd : 1 ≤ d) (hcd : c ∣ d)
    (h : ∀ n, c ∣ n → ∃ m, ∀ j, ∑ i, (a i).1 * (w i).1 ^ (n + d * j) = (∑ k, (b k).1 * (y k).1 ^ (n + d * j)) * ev m j) :
    ∃ (μ : Type) (_ : Fintype μ) (v : μ → (PadicAlgCl p)ˣ) (e : μ → Z), (∀ l, ‖(v l).1‖ = 1) ∧
      ∀ n, c ∣ n → ∑ i, (a i).1 * (w i).1 ^ n = (∑ k, (b k).1 * (y k).1 ^ n) * ∑ l, (e l).1 * (v l).1 ^ n := by
  obtain ⟨d', rfl⟩ := hcd
  have hc : 1 ≤ c := Nat.pos_of_mul_pos_right hd
  have hd' : 1 ≤ d' := Nat.pos_of_mul_pos_left hd
  obtain ⟨h0, h1⟩ := psi y b hb hy c hc _ rfl
  obtain ⟨m, hm⟩ := hdiv _ Z (∑ k, .single (y k ^ c) (b k)) (∑ i, .single (w i ^ c) (a i))
    (fun e => h0 (by simpa using congrArg MonoidAlgebra.coeff e)) (by simpa using h1) ⟨d', hd', fun n => by
      obtain ⟨m, hm⟩ := h (c * n) (dvd_mul_right _ _)
      refine ⟨m, fun j => ?_⟩
      simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
      have e1 := finsupp_sum_single_mul Finset.univ (fun i => w i ^ c) a Z.subtype (fun x => x.1 ^ (n + d' * j))
      have e2 := finsupp_sum_single_mul Finset.univ (fun i => y i ^ c) b Z.subtype (fun x => x.1 ^ (n + d' * j))
      simp only [Subring.subtype_apply, Units.val_pow_eq_pow_val, ← pow_mul, mul_add, ← mul_assoc] at e1 e2
      rw [e1, e2]; exact hm j⟩
  choose! r r1 r2 using fun (x : (PadicAlgCl p)ˣ) (hx : ‖x.1‖ = 1) => root x hx c hc
  refine ⟨m.coeff.support, inferInstance, fun x => if ‖x.1.1‖ = 1 then r x.1 else 1,
    fun x => if ‖x.1.1‖ = 1 then m.coeff x else 0, fun x => ?_, ?_⟩
  · beta_reduce
    split_ifs with h
    · exact r1 _ h
    · simp
  rintro _ ⟨n, rfl⟩
  let θ : (PadicAlgCl p)ˣ → PadicAlgCl p := fun x => if ‖x.1‖ = 1 then x.1 ^ n else 0
  have hm' : m = ∑ x : m.coeff.support, .single x.1 (m.coeff x) := by
    conv_lhs => rw [← m.sum_coeff_single, Finsupp.sum, ← Finset.sum_coe_sort]
  rw [hm', Finset.sum_mul_sum, ← Finset.sum_product'] at hm
  have := congrArg (fun z : MonoidAlgebra Z (PadicAlgCl p)ˣ => z.coeff.sum fun x c => Z.subtype c * θ x) hm
  simp only [MonoidAlgebra.single_mul_single, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, finsupp_sum_single_mul] at this
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  convert this using 2 with i _ z _
  · simp [θ, nw, pow_mul]
  · by_cases h : ‖z.2.1.1‖ = 1
    · have := congrArg Units.val (r2 _ h)
      simp only [Units.val_pow_eq_pow_val] at this
      simp [θ, ny, h, pow_mul, this, mul_pow]; ring
    · simp [θ, ny, h]
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfF
