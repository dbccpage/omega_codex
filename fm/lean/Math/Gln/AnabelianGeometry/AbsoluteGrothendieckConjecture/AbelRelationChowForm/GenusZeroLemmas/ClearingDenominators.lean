import Mathlib.NumberTheory.Padics.PadicIntegers

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Matrix Module

theorem exists_norm_prime_pow_mul_le_one {ι : Type} [Fintype ι] (q : ι → ℚ_[p]) :
    ∃ m : ℕ, ∀ i, ‖(p : ℚ_[p]) ^ m * q i‖ ≤ 1 := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (∑ i, ‖q i‖)
    (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1 : ℝ) < p)
  refine ⟨m, fun i => ?_⟩
  have hi : ‖q i‖ ≤ ∑ j, ‖q j‖ := Finset.single_le_sum (fun j _ => norm_nonneg (q j)) (Finset.mem_univ i)
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) m
  rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ hp]
  linarith

theorem linearIndependent_castSucc_of_relation_const (n h : ℕ) (x : Fin (n + 1) → Fin h → ℤ_[p])
    (hx : ∀ s : Fin (n + 1) → ℤ_[p], ∑ i, s i • x i = 0 → ∀ i j, s i = s j) :
    LinearIndependent ℚ_[p] (fun (j : Fin n) (k : Fin h) => ((x j.castSucc k : ℤ_[p]) : ℚ_[p])) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  obtain ⟨m, hm⟩ := exists_norm_prime_pow_mul_le_one (p := p) g
  let c : Fin n → ℤ_[p] := fun j => ⟨(p : ℚ_[p]) ^ m * g j, hm j⟩
  have hc : ∀ j, (c j : ℚ_[p]) = (p : ℚ_[p]) ^ m * g j := fun j => rfl
  let s : Fin (n + 1) → ℤ_[p] := Fin.snoc (α := fun _ => ℤ_[p]) c 0
  have hs : ∑ i, s i • x i = 0 := by
    funext k
    rw [Pi.zero_apply, ← PadicInt.coe_eq_zero]
    have := congrFun hg k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [s, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
    rw [PadicInt.coe_sum]
    simp only [PadicInt.coe_mul, hc, mul_assoc, ← Finset.mul_sum, this, mul_zero]
  have h1 := hx s hs j.castSucc (Fin.last n)
  have h2 : (p : ℚ_[p]) ^ m * g j = 0 := by
    have := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) h1
    simp only [s, Fin.snoc_castSucc, Fin.snoc_last] at this
    simpa [hc] using this
  exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem exists_dual_family_of_linearIndependent {K : Type} [Field K] {n h : ℕ} (v : Fin n → Fin h → K) (hv : LinearIndependent K v) :
    ∃ w : Fin n → Fin h → K, ∀ i j, w i ⬝ᵥ v j = if i = j then 1 else 0 := by
  have hex : ∀ i, ∃ g : (Fin h → K) →ₗ[K] K,
      g.comp (Submodule.span K (Set.range v)).subtype = (Basis.span hv).coord i :=
    fun i => LinearMap.exists_extend _
  choose g hg using hex
  refine ⟨fun i k => g i (fun l => if k = l then 1 else 0), fun i j => ?_⟩
  have h1 : g i (v j) = if i = j then 1 else 0 := by
    have := LinearMap.congr_fun (hg i) (Basis.span hv j)
    rw [Basis.coord_apply, Basis.repr_self] at this
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply] at this
    rw [this, Finsupp.single_apply]
    simp [eq_comm]
  rw [← h1]
  conv_rhs => rw [LinearMap.pi_apply_eq_sum_univ (g i) (v j)]
  simp [dotProduct, mul_comm]

theorem exists_pow_dotProduct_eq_of_sum_zero (n h : ℕ) (x : Fin (n + 1) → Fin h → ℤ_[p]) (h0 : ∑ i, x i = 0)
    (hx : ∀ s : Fin (n + 1) → ℤ_[p], ∑ i, s i • x i = 0 → ∀ i j, s i = s j) :
    ∃ m : ℕ, ∀ t : Fin (n + 1) → ℤ_[p], ∑ i, t i = 0 → ∃ l : Fin h → ℤ_[p], ∀ i, l ⬝ᵥ x i = (p : ℤ_[p]) ^ m * t i := by
  obtain ⟨w, hw⟩ := exists_dual_family_of_linearIndependent _ (linearIndependent_castSucc_of_relation_const n h x hx)
  obtain ⟨m, hm⟩ := exists_norm_prime_pow_mul_le_one (p := p) (fun ik : Fin n × Fin h => w ik.1 ik.2)
  let u : Fin n → Fin h → ℤ_[p] := fun i k => ⟨(p : ℚ_[p]) ^ m * w i k, hm (i, k)⟩
  refine ⟨m, fun t ht => ⟨∑ i, t i.castSucc • u i, ?_⟩⟩
  have key : ∀ j : Fin n, (∑ i, t i.castSucc • u i) ⬝ᵥ x j.castSucc = (p : ℤ_[p]) ^ m * t j.castSucc := by
    intro j
    apply Subtype.ext
    have hwj := fun i => hw i j
    simp only [dotProduct] at hwj
    have e1 : ∀ k, (((∑ i, t i.castSucc • u i) k : ℤ_[p]) : ℚ_[p]) =
        ∑ i, (t i.castSucc : ℚ_[p]) * ((p : ℚ_[p]) ^ m * w i k) := by
      intro k
      rw [Finset.sum_apply, PadicInt.coe_sum]
      rfl
    show (((∑ i, t i.castSucc • u i) ⬝ᵥ x j.castSucc : ℤ_[p]) : ℚ_[p]) = (((p : ℤ_[p]) ^ m * t j.castSucc : ℤ_[p]) : ℚ_[p])
    rw [dotProduct, PadicInt.coe_sum]
    simp only [PadicInt.coe_mul, e1, PadicInt.coe_pow, PadicInt.coe_natCast]
    calc ∑ k, (∑ i, (t i.castSucc : ℚ_[p]) * ((p : ℚ_[p]) ^ m * w i k)) * (x j.castSucc k : ℚ_[p])
        = (p : ℚ_[p]) ^ m * ∑ i, (t i.castSucc : ℚ_[p]) * ∑ k, w i k * (x j.castSucc k : ℚ_[p]) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
      _ = (p : ℚ_[p]) ^ m * t j.castSucc := by simp [hwj]
  intro i
  refine Fin.lastCases ?_ (fun j => key j) i
  have hl : x (Fin.last n) = -∑ j : Fin n, x j.castSucc := by
    rw [Fin.sum_univ_castSucc] at h0; exact eq_neg_of_add_eq_zero_right h0
  have htl : t (Fin.last n) = -∑ j : Fin n, t j.castSucc := by
    rw [Fin.sum_univ_castSucc] at ht; exact eq_neg_of_add_eq_zero_right ht
  rw [hl, htl, dotProduct_neg, dotProduct_sum, Finset.sum_congr rfl (fun j _ => key j), ← Finset.mul_sum, mul_neg]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.GenusZeroLemmas
