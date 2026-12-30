import Gln.AnabelianGeometry.Foundations.PadicGroups.Logarithm.BinomialEstimate

namespace PadicSections
namespace G
namespace Hzk
namespace PadicDivisibilityCompleteness

variable {p : ℕ} [hp : Fact p.Prime]

theorem padicInt_smodEq_iff_pow_dvd_sub (x y : ℤ_[p]) (m : ℕ) :
    x ≡ y [SMOD ((IsLocalRing.maximalIdeal ℤ_[p]) ^ m • ⊤ : Submodule ℤ_[p] ℤ_[p])] ↔
      (p : ℤ_[p]) ^ m ∣ x - y := by
  simp only [← Ideal.one_eq_top, smul_eq_mul, mul_one, SModEq.sub_mem, PadicInt.maximalIdeal_eq_span_p,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton]

theorem padicInt_pow_dvd_add_sub_telescope (a : ℕ → ℤ_[p]) (e : ℕ) (h : ∀ j, (p : ℤ_[p]) ^ (j + e) ∣ a (j + 1) - a j) :
    ∀ j n, (p : ℤ_[p]) ^ (j + e) ∣ a (j + n) - a j := by
  intro j n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h (j + n)
    have h2 : (p : ℤ_[p]) ^ (j + e) ∣ (p : ℤ_[p]) ^ (j + n + e) := pow_dvd_pow _ (by omega)
    have : a (j + (n + 1)) - a j = (a (j + n + 1) - a (j + n)) + (a (j + n) - a j) := by
      rw [← add_assoc]; ring
    rw [this]; exact dvd_add (h2.trans h1) ih

theorem padicInt_exists_limit_of_pow_dvd_succ_sub (a : ℕ → ℤ_[p]) (e : ℕ) (h : ∀ j, (p : ℤ_[p]) ^ (j + e) ∣ a (j + 1) - a j) :
    ∃ l : ℤ_[p], ∀ j, (p : ℤ_[p]) ^ (j + e) ∣ l - a j := by
  have tele := padicInt_pow_dvd_add_sub_telescope a e h
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := IsLocalRing.maximalIdeal ℤ_[p]) (fun n => a (n + e))
    (by
      intro m n hmn
      rw [padicInt_smodEq_iff_pow_dvd_sub]
      have := tele (m + e) (n - m)
      rw [show m + e + (n - m) = n + e by omega] at this
      rw [← neg_sub, dvd_neg]
      exact (pow_dvd_pow _ (by omega)).trans this)
  refine ⟨L, fun j => ?_⟩
  have h1 := (padicInt_smodEq_iff_pow_dvd_sub _ _ (j + e)).1 (hL (j + e))
  have h2 := tele j (e + e)
  rw [show j + (e + e) = j + e + e by omega] at h2
  have : L - a j = -(a (j + e + e) - L) + (a (j + e + e) - a j) := by ring
  rw [this]; exact dvd_add (dvd_neg.2 h1) h2

theorem padicInt_eq_zero_of_pow_dvd_all (a : ℤ_[p]) (h : ∀ k, (p : ℤ_[p]) ^ k ∣ a) : a = 0 := by
  by_contra ha
  have := (PadicInt.mem_span_pow_iff_le_valuation a ha (a.valuation + 1)).1
    (Ideal.mem_span_singleton.2 (h _))
  omega

variable {AA : Type} [Ring AA] [Algebra ℤ_[p] AA] [Module.Free ℤ_[p] AA] [Module.Finite ℤ_[p] AA]

theorem iff_coord {k : ℕ} {Y : AA} : IsDivisibleByPrimePow p k Y ↔
    ∀ i, (p : ℤ_[p]) ^ k ∣ (Module.Free.chooseBasis ℤ_[p] AA).equivFun Y i := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  constructor
  · rintro ⟨y, rfl⟩ i
    rw [map_smul, Pi.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
  · intro h
    choose d hd using h
    refine ⟨b.equivFun.symm d, ?_⟩
    apply b.equivFun.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    funext i; rw [hd i]; rfl

theorem inter {Y : AA} (h : ∀ k, IsDivisibleByPrimePow p k Y) : Y = 0 := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  apply b.equivFun.injective
  funext i
  rw [map_zero, Pi.zero_apply]
  exact padicInt_eq_zero_of_pow_dvd_all _ (fun k => iff_coord.1 (h k) i)

theorem smul_inj {c : ℤ_[p]} (hc : c ≠ 0) {x y : AA} (h : c • x = c • y) : x = y := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  apply b.equivFun.injective
  funext i
  have := congrFun (congrArg b.equivFun h) i
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hc this

theorem ppow_ne (l : ℕ) : ((p : ℤ_[p]) ^ l) ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)

theorem cancel {l k : ℕ} {Y : AA} (h : IsDivisibleByPrimePow p (l + k) (((p : ℤ_[p]) ^ l) • Y)) : IsDivisibleByPrimePow p k Y := by
  obtain ⟨y, hy⟩ := h
  refine ⟨y, smul_inj (ppow_ne (p := p) l) ?_⟩
  rw [hy, smul_smul, ← pow_add]

theorem complete (X : ℕ → AA) (e : ℕ) (h : ∀ j, IsDivisibleByPrimePow p (j + e) (X (j + 1) - X j)) :
    ∃ L : AA, ∀ j, IsDivisibleByPrimePow p (j + e) (L - X j) := by
  set b := Module.Free.chooseBasis ℤ_[p] AA
  have hc : ∀ i, ∃ l : ℤ_[p], ∀ j, (p : ℤ_[p]) ^ (j + e) ∣ l - b.equivFun (X j) i := by
    intro i
    exact padicInt_exists_limit_of_pow_dvd_succ_sub (fun j => b.equivFun (X j) i) e (fun j => by
      have := iff_coord.1 (h j) i
      simpa [map_sub] using this)
  choose l hl using hc
  refine ⟨b.equivFun.symm l, fun j => iff_coord.2 (fun i => ?_)⟩
  rw [map_sub, LinearEquiv.apply_symm_apply, Pi.sub_apply]
  exact hl i j

end PadicDivisibilityCompleteness
end Hzk
end G
end PadicSections
