import Gln.AutomorphicForms.GeneralLinear.Proofs.Round.Part05

open NumberField IsDedekindDomain RamanujanSelberg
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.Round
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Rq

namespace RoundPart10
variable {k : Type} [Field k] [NumberField k]

lemma val_le {v : Pl k} {a : 𝓞 k} {n : ℤ} (h : a ∈ v.asIdeal ^ n.toNat) :
    v.valuation k (a : k) ≤ WithZero.exp (-n) := by
  have := (v.intValuation_le_pow_iff_mem a n.toNat).2 h
  rw [← v.valuation_of_algebraMap (K := k)] at this
  exact this.trans (WithZero.exp_le_exp.2 (by omega))

lemma val_div_le {v : Pl k} {x d : k} {n : ℤ} (hd : d ≠ 0)
    (h : v.valuation k x ≤ WithZero.exp (-(n + od v d))) : v.valuation k (x / d) ≤ WithZero.exp (-n) := by
  have h0 : v.valuation k d ≠ 0 := (map_ne_zero _).2 hd
  rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 h0), ← WithZero.exp_log h0, ← WithZero.exp_add]
  refine h.trans_eq ?_
  congr 1; unfold od; ring

lemma approx (S : Finset (Pl k)) (t : Pl k → k) (n : Pl k → ℤ) :
    ∃ y : k, ∀ v ∈ S, v.valuation k (y - t v) ≤ WithZero.exp (-n v) := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 k)) S t
  have hd0 : ((d : 𝓞 k) : k) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.coe_ne_zero d)
  choose a ha using hd
  obtain ⟨z, hz⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S) (fun v => v.asIdeal)
    (fun v => (n v + od v ((d : 𝓞 k) : k)).toNat) (fun v _ => v.prime)
    (fun v _ w _ h e => h (HeightOneSpectrum.ext e)) (fun v => a v.1 v.2)
  refine ⟨(z : k) / (d : 𝓞 k), fun v hv => ?_⟩
  have e : (z : k) / (d : 𝓞 k) - t v = ((z - a v hv : 𝓞 k) : k) / (d : 𝓞 k) := by
    have h : ((a v hv : 𝓞 k) : k) = (d : 𝓞 k) * t v := by
      have := ha v hv
      rwa [Algebra.smul_def] at this
    rw [show ((z - a v hv : 𝓞 k) : k) = (z : k) - (a v hv : k) from map_sub (algebraMap (𝓞 k) k) _ _, h]
    field_simp
  rw [e]
  exact val_div_le hd0 (val_le (hz v hv))

lemma wa (S : Finset (Pl k)) (t : Pl k → k) (n : Pl k → ℤ) (B : ℝ) :
    ∃ x : k, x ≠ 0 ∧ (∀ v ∈ S, v.valuation k (x - t v) ≤ WithZero.exp (-n v)) ∧
      ∀ φ : k →+* ℝ, B < φ x := by
  obtain ⟨y, hy⟩ := approx S t n
  set I : Ideal (𝓞 k) := ∏ v ∈ S, v.asIdeal ^ (n v).toNat
  have hI : I ≠ ⊥ := Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ v.ne_bot
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, N ≠ 0 ∧ (N : 𝓞 k) ∈ I :=
    ⟨_, fun h => hI (Ideal.absNorm_eq_zero_iff.1 h), Ideal.absNorm_mem I⟩
  have hv : ∀ m : ℕ, ∀ v ∈ S, v.valuation k (y + m * N - t v) ≤ WithZero.exp (-n v) := by
    intro m v hv
    have h1 : ((m : 𝓞 k) * N) ∈ v.asIdeal ^ (n v).toNat :=
      Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hv) (I.mul_mem_left _ hN)
    have h2 : v.valuation k ((m : k) * N) ≤ WithZero.exp (-n v) := by simpa using val_le h1
    rw [add_sub_right_comm]
    exact Valuation.map_add_le _ (hy v hv) h2
  obtain ⟨C, hC⟩ := (Set.finite_range fun φ : k →+* ℝ => B - φ y).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_gt C
  have hr : ∀ m : ℕ, M ≤ m → ∀ φ : k →+* ℝ, B < φ (y + m * N) := by
    intro m hm φ
    have h1 : B - φ y ≤ C := hC ⟨φ, rfl⟩
    have h2 : (M : ℝ) ≤ m * N := by
      exact_mod_cast hm.trans (Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hN0))
    rw [map_add, map_mul, map_natCast, map_natCast]
    linarith
  by_cases h : y + M * N = 0
  · refine ⟨_, fun h' => ?_, hv (M + 1), hr (M + 1) M.le_succ⟩
    push_cast at h'
    exact (Nat.cast_ne_zero (R := k)).2 hN0 (by linear_combination h' - h)
  · exact ⟨_, h, hv M, hr M le_rfl⟩

lemma round_lemma1 {ξ : k} (h : ξ ≠ 0) : {v : Pl k | od v ξ ≠ 0}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 k) ξ).union
    (HeightOneSpectrum.Support.finite (𝓞 k) ξ⁻¹)).subset fun v hv => ?_
  have h1 : v.valuation k ξ ≠ 1 := fun e => hv (by simp [od, e])
  rcases h1.lt_or_gt with h2 | h2
  · right
    show 1 < v.valuation k ξ⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((map_ne_zero _).2 h))).2 h2
  · exact Or.inl h2

lemma sg_mul {α β : 𝓞 k} {v : Pl k} (h : α * β ∉ v.asIdeal) : sg (α * β) v = sg α v * sg β v := by
  have := v.isMaximal
  let := Ideal.Quotient.field v.asIdeal
  have := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let := Fintype.ofFinite (𝓞 k ⧸ v.asIdeal)
  have key : ∀ a ∉ v.asIdeal,
      sg a v = (quadraticChar (𝓞 k ⧸ v.asIdeal) (Ideal.Quotient.mk v.asIdeal a) : ℤ) := by
    intro a ha
    have h0 : Ideal.Quotient.mk v.asIdeal a ≠ 0 := fun e => ha (Ideal.Quotient.eq_zero_iff_mem.1 e)
    have hs : (∃ x : 𝓞 k, x ^ 2 - a ∈ v.asIdeal) ↔ IsSquare (Ideal.Quotient.mk v.asIdeal a) := by
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨Ideal.Quotient.mk _ x, by rw [← Ideal.Quotient.eq.2 hx, sq, map_mul]⟩
      · rintro ⟨x, hx⟩
        obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
        exact ⟨x, Ideal.Quotient.eq.1 (by rw [hx, sq, map_mul])⟩
    unfold sg
    split_ifs with c
    · rw [(quadraticChar_one_iff_isSquare h0).2 (hs.1 c)]; simp
    · rw [quadraticChar_neg_one_iff_not_isSquare.2 (fun e => c (hs.2 e))]; simp
  rw [key _ h, key α fun e => h (Ideal.mul_mem_right _ _ e), key β fun e => h (Ideal.mul_mem_left _ _ e),
    map_mul, map_mul, Int.cast_mul]

end RoundPart10
open RoundPart10

theorem round_lemma3 : RoundDef2 := fun _ _ _ S t n B => wa S t (fun _ => n) B

theorem l_inter (hm : L_mul) : L_inter := by
  rintro k _ _ α S T ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b, fun ξ h0 hp hξ => ?_⟩
  obtain ⟨c, hc0, hc, hcp⟩ := wa (S ∪ T) (fun v => if v ∈ T then ξ else 1)
    (fun v => if v ∈ T then (a + b : ℕ) + od v ξ else (a + b : ℕ)) 0
  have hT : ∀ v ∈ T, v.valuation k (c / ξ - 1) ≤ WithZero.exp (-((a + b : ℕ) : ℤ)) := by
    intro v hv
    have := hc v (Finset.mem_union_right _ hv)
    simp only [ite_eq_left hv] at this
    rw [div_sub_one h0]
    exact val_div_le h0 this
  have hS : ∀ v ∈ S, v.valuation k (c - 1) ≤ WithZero.exp (-((a + b : ℕ) : ℤ)) := by
    intro v hv
    by_cases hv' : v ∈ T
    · have h1 := hξ v (Finset.mem_inter.2 ⟨hv, hv'⟩)
      have h2 : v.valuation k (ξ - 1) ≤ 1 :=
        h1.trans (WithZero.exp_zero (M := ℤ) ▸ WithZero.exp_le_exp.2 (by omega))
      rw [show c - 1 = (c / ξ - 1) * (ξ - 1) + (c / ξ - 1) + (ξ - 1) by field_simp; ring]
      refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ (hT v hv')) h1
      rw [map_mul]
      exact (mul_le_of_le_one_right' h2).trans (hT v hv')
    · simpa only [ite_eq_right hv'] using hc v (Finset.mem_union_left _ hv)
  have e1 := ha c hc0 hcp fun v hv => (hS v hv).trans (WithZero.exp_le_exp.2 (by omega))
  have e2 := hb (c / ξ) (div_ne_zero hc0 h0) (fun φ => by rw [map_div₀]; exact div_pos (hcp φ) (hp φ))
    fun v hv => (hT v hv).trans (WithZero.exp_le_exp.2 (by omega))
  have e3 := hm k α (c / ξ) ξ (div_ne_zero hc0 h0) h0
  rw [div_mul_cancel₀ _ h0, e1, e2, one_mul] at e3
  exact e3.symm

theorem l_prod : L_prod := by
  rintro k _ _ α β S hS ⟨a, ha⟩ ⟨b, hb⟩
  refine ⟨a + b + 1, fun ξ h0 hp hξ => ?_⟩
  have e1 := ha ξ h0 hp fun v hv => (hξ v hv).trans (WithZero.exp_le_exp.2 (by omega))
  have e2 := hb ξ h0 hp fun v hv => (hξ v hv).trans (WithZero.exp_le_exp.2 (by omega))
  have hf : ∀ γ : 𝓞 k, (Function.mulSupport fun v : Pl k => sg γ v ^ od v ξ).Finite := fun γ =>
    (round_lemma1 h0).subset fun v hv e => hv (by simp only [e, zpow_zero])
  have e3 : fa (α * β) ξ = fa α ξ * fa β ξ := by
    unfold fa
    rw [← finprod_mul_distrib (hf α) (hf β)]
    refine finprod_congr fun v => ?_
    by_cases hv : v ∈ S
    · have h1 : v.valuation k (ξ - 1) < 1 :=
        (hξ v hv).trans_lt (WithZero.exp_zero (M := ℤ) ▸ WithZero.exp_lt_exp.2 (by omega))
      have h2 := (v.valuation k).map_one_add_of_lt h1
      rw [add_sub_cancel] at h2
      simp [od, h2]
    · rw [sg_mul (hS v hv), mul_zpow]
  rw [e1, e2, mul_one] at e3
  exact e3.symm

end GeneralLinearForms.Proofs₂.Round
