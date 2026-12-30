import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part03

noncomputable section
namespace MumfordTateTateForms.LG

open MvPolynomial Finset

section Tower
variable {V : Type}

def PartsDef17 (B : ℕ) (v : Option V) : MvPolynomial (V ⊕ Option V × Fin B) ℤ :=
  v.elim (C 2) fun a => X (Sum.inl a)

def PartsDef19 (B : ℕ) (v : Option V) : ℕ → MvPolynomial (V ⊕ Option V × Fin B) ℤ
  | 0 => PartsDef17 B v
  | t + 1 => if h : t < B then X (Sum.inr (v, ⟨t, h⟩)) else 0

def PartsDef12 (j B κ : ℕ) (v : Option V) : ℕ → MvPolynomial (V ⊕ Option V × Fin B) ℤ
  | 0 => PartsDef17 B v
  | t + 1 => ∑ i ∈ range j, C (κ.choose i : ℤ) * PartsDef19 B v t ^ (κ - i) *
      (PartsDef12 j B κ v t - PartsDef19 B v t) ^ i

def PartsDef15 (j B κ : ℕ) (v : Option V) (e : ℕ) : MvPolynomial (V ⊕ Option V × Fin B) ℤ :=
  ∏ t ∈ range (B + 1), PartsDef12 j B κ v t ^ (e / κ ^ t % κ)

def PartsDef14 (j B κ : ℕ) (V : Type) (c : ℤ) : MvPolynomial (V ⊕ Option V × Fin B) ℤ :=
  C c.sign * ∑ t ∈ range (κ ^ B + 1), C ((c.natAbs / 2 ^ t % 2 : ℕ) : ℤ) * PartsDef15 j B κ (none : Option V) t

def PartsDef13 (j B κ : ℕ) [Fintype V] (F : MvPolynomial V ℤ) : MvPolynomial (V ⊕ Option V × Fin B) ℤ :=
  ∑ μ ∈ F.support, PartsDef14 j B κ V (F.coeff μ) * ∏ v, PartsDef15 j B κ (some v) (μ v)

theorem parts_lemma22 (B : ℕ) (v : Option V) : PartsDef16 (PartsDef17 B v) 1 1 := by
  cases v with
  | none => exact parts_lemma23 (by omega) le_rfl (parts_lemma18 (by norm_num))
  | some a => exact parts_lemma23 le_rfl (by omega) (parts_lemma20 _)

theorem parts_lemma26 (B : ℕ) (v : Option V) : ∀ t, PartsDef16 (PartsDef19 B v t) 1 1
  | 0 => parts_lemma22 B v
  | t + 1 => by
    rw [PartsDef19]
    split_ifs
    · exact parts_lemma23 le_rfl (by omega) (parts_lemma20 _)
    · exact parts_lemma23 (by omega) (by omega) parts_lemma32

theorem parts_lemma17 (j B κ : ℕ) (v : Option V) :
    ∀ t, PartsDef16 (PartsDef12 j B κ v t) ((2 * j + 2) ^ t * (κ + 2)) ((2 * j + 2) ^ t * (κ + 2))
  | 0 => parts_lemma23 (by rw [pow_zero, one_mul]; omega) (by rw [pow_zero, one_mul]; omega) (parts_lemma22 B v)
  | t + 1 => by
    have ih := parts_lemma17 j B κ v t
    set Y := (2 * j + 2) ^ t * (κ + 2) with hY
    have hY2 : κ + 2 ≤ Y := Nat.le_mul_of_pos_left _ (Nat.pow_pos (n := t) (by omega))
    have hterm : ∀ i ∈ range j, PartsDef16 (C (κ.choose i : ℤ) * PartsDef19 B v t ^ (κ - i) *
        (PartsDef12 j B κ v t - PartsDef19 B v t) ^ i) (κ + j * (Y + 1)) (2 * κ + j * (Y + 1)) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hc : PartsDef16 (C (κ.choose i : ℤ) : MvPolynomial (V ⊕ Option V × Fin B) ℤ) 0 κ :=
        parts_lemma18 (by rw [Int.natAbs_natCast]; exact Nat.choose_le_two_pow κ i)
      have ho : PartsDef16 (PartsDef19 B v t ^ (κ - i)) κ κ :=
        parts_lemma23 (by omega) (by omega) (parts_lemma28 (parts_lemma26 B v t) (κ - i))
      have hd : PartsDef16 (PartsDef12 j B κ v t - PartsDef19 B v t) (Y + 1) (Y + 1) :=
        parts_lemma23 (by omega) (by omega) (parts_lemma30 ih (parts_lemma26 B v t))
      have hp : PartsDef16 ((PartsDef12 j B κ v t - PartsDef19 B v t) ^ i) (j * (Y + 1)) (j * (Y + 1)) :=
        parts_lemma23 (Nat.mul_le_mul hi.le le_rfl) (Nat.mul_le_mul hi.le le_rfl) (parts_lemma28 hd i)
      exact parts_lemma23 (by omega) (by omega) (parts_lemma24 (parts_lemma24 hc ho) hp)
    have hs := parts_lemma31 (range j) _ (r := j) (by rw [Finset.card_range]; exact (Nat.lt_two_pow_self).le) hterm
    rw [PartsDef12]
    refine parts_lemma23 ?_ ?_ hs
    · rw [pow_succ]; nlinarith
    · rw [pow_succ]; nlinarith

theorem parts_lemma19 (j B κ : ℕ) (hκ : 0 < κ) (v : Option V) (e : ℕ) :
    PartsDef16 (PartsDef15 j B κ v e) ((B + 1) * (κ * ((2 * j + 2) ^ B * (κ + 2))))
      ((B + 1) * (κ * ((2 * j + 2) ^ B * (κ + 2)))) := by
  unfold PartsDef15
  have := parts_lemma29 (range (B + 1)) (fun t => PartsDef12 j B κ v t ^ (e / κ ^ t % κ))
    (d := κ * ((2 * j + 2) ^ B * (κ + 2))) (m := κ * ((2 * j + 2) ^ B * (κ + 2))) (fun t ht => by
      rw [Finset.mem_range] at ht
      have hb : (2 * j + 2) ^ t * (κ + 2) ≤ (2 * j + 2) ^ B * (κ + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) le_rfl
      have hdig : e / κ ^ t % κ ≤ κ := (Nat.mod_lt _ hκ).le
      exact parts_lemma23 (Nat.mul_le_mul hdig hb) (Nat.mul_le_mul hdig hb)
        (parts_lemma28 (parts_lemma17 j B κ v t) _))
  rwa [Finset.card_range] at this

end Tower

section Eval
variable {V : Type} {R : Type*} [CommRing R]

theorem parts_lemma47 {σ : Type*} (ψ : MvPolynomial σ ℤ →+* R) (c : ℤ) : ψ (C c) = c := by
  have := eq_intCast (ψ.comp (C : ℤ →+* MvPolynomial σ ℤ)) c
  simpa using this

theorem parts_lemma46 (j B κ : ℕ) (v : Option V) (ψ : MvPolynomial (V ⊕ Option V × Fin B) ℤ →+* R) (G : R)
    (h0 : ψ (PartsDef17 B v) = G) (hs : ∀ t < B, (G ^ κ ^ t - ψ (PartsDef19 B v t)) ^ j = 0) :
    ∀ t ≤ B, ψ (PartsDef12 j B κ v t) = G ^ κ ^ t
  | 0, _ => by simp [PartsDef12, h0]
  | t + 1, ht => by
    have ih := parts_lemma46 j B κ v ψ G h0 hs t (by omega)
    have hx : ψ (PartsDef19 B v t) + (G ^ κ ^ t - ψ (PartsDef19 B v t)) = G ^ κ ^ t := by ring
    rw [PartsDef12, map_sum, pow_succ, pow_mul, ← hx, parts_lemma44 _ _ j κ (hs t (by omega))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul, map_pow, map_pow, map_sub, ih, parts_lemma47, Int.cast_natCast]

theorem parts_lemma49 (j B κ : ℕ) (hκ : 0 < κ) (v : Option V) (ψ : MvPolynomial (V ⊕ Option V × Fin B) ℤ →+* R)
    (G : R) (hA : ∀ t ≤ B, ψ (PartsDef12 j B κ v t) = G ^ κ ^ t) (e : ℕ) (he : e < κ ^ (B + 1)) :
    ψ (PartsDef15 j B κ v e) = G ^ e := by
  unfold PartsDef15
  rw [map_prod]
  calc ∏ t ∈ range (B + 1), ψ (PartsDef12 j B κ v t ^ (e / κ ^ t % κ))
      = ∏ t ∈ range (B + 1), G ^ (κ ^ t * (e / κ ^ t % κ)) := by
        refine Finset.prod_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht
        rw [map_pow, hA t (by omega), pow_mul]
    _ = G ^ e := by rw [Finset.prod_pow_eq_pow_sum, LGETw_digits κ hκ (B + 1) e he]

theorem parts_lemma48 (j B κ : ℕ) (hκ : 2 ≤ κ) (ψ : MvPolynomial (V ⊕ Option V × Fin B) ℤ →+* R)
    (hA : ∀ t ≤ B, ψ (PartsDef12 j B κ (none : Option V) t) = 2 ^ κ ^ t) (c : ℤ)
    (hc : c.natAbs < 2 ^ (κ ^ B + 1)) : ψ (PartsDef14 j B κ V c) = c := by
  have hlt : κ ^ B < κ ^ (B + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
  unfold PartsDef14
  rw [map_mul, map_sum, parts_lemma47]
  have hsum : ∑ t ∈ range (κ ^ B + 1), ψ (C ((c.natAbs / 2 ^ t % 2 : ℕ) : ℤ) * PartsDef15 j B κ (none : Option V) t)
      = ((c.natAbs : ℕ) : R) := by
    conv_rhs => rw [← LGETw_digits 2 (by norm_num) (κ ^ B + 1) c.natAbs hc]
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    rw [map_mul, parts_lemma47, parts_lemma49 j B κ (by omega) none ψ 2 hA t (by omega), Int.cast_natCast,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  rw [hsum, show ((c.natAbs : ℕ) : R) = ((c.natAbs : ℤ) : R) from (Int.cast_natCast _).symm,
    ← Int.cast_mul, Int.sign_mul_natAbs]

end Eval

theorem towerStmt : ApproximatingTowers := by
  intro j B V _
  obtain ⟨K0, hK0⟩ := parts_lemma35 ((2 * j + 2) ^ B) B (Fintype.card V)
  filter_upwards [Filter.eventually_ge_atTop K0] with κ hκ
  obtain ⟨hκ2, norms_le_uniformBound⟩ := hK0 κ hκ
  intro F hF
  set Q := (B + 1) * (κ * ((2 * j + 2) ^ B * (κ + 2))) with hQ
  have hcard : F.support.card ≤ 2 ^ ((κ * B + 1) * Fintype.card V) := by
    refine (parts_lemma33 F (κ ^ B) hF.1).trans ?_
    rw [pow_mul]; exact Nat.pow_le_pow_left (parts_lemma45 κ B) _
  have hK : ∀ c : ℤ, PartsDef16 (PartsDef14 j B κ V c) Q (Q + (κ * B + 1)) := by
    intro c
    have hs := parts_lemma31 (range (κ ^ B + 1)) (fun t => C ((c.natAbs / 2 ^ t % 2 : ℕ) : ℤ) *
      PartsDef15 j B κ (none : Option V) t) (d := Q) (m := Q) (r := κ * B + 1)
      (by rw [Finset.card_range]; exact parts_lemma45 κ B) (fun t _ => by
        have hb : PartsDef16 (C ((c.natAbs / 2 ^ t % 2 : ℕ) : ℤ) : MvPolynomial (V ⊕ Option V × Fin B) ℤ) 0 0 :=
          parts_lemma18 (by rw [Int.natAbs_natCast]; have := Nat.mod_lt (c.natAbs / 2 ^ t) (by norm_num : 0 < 2); simp; omega)
        simpa using parts_lemma24 hb (parts_lemma19 j B κ (by omega) none t))
    have hsg : PartsDef16 (C c.sign : MvPolynomial (V ⊕ Option V × Fin B) ℤ) 0 0 :=
      parts_lemma18 (by rcases Int.sign_trichotomy c with h | h | h <;> simp [h])
    have h2 := parts_lemma24 hsg hs
    rw [zero_add, zero_add] at h2
    exact h2
  have hT : ∀ μ ∈ F.support, PartsDef16 (PartsDef14 j B κ V (F.coeff μ) * ∏ v, PartsDef15 j B κ (some v) (μ v))
      (Q + Fintype.card V * Q) (Q + (κ * B + 1) + Fintype.card V * Q) := by
    intro μ _
    have hp := parts_lemma29 (Finset.univ : Finset V) (fun v => PartsDef15 j B κ (some v) (μ v)) (d := Q) (m := Q)
      (fun v _ => parts_lemma19 j B κ (by omega) (some v) (μ v))
    rw [Finset.card_univ] at hp
    exact parts_lemma24 (hK _) hp
  have hSz := parts_lemma31 F.support _ hcard hT
  have e : (Q + (κ * B + 1)) * (Fintype.card V + 1) =
      (Q + Fintype.card V * Q) + ((κ * B + 1) + (κ * B + 1) * Fintype.card V) := by ring
  rw [e] at norms_le_uniformBound
  refine ⟨PartsDef13 j B κ F, ⟨hSz.1.trans ?_, fun μ => ?_⟩, ?_⟩
  · exact le_trans (Nat.le_add_right _ _) norms_le_uniformBound
  · have h1 := (parts_lemma34 (PartsDef13 j B κ F) μ).trans hSz.2
    have h2 : 2 ^ (Q + (κ * B + 1) + Fintype.card V * Q + (κ * B + 1) * Fintype.card V) ≤ 2 ^ κ ^ 3 :=
      Nat.pow_le_pow_right (by norm_num) (by linarith)
    have h3 : ((PartsDef13 j B κ F).coeff μ).natAbs ≤ 2 ^ κ ^ 3 := h1.trans h2
    rw [← Int.natCast_natAbs]
    exact_mod_cast h3
  · intro A _ 𝔪 w o ho
    refine Ideal.Quotient.eq.1 ?_
    set ψ : MvPolynomial (V ⊕ Option V × Fin B) ℤ →+* A ⧸ 𝔪 ^ j :=
      (Ideal.Quotient.mk (𝔪 ^ j)).comp (MvPolynomial.aeval (Sum.elim w o)).toRingHom with hψ
    have hAll : ∀ v : Option V, ∀ t ≤ B, ψ (PartsDef12 j B κ v t) =
        (Ideal.Quotient.mk (𝔪 ^ j)) (v.elim 2 w) ^ κ ^ t := by
      intro v
      refine parts_lemma46 j B κ v ψ _ (by cases v <;> simp [hψ, PartsDef17]) fun t ht => ?_
      obtain ⟨z, hz, hm⟩ : ∃ z : A, ψ (PartsDef19 B v t) = Ideal.Quotient.mk (𝔪 ^ j) z ∧
          v.elim 2 w ^ κ ^ t - z ∈ 𝔪 := by
        cases t with
        | zero => exact ⟨v.elim 2 w, by cases v <;> simp [hψ, PartsDef19, PartsDef17], by simp⟩
        | succ s =>
          have hsB : s < B := by omega
          refine ⟨o (v, ⟨s, hsB⟩), by simp [hψ, PartsDef19, hsB], ?_⟩
          have := 𝔪.neg_mem (ho v ⟨s, hsB⟩)
          rwa [neg_sub] at this
      rw [hz, ← map_pow, ← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hm j
    have hnone : ∀ t ≤ B, ψ (PartsDef12 j B κ (none : Option V) t) = 2 ^ κ ^ t := by
      intro t ht
      rw [hAll none t ht]
      show (Ideal.Quotient.mk (𝔪 ^ j)) (2 : A) ^ κ ^ t = 2 ^ κ ^ t
      rw [map_ofNat]
    show ψ (PartsDef13 j B κ F) = Ideal.Quotient.mk (𝔪 ^ j) (MvPolynomial.aeval w F)
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', map_sum, PartsDef13, map_sum]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμB : ∀ v, μ v < κ ^ (B + 1) := fun v =>
      ((parts_lemma36 μ v).trans ((MvPolynomial.le_totalDegree hμ).trans hF.1)).trans_lt
        (Nat.pow_lt_pow_right (by omega) (by omega))
    have hcμ : (F.coeff μ).natAbs < 2 ^ (κ ^ B + 1) := by
      have h1 : (((F.coeff μ).natAbs : ℕ) : ℤ) ≤ 2 ^ κ ^ B := by rw [Int.natCast_natAbs]; exact hF.2 μ
      have h2 : (F.coeff μ).natAbs ≤ 2 ^ κ ^ B := by exact_mod_cast h1
      have h3 : 1 ≤ 2 ^ κ ^ B := Nat.one_le_two_pow
      rw [pow_succ]; omega
    rw [map_mul, map_mul, parts_lemma48 j B κ hκ2 ψ hnone _ hcμ, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [parts_lemma49 j B κ (by omega) (some v) ψ _ (hAll (some v)) (μ v) (hμB v), map_pow]
    rfl

end MumfordTateTateForms.LG
