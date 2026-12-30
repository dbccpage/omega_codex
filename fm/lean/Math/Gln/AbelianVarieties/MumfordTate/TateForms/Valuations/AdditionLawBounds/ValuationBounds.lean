import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem absoluteValue_sum_le_pow_card_mul {F : Type} [Field F] (v : AbsoluteValue F ℝ) {θ : ℝ} (h1 : 1 ≤ θ)
    (h : ∀ a b, v (a + b) ≤ θ * max (v a) (v b)) {J : Type} (s : Finset J) (f : J → F) {t : ℝ}
    (ht : 0 ≤ t) (hf : ∀ i, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ θ ^ s.card * t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', mul_assoc]
    refine (h _ _).trans (mul_le_mul_of_nonneg_left (max_le ((hf a).trans ?_) ih) (by linarith))
    exact le_mul_of_one_le_left ht (one_le_pow₀ h1)

theorem finite_range_of_periodic {n M : ℕ} (hM : M ≠ 0) {T : Type} (y : (Fin n → ℤ) → T)
    (h : ∀ x l, y (x + M • l) = y x) : (Set.range y).Finite := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  refine ((Set.finite_Icc (0 : Fin n → ℤ) (fun _ => M)).image y).subset ?_
  rintro _ ⟨x, rfl⟩
  refine ⟨fun a => x a % M, ⟨fun a => Int.emod_nonneg _ hM'.ne',
    fun a => (Int.emod_lt_of_pos _ hM').le⟩, ?_⟩
  rw [← h _ (fun a => x a / M)]
  congr 1
  funext a
  simp [Int.emod_add_mul_ediv]

theorem absoluteValue_mul_le_mul {F : Type} [Field F] (v : AbsoluteValue F ℝ) {a b : F} {s t : ℝ}
    (h : v a ≤ s) (k : v b ≤ t) : v (a * b) ≤ s * t := by
  rw [map_mul]
  exact mul_le_mul h k (v.nonneg _) ((v.nonneg _).trans h)

theorem val_bounds (ι : Type) [Fintype ι] : ∃ e : ℕ, ∀ (F : Type) [Field F]
    (v : AbsoluteValue F ℝ) (θ A : ℝ) (n M : ℕ) (y d : (Fin n → ℤ) → ι → F)
    (W : ι → ι → ι → ι → F) (B : ι → ι → ι → ι → ι → ι → F) (Nu : ι → ι → F),
    1 ≤ θ → 1 ≤ A → M ≠ 0 → (∀ a b, v (a + b) ≤ θ * max (v a) (v b)) →
    (∀ i j p q, v (W i j p q) ≤ A) → (∀ i j p q r s, v (B i j p q r s) ≤ A) →
    (∀ i p, v (Nu i p) ≤ A) → (∃ j, 1 ≤ A * v (y 0 j)) → (∀ i, v (d 0 i) ≤ A) →
    (∀ x, ∃ i, y x i ≠ 0) → (∀ x l, y (x + M • l) = y x ∧ d (x + M • l) = d x) →
    (∀ x i j, d x i * y x j - y x i * d x j = ∑ p, ∑ q, W i j p q * (y x p * y x q)) →
    (∀ x i, y x i ^ 4 = ∑ p, Nu i p * y (x + x) p) →
    (∀ x x' i j, y (x + x') i * y (x - x') j
      = ∑ p, ∑ q, ∑ r, ∑ s, B i j p q r s * (y x p * y x q * (y x' r * y x' s))) →
    (∀ x x' i j, 2 * d (x + x') i * y (x - x') j = ∑ p, ∑ q, ∑ r, ∑ s, B i j p q r s *
      ((d x p * y x q + y x p * d x q) * (y x' r * y x' s)
        + y x p * y x q * (d x' r * y x' s + y x' r * d x' s))) →
    ∀ x i, v (y x i) ≤ (θ * A) ^ e ∧ v (2 * M * d x i) ≤ 4 * M * (θ * A) ^ e ∧
      (θ = 1 → v (2 * M * d x i) ≤ A ^ e) := by
  refine ⟨(4 * Fintype.card ι + 2) * 19, ?_⟩
  intro F _ v θ A n M y d W B Nu hθ hA hM hv hW hB hN ⟨j₀, hj₀⟩ _ hnz hper hwr hnull hfe hde
  haveI : Nonempty ι := ⟨j₀⟩
  set c := Fintype.card ι with hc
  have hsum : ∀ (f : ι → F) (t : ℝ), 0 ≤ t → (∀ i, v (f i) ≤ t) → v (∑ i, f i) ≤ θ ^ c * t :=
    fun f t ht hf => absoluteValue_sum_le_pow_card_mul v hθ hv Finset.univ f ht hf
  choose J hJ using fun u : ι → F => Finite.exists_max fun i => v (u i)
  set μ : (Fin n → ℤ) → ℝ := fun x => v (y x (J (y x))) with hμ
  have hle : ∀ x i, v (y x i) ≤ μ x := fun x i => hJ (y x) i
  have hpos : ∀ x, 0 < μ x := fun x => by
    obtain ⟨i, hi⟩ := hnz x
    exact (v.pos hi).trans_le (hle x i)
  have hne : ∀ x, y x (J (y x)) ≠ 0 := fun x => v.pos_iff.1 (hpos x)
  have hfin : (Set.range μ).Finite := finite_range_of_periodic hM μ fun x l => by simp only [hμ, (hper x l).1]
  obtain ⟨_, ⟨x₁, rfl⟩, h₁⟩ := Set.exists_max_image _ id hfin (Set.range_nonempty μ)
  obtain ⟨_, ⟨x₀, rfl⟩, h₀⟩ := Set.exists_min_image _ id hfin (Set.range_nonempty μ)
  have h₁' : ∀ x, μ x ≤ μ x₁ := fun x => h₁ _ ⟨x, rfl⟩
  have h₀' : ∀ x, μ x₀ ≤ μ x := fun x => h₀ _ ⟨x, rfl⟩
  have hθ0 : 0 ≤ θ := by linarith
  have hA0 : 0 ≤ A := by linarith
  rw [pow_mul, pow_mul]
  set G := (θ * A) ^ (4 * c + 2) with hG
  have hGge : ∀ a b : ℕ, a ≤ 4 * c + 2 → b ≤ 4 * c + 2 → θ ^ a * A ^ b ≤ G := fun a b ha hb => by
    rw [hG, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hθ ha) (pow_le_pow_right₀ hA hb) (by positivity)
      (by positivity)
  have hG1 : 1 ≤ G := by simpa using hGge 0 0 (by omega) (by omega)
  have hG0 : 0 < G := by linarith
  have hθG : θ ≤ G := by simpa using hGge 1 0 (by omega) (by omega)
  have hAG : A ≤ G := by simpa using hGge 0 1 (by omega) (by omega)
  have hcG : θ ^ c ≤ G := by simpa using hGge c 0 (by omega) (by omega)
  have hup : μ x₁ ≤ G := by
    have hp := hpos x₁
    have e1 : μ x₁ ^ 4 ≤ θ ^ c * (A * μ x₁) := by
      have : μ x₁ ^ 4 = v (y x₁ (J (y x₁)) ^ 4) := by rw [map_pow]
      rw [this, hnull]
      exact hsum _ _ (by positivity) fun p => absoluteValue_mul_le_mul v (hN _ _) ((hle _ _).trans (h₁' _))
    have e2 : θ ^ c * A ≤ G := by simpa using hGge c 1 (by omega) (by omega)
    have e3 : μ x₁ ^ 3 ≤ G := by
      refine le_trans (le_of_mul_le_mul_right ?_ hp) e2
      calc μ x₁ ^ 3 * μ x₁ = μ x₁ ^ 4 := by ring
        _ ≤ _ := e1
        _ = _ := by ring
    rcases le_total (μ x₁) 1 with h | h
    · linarith
    · exact (le_self_pow₀ h (by norm_num)).trans e3
  have hlow : 1 ≤ G * μ x₀ := by
    have hp := hpos x₀
    have e1 : μ (x₀ + x₀) * v (y 0 j₀)
        ≤ θ ^ c * (θ ^ c * (θ ^ c * (θ ^ c * (A * (μ x₀ * μ x₀ * (μ x₀ * μ x₀)))))) := by
      have := hfe x₀ x₀ (J (y (x₀ + x₀))) j₀
      rw [sub_self] at this
      rw [hμ, ← map_mul, this]
      refine hsum _ _ (by positivity) fun p => hsum _ _ (by positivity) fun q =>
        hsum _ _ (by positivity) fun r => hsum _ _ (by positivity) fun s => ?_
      exact absoluteValue_mul_le_mul v (hB ..) (absoluteValue_mul_le_mul v (absoluteValue_mul_le_mul v (hle _ _) (hle _ _))
        (absoluteValue_mul_le_mul v (hle _ _) (hle _ _)))
    have e2 := hGge (4 * c) 2 (by omega) (by omega)
    have e3 : 1 ≤ G * μ x₀ ^ 3 := by
      refine le_of_mul_le_mul_right ?_ hp
      calc 1 * μ x₀ ≤ (A * v (y 0 j₀)) * μ (x₀ + x₀) :=
            mul_le_mul hj₀ (h₀' _) hp.le (by linarith)
        _ = A * (μ (x₀ + x₀) * v (y 0 j₀)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hA0
        _ = (θ ^ (4 * c) * A ^ 2) * μ x₀ ^ 4 := by ring
        _ ≤ G * μ x₀ ^ 4 := mul_le_mul_of_nonneg_right e2 (by positivity)
        _ = _ := by ring
    rcases le_total (μ x₀) 1 with h | h
    · exact e3.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one hp.le h (by norm_num)) hG0.le)
    · exact one_le_mul_of_one_le_of_one_le hG1 h
  have Sy : ∀ x i, v (y x i) ≤ G ^ 1 := fun x i => by
    rw [pow_one]; exact (hle _ _).trans ((h₁' _).trans hup)
  have Si : ∀ x, v (y x (J (y x)))⁻¹ ≤ G ^ 1 := fun x => by
    rw [pow_one, map_inv₀, inv_le_iff_one_le_mul₀ (hpos x)]
    exact hlow.trans (mul_le_mul_of_nonneg_left (h₀' x) hG0.le)
  have Sm : ∀ {a b : F} {k l : ℕ}, v a ≤ G ^ k → v b ≤ G ^ l → v (a * b) ≤ G ^ (k + l) :=
    fun h k => by rw [pow_add]; exact absoluteValue_mul_le_mul v h k
  have Sa : ∀ {a b : F} {k : ℕ}, v a ≤ G ^ k → v b ≤ G ^ k → v (a + b) ≤ G ^ (k + 1) :=
    fun h k => by
      rw [pow_succ']
      exact (hv _ _).trans (mul_le_mul hθG (max_le h k) (by positivity) hG0.le)
  have Ss : ∀ {f : ι → F} {k : ℕ}, (∀ i, v (f i) ≤ G ^ k) → v (∑ i, f i) ≤ G ^ (k + 1) :=
    fun h => by
      rw [pow_succ']
      exact (hsum _ _ (by positivity) h).trans (mul_le_mul_of_nonneg_right hcG (by positivity))
  have SW : ∀ i j p q, v (W i j p q) ≤ G ^ 1 := fun i j p q => by
    rw [pow_one]; exact (hW ..).trans hAG
  have SB : ∀ i j p q r s, v (B i j p q r s) ≤ G ^ 1 := fun i j p q r s => by
    rw [pow_one]; exact (hB ..).trans hAG
  set z : (Fin n → ℤ) → F := fun x => d x (J (y x)) / y x (J (y x)) with hz
  set er : (Fin n → ℤ) → ι → F := fun x p => d x p - z x * y x p with her
  have hd : ∀ x p, d x p = z x * y x p + er x p := fun x p => by simp [her]
  have hdJ : ∀ x, d x (J (y x)) = z x * y x (J (y x)) := fun x =>
    (div_mul_cancel₀ _ (hne x)).symm
  have hzper : ∀ x, z (M • x) = z 0 := fun x => by
    have := hper 0 x
    rw [zero_add] at this
    simp only [hz, this.1, this.2]
  have Se : ∀ x p, v (er x p) ≤ G ^ 6 := fun x p => by
    have : er x p = (∑ a, ∑ b, W p (J (y x)) a b * (y x a * y x b)) * (y x (J (y x)))⁻¹ := by
      rw [← hwr, hdJ, her]
      have := hne x
      field_simp
    rw [this]
    exact Sm (k := 5) (Ss fun a => Ss (k := 3) fun b => Sm (SW ..) (Sm (Sy ..) (Sy ..))) (Si x)
  clear_value er z
  have Sd : ∀ x x', v (2 * z (x + x') - 2 * z x - 2 * z x') ≤ G ^ 18 := fun x x' => by
    set i := J (y (x + x')) with hi
    set j := J (y (x - x')) with hj
    have e : (2 * z (x + x') - 2 * z x - 2 * z x') * (y (x + x') i * y (x - x') j)
        = ∑ p, ∑ q, ∑ r, ∑ s, B i j p q r s *
          ((er x p * y x q + er x q * y x p) * (y x' r * y x' s)
            + (er x' r * y x' s + er x' s * y x' r) * (y x p * y x q)) := by
      have e1 := hde x x' i j
      rw [hi, hdJ, ← hi] at e1
      calc _ = 2 * (z (x + x') * y (x + x') i) * y (x - x') j
            - (2 * z x + 2 * z x') * (y (x + x') i * y (x - x') j) := by ring
        _ = _ := by
          rw [e1, hfe]
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
            Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          rw [hd x p, hd x q, hd x' r, hd x' s]
          ring
    have n1 : y (x + x') i ≠ 0 := hne _
    have n2 : y (x - x') j ≠ 0 := hne _
    rw [(eq_mul_inv_iff_mul_eq₀ (mul_ne_zero n1 n2)).2 e, mul_inv]
    have t : ∀ x x' p q r s, v ((er x p * y x q + er x q * y x p) * (y x' r * y x' s)) ≤ G ^ 10 :=
      fun x x' p q r s =>
        Sm (k := 8) (Sa (Sm (Se ..) (Sy ..)) (Sm (Se ..) (Sy ..))) (Sm (Sy ..) (Sy ..))
    exact Sm (k := 16) (l := 2) (Ss fun p => Ss (k := 14) fun q => Ss fun r =>
      Ss (k := 12) fun s => Sm (l := 11) (SB ..) (Sa (t ..) (t ..))) (Sm (Si _) (Si _))
  intro x i
  have tel : ∀ k : ℕ, ∑ t ∈ Finset.range k, (2 * z (t • x + x) - 2 * z (t • x) - 2 * z x)
      = 2 * z (k • x) - 2 * z 0 - 2 * k * z x := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, succ_nsmul]; push_cast; ring
  have tM : v (2 * M * z x)
      = v (∑ t ∈ Finset.range M, (2 * z (t • x + x) - 2 * z (t • x) - 2 * z x)) := by
    rw [tel, hzper, sub_self, zero_sub, v.map_neg]
  have eM : (2 * M : F) = ∑ t ∈ Finset.range (2 * M), 1 := by simp
  have ed : 2 * M * d x i = 2 * M * z x * y x i + 2 * M * er x i := by rw [hd]; ring
  have g6 : G ^ 6 ≤ G ^ 19 := pow_le_pow_right₀ hG1 (by norm_num)
  refine ⟨(Sy x i).trans (pow_le_pow_right₀ hG1 (by norm_num)), ?_, fun h => ?_⟩
  · have a1 : v (2 * M * z x) ≤ M * G ^ 18 := by
      rw [tM]
      refine (v.sum_le _ _).trans ((Finset.sum_le_sum fun t _ => Sd _ _).trans ?_)
      simp
    have a2 : v (2 * M : F) ≤ 2 * M := by
      rw [eM]
      refine (v.sum_le _ _).trans ?_
      simp
    have a3 := absoluteValue_mul_le_mul v a1 (Sy x i)
    have a4 := absoluteValue_mul_le_mul v a2 ((Se x i).trans g6)
    have a5 : 0 ≤ (M : ℝ) * G ^ 19 := by positivity
    rw [ed]
    refine (v.add_le _ _).trans ((add_le_add a3 a4).trans ?_)
    have : (M : ℝ) * G ^ 18 * G ^ 1 = M * G ^ 19 := by ring
    rw [this]
    linarith
  · have hGA : A ^ (4 * c + 2) = G := by rw [hG, h, one_mul]
    rw [hGA]
    have a1 : v (2 * M * z x) ≤ G ^ 18 := by
      rw [tM]
      refine (absoluteValue_sum_le_pow_card_mul v hθ hv _ _ (by positivity) fun t => Sd _ _).trans ?_
      simp [h]
    have a2 : v (2 * M : F) ≤ G ^ 0 := by
      rw [eM]
      refine (absoluteValue_sum_le_pow_card_mul v hθ hv _ _ zero_le_one fun t => v.map_one.le).trans ?_
      simp [h]
    rw [ed]
    refine (hv _ _).trans ?_
    rw [h, one_mul]
    exact max_le (Sm a1 (Sy x i)) ((Sm a2 (Se x i)).trans g6)

end MumfordTateTateForms
