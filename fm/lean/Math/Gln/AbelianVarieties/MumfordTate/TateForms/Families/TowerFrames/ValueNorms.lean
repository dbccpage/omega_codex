import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.Defs

noncomputable section
namespace MumfordTateTateForms.LG

theorem norm_sum_mul_le_sum_norm_mul {F κ : Type} [NormedField F] (s : Finset κ) (a b : κ → F) (K : ℝ)
    (hb : ∀ p, ‖b p‖ ≤ K) : ‖∑ p ∈ s, a p * b p‖ ≤ (∑ p ∈ s, ‖a p‖) * K := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb p) (norm_nonneg _)

theorem norm_mul_sub_mul_le₂ {F : Type} [NormedField F] (a a' b b' : F) :
    ‖a * b - a' * b'‖ ≤ ‖a - a'‖ * ‖b‖ + ‖a'‖ * ‖b - b'‖ := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [e, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

theorem norm_four_mul_sub_sq_mul_le {F : Type} [NormedField F] (η a₁ a₂ b₁ b₂ d₁ d₂ : F) (K ε : ℝ) (hη : ‖η‖ = 1)
    (ha₁ : ‖a₁ - η * b₁‖ ≤ ε) (ha₂ : ‖a₂ - η * b₂‖ ≤ ε) (hK : ‖a₂‖ ≤ K) (hb₁ : ‖b₁‖ ≤ K)
    (hd₁ : ‖d₁‖ ≤ K) (hd₂ : ‖d₂‖ ≤ K) :
    ‖a₁ * a₂ * (d₁ * d₂) - η ^ 2 * (b₁ * b₂ * (d₁ * d₂))‖ ≤ 2 * K ^ 3 * ε := by
  have e : a₁ * a₂ * (d₁ * d₂) - η ^ 2 * (b₁ * b₂ * (d₁ * d₂)) =
      (a₁ * a₂ - η * b₁ * (η * b₂)) * (d₁ * d₂) := by ring
  have hε : 0 ≤ ε := (norm_nonneg _).trans ha₁
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have h := norm_mul_sub_mul_le₂ a₁ (η * b₁) a₂ (η * b₂)
  rw [norm_mul η b₁, hη, one_mul] at h
  have h2 : ‖a₁ * a₂ - η * b₁ * (η * b₂)‖ ≤ 2 * K * ε :=
    calc _ ≤ _ := h
      _ ≤ ε * K + K * ε := add_le_add (mul_le_mul ha₁ hK (norm_nonneg _) hε)
          (mul_le_mul hb₁ ha₂ (norm_nonneg _) hK0)
      _ = 2 * K * ε := by ring
  rw [e, norm_mul, norm_mul d₁]
  calc _ ≤ (2 * K * ε) * (K * K) := mul_le_mul h2 (mul_le_mul hd₁ hd₂ (norm_nonneg _) hK0)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (mul_nonneg (by norm_num) hK0) hε)
    _ = 2 * K ^ 3 * ε := by ring

theorem norm_jet_zero_upper_and_lower_bound {F ι : Type} [NormedField F] [Fintype ι] {n g : ℕ} (c : TowerCoefficients ι g F) (N : ℕ) (ζ : F)
    (Z : Tab n ι g F) (hN : N ≠ 0) (hR : Rel c N Z) (hP : Per N ζ Z) (hz : ∀ m, ∃ i, Z m i 0 ≠ 0) :
    (∀ m i, ‖Z m i 0‖ ≤ max 1 (∑ i, ∑ p, ‖c.nu i p‖)) ∧
    ∀ m, ∃ i, (max 1 (∑ i, ∑ j, ‖c.r j‖ * ∑ p, ‖c.ad i j p‖))⁻¹ ≤ ‖Z m i 0‖ := by
  classical
  haveI : NeZero N := ⟨hN⟩
  have hζ : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ N = 1 := by rw [← norm_pow, hP.1, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN).1 h1
  have hinv : ∀ m m' : Fin n → ℤ, (∀ s, (m s : ZMod N) = m' s) → ∀ i, ‖Z m' i 0‖ = ‖Z m i 0‖ := by
    intro m m' h i
    obtain ⟨e, he⟩ := hP.2 m m' h
    rw [he, norm_mul, norm_pow, hζ, one_pow, one_mul]
  let rep : (Fin n → ZMod N) → Fin n → ℤ := fun x s => ((x s).val : ℤ)
  have hrep : ∀ m : Fin n → ℤ, ∀ i, ‖Z (rep (fun s => (m s : ZMod N))) i 0‖ = ‖Z m i 0‖ := by
    intro m i
    refine hinv m _ (fun s => ?_) i
    show (m s : ZMod N) = (((((m s : ZMod N)).val : ℕ) : ℤ) : ZMod N)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨i₀, -⟩ := hz 0
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ _⟩
  let L : (Fin n → ℤ) → ℝ := fun m => Finset.univ.sup' hne fun i => ‖Z m i 0‖
  have hle : ∀ m i, ‖Z m i 0‖ ≤ L m := fun m i => Finset.le_sup' (fun i => ‖Z m i 0‖) (Finset.mem_univ i)
  have hat : ∀ m, ∃ i, L m = ‖Z m i 0‖ := fun m => by
    obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup' hne (fun i => ‖Z m i 0‖)
    exact ⟨i, h⟩
  have hpos : ∀ m, 0 < L m := fun m => by
    obtain ⟨i, hi⟩ := hz m
    exact (norm_pos_iff.2 hi).trans_le (hle m i)
  clear_value L
  obtain ⟨x₁, -, hx₁⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → ZMod N))
    (fun x => L (rep x)) Finset.univ_nonempty
  obtain ⟨x₀, -, hx₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n → ZMod N))
    (fun x => L (rep x)) Finset.univ_nonempty
  have hmax : ∀ m, L m ≤ L (rep x₁) := fun m => by
    obtain ⟨i, hi⟩ := hat m
    rw [hi, ← hrep m i]
    exact (hle _ i).trans (hx₁ _ (Finset.mem_univ _))
  have hmin : ∀ m, L (rep x₀) ≤ L m := fun m => by
    obtain ⟨i, hi⟩ := hat (rep fun s => (m s : ZMod N))
    refine (hx₀ (fun s => (m s : ZMod N)) (Finset.mem_univ _)).trans ?_
    rw [hi, hrep m i]
    exact hle m i
  clear_value rep
  constructor
  ·
    obtain ⟨i₁, hi₁⟩ := hat (rep x₁)
    set T := L (rep x₁) with hT
    set A := ∑ i, ∑ p, ‖c.nu i p‖ with hA
    have hT0 : 0 < T := hpos _
    have hT4 : T ^ 4 ≤ A * T := by
      calc T ^ 4 = ‖Z (rep x₁) i₁ 0 ^ 4‖ := by rw [hi₁, norm_pow]
        _ = ‖∑ p, c.nu i₁ p * Z (rep x₁ + rep x₁) p 0‖ := by rw [hR.null]
        _ ≤ (∑ p, ‖c.nu i₁ p‖) * T :=
            norm_sum_mul_le_sum_norm_mul Finset.univ (c.nu i₁) (fun p => Z (rep x₁ + rep x₁) p 0) T
              (fun p => (hle _ p).trans (hmax _))
        _ ≤ A * T := by
            refine mul_le_mul_of_nonneg_right ?_ hT0.le
            exact Finset.single_le_sum (f := fun i => ∑ p, ‖c.nu i p‖)
              (fun i _ => Finset.sum_nonneg fun p _ => norm_nonneg _) (Finset.mem_univ i₁)
    have hTle : T ≤ max 1 A := by
      by_contra h
      push_neg at h
      have h1 : 1 < T := lt_of_le_of_lt (le_max_left _ _) h
      have h2 : A < T := lt_of_le_of_lt (le_max_right _ _) h
      have h3 : T * T ≤ T ^ 4 := by
        have e : T ^ 4 = T * T * (T * T) := by ring
        rw [e]
        exact le_mul_of_one_le_right (mul_nonneg hT0.le hT0.le) (one_le_mul_of_one_le_of_one_le h1.le h1.le)
      have h4 : A * T < T * T := mul_lt_mul_of_pos_right h2 hT0
      linarith
    exact fun m i => ((hle m i).trans (hmax m)).trans hTle
  ·
    set μ := L (rep x₀) with hμ
    set A' := ∑ i, ∑ j, ‖c.r j‖ * ∑ p, ‖c.ad i j p‖ with hA'
    have hμ0 : 0 < μ := hpos _
    have hZ0 : ∀ p, ‖Z (rep x₀) p 0‖ ≤ μ := fun p => hle _ p
    have h2m : L (rep x₀ + rep x₀) ≤ A' * μ ^ 4 := by
      obtain ⟨i, hi⟩ := hat (rep x₀ + rep x₀)
      rw [hi]
      set m := rep x₀
      have e1 : Z (m + m) i 0 = ∑ j, c.r j * (Z (m + m) i 0 * Z (m - m) j 0) := by
        calc Z (m + m) i 0 = Z (m + m) i 0 * ∑ j, c.r j * c.t j := by rw [hR.zero.2, mul_one]
          _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [sub_self, hR.zero.1 j]
            ring
      have hX : ∀ j, ‖Z (m + m) i 0 * Z (m - m) j 0‖ ≤ (∑ p, ‖c.ad i j p‖) * μ ^ 4 := by
        intro j
        rw [hR.add m m i j]
        refine norm_sum_mul_le_sum_norm_mul _ _ _ _ fun p => ?_
        simp only [norm_mul]
        calc _ ≤ μ * μ * (μ * μ) := by gcongr <;> exact hZ0 _
          _ = μ ^ 4 := by ring
      rw [e1]
      calc ‖∑ j, c.r j * (Z (m + m) i 0 * Z (m - m) j 0)‖
          ≤ ∑ j, ‖c.r j‖ * ((∑ p, ‖c.ad i j p‖) * μ ^ 4) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hX j) (norm_nonneg _)
        _ = (∑ j, ‖c.r j‖ * ∑ p, ‖c.ad i j p‖) * μ ^ 4 := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ A' * μ ^ 4 := by
            refine mul_le_mul_of_nonneg_right ?_ (pow_pos hμ0 4).le
            exact Finset.single_le_sum (f := fun i => ∑ j, ‖c.r j‖ * ∑ p, ‖c.ad i j p‖)
              (fun i _ => Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _)
                (Finset.sum_nonneg fun p _ => norm_nonneg _)) (Finset.mem_univ i)
    have hμle : (max 1 A')⁻¹ ≤ μ := by
      by_contra h
      push_neg at h
      set M := max 1 A'
      have hM1 : 1 ≤ M := le_max_left _ _
      have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
      have hμM : μ * M < 1 := by
        have := mul_lt_mul_of_pos_right h hM0
        rwa [inv_mul_cancel₀ hM0.ne'] at this
      have hμ1 : μ < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hμ0.le hM1) hμM
      have h5 : M * μ ^ 4 < μ :=
        calc M * μ ^ 4 = (μ * M) * μ ^ 3 := by ring
          _ < 1 * μ ^ 3 := mul_lt_mul_of_pos_right hμM (pow_pos hμ0 3)
          _ = μ ^ 3 := one_mul _
          _ ≤ μ := pow_le_of_le_one hμ0.le hμ1.le (by norm_num)
      have h6 : μ ≤ M * μ ^ 4 :=
        (hmin _).trans (h2m.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos hμ0 4).le))
      linarith
    intro m
    obtain ⟨i, hi⟩ := hat m
    exact ⟨i, hμle.trans ((hmin m).trans hi.le)⟩

theorem valNorm {F ι : Type} [NormedField F] [Fintype ι] {n g : ℕ} (c : TowerCoefficients ι g F) (c₀ : ℝ) (h₀ : 0 < c₀) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (N : ℕ) (ζ : F) (Z : Tab n ι g F), N ≠ 0 → Rel c N Z → Per N ζ Z → (∀ m, ∃ i, Z m i 0 ≠ 0) →
      (∀ m i, ‖Z m i 0‖ ≤ C) ∧ (∀ m, ∃ i, C⁻¹ ≤ ‖Z m i 0‖) ∧ ∀ m₁ m₂ (η : F), ‖η‖ = 1 →
        (∃ j k, c₀ ≤ ‖Z (m₁ - m₂) j 0 * Z 0 k 0 - Z (m₁ - m₂) k 0 * Z 0 j 0‖) → ∃ i, C⁻¹ ≤ ‖Z m₁ i 0 - η * Z m₂ i 0‖ := by
  classical
  obtain ⟨C₁, C₂, hC₁, hC₂, hbd⟩ : ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ ∀ (N : ℕ) (ζ : F) (Z : Tab n ι g F), N ≠ 0 →
      Rel c N Z → Per N ζ Z → (∀ m, ∃ i, Z m i 0 ≠ 0) →
        (∀ m i, ‖Z m i 0‖ ≤ C₁) ∧ ∀ m, ∃ i, C₂⁻¹ ≤ ‖Z m i 0‖ :=
    ⟨_, _, le_max_left _ _, le_max_left _ _, fun N ζ Z hN hR hP hz => norm_jet_zero_upper_and_lower_bound c N ζ Z hN hR hP hz⟩
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ i j, ∑ p, ‖c.ad i j p‖ ≤ B := by
    refine ⟨∑ i, ∑ j, ∑ p, ‖c.ad i j p‖, by positivity, fun i j => ?_⟩
    exact (Finset.single_le_sum (f := fun j => ∑ p, ‖c.ad i j p‖)
      (fun j _ => Finset.sum_nonneg fun p _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ∑ p, ‖c.ad i j p‖)
        (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun p _ => norm_nonneg _) (Finset.mem_univ i))
  have hK : 0 ≤ 4 * B * C₁ ^ 4 * C₂ / c₀ :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB0) (pow_nonneg (by linarith) 4)) (by linarith)) h₀.le
  refine ⟨C₁ + C₂ + 4 * B * C₁ ^ 4 * C₂ / c₀ + 1, by linarith, ?_⟩
  set C := C₁ + C₂ + 4 * B * C₁ ^ 4 * C₂ / c₀ + 1 with hC
  intro N ζ Z hN hR hP hz
  obtain ⟨h1, h2⟩ := hbd N ζ Z hN hR hP hz
  have hC0 : 0 < C := by linarith
  have hC₂0 : 0 < C₂ := by linarith
  refine ⟨fun m i => (h1 m i).trans (by linarith), fun m => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := h2 m
    exact ⟨i, (inv_anti₀ hC₂0 (by linarith)).trans hi⟩
  · rintro m₁ m₂ η hη ⟨j, k, hjk⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨i, hi⟩ := h2 (m₁ + m₂)
    have hE' : 0 ≤ 2 * C₁ ^ 3 * C⁻¹ :=
      mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (by linarith) 3)) (inv_nonneg.2 hC0.le)
    have herr : ∀ j', ‖Z (m₁ + m₂) i 0 * Z (m₁ - m₂) j' 0 - η ^ 2 * (Z (m₂ + m₂) i 0 * Z 0 j' 0)‖ ≤
        B * (2 * C₁ ^ 3 * C⁻¹) := by
      intro j'
      have e2 := hR.add m₂ m₂ i j'
      rw [sub_self] at e2
      rw [hR.add m₁ m₂ i j', e2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      calc _ = ‖∑ p, c.ad i j' p * (Z m₁ p.1 0 * Z m₁ p.2.1 0 * (Z m₂ p.2.2.1 0 * Z m₂ p.2.2.2 0) -
              η ^ 2 * (Z m₂ p.1 0 * Z m₂ p.2.1 0 * (Z m₂ p.2.2.1 0 * Z m₂ p.2.2.2 0)))‖ := by
            congr 1
            exact Finset.sum_congr rfl fun p _ => by ring
        _ ≤ (∑ p, ‖c.ad i j' p‖) * (2 * C₁ ^ 3 * C⁻¹) := norm_sum_mul_le_sum_norm_mul _ _ _ _ fun p =>
            norm_four_mul_sub_sq_mul_le η _ _ _ _ _ _ C₁ C⁻¹ hη (hcon p.1).le (hcon p.2.1).le (h1 _ _) (h1 _ _) (h1 _ _) (h1 _ _)
        _ ≤ B * (2 * C₁ ^ 3 * C⁻¹) :=
            mul_le_mul_of_nonneg_right (hB i j') hE'
    have hid : Z (m₁ + m₂) i 0 * (Z (m₁ - m₂) j 0 * Z 0 k 0 - Z (m₁ - m₂) k 0 * Z 0 j 0) =
        (Z (m₁ + m₂) i 0 * Z (m₁ - m₂) j 0 - η ^ 2 * (Z (m₂ + m₂) i 0 * Z 0 j 0)) * Z 0 k 0 -
        (Z (m₁ + m₂) i 0 * Z (m₁ - m₂) k 0 - η ^ 2 * (Z (m₂ + m₂) i 0 * Z 0 k 0)) * Z 0 j 0 := by ring
    have hlow : C₂⁻¹ * c₀ ≤ ‖Z (m₁ + m₂) i 0 * (Z (m₁ - m₂) j 0 * Z 0 k 0 - Z (m₁ - m₂) k 0 * Z 0 j 0)‖ := by
      rw [norm_mul]
      exact mul_le_mul hi hjk h₀.le (norm_nonneg _)
    have hE : 0 ≤ B * (2 * C₁ ^ 3 * C⁻¹) := mul_nonneg hB0 hE'
    have hup : ‖Z (m₁ + m₂) i 0 * (Z (m₁ - m₂) j 0 * Z 0 k 0 - Z (m₁ - m₂) k 0 * Z 0 j 0)‖ ≤
        4 * B * C₁ ^ 4 * C⁻¹ := by
      rw [hid]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      calc _ ≤ B * (2 * C₁ ^ 3 * C⁻¹) * C₁ + B * (2 * C₁ ^ 3 * C⁻¹) * C₁ :=
            add_le_add (mul_le_mul (herr j) (h1 _ _) (norm_nonneg _) hE)
              (mul_le_mul (herr k) (h1 _ _) (norm_nonneg _) hE)
        _ = 4 * B * C₁ ^ 4 * C⁻¹ := by ring
    have key := hlow.trans hup
    have e1 : C₂⁻¹ * c₀ * (C * C₂) = c₀ * C := by
      rw [show C₂⁻¹ * c₀ * (C * C₂) = c₀ * C * (C₂⁻¹ * C₂) by ring, inv_mul_cancel₀ hC₂0.ne', mul_one]
    have e2 : 4 * B * C₁ ^ 4 * C⁻¹ * (C * C₂) = 4 * B * C₁ ^ 4 * C₂ := by
      rw [show 4 * B * C₁ ^ 4 * C⁻¹ * (C * C₂) = 4 * B * C₁ ^ 4 * C₂ * (C⁻¹ * C) by ring,
        inv_mul_cancel₀ hC0.ne', mul_one]
    have e3 : 4 * B * C₁ ^ 4 * C₂ / c₀ * c₀ = 4 * B * C₁ ^ 4 * C₂ := div_mul_cancel₀ _ h₀.ne'
    have k1 := mul_le_mul_of_nonneg_right key (le_of_lt (mul_pos hC0 hC₂0))
    rw [e1, e2] at k1
    have hKC : 4 * B * C₁ ^ 4 * C₂ / c₀ < C := by linarith
    have k2 := mul_lt_mul_of_pos_right hKC h₀
    rw [e3] at k2
    linarith

end MumfordTateTateForms.LG
