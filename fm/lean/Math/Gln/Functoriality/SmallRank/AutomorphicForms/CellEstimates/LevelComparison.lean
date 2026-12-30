import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.SUnitCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.VanishingMoments
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Lemmas
section
open NumberField IsDedekindDomain
noncomputable section
namespace CellEstimates

theorem interp' {K : ℕ} (hK : 1 ≤ K) (ι : Type) [Fintype ι] : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (G : V → ℂ) (b : ι → V) (x : V)
      (h B ε : ℝ) (t : ι → ℝ), ContDiff ℝ K G → 0 ≤ h → (∀ j, ‖b j‖ ≤ h) →
      (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) →
      (∀ i ≤ K, ∀ y ∈ Metric.closedBall x (Fintype.card ι * K * h), ‖iteratedFDeriv ℝ i G y‖ ≤ B) →
      (∀ k : ι → ℕ, (∀ j, k j ≤ K) → ‖G (x + ∑ j, (k j : ℝ) • b j)‖ ≤ ε) →
      ‖G (x + ∑ j, t j • b j)‖ ≤ C * (ε + h ^ K * B) := by
  obtain ⟨C, hC, H⟩ := interp hK (Fintype.card ι)
  refine ⟨C, hC, fun V _ _ G b x h B ε t hG hh hb ht hB hε => ?_⟩
  set e := Fintype.equivFin ι
  have := H V G (fun j => b (e.symm j)) x h B ε (fun j => t (e.symm j)) hG hh (fun _ => hb _)
    (fun _ => ht _) hB fun k => by
      have := hε (fun j => k (e j)) fun j => Nat.lt_succ_iff.1 (k _).2
      rw [← e.symm.sum_comp] at this
      simpa using this
  rwa [e.symm.sum_comp (fun j => t j • b j)] at this

theorem norm_sum_smul_le {V ι : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
    (b : ι → V) (t : ι → ℝ) {h T : ℝ} (hb : ∀ j, ‖b j‖ ≤ h) (ht : ∀ j, 0 ≤ t j ∧ t j ≤ T) :
    ‖∑ j, t j • b j‖ ≤ Fintype.card ι * T * h := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => T * h) fun j _ => ?_).trans
    (by simp [mul_assoc]))
  rw [norm_smul, Real.norm_of_nonneg (ht j).1]
  exact mul_le_mul (ht j).2 (hb j) (norm_nonneg _) ((ht j).1.trans (ht j).2)

variable {F : Type} [Field F] [NumberField F]

def Lvl (S : Finset (FinitePrime F)) (n : ℕ) {P : Type} [TopologicalSpace P] (sz : P → ℝ)
    (c : (Fin n → F) → P → ℂ) (C₃ : ℝ) (i₀ K : ℕ) (ε b'' C M : ℝ) (D : 𝓞 F)
    (G : Rn S n → P → ℂ) : Prop :=
    Continuous (Function.uncurry G) ∧ (∀ x₂ p, ContDiff ℝ K fun x₁ => G (x₁, x₂) p) ∧
    (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ ζ : Fin n → SIntegerRing₂ S,
      emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
      ‖c (fun i => (ζ i : F) / D) p - G (emb S fun i => (ζ i : F) / D) p‖ ≤ C * Λ ^ M * (nrm D)⁻¹) ∧
    (∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ k ≤ K, ∀ x ∈ box S n i₀ Λ,
      ‖iteratedFDeriv ℝ k (fun x₁ => G (x₁, x.2) p) x.1‖ ≤ C * Λ ^ M * nrm D ^ b'') ∧
    (∀ x₁ p, ∀ x₂ ∈ Omega S n i₀, ∀ x₂' ∈ Omega S n i₀,
      (∀ i v, ‖x₂ i v - x₂' i v‖ ≤ (C₃ * nrm D ^ ε)⁻¹) → G (x₁, x₂) p = G (x₁, x₂') p)

variable {S : Finset (FinitePrime F)} {n : ℕ} {P : Type} [TopologicalSpace P] {sz : P → ℝ}
    {c : (Fin n → F) → P → ℂ} {C₀ C₃ : ℝ} {i₀ K : ℕ} {ε b'' C M : ℝ}

theorem Lvl.abs {D : 𝓞 F} {G : Rn S n → P → ℂ} (h : Lvl S n sz c C₃ i₀ K ε b'' C M D G) :
    Lvl S n sz c C₃ i₀ K ε b'' |C| M D G := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := nrm_nonneg D
  refine ⟨h1, h2, fun Λ p hΛ hp ζ hζ => (h3 Λ p hΛ hp ζ hζ).trans ?_,
    fun Λ p hΛ hp k hk x hx => (h4 Λ p hΛ hp k hk x hx).trans ?_, h5⟩ <;>
  · gcongr; exact le_abs_self C

theorem mesh_le {d n₀ : ℕ} {N N' C₁ m : ℝ} (hN : 1 ≤ N) (hN' : 0 ≤ N') (h2 : N' ≤ N ^ 2) (hε : 0 ≤ ε)
    (hC₃ : 1 ≤ C₃) (hC₁ : 1 ≤ C₁) (hεd : 2 * ε * n₀ ≤ (d : ℝ)⁻¹ / 2)
    (hm : m ≤ C₁ * (C₃ * N' ^ ε) ^ n₀) :
    m * (N ^ (d : ℝ)⁻¹)⁻¹ ≤ C₁ * C₃ ^ n₀ * N ^ (-((d : ℝ)⁻¹ / 2)) := by
  have hN0 : 0 < N := by linarith
  have h3 : (N' ^ ε) ^ n₀ ≤ N ^ ((d : ℝ)⁻¹ / 2) := by
    calc _ ≤ ((N ^ 2) ^ ε) ^ n₀ := by gcongr
      _ = N ^ (2 * ε * n₀) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
          ← Real.rpow_mul hN0.le]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN hεd
  calc _ ≤ C₁ * (C₃ ^ n₀ * N ^ ((d : ℝ)⁻¹ / 2)) * (N ^ (d : ℝ)⁻¹)⁻¹ := by
        gcongr; refine hm.trans ?_; rw [mul_pow]; gcongr
    _ = _ := by
        rw [← Real.rpow_neg hN0.le, mul_assoc, mul_assoc, ← Real.rpow_add hN0, mul_assoc]
        congr 3; ring

theorem cmp_levels [IsTotallyReal F] (hK : 1 ≤ K) (hC₀ : 1 ≤ C₀) (hC₃ : 1 ≤ C₃) (hε : 0 ≤ ε)
    (hM : 0 ≤ M) (hb : 0 ≤ b'') (hC : 0 ≤ C)
    (hεd : 2 * ε * S.card ≤ (Module.finrank ℚ F : ℝ)⁻¹ / 2)
    (hKd : 2 * b'' + 1 ≤ (Module.finrank ℚ F : ℝ)⁻¹ / 2 * K) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (D₁ E : 𝓞 F) (G₁ G : Rn S n → P → ℂ), PrimeTo S D₁ → Balanced C₀ D₁ →
      E ≠ 0 → nrm (D₁ * E) ≤ nrm D₁ ^ 2 → Lvl S n sz c C₃ i₀ K ε b'' C M D₁ G₁ →
      Lvl S n sz c C₃ i₀ K ε b'' C M (D₁ * E) G → ∀ Λ p, 2 ≤ Λ → sz p ≤ Λ → ∀ x ∈ box S n i₀ Λ,
      ‖G x p - G₁ x p‖ ≤ C' * Λ ^ M * (nrm D₁)⁻¹ := by
  obtain ⟨Ci, hCi, hint⟩ := interp' hK (GIx F n)
  obtain ⟨Cb, hCb, hgrid⟩ := exists_grid S n
  obtain ⟨C₁, hC₁, hsm⟩ := exists_small_nat S
  set d := Module.finrank ℚ F
  set q : ℝ := (Fintype.card (GIx F n) : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  set c₄ : ℝ := Cb * C₀ * (C₁ * C₃ ^ S.card) with hc₄
  have hc₄0 : 0 ≤ c₄ := by positivity
  refine ⟨Ci * (2 * C * (1 + q * K * c₄) ^ M) * (1 + c₄ ^ K), by positivity,
    fun D₁ E G₁ G hD hbal hE hN2 ⟨_, a2, a3, a4, a5⟩ ⟨_, b2, b3, b4, b5⟩ Λ p hΛ hp x hx => ?_⟩
  have hN := one_le_nrm hD.1
  have hNN : nrm D₁ ≤ nrm (D₁ * E) := by
    rw [nrm_mul]; exact le_mul_of_one_le_right (by linarith) (one_le_nrm hE)
  set N := nrm D₁
  set N' := nrm (D₁ * E)
  have hN0 : 0 < N := by linarith
  have hY : 1 ≤ C₃ * N' ^ ε := one_le_mul_of_one_le_of_one_le hC₃ (Real.one_le_rpow (by linarith) hε)
  obtain ⟨m, hm1, hmv, hm⟩ := hsm _ hY
  have hmesh := mesh_le hN (by linarith) hN2 hε hC₃ hC₁ hεd hm
  obtain ⟨x₀, b, t, hbh, ht, hx₀, hpt⟩ := hgrid D₁ m _ (C₀ * (N ^ (d : ℝ)⁻¹)⁻¹) x hD hm1
    (by positivity) (by positivity) hmv fun σ => by
      have := (hbal σ).1
      rw [← inv_inv C₀, ← mul_inv]
      exact inv_anti₀ (by positivity) this
  set h := c₄ * N ^ (-((d : ℝ)⁻¹ / 2)) with hh
  have hh0 : 0 ≤ h := by positivity
  have hbh' : ∀ j, ‖b j‖ ≤ h := fun j => (hbh j).trans (by
    calc _ = Cb * C₀ * (m * (N ^ (d : ℝ)⁻¹)⁻¹) := by ring
      _ ≤ Cb * C₀ * (C₁ * C₃ ^ S.card * N ^ (-((d : ℝ)⁻¹ / 2))) := by gcongr
      _ = _ := by rw [hh, hc₄]; ring)
  have hhc : h ≤ c₄ := mul_le_of_le_one_right hc₄0
    (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.2 (by positivity)))
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set Λ' := (1 + q * K * c₄) * Λ with hΛ'
  have hqc : 0 ≤ q * K * c₄ := by positivity
  have hΛΛ : Λ ≤ Λ' := le_mul_of_one_le_left (by linarith) (by linarith)
  have hball : ∀ y ∈ Metric.closedBall x₀ (q * K * h), ‖y‖ ≤ Λ' := fun y hy => by
    have h1 := norm_sum_smul_le b t hbh' (T := K) fun j => ⟨(ht j).1, (ht j).2.trans hK'⟩
    have h2 : ‖y‖ ≤ ‖x.1‖ + ‖∑ j, t j • b j‖ + ‖y - x₀‖ := by
      have : y = x.1 - ∑ j, t j • b j + (y - x₀) := by rw [hx₀]; abel
      conv_lhs => rw [this]
      exact (norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    have h3 : q * K * h ≤ q * K * c₄ := by gcongr
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    nlinarith [hx.1]
  set A := C * Λ' ^ M with hA
  have hA0 : 0 ≤ A := by have : 0 ≤ Λ' := by linarith
                         positivity
  have key := hint (Arch F n) (fun y => G (y, x.2) p - G₁ (y, x.2) p) b x₀ h (2 * A * N ^ (2 * b''))
    (2 * A * N⁻¹) t ((b2 _ _).sub (a2 _ _)) hh0 hbh' ht (fun i hi y hy => by
      have hi' : (i : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
      rw [fun_iteratedFDeriv_sub_apply ((b2 _ _).of_le hi').contDiffAt
        ((a2 _ _).of_le hi').contDiffAt]
      have e1 := b4 Λ' p (by linarith) (by linarith) i hi (y, x.2) ⟨hball y hy, hx.2⟩
      have e2 := a4 Λ' p (by linarith) (by linarith) i hi (y, x.2) ⟨hball y hy, hx.2⟩
      have e3 : N' ^ b'' ≤ N ^ (2 * b'') := by
        rw [Real.rpow_mul hN0.le]
        exact Real.rpow_le_rpow (by linarith) (by simpa using hN2) hb
      have e4 : N ^ b'' ≤ N ^ (2 * b'') := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
      have e5 := norm_sub_le (iteratedFDeriv ℝ i (fun x₁ => G (x₁, x.2) p) y)
        (iteratedFDeriv ℝ i (fun x₁ => G₁ (x₁, x.2) p) y)
      linarith [mul_le_mul_of_nonneg_left e3 hA0, mul_le_mul_of_nonneg_left e4 hA0])
    (fun k hk => by
      obtain ⟨ζ, z1, z2⟩ := hpt k
      have hΩ := Omega_near hx.2 fun i v => (z2 i v).trans (inv_le_one_of_one_le₀ hY)
      have hbox : emb S (fun i => (ζ i : F) / D₁) ∈ box S n i₀ Λ' := ⟨hball _ (by
        rw [z1, Metric.mem_closedBall, dist_self_add_left]
        exact norm_sum_smul_le b _ hbh' fun j => ⟨Nat.cast_nonneg _, by exact_mod_cast hk j⟩), hΩ⟩
      have hE' : (E : F) ≠ 0 := by simpa using hE
      have hr : (fun i => ((E • ζ i : SIntegerRing₂ S) : F) / (D₁ * E : 𝓞 F)) = fun i => (ζ i : F) / D₁ := by
        ext i
        have := hD.coe_ne_zero
        rw [Subalgebra.coe_smul, Algebra.smul_def]
        push_cast
        field_simp
      have e1 := b3 Λ' p (by linarith) (by linarith) (fun i => E • ζ i) (by rw [hr]; exact hbox)
      have e2 := a3 Λ' p (by linarith) (by linarith) ζ hbox
      rw [hr] at e1
      rw [← z1, ← b5 _ p _ hΩ _ hx.2 z2, ← a5 _ p _ hΩ _ hx.2 fun i v => (z2 i v).trans (by gcongr)]
      have e3 : A * N'⁻¹ ≤ A * N⁻¹ := by gcongr
      have := norm_sub_le (c (fun i => (ζ i : F) / D₁) p - G₁ (emb S fun i => (ζ i : F) / D₁) p)
        (c (fun i => (ζ i : F) / D₁) p - G (emb S fun i => (ζ i : F) / D₁) p)
      rw [sub_sub_sub_cancel_left] at this
      refine this.trans ?_
      linarith)
  rw [← hx₀] at key
  refine key.trans ?_
  have e : (N ^ (-((d : ℝ)⁻¹ / 2))) ^ K * N ^ (2 * b'') ≤ N⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0, ← Real.rpow_neg_one N]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have e' : h ^ K * (2 * A * N ^ (2 * b'')) ≤ c₄ ^ K * (2 * A) * N⁻¹ := by
    calc _ = c₄ ^ K * (2 * A) * ((N ^ (-((d : ℝ)⁻¹ / 2))) ^ K * N ^ (2 * b'')) := by
          rw [hh, mul_pow]; ring
      _ ≤ _ := by gcongr
  calc _ ≤ Ci * (2 * A * N⁻¹ + c₄ ^ K * (2 * A) * N⁻¹) := by gcongr
    _ = _ := by rw [hA, hΛ', Real.mul_rpow (by linarith) (by linarith)]; ring
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace CellEstimates

theorem exists_limit {X : Type} [TopologicalSpace X] (f : ℕ → X → ℂ) (w : X → ℝ) {C : ℝ}
    (hf : ∀ i, Continuous (f i)) (hw : Continuous w) (hw0 : ∀ x, 0 < w x)
    (h0 : ∀ x, ‖f 0 x‖ ≤ C * w x) (h1 : ∀ i x, ‖f (i + 1) x - f i x‖ ≤ C * w x * (1 / 2) ^ i) :
    ∃ g : X → ℂ, Continuous g ∧ (∀ x, Tendsto (fun i => f i x) atTop (𝓝 (g x))) ∧
      ∀ x, ‖g x‖ ≤ 3 * C * w x := by
  set u : ℕ → X → ℂ := fun i x => (f (i + 1) x - f i x) / w x with hu
  have hw' : ∀ x, (w x : ℂ) ≠ 0 := fun x => by exact_mod_cast (hw0 x).ne'
  have hb : ∀ i x, ‖u i x‖ ≤ C * (1 / 2) ^ i := fun i x => by
    simp only [hu]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hw0 x).le, div_le_iff₀ (hw0 x)]
    exact (h1 i x).trans (le_of_eq (by ring))
  have hs : HasSum (fun i : ℕ => C * (1 / 2 : ℝ) ^ i) (C * 2) := hasSum_geometric_two.mul_left C
  refine ⟨fun x => f 0 x + w x * ∑' i, u i x, (hf 0).add ((Complex.continuous_ofReal.comp hw).mul
    (continuous_tsum (fun i => ((hf _).sub (hf _)).div (Complex.continuous_ofReal.comp hw) hw')
      hs.summable hb)), fun x => ?_, fun x => ?_⟩
  · have := (((Summable.of_norm_bounded hs.summable fun i => hb i x).hasSum.tendsto_sum_nat).const_mul
      (w x : ℂ)).const_add (f 0 x)
    refine this.congr fun N => ?_
    simp only [hu]
    rw [← Finset.sum_div, mul_div_cancel₀ _ (hw' x), Finset.sum_range_sub (fun i => f i x)]
    ring
  · refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 x).le]
    have := tsum_of_norm_bounded hs fun i => hb i x
    nlinarith [h0 x, mul_le_mul_of_nonneg_left this (hw0 x).le]

variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)}

theorem Balanced.mul_nat {C₀ : ℝ} {D : 𝓞 F} (h : Balanced C₀ D) (m : ℕ) :
    Balanced C₀ ((m : 𝓞 F) * D) := fun σ => by
  have hd : Module.finrank ℚ F ≠ 0 := by have := finrank_pos' (F := F); omega
  have e : nrm ((m : 𝓞 F) * D) ^ (Module.finrank ℚ F : ℝ)⁻¹ =
      m * nrm D ^ (Module.finrank ℚ F : ℝ)⁻¹ := by
    rw [nrm_mul, nrm_natCast, Real.mul_rpow (by positivity) (nrm_nonneg _),
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) hd]
  have e' : |σ (((m : 𝓞 F) * D : 𝓞 F) : F)| = m * |σ (D : F)| := by simp [abs_mul]
  rw [e, e', mul_left_comm, mul_left_comm C₀]
  exact ⟨mul_le_mul_of_nonneg_left (h σ).1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (h σ).2 (Nat.cast_nonneg _)⟩

theorem balanced_nat {C₀ : ℝ} (h : 1 ≤ C₀) (m : ℕ) : Balanced C₀ (m : 𝓞 F) := by
  have : Balanced C₀ (1 : 𝓞 F) := fun σ => by
    simpa [nrm_one, h] using inv_le_one_of_one_le₀ h
  simpa using this.mul_nat m

theorem step2 : StStep2 := by
  intro n d n₀ b'' hn hb
  refine ⟨1 / (4 * (d + 1) * (n₀ + 1)), ⌈2 * d * (2 * b'' + 1)⌉₊ + 1, by positivity,
    fun ε hε hε' K hK M hM F _ _ _ S hd hS P _ sz c C₀ C₃ i₀ C hsz hsz0 hC₀ hbal hC₃ hsupp hE =>
      ⟨denseRange_emb S n, ?_⟩⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd ▸ finrank_pos' (F := F)
  obtain ⟨C', hC', cmp⟩ := cmp_levels (S := S) (n := n) (sz := sz) (c := c) (i₀ := i₀) (K := K)
    (C := |C|) (by omega) hC₀ hC₃ hε.le hM hb (abs_nonneg C) (by
      rw [hd, hS]
      rw [le_div_iff₀ (by positivity)] at hε'
      rw [le_div_iff₀ two_pos, ← one_div, le_div_iff₀ (by linarith)]
      have := Nat.cast_nonneg (α := ℝ) n₀
      nlinarith [mul_nonneg hε.le this, mul_nonneg hε.le (by linarith : (0 : ℝ) ≤ d)]) (by
      rw [hd]
      have : (2 * d * (2 * b'' + 1) : ℝ) ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
      rw [show (d : ℝ)⁻¹ / 2 * K = K / (2 * d) by field_simp, le_div_iff₀ (by positivity)]
      linarith)
  have hE' : ∀ D : 𝓞 F, PrimeTo S D → Balanced C₀ D →
      ∃ G, Lvl S n sz c C₃ i₀ K ε b'' |C| M D G := fun D h1 h2 =>
    (hE D h1 h2).imp fun G hG => Lvl.abs hG
  choose! G hG using hE'
  obtain ⟨l, hl, hl'⟩ := exists_prime_isPrimeToExceptionalSet S
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl.two_le
  set T : ℕ → 𝓞 F := fun i => ((l ^ (i + 1) : ℕ) : 𝓞 F) with hT
  have hTp : ∀ i, PrimeTo S (T i) := fun i => hl'.pow _
  have hTb : ∀ i, Balanced C₀ (T i) := fun i => balanced_nat hC₀ _
  have hTn : ∀ i, (2 : ℝ) ^ i ≤ nrm (T i) := fun i => by
    simp only [hT]
    rw [nrm_natCast]; push_cast
    rw [← pow_mul]
    refine (pow_le_pow_left₀ zero_le_two hl2 i).trans (pow_le_pow_right₀ (by linarith) ?_)
    nlinarith [finrank_pos' (F := F)]
  have hTi : ∀ i, (nrm (T i))⁻¹ ≤ (1 / 2) ^ i := fun i => by
    rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) (hTn i)
  have hTs : ∀ i, T (i + 1) = T i * l := fun i => by simp [hT, pow_succ]
  set Λ : Rn S n × P → ℝ := fun y => 2 + ‖y.1.1‖ + sz y.2 with hΛ
  have hΛ2 : ∀ y, 2 ≤ Λ y := fun y => by have := hsz0 y.2; have := norm_nonneg y.1.1; simp only [hΛ]; linarith
  have hΛs : ∀ y, sz y.2 ≤ Λ y := fun y => by have := norm_nonneg y.1.1; simp only [hΛ]; linarith
  have hΛb : ∀ y : Rn S n × P, y.1.2 ∈ Omega S n i₀ → y.1 ∈ box S n i₀ (Λ y) := fun y hy =>
    ⟨by have := hsz0 y.2; simp only [hΛ]; linarith, hy⟩
  have hw : ∀ y, 0 < Λ y ^ M := fun y => Real.rpow_pos_of_pos (by linarith [hΛ2 y]) _
  set U : Set (Rn S n × P) := (fun y => y.1.2) ⁻¹' Omega S n i₀ with hU
  have hUc : IsClopen U := (isClopen_Omega n i₀).preimage (by fun_prop)
  have hp0 : 0 ≤ |C| * nrm (T 0) ^ b'' := by have := nrm_nonneg (T 0); positivity
  obtain ⟨g, g1, g2, g3⟩ := exists_limit (fun i => U.indicator (Function.uncurry (G (T i))))
    (fun y => Λ y ^ M) (C := C' + |C| * nrm (T 0) ^ b'')
    (fun i => hUc.continuous_indicator (hG _ (hTp i) (hTb i)).1)
    (Continuous.rpow_const (by simp only [hΛ]; fun_prop) fun _ => Or.inr hM) hw
    (fun y => by
      have := hw y
      by_cases hy : y ∈ U
      · have := (hG _ (hTp 0) (hTb 0)).2.2.2.1 _ _ (hΛ2 y) (hΛs y) 0 (by omega) _ (hΛb y hy)
        rw [norm_iteratedFDeriv_zero] at this
        rw [Set.indicator_of_mem hy]
        refine this.trans ?_
        nlinarith [mul_nonneg hC' (hw y).le]
      · rw [Set.indicator_of_notMem hy, norm_zero]; positivity)
    (fun i y => by
      have := hw y
      by_cases hy : y ∈ U
      · have h := cmp (T i) l _ _ (hTp i) (hTb i) hl'.1 (by
          rw [nrm_mul, sq]
          refine mul_le_mul_of_nonneg_left ?_ (nrm_nonneg _)
          simp only [hT]
          rw [nrm_natCast, nrm_natCast]
          gcongr
          exact Nat.le_self_pow (by omega) _) (hG _ (hTp i) (hTb i))
          (hTs i ▸ hG _ (hTp (i + 1)) (hTb (i + 1))) _ _ (hΛ2 y) (hΛs y) _ (hΛb y hy)
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, hTs i]
        refine h.trans ?_
        have := nrm_nonneg (T i)
        gcongr
        · linarith
        · exact hTi i
      · simp only [Set.indicator_of_notMem hy, sub_zero, norm_zero]; positivity)
  refine ⟨fun x p => g (x, p), g1, fun r p => ?_, _, fun x p => g3 (x, p)⟩
  refine tendsto_nhds_unique (g2 (emb S r, p)) ?_
  by_cases hy : (emb S r, p) ∈ U
  swap
  · simp only [Set.indicator_of_notMem hy]
    rw [show c r p = 0 by by_contra h; exact hy (hsupp r p h)]
    exact tendsto_const_nhds
  simp only [Set.indicator_of_mem hy, Function.uncurry_apply_pair]
  choose D₀ hD₀ hD₀' using fun i => exists_primeTo_den S (r i)
  have hP : PrimeTo S (∏ i, D₀ i) := Finset.prod_induction _ _ (fun _ _ => PrimeTo.mul) primeTo_one
    fun i _ => hD₀ i
  obtain ⟨u, hu⟩ := hbal _ hP.1
  set E := (u : 𝓞 F) * ∏ i, D₀ i with hEdef
  have hEp : PrimeTo S E := hP.unit_mul u
  have hEr : ∀ k i, ((T k * E : 𝓞 F) : F) * r i ∈ SIntegerRing₂ S := fun k i => by
    rw [hEdef, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), ← mul_assoc, ← mul_assoc,
      RingOfIntegers.coe_eq_algebraMap, map_mul, mul_assoc]
    exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (hD₀' i)
  set y : Rn S n × P := (emb S r, p)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have lim : Tendsto (fun k : ℕ => (C' + |C|) * Λ y ^ M * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul ((C' + |C|) * Λ y ^ M)
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ lim
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
    (nrm E)] with k hk
  have hL := hG _ ((hTp k).mul hEp) (hu.mul_nat _)
  have h1 := cmp (T k) E _ _ (hTp k) (hTb k) hEp.1 (by
    rw [nrm_mul, sq]
    exact mul_le_mul_of_nonneg_left (hk.trans (hTn k)) (nrm_nonneg _)) (hG _ (hTp k) (hTb k)) hL
    _ _ (hΛ2 y) (hΛs y) _ (hΛb y hy)
  have hr : (fun i => ((⟨_, hEr k i⟩ : SIntegerRing₂ S) : F) / (T k * E : 𝓞 F)) = r := by
    ext i
    exact mul_div_cancel_left₀ _ ((hTp k).mul hEp).coe_ne_zero
  have h2 := hL.2.2.1 _ p (hΛ2 y) (hΛs y) (fun i => ⟨_, hEr k i⟩) (by rw [hr]; exact hΛb y hy)
  rw [hr] at h2
  have h3 : (nrm (T k * E))⁻¹ ≤ (1 / 2) ^ k := le_trans (inv_anti₀ (nrm_pos (hTp k).1) (by
    rw [nrm_mul]; exact le_mul_of_one_le_right (nrm_nonneg _) (one_le_nrm hEp.1))) (hTi k)
  have := hw y
  have h4 := norm_add_le (G (T k * E) (emb S r) p - G (T k) (emb S r) p)
    (c r p - G (T k * E) (emb S r) p)
  rw [sub_add_sub_cancel'] at h4
  rw [norm_sub_rev]
  refine h4.trans ((add_le_add h1 h2).trans ?_)
  rw [add_mul, add_mul]
  gcongr
  exact hTi k
end CellEstimates
end
end
