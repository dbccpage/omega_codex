import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.HeisenbergAction
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Lemmas
section
open NumberField Matrix MeasureTheory
open scoped ENNReal
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 : Type}

structure AdeleModel (S : Finset (FinitePrime F)) (n : ℕ) (A : Type) [CommRing A] [Algebra F A]
    [MeasurableSpace (Fin n → A)] (μ : Measure (Fin n → A)) (O : Subring A)
    (ψ : AddChar A Circle) : Prop where
  int_iff : ∀ x : F, algebraMap F A x ∈ O ↔ x ∈ SIntegerRing₂ S
  den : ∀ a : A, ∃ D : 𝓞 F, PrimeTo S D ∧ algebraMap F A D * a ∈ O
  triv : ∀ z ∈ O, ψ z = 1
  ann : ∃ e : 𝓞 F, PrimeTo S e ∧ ∀ x : A, (∀ z ∈ O, ψ (x * z) = 1) → algebraMap F A e * x ∈ O
  meas : ∀ r M, MeasurableSet (cosetO (n := n) O r M)
  vol_ne_zero : μ (cosetO O 0 1) ≠ 0
  vol_ne_top : μ (cosetO O 0 1) ≠ ⊤
  vol : ∀ M : 𝓞 F, PrimeTo S M →
    μ (cosetO O 0 (algebraMap F A M)) * ENNReal.ofReal (nrm M ^ n) = μ (cosetO O 0 1)

structure WeilModel (fr : Frames S n 𝓛) (A : Type) [CommRing A] [Invertible (2 : A)] [Algebra F A]
    [MeasurableSpace (Fin n → A)] (μ : Measure (Fin n → A)) (O : Subring A)
    (ψ : AddChar A Circle) (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ) where
  𝒮 : Set ((Fin n → A) → ℂ)
  ind_mem : ∀ (r : Fin n → A) (N : 𝓞 F), PrimeTo S N → cosetIndicator₄ O r (algebraMap F A N) ∈ 𝒮
  U : 𝓛 → ((Fin n → A) → ℂ) → (Fin n → A) → ℂ
  k : 𝓛 → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A
  k' : 𝓛 → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) A
  k_int : ∀ L i j, k L i j ∈ O
  k_inv : ∀ L, k L * k' L = 1
  U_heis : ∀ L, ∀ Φ ∈ 𝒮, ∀ v, U L (heis ψ v Φ) = heis ψ (v ᵥ* k' L) (U L Φ)
  U_unitary : ∀ L, ∀ Φ ∈ 𝒮, ∫⁻ x, ‖U L Φ x‖ₑ ^ 2 ∂μ = ∫⁻ x, ‖Φ x‖ₑ ^ 2 ∂μ
  𝔠 : 𝓛 → Matrix (Fin n) (Fin n) A
  𝔠_fin : (Set.range 𝔠).Finite
  𝔠_unit : ∀ L, IsUnit (𝔠 L).det
  χ : Matrix (Fin n) (Fin n) A → ℂ
  ζ : 𝓛 → (Fin n → F) → ℂ
  ζ_norm : ∀ L y, ‖ζ L y‖ = 1
  auxiliaryValue_eq : ∀ L r' N y, PrimeTo S N → aA L r' N y = ζ L y * χ (𝔠 L) *
    U L (cosetIndicator₄ O (fun i => algebraMap F A (r' i)) (algebraMap F A N))
      ((fun i => algebraMap F A (y i)) ᵥ* 𝔠 L)
  auxiliaryValue_frame_eq : ∀ r' N y, PrimeTo S N → aA fr.X r' N y =
    cosetIndicator₄ O (fun i => algebraMap F A (r' i)) (algebraMap F A N) fun i => algebraMap F A (y i)

def StLemma43 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePrime F)) (n : ℕ) (𝓛 : Type)
    (fr : Frames S n 𝓛) (A : Type) [CommRing A] [Invertible (2 : A)] [Algebra F A]
    [MeasurableSpace (Fin n → A)] [MeasurableAdd (Fin n → A)] (μ : Measure (Fin n → A))
    [μ.IsAddLeftInvariant] (O : Subring A) (ψ : AddChar A Circle)
    (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ),
    AdeleModel S n A μ O ψ → WeilModel fr A μ O ψ aA → FrameIndicatorProperties fr aA

section
variable {A : Type} [CommRing A] [Algebra F A] [MeasurableSpace (Fin n → A)]
  {μ : Measure (Fin n → A)} {O : Subring A} {ψ : AddChar A Circle}

theorem AdeleModel.int_mem (h : AdeleModel S n A μ O ψ) (a : 𝓞 F) : algebraMap F A a ∈ O :=
  (h.int_iff _).2 (coe_ringOfIntegers_mem_sIntegerRing a)

theorem AdeleModel.den_finite (h : AdeleModel S n A μ O ψ) {s : Set A} (hs : s.Finite) :
    ∃ D : 𝓞 F, PrimeTo S D ∧ ∀ a ∈ s, algebraMap F A D * a ∈ O := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, primeTo_one, by simp⟩
  | @insert a s _ _ ih =>
    obtain ⟨D, hD, h1⟩ := ih
    obtain ⟨E, hE, h2⟩ := h.den a
    refine ⟨D * E, hD.mul hE, fun b hb => ?_⟩
    have e : algebraMap F A ((D * E : 𝓞 F) : F) = algebraMap F A D * algebraMap F A E := by
      rw [← map_mul]; simp
    rw [e]
    rcases hb with rfl | hb
    · rw [mul_assoc]; exact mul_mem (h.int_mem D) h2
    · rw [mul_comm (algebraMap F A D), mul_assoc]; exact mul_mem (h.int_mem E) (h1 b hb)

theorem AdeleModel.mem_coset (h : AdeleModel S n A μ O ψ) (r y : Fin n → F) {N : 𝓞 F}
    (hN : PrimeTo S N) : (fun i => algebraMap F A (y i)) ∈
      cosetO O (fun i => algebraMap F A (r i)) (algebraMap F A N) ↔
      ∀ i, ∃ z ∈ SIntegerRing₂ S, y i = r i + N * z := by
  refine forall_congr' fun i => ⟨?_, ?_⟩
  · rintro ⟨z, hz, e⟩
    have h0 := hN.coe_ne_zero
    refine ⟨(N : F)⁻¹ * (y i - r i), (h.int_iff _).1 ?_, by field_simp; ring⟩
    have e' : algebraMap F A (y i) = algebraMap F A (r i) + algebraMap F A N * z := e
    rw [map_mul, map_sub, e', add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h0,
      map_one, one_mul]
    exact hz
  · rintro ⟨z, hz, e⟩
    exact ⟨_, (h.int_iff _).2 hz, by simp only [e, map_add, map_mul]⟩

theorem AdeleModel.size (h : AdeleModel S n A μ O ψ) {N M : 𝓞 F} (hN : PrimeTo S N)
    (hM : PrimeTo S M) {c : ℂ} (hc : ‖c‖ₑ ^ 2 * μ (cosetO O 0 (algebraMap F A M)) ≤
      μ (cosetO O 0 (algebraMap F A N))) : ‖c‖ ≤ (nrm M / nrm N) ^ ((n : ℝ) / 2) := by
  have hN0 := nrm_pos hN.1
  have hM0 := nrm_pos hM.1
  have h1 : ‖c‖ₑ ^ 2 * ENNReal.ofReal (nrm N ^ n) * μ (cosetO O 0 1) ≤
      ENNReal.ofReal (nrm M ^ n) * μ (cosetO O 0 1) := by
    calc _ = ‖c‖ₑ ^ 2 * μ (cosetO O 0 (algebraMap F A M)) *
          (ENNReal.ofReal (nrm M ^ n) * ENNReal.ofReal (nrm N ^ n)) := by
          rw [← h.vol M hM]; ring
      _ ≤ μ (cosetO O 0 (algebraMap F A N)) *
          (ENNReal.ofReal (nrm M ^ n) * ENNReal.ofReal (nrm N ^ n)) := by gcongr
      _ = _ := by rw [← h.vol N hN]; ring
  rw [ENNReal.mul_le_mul_iff_left h.vol_ne_zero h.vol_ne_top, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), ← le_div_iff₀ (by positivity), ← div_pow] at h1
  rw [show (n : ℝ) / 2 = n * (1 / 2) by ring, Real.rpow_mul (by positivity), Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le h1
end

theorem lemma43 : StLemma43 := by
  intro F _ _ S n 𝓛 fr A _ _ _ _ _ μ _ O ψ aA h W
  refine ⟨fun r' N y hN => ?_, ?_⟩
  · rw [W.auxiliaryValue_frame_eq r' N y hN, ← h.mem_coset r' y hN]
    exact ⟨fun hy => Set.indicator_of_mem hy _, fun hy => Set.indicator_of_notMem hy _⟩
  obtain ⟨e, he, hann⟩ := h.ann
  obtain ⟨e₂, he₂, h2⟩ := exists_primeTo_den S (2⁻¹ : F)
  have hfin : (⋃ c ∈ Set.range W.𝔠, Set.range fun ij : Fin n × Fin n => c⁻¹ ij.1 ij.2).Finite :=
    W.𝔠_fin.biUnion fun _ _ => Set.finite_range _
  obtain ⟨e₁, he₁, h1⟩ := h.den_finite hfin
  obtain ⟨B, hB⟩ := (W.𝔠_fin.image fun c => ‖W.χ c‖).bddAbove
  set t₂ := algebraMap F A ((e₂ : F) * 2⁻¹) with ht₂
  have ht₂O : t₂ ∈ O := (h.int_iff _).2 h2
  have he2 : algebraMap F A e₂ = 2 * t₂ := by
    rw [ht₂, ← map_ofNat (algebraMap F A) 2, ← map_mul]; congr 1; field_simp
  refine ⟨e₁ * e * e₂, B * nrm e₂ ^ ((n : ℝ) / 2), (he₁.mul he).mul he₂, ?_⟩
  rintro L r' N _ y hN hN' ⟨t, rfl⟩ hr
  have eN : algebraMap F A ((N * t : 𝓞 F) : F) = algebraMap F A N * algebraMap F A t := by
    rw [← map_mul]; simp
  obtain ⟨hs, -, hb⟩ := lemma43abs A n μ O ψ W.𝒮 (W.U L) (W.k L) (W.k' L) h.triv h.meas (W.k_int L)
    (W.k_inv L) (W.U_heis L) (W.U_unitary L) (fun i => algebraMap F A (r' i)) _ _ (h.int_mem N)
    (h.int_mem t) (fun i => by rw [← eN, ← map_mul]; exact (h.int_iff _).2 (hr i))
    (W.ind_mem _ N hN) ((fun i => algebraMap F A (y i)) ᵥ* W.𝔠 L)
  rw [W.auxiliaryValue_eq L r' N y hN]
  refine ⟨fun h0 i => (h.int_iff _).1 ?_, ?_⟩
  · have hs' := fun j => hann _ (hs (right_ne_zero_of_mul h0) j)
    set x := (fun i => algebraMap F A (y i)) ᵥ* W.𝔠 L with hx
    have hy : algebraMap F A (y i) = ∑ j, x j * (W.𝔠 L)⁻¹ j i := by
      have : x ᵥ* (W.𝔠 L)⁻¹ = fun i => algebraMap F A (y i) := by
        rw [hx, vecMul_vecMul, mul_nonsing_inv _ (W.𝔠_unit L), vecMul_one]
      exact (congrFun this i).symm
    have eE : algebraMap F A ((e₁ * e * e₂ : 𝓞 F) : F) =
        algebraMap F A e₁ * algebraMap F A e * algebraMap F A e₂ := by
      rw [← map_mul, ← map_mul]; simp
    rw [map_mul, map_mul, eE, eN, he2, hy, Finset.mul_sum]
    refine sum_mem fun j _ => ?_
    have h3 := h1 ((W.𝔠 L)⁻¹ j i) (Set.mem_biUnion ⟨L, rfl⟩ ⟨(j, i), rfl⟩)
    convert mul_mem (mul_mem ht₂O h3) (hs' j) using 1
    ring
  · have eM : algebraMap F A ((e₂ * (N * t) : 𝓞 F) : F) =
        2 * (algebraMap F A N * algebraMap F A t) * t₂ := by
      have : ((e₂ * (N * t) : 𝓞 F) : F) = e₂ * (N * t : 𝓞 F) := by simp
      rw [this, map_mul, eN, he2]; ring
    have hsub : cosetO (n := n) O 0 (algebraMap F A ((e₂ * (N * t) : 𝓞 F) : F)) ⊆
        cosetO O 0 (2 * (algebraMap F A N * algebraMap F A t)) := fun x hx i => by
      obtain ⟨z, hz, e⟩ := hx i
      exact ⟨t₂ * z, mul_mem ht₂O hz, by rw [e, eM, mul_assoc _ t₂]⟩
    have := h.size hN (he₂.mul hN') (le_trans (by gcongr) hb)
    rw [nrm_mul, mul_div_assoc, Real.mul_rpow (nrm_nonneg _)
      (div_nonneg (nrm_nonneg _) (nrm_nonneg _))] at this
    have hχ : ‖W.χ (W.𝔠 L)‖ ≤ B := hB ⟨_, ⟨L, rfl⟩, rfl⟩
    rw [norm_mul, norm_mul, W.ζ_norm, one_mul, mul_assoc]
    exact mul_le_mul hχ this (norm_nonneg _) ((norm_nonneg _).trans hχ)
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 : Type}

theorem tsum_le_of_inj {α β : Type} {Q : β → Prop} {w : β → ℝ}
    (hs : Summable fun y : {y // Q y} => w y) (hw : ∀ y, 0 ≤ w y) (τ : α → β)
    (hτ : Function.Injective τ) (g : α → ℝ) (hg : ∀ x, 0 ≤ g x) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x, g x ≠ 0 → Q (τ x) ∧ g x ≤ a * w (τ x)) :
    Summable g ∧ ∑' x, g x ≤ a * ∑' y : {y // Q y}, w y := by
  have h1 : Summable ({y | Q y}.indicator w) := summable_subtype_iff_indicator.1 hs
  have h2 : ∑' y : {y // Q y}, w y = ∑' y, {y | Q y}.indicator w y := tsum_subtype {y | Q y} w
  have h0 : ∀ y, 0 ≤ {y | Q y}.indicator w y := Set.indicator_nonneg fun y _ => hw y
  have h3 : ∀ x, g x ≤ a * {y | Q y}.indicator w (τ x) := fun x => by
    by_cases hx : g x = 0
    · rw [hx]; exact mul_nonneg ha (h0 _)
    · rw [Set.indicator_of_mem (show τ x ∈ {y | Q y} from (h x hx).1)]; exact (h x hx).2
  have h4 := h1.mul_left a
  have h5 : Summable g := Summable.of_nonneg_of_le hg h3 (h4.comp_injective hτ)
  refine ⟨h5, ?_⟩
  rw [h2, ← tsum_mul_left]
  exact h5.tsum_le_tsum_of_inj τ hτ (fun _ _ => mul_nonneg ha (h0 _)) h3 h4

theorem one_add_ynorm_le_bracket (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n)
    (y : Fin n → F) (σ : RPl F) : 1 + realPlaceEuclideanNorm c c' T g y σ ≤ archimedeanBracket c c' T g y := by
  classical
  have h0 : ∀ τ, 0 ≤ realPlaceEuclideanNorm c c' T g y τ := fun τ => Real.sqrt_nonneg _
  rw [archimedeanBracket, ← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)]
  refine le_mul_of_one_le_right (by linarith [h0 σ]) ?_
  calc (1 : ℝ) = ∏ _τ ∈ Finset.univ.erase σ, 1 := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun τ _ => by linarith [h0 τ]

theorem one_le_bracket (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n)
    (y : Fin n → F) : 1 ≤ archimedeanBracket c c' T g y := by
  have h0 : ∀ τ, 0 ≤ realPlaceEuclideanNorm c c' T g y τ := fun τ => Real.sqrt_nonneg _
  calc (1 : ℝ) = ∏ _τ : RPl F, 1 := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun τ _ => by linarith [h0 τ]

theorem Lemma41.abs_realPlace_le_mul_archimedeanBracket_sub_one {fr : Frames S n 𝓛} {d : ℕ} {c₀ C : ℝ} (h : Lemma41 fr d c₀ C) (L : 𝓛)
    {T : ℕ} (hT : 1 ≤ T) {g : ArchimedeanComponent₃ F n} (hg : ∀ σ, (g σ).det ≠ 0) (y : Fin n → F) (σ : RPl F)
    (i : Fin n) : |σ (y i)| ≤ C * htH (fr.c L) (fr.c' L) * T * gnorm g *
      (archimedeanBracket (fr.c L) (fr.c' L) T g y - 1) := by
  refine (h.y_le L T g y σ i hT hg).trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · linarith [one_add_ynorm_le_bracket (fr.c L) (fr.c' L) T g y σ]
  · have := h.one_le_C
    have := h.c₀_pos.le.trans (h.H_ge L)
    have := h.c₀_pos.le.trans (h.gnorm_ge g hg)
    positivity

theorem Lemma41.sq_le_cellHeightBound {P : Type} [TopologicalSpace P] {fr : Frames S n 𝓛} {d : ℕ} {c₀ C : ℝ}
    (h : Lemma41 fr d c₀ C) (pa : Params F n P) (L : 𝓛) {T : ℕ} (hT : 1 ≤ T) {𝔮 : Ideal (𝓞 F)}
    (hq : 𝔮 ≠ ⊥) (p : P) : c₀ ^ 2 ≤ cellHeightBound fr pa L T 𝔮 p := by
  have h1 := h.H_ge L
  have h2 := h.gnorm_ge _ (pa.g_unit p)
  have h3 := one_le_absNorm hq
  have h4 : (1 : ℝ) ≤ (T : ℝ) ^ Module.finrank ℚ F := one_le_pow₀ (by exact_mod_cast hT)
  have h0 := h.c₀_pos
  calc c₀ ^ 2 = c₀ * 1 * 1 * c₀ := by ring
    _ ≤ _ := by have := h0.le.trans h1; unfold cellHeightBound; gcongr

theorem Lemma41.decay_bound_key {P : Type} [TopologicalSpace P] {fr : Frames S n 𝓛} {c₀ C : ℝ}
    (h : Lemma41 fr (Module.finrank ℚ F) c₀ C) (pa : Params F n P) (L : 𝓛) {T : ℕ} (hT : IsPrimeToExceptionalSet S T)
    {𝔮 : Ideal (𝓞 F)} (hq : 𝔮 ≠ ⊥) (p : P) (m : ℕ) (y : Fin n → F) :
    archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-(n * Module.finrank ℚ F + 1 : ℝ)) ≤
      (((c₀ ^ 2)⁻¹ + m * C) * cellHeightBound fr pa L T 𝔮 p) ^ (n * Module.finrank ℚ F + 1) *
      (1 + (m * Ideal.absNorm 𝔮 : ℕ) * ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖) ^
        (-(n * Module.finrank ℚ F + 1 : ℝ)) := by
  set d := Module.finrank ℚ F with hd
  have hd1 : 1 ≤ d := finrank_pos'
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  set K := (c₀ ^ 2)⁻¹ + m * C with hK
  set Q := cellHeightBound fr pa L T 𝔮 p with hQ
  have hQ0 : c₀ ^ 2 ≤ Q := h.sq_le_cellHeightBound pa L hT.one_le hq p
  have hQp : 0 < Q := lt_of_lt_of_le (by positivity) hQ0
  set B := archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y
  have hB : 1 ≤ B := one_le_bracket _ _ _ _ _
  have hH := h0.le.trans (h.H_ge L)
  have hg := h0.le.trans (h.gnorm_ge _ (pa.g_unit p))
  have h1 : ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖ ≤
      C * htH (fr.c L) (fr.c' L) * T * gnorm (pa.g p) * B := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => ?_
    refine (h.abs_realPlace_le_mul_archimedeanBracket_sub_one L hT.one_le (pa.g_unit p) y σ i).trans ?_
    gcongr; linarith
  have hTd : (T : ℝ) ≤ (T : ℝ) ^ d := le_self_pow₀ (by exact_mod_cast hT.one_le) (by omega)
  set X := 1 + ((m * Ideal.absNorm 𝔮 : ℕ) : ℝ) *
      ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖ with hX
  have hX0 : 0 < X := by positivity
  have h2 : X ≤ K * Q * B := by
    have h3 : 1 ≤ (c₀ ^ 2)⁻¹ * Q * B := by
      have : 1 ≤ (c₀ ^ 2)⁻¹ * Q := by rw [le_inv_mul_iff₀ (by positivity)]; linarith
      nlinarith
    have h4 : ((m * Ideal.absNorm 𝔮 : ℕ) : ℝ) *
        ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖ ≤ m * C * Q * B := by
      calc _ ≤ ((m * Ideal.absNorm 𝔮 : ℕ) : ℝ) *
          (C * htH (fr.c L) (fr.c' L) * T ^ d * gnorm (pa.g p) * B) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            gcongr
        _ = _ := by rw [hQ, cellHeightBound]; push_cast; ring
    rw [hK, hX]; linarith
  have hKQ : 0 < K * Q := by positivity
  have h5 : B ^ (-(n * d + 1 : ℝ)) ≤ (X / (K * Q)) ^ (-(n * d + 1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by rw [div_le_iff₀ hKQ]; linarith)
      (neg_nonpos.2 (by positivity))
  refine h5.trans (le_of_eq ?_)
  rw [Real.div_rpow hX0.le hKQ.le, Real.rpow_neg hKQ.le, div_inv_eq_mul, mul_comm]
  norm_cast

theorem stCount (h41 : StLemma41) : StCount := by
  intro F _ _ _ S n 𝓛 P _ fr pa Cs hn
  obtain ⟨c₀, C, h⟩ := h41 F S n 𝓛 fr hn
  obtain ⟨m, hm, hclear⟩ := exists_clear S Cs
  set d := Module.finrank ℚ F with hd
  have hd1 : 1 ≤ d := finrank_pos'
  obtain ⟨C₁, hC₁, hsum⟩ := tsum_lattice_le (F := F) (Fin n) (t := n * d + 1) (by simp [hd])
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  set K := (c₀ ^ 2)⁻¹ + m * C with hK
  refine ⟨K ^ (n * d + 1) * C₁ / (c₀ ^ 2) ^ (n * d - 1), fun L T 𝔮 p hT hq => ?_⟩
  set Q := cellHeightBound fr pa L T 𝔮 p with hQ
  have hQ0 : c₀ ^ 2 ≤ Q := h.sq_le_cellHeightBound pa L hT.one_le hq p
  have hQp : 0 < Q := lt_of_lt_of_le (by positivity) hQ0
  have hN := one_le_absNorm hq
  have hm' : 1 ≤ m * Ideal.absNorm 𝔮 := Nat.mul_pos hm (by exact_mod_cast hN)
  obtain ⟨hs, hle⟩ := hsum _ hm'
  obtain ⟨hsum', hle'⟩ := tsum_le_of_inj
    (w := fun y : Fin n → F => (1 + (m * Ideal.absNorm 𝔮 : ℕ) *
      ‖(fun i (σ : RPl F) => σ (y i) : Fin n → RPl F → ℝ)‖) ^ (-(n * d + 1 : ℝ))) hs (fun _ => by positivity)
    (Subtype.val : {y : Fin n → F // (∀ a ∈ 𝔮, ∀ i, (a : F) * y i ∈ SIntegerRing₂ S) ∧
      ∀ v ∈ S, ∀ i, finitePlaceAbs₂ v (y i) ≤ Cs} → _) Subtype.val_injective
    (fun y => archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-(n * d + 1 : ℝ)))
    (fun y => Real.rpow_nonneg (zero_le_one.trans (one_le_bracket _ _ _ _ _)) _)
    (a := (K * Q) ^ (n * d + 1)) (by positivity) fun y _ => ⟨fun i => by
      obtain ⟨a, ha⟩ := hclear _ (y.2.1 _ (Ideal.absNorm_mem 𝔮) i) fun v hv => by
        rw [finitePlaceAbs₂_mul]
        exact (mul_le_of_le_one_left (finitePlaceAbs₂_nonneg _ _) (finitePlaceAbs₂_int_le_one _ _)).trans (y.2.2 v hv i)
      exact ⟨a, by rw [ha]; simp [mul_assoc]⟩, h.decay_bound_key pa L hT hq p m y.1⟩
  refine ⟨hsum', hle'.trans ?_⟩
  have hnd : 1 ≤ n * d := Nat.mul_pos hn hd1
  have e : Q ^ (2 * n * d) = Q ^ (n * d + 1) * Q ^ (n * d - 1) := by
    rw [← pow_add]; congr 1; rw [mul_assoc]; omega
  calc _ ≤ (K * Q) ^ (n * d + 1) * C₁ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = K ^ (n * d + 1) * C₁ / (c₀ ^ 2) ^ (n * d - 1) *
        (Q ^ (n * d + 1) * (c₀ ^ 2) ^ (n * d - 1)) := by rw [mul_pow]; field_simp
    _ ≤ _ := by
      rw [e]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hQ0 _) (by positivity)) (by positivity)
end CellEstimates
end
end
