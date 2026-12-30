import Mathlib
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
import Gln.Functoriality.SmallRank.AutomorphicForms.WeilRepresentation.AdelicModel
section
namespace CellEstimates

theorem mul_pow_le_majorant_rpow_prod {W l hB δ B B₀ ρ a c C V Q Z e₁ e₂ m₁ b s α ς : ℝ} {K : ℕ}
    (hW : 1 ≤ W) (hl : 1 ≤ l) (hhB : 1 ≤ hB) (hδ : 0 < δ) (hδB : δ ≤ hB) (hB1 : 1 ≤ B)
    (hB₀ : 0 < B₀) (hBB : B₀ ≤ W ^ e₂ * B) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ W ^ e₁) (ha0 : 0 ≤ a)
    (ha : a ≤ W) (hC : 0 ≤ C) (hc0 : 0 ≤ c) (hc : c ≤ C * V ^ ς * Q ^ b * B ^ (-(K + s)))
    (hV0 : 0 ≤ V) (hV : V ≤ l ^ m₁ / hB) (hQ0 : 0 ≤ Q) (hQ : Q ≤ W ^ (9 : ℝ)) (hZ0 : 0 ≤ Z)
    (hZ : Z ≤ l ^ (4 : ℝ) * hB * B) (hb : 0 ≤ b) (hs : 0 ≤ s) (hα : 0 ≤ α)
    (hς : 2 * K + 2 * α ≤ ς) :
    ρ * a * c * Z ^ K ≤ C * W ^ (e₁ + 1 + 9 * b + e₂ * s) * l ^ (m₁ * ς + 4 * K) * hB ^ (-α) *
      B₀ ^ (-s) * δ ^ (-ς / 2) := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hς0 : 0 ≤ ς := by linarith
  have hW0 : 0 < W := by linarith
  have hl0 : 0 < l := by linarith
  have hh0 : 0 < hB := by linarith
  have hB0 : 0 < B := by linarith
  have h1 : V ^ ς ≤ l ^ (m₁ * ς) * hB ^ (-ς) := by
    refine (Real.rpow_le_rpow hV0 hV hς0).trans_eq ?_
    rw [Real.div_rpow (by positivity) hh0.le, ← Real.rpow_mul hl0.le, Real.rpow_neg hh0.le,
      div_eq_mul_inv]
  have h2 : Q ^ b ≤ W ^ (9 * b) := by
    refine (Real.rpow_le_rpow hQ0 hQ hb).trans_eq ?_
    rw [← Real.rpow_mul hW0.le]
  have h3 : Z ^ K ≤ l ^ (4 * K : ℝ) * hB ^ (K : ℝ) * B ^ (K : ℝ) := by
    rw [← Real.rpow_natCast]
    refine (Real.rpow_le_rpow hZ0 hZ hK).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hB0.le, Real.mul_rpow (by positivity) hh0.le,
      ← Real.rpow_mul hl0.le]
  have h4 : B ^ (-s) ≤ W ^ (e₂ * s) * B₀ ^ (-s) := by
    have : (W ^ e₂ * B) ^ (-s) ≤ B₀ ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hB₀ hBB (by linarith)
    rw [Real.mul_rpow (by positivity) hB0.le, ← Real.rpow_mul hW0.le] at this
    calc B ^ (-s) = W ^ (e₂ * s) * (W ^ (e₂ * -s) * B ^ (-s)) := by
          rw [← mul_assoc, ← Real.rpow_add hW0]; simp
      _ ≤ _ := by gcongr
  have h5 : hB ^ (-ς) * hB ^ (K : ℝ) ≤ hB ^ (-α) * δ ^ (-ς / 2) := by
    have : hB ^ (-ς / 2) ≤ δ ^ (-ς / 2) := Real.rpow_le_rpow_of_nonpos hδ hδB (by linarith)
    calc hB ^ (-ς) * hB ^ (K : ℝ) = hB ^ (-ς + K) := by rw [Real.rpow_add hh0]
      _ ≤ hB ^ (-α + -ς / 2) := Real.rpow_le_rpow_of_exponent_le hhB (by linarith)
      _ = hB ^ (-α) * hB ^ (-ς / 2) := by rw [Real.rpow_add hh0]
      _ ≤ _ := by gcongr
  have h6 : B ^ (-(K + s)) * B ^ (K : ℝ) = B ^ (-s) := by
    rw [← Real.rpow_add hB0]; congr 1; ring
  calc ρ * a * c * Z ^ K
      ≤ W ^ e₁ * W * (C * (l ^ (m₁ * ς) * hB ^ (-ς)) * W ^ (9 * b) * B ^ (-(K + s))) *
        (l ^ (4 * K : ℝ) * hB ^ (K : ℝ) * B ^ (K : ℝ)) := by
        gcongr
        refine hc.trans ?_
        gcongr
    _ = C * (W ^ e₁ * W * W ^ (9 * b)) * (l ^ (m₁ * ς) * l ^ (4 * K : ℝ)) *
        (hB ^ (-ς) * hB ^ (K : ℝ)) * (B ^ (-(K + s)) * B ^ (K : ℝ)) := by ring
    _ ≤ C * (W ^ e₁ * W * W ^ (9 * b)) * (l ^ (m₁ * ς) * l ^ (4 * K : ℝ)) *
        (hB ^ (-α) * δ ^ (-ς / 2)) * (W ^ (e₂ * s) * B₀ ^ (-s)) := by
        rw [h6]; gcongr
    _ = _ := by
        rw [Real.rpow_add hW0, Real.rpow_add hW0, Real.rpow_add hW0, Real.rpow_add hl0,
          Real.rpow_one]; ring

theorem majorant_rpow_prod_le_height_rpow_neg {l h x hB β γ s m C Cc Q q e : ℝ} (hl : 1 ≤ l) (hh : 1 ≤ h) (hx : 1 ≤ x)
    (hhB : 1 ≤ hB) (hβ : 0 ≤ β) (hs : 0 ≤ s) (hq : 0 ≤ q) (hC : 0 ≤ C) (hCc : 0 ≤ Cc)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ (l * h * x) ^ (9 : ℝ)) (hle : h ≤ hB * (l * x) ^ e)
    (hγ : γ = β + 9 * q + e * (β + 9 * q + s)) :
    C * (l * h * x) ^ β * l ^ m * hB ^ (-(β + 9 * q + s)) * (Cc * Q ^ q) ≤
      C * Cc * l ^ (m + γ) * x ^ γ * h ^ (-s) := by
  have hl0 : 0 < l := by linarith
  have hh0 : 0 < h := by linarith
  have hx0 : 0 < x := by linarith
  have hB0 : 0 < hB := by linarith
  have hlx : 0 < l * x := by positivity
  set α := β + 9 * q + s with hα
  have hα0 : 0 ≤ α := by positivity
  have h2 : Q ^ q ≤ (l * h * x) ^ (9 * q) := by
    refine (Real.rpow_le_rpow hQ0 hQ hq).trans_eq ?_
    rw [← Real.rpow_mul (by positivity)]
  have h4 : hB ^ (-α) ≤ (l * x) ^ (e * α) * h ^ (-α) := by
    have : (hB * (l * x) ^ e) ^ (-α) ≤ h ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hh0 hle (by linarith)
    rw [Real.mul_rpow hB0.le (by positivity), ← Real.rpow_mul hlx.le] at this
    calc hB ^ (-α) = (l * x) ^ (e * α) * (hB ^ (-α) * (l * x) ^ (e * -α)) := by
          rw [mul_comm (hB ^ (-α)), ← mul_assoc, ← Real.rpow_add hlx]; simp
      _ ≤ _ := by gcongr
  have h5 : (l * h * x) ^ β * (l * h * x) ^ (9 * q) = (l * x) ^ (β + 9 * q) * h ^ (β + 9 * q) := by
    rw [← Real.rpow_add (by positivity), ← Real.mul_rpow hlx.le hh0.le]; congr 1; ring
  have h6 : h ^ (β + 9 * q) * h ^ (-α) = h ^ (-s) := by
    rw [← Real.rpow_add hh0]; congr 1; rw [hα]; ring
  have h7 : (l * x) ^ (β + 9 * q) * (l * x) ^ (e * α) = l ^ γ * x ^ γ := by
    rw [← Real.rpow_add hlx, ← hγ, Real.mul_rpow hl0.le hx0.le]
  calc _ ≤ C * (l * h * x) ^ β * l ^ m * ((l * x) ^ (e * α) * h ^ (-α)) *
        (Cc * (l * h * x) ^ (9 * q)) := by gcongr
    _ = C * Cc * l ^ m * ((l * h * x) ^ β * (l * h * x) ^ (9 * q)) * (l * x) ^ (e * α) * h ^ (-α) := by
        ring
    _ = C * Cc * l ^ m * ((l * x) ^ (β + 9 * q) * (l * x) ^ (e * α)) * (h ^ (β + 9 * q) * h ^ (-α)) := by
        rw [h5]; ring
    _ = _ := by rw [h6, h7, Real.rpow_add hl0]; ring
end CellEstimates
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

abbrev InvertibleFrameVectorIndex {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 : Type}
    (fr : Frames S n 𝓛) := {L // (fr.c L).det ≠ 0} × (Fin n → F)

def CellMajorantBound : Prop :=
  ∀ (n d : ℕ) (b₀ b : ℝ), 1 ≤ n → 0 ≤ b₀ → 0 ≤ b → ∃ b' b'' : ℝ, 0 ≤ b' ∧ 0 ≤ b'' ∧
    ∀ (K : ℕ) (ς : ℝ), 2 * K + b' ≤ ς → ∃ M : ℝ, 0 ≤ M ∧
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → ∀ (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛)
      (pa : Params F n P) (cB : 𝓛 → ℕ → (Fin n → F) → P → ℂ) (c₀ C₁ E : ℝ),
      Lemma42 fr pa (-1) ς b cB → Lemma41 fr d c₀ C₁ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (T : ℕ) (N : 𝓞 F), 1 ≤ x → IsPrimeToExceptionalSet S T → (T : ℝ) ^ d ≤ E * x →
        N ≠ 0 → nrm N ≤ E * x ^ 3 → ∀ Λ p₀, 2 ≤ Λ → pa.parameterSizeBound p₀ ≤ Λ →
        ∃ w : InvertibleFrameVectorIndex fr → ℝ, (∀ i, 0 ≤ w i) ∧ Summable w ∧ ∑' i, w i ≤ C * Λ ^ M * x ^ b'' ∧
          ∀ (i : InvertibleFrameVectorIndex fr) p, pa.parameterSizeBound p ≤ Λ →
            (∀ a ∈ den S ((fr.c i.1)⁻¹ * fr.c' i.1), ∀ j, ((N * a : 𝓞 F) : F) * i.2 j ∈ SIntegerRing₂ S) →
            ∃ R : ℝ, 1 ≤ R ∧
              (∀ (σ : RPl F) j k, |σ (((fr.c i.1)⁻¹ * fr.c' i.1) j k)| / (T : ℝ) ^ 2 ≤ R) ∧
              (∀ (σ : RPl F) j, |σ (i.2 j)| / T ≤ R) ∧
              ((T : ℝ) ^ d) ^ (n * b₀) * finiteAbsOutside S (fr.c i.1).det ^ (-(1 / 2) : ℝ) *
                  ‖cB i.1 T (-(fr.c i.1 *ᵥ i.2)) p‖ * (Λ * R) ^ K ≤
                w i * (htδ (fr.c i.1) / c₀) ^ (-ς / 2)
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

theorem exists_i₀ (S : Finset (FinitePrime F)) (n : ℕ) (Cs : ℝ) : ∃ i₀ : ℕ, ∀ r : Fin n → F,
    (∀ v ∈ S, ∀ i, finitePlaceAbs₂ v (r i) ≤ Cs) → (emb S r).2 ∈ Omega S n i₀ := by
  obtain ⟨i₀, hi⟩ := pow_unbounded_of_one_lt Cs (one_lt_two (α := ℝ))
  refine ⟨i₀, fun r hr i v => ?_⟩
  have h2 : (2 : ℝ) ≤ Ideal.absNorm v.1.asIdeal := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm v.1
    exact_mod_cast this
  have := hr v.1 v.2 i
  rw [finitePlaceAbs_eq_norm_embedding] at this
  exact this.trans (hi.le.trans (pow_le_pow_left₀ (by norm_num) h2 _))

theorem absValue_le_mul_of_mulVec_le (v : FinitePrime F) (c : Matrix (Fin n) (Fin n) F) (hc : c.det ≠ 0)
    (y : Fin n → F) {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hA : ∀ i j, finitePlaceAbs₂ v (c⁻¹ i j) ≤ A)
    (hB : ∀ i, finitePlaceAbs₂ v ((-(c *ᵥ y)) i) ≤ B) (i : Fin n) : finitePlaceAbs₂ v (y i) ≤ A * B := by
  have : y = c⁻¹ *ᵥ (c *ᵥ y) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hc), one_mulVec]
  rw [this, mulVec, dotProduct]
  refine finitePlaceAbs₂_sum_le v _ _ (mul_nonneg hA0 hB0) fun j _ => ?_
  rw [finitePlaceAbs₂_mul]
  refine mul_le_mul (hA i j) ?_ (finitePlaceAbs₂_nonneg _ _) hA0
  simpa [finitePlaceAbs₂_neg] using hB j

theorem term_bound {a g m q c : ℂ} {τ N f U k w η : ℝ} (ha : ‖a‖ ≤ τ) (hm : ‖m‖ = 1) (hN : 1 ≤ N)
    (hf : 0 ≤ f) (hq : q = ((N : ℂ) ^ n)⁻¹) (hk : 0 ≤ k) (h : τ * f * ‖c‖ * U ≤ w * η)
    (hU : 0 ≤ U) : ‖a * g * q * (m * (f : ℝ) * c)‖ * (k * U) ≤ η * (‖g‖ * k * w) := by
  have hq1 : ‖q‖ ≤ 1 := by
    rw [hq, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hN)
  simp only [norm_mul, hm, Complex.norm_real, Real.norm_of_nonneg hf]
  calc ‖a‖ * ‖g‖ * ‖q‖ * (1 * f * ‖c‖) * (k * U) ≤ τ * ‖g‖ * 1 * (1 * f * ‖c‖) * (k * U) := by
        have := le_trans (norm_nonneg _) ha
        gcongr
    _ = ‖g‖ * k * (τ * f * ‖c‖ * U) := by ring
    _ ≤ ‖g‖ * k * (w * η) := by gcongr
    _ = _ := by ring

theorem nrm_N_le {e D ν : 𝓞 F} {T d : ℕ} {E : ℝ} (hd : Module.finrank ℚ F = d)
    (hν : nrm ν ≤ nrm D) (hT : (T : ℝ) ^ d ≤ E * nrm D) (hE : 0 ≤ E) :
    nrm (e * (D * (T : 𝓞 F) * ν)) ≤ nrm e * E * nrm D ^ 3 := by
  rw [nrm_mul, nrm_mul, nrm_mul, nrm_natCast, hd]
  have := nrm_nonneg e; have := nrm_nonneg D; have := nrm_nonneg ν
  calc nrm e * (nrm D * (T : ℝ) ^ d * nrm ν) ≤ nrm e * (nrm D * (E * nrm D) * nrm D) := by gcongr
    _ = _ := by ring

theorem final_a {a b CA CB c Λ x y M₁ M₂ M b₁ b₂ b'' ς : ℝ} (hΛ : 1 ≤ Λ) (hx : 1 ≤ x) (hy : 0 ≤ y)
    (hCB : 0 ≤ CB) (hc : 0 ≤ c) (h1 : M₁ ≤ M) (h2 : M₂ ≤ M) (h3 : b₁ ≤ b'') (h4 : b₂ ≤ b'')
    (ha : a ≤ CA * Λ ^ M₁ * x ^ (b₁ - ς)) (hb : b ≤ c * y * (CB * Λ ^ M₂ * x ^ b₂)) :
    a + b ≤ (|CA| + CB * (1 + c)) * Λ ^ M * (x ^ b'' * (y + x ^ (-ς))) := by
  have e1 : Λ ^ M₁ ≤ Λ ^ M := Real.rpow_le_rpow_of_exponent_le hΛ h1
  have e2 : Λ ^ M₂ ≤ Λ ^ M := Real.rpow_le_rpow_of_exponent_le hΛ h2
  have e3 : x ^ (b₁ - ς) ≤ x ^ b'' * x ^ (-ς) := by
    rw [← Real.rpow_add (by linarith)]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have e4 : x ^ b₂ ≤ x ^ b'' := Real.rpow_le_rpow_of_exponent_le hx h4
  have ha' : a ≤ |CA| * Λ ^ M * (x ^ b'' * x ^ (-ς)) := ha.trans (by gcongr; exact le_abs_self _)
  have hb' : b ≤ c * y * (CB * Λ ^ M * x ^ b'') := hb.trans (by gcongr)
  have p1 : 0 ≤ Λ ^ M := by positivity
  have p2 : 0 ≤ x ^ b'' := by positivity
  have p3 : 0 ≤ x ^ (-ς) := by positivity
  have p4 := abs_nonneg CA
  have : (|CA| + CB * (1 + c)) * Λ ^ M * (x ^ b'' * (y + x ^ (-ς))) =
    |CA| * Λ ^ M * (x ^ b'' * x ^ (-ς)) + c * y * (CB * Λ ^ M * x ^ b'') +
      Λ ^ M * x ^ b'' * (|CA| * y + CB * y + CB * (1 + c) * x ^ (-ς)) := by ring
  have p5 : 0 ≤ Λ ^ M * x ^ b'' * (|CA| * y + CB * y + CB * (1 + c) * x ^ (-ς)) := by positivity
  linarith

theorem final_b {CA CB c Λ x M₂ M b₂ b'' : ℝ} (hΛ : 1 ≤ Λ) (hx : 1 ≤ x)
    (hCB : 0 ≤ CB) (hc : 0 ≤ c) (h2 : M₂ ≤ M) (h4 : b₂ ≤ b'') :
    CB * Λ ^ M₂ * x ^ b₂ ≤ (|CA| + CB * (1 + c)) * Λ ^ M * x ^ b'' := by
  have e2 : Λ ^ M₂ ≤ Λ ^ M := Real.rpow_le_rpow_of_exponent_le hΛ h2
  have e4 : x ^ b₂ ≤ x ^ b'' := Real.rpow_le_rpow_of_exponent_le hx h4
  have : CB ≤ |CA| + CB * (1 + c) := by nlinarith [abs_nonneg CA]
  gcongr

theorem tail_fac {δ Y c₀ ς : ℝ} (hc : 0 < c₀) (hY : 0 < Y) (h : Y ≤ δ) (hς : 0 ≤ ς) :
    (δ / c₀) ^ (-ς / 2) ≤ c₀ ^ (ς / 2) * Y ^ (-ς / 2) := by
  calc (δ / c₀) ^ (-ς / 2) ≤ (Y / c₀) ^ (-ς / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
    _ = _ := by
        rw [Real.div_rpow hY.le hc.le, neg_div, Real.rpow_neg hc.le, div_inv_eq_mul, mul_comm]
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 : Type}

theorem abs_entry_le_entrySupNorm {m : Type} [Fintype m] (A : Matrix m m ℝ) (i j : m) : |A i j| ≤ entrySupNorm A :=
  (norm_le_pi_norm ((fun i j => A i j : m → m → ℝ) i) j).trans
    (norm_le_pi_norm (fun i j => A i j : m → m → ℝ) i)

theorem sqrt_quadForm_le_of_entrySupNorm_le (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) {a m : ℝ} (ha : 0 ≤ a)
    (hm : 0 ≤ m) (hA : entrySupNorm A ≤ a ^ 2) (hv : ∀ i, |v i| ≤ m) :
    √(v ⬝ᵥ A *ᵥ v) ≤ n * m * a := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  simp only [dotProduct, mulVec, Finset.mul_sum]
  calc ∑ i, ∑ j, v i * (A i j * v j) ≤ ∑ _i : Fin n, ∑ _j : Fin n, m * (a ^ 2 * m) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        have := (abs_entry_le_entrySupNorm A i j).trans hA
        gcongr
        · exact hv i
        · exact hv j
    _ = _ := by simp; ring

omit [NumberField F] in
theorem realPlaceEuclideanNorm_nonneg (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (y : Fin n → F)
    (σ : RPl F) : 0 ≤ realPlaceEuclideanNorm c c' T g y σ := Real.sqrt_nonneg _

theorem one_le_archimedeanBracket (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (y : Fin n → F) :
    1 ≤ archimedeanBracket c c' T g y :=
  Finset.one_le_prod₀ fun σ _ => le_add_of_nonneg_right (realPlaceEuclideanNorm_nonneg c c' T g y σ)

theorem realPlaceEuclideanNorm_le_archimedeanBracket (c c' : Matrix (Fin n) (Fin n) F) (T : ℕ) (g : ArchimedeanComponent₃ F n) (y : Fin n → F)
    (σ : RPl F) : realPlaceEuclideanNorm c c' T g y σ ≤ archimedeanBracket c c' T g y := by
  classical
  unfold archimedeanBracket
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ σ)]
  have h1 : 1 ≤ ∏ τ ∈ Finset.univ.erase σ, (1 + realPlaceEuclideanNorm c c' T g y τ) :=
    Finset.one_le_prod₀ fun σ _ => le_add_of_nonneg_right (realPlaceEuclideanNorm_nonneg c c' T g y σ)
  have := realPlaceEuclideanNorm_nonneg c c' T g y σ
  nlinarith

theorem archimedeanBracket_le_pow_finrank_mul [IsTotallyReal F] {fr : Frames S n 𝓛} {d : ℕ} {c₀ C : ℝ}
    (h : Lemma41 fr d c₀ C) (L : 𝓛) {T : ℕ} (hT : 1 ≤ T) {g g₀ : ArchimedeanComponent₃ F n}
    (hg : ∀ σ, (g σ).det ≠ 0) (hg₀ : ∀ σ, (g₀ σ).det ≠ 0) {A k : ℝ}
    (hA : C * htH (fr.c L) (fr.c' L) * T * gnorm g ≤ A)
    (hA₀ : C * htH (fr.c L) (fr.c' L) * T * gnorm g₀ ≤ A) (hk : 1 ≤ k) (hk' : n * A * A ≤ k)
    (y : Fin n → F) :
    archimedeanBracket (fr.c L) (fr.c' L) T g₀ y ≤ k ^ Module.finrank ℚ F * archimedeanBracket (fr.c L) (fr.c' L) T g y := by
  have hc := h.c₀_pos
  have hC := h.one_le_C
  have hH := h.H_ge L
  have hgg := h.gnorm_ge g₀ hg₀
  have h0 : 0 ≤ C * htH (fr.c L) (fr.c' L) * T * gnorm g₀ := by
    have : 0 ≤ htH (fr.c L) (fr.c' L) := by linarith
    have : 0 ≤ gnorm g₀ := by linarith
    positivity
  have hA0 : 0 ≤ A := h0.trans hA₀
  unfold archimedeanBracket
  rw [← card_realPlaces_eq_finrank₂, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun σ _ => add_nonneg zero_le_one (realPlaceEuclideanNorm_nonneg _ _ _ _ _ _))
    fun σ _ => ?_
  have hy := realPlaceEuclideanNorm_nonneg (fr.c L) (fr.c' L) T g y σ
  have h1 : realPlaceEuclideanNorm (fr.c L) (fr.c' L) T g₀ y σ ≤ n * (A * realPlaceEuclideanNorm (fr.c L) (fr.c' L) T g y σ) * A := by
    refine sqrt_quadForm_le_of_entrySupNorm_le _ _ hA0 (by positivity)
      (((h.gram_le L T g₀ σ hT hg₀).2).trans (by gcongr)) fun i => ?_
    exact (h.y_le L T g y σ i hT hg).trans (by gcongr)
  have h2 := mul_le_mul_of_nonneg_right hk' hy
  nlinarith

omit [NumberField F] in
theorem tsum_indicator_neg_mulVec_le {c : Matrix (Fin n) (Fin n) F} (hc : c.det ≠ 0) (s : Set (Fin n → F))
    (f : (Fin n → F) → ℝ) (hf : ∀ y, 0 ≤ f y) (hs : Summable fun y : s => f y) :
    (Summable fun y => s.indicator f (-(c *ᵥ y))) ∧
      ∑' y, s.indicator f (-(c *ᵥ y)) ≤ ∑' y : s, f y := by
  have hi : Function.Injective fun y : Fin n → F => -(c *ᵥ y) := fun y y' hyy =>
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det c).2 (Ne.isUnit hc))
      (neg_injective hyy)
  have h1 : Summable (s.indicator f) := summable_subtype_iff_indicator.1 hs
  refine ⟨h1.comp_injective hi, ?_⟩
  rw [tsum_subtype]
  exact tsum_comp_le_tsum_of_inj h1 (fun y => Set.indicator_nonneg (fun y _ => hf y) y) hi

theorem mul_neg_mulVec_mem_sIntegerRing (fr : Frames S n 𝓛) (L : 𝓛) (N : 𝓞 F) (I : Ideal (𝓞 F)) (y : Fin n → F)
    (hy : ∀ a ∈ I, ∀ j, ((N * a : 𝓞 F) : F) * y j ∈ SIntegerRing₂ S) :
    ∀ a ∈ Ideal.span {fr.e₁ * N} * I, ∀ i, (a : F) * (-(fr.c L *ᵥ y)) i ∈ SIntegerRing₂ S := by
  intro a ha i
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_span_singleton_mul.1 ha
  have : ((fr.e₁ * N * z : 𝓞 F) : F) * (-(fr.c L *ᵥ y)) i =
      -∑ j, ((fr.e₁ : F) * fr.c L i j) * (((N * z : 𝓞 F) : F) * y j) := by
    simp only [Pi.neg_apply, mulVec, dotProduct, mul_neg, Finset.mul_sum]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  refine neg_mem (sum_mem fun j _ => mul_mem ?_ (hy z hz j))
  obtain ⟨b, hb⟩ := (fr.int L i j).1
  rw [← hb]; exact coe_ringOfIntegers_mem_sIntegerRing b
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

structure CellSizes (fr : Frames S n 𝓛) (pa : Params F n P) (d : ℕ) (c₀ C₁ l x : ℝ) (T : ℕ)
    (N : 𝓞 F) (L : 𝓛) (p : P) (Λ : ℝ) : Prop where
  h1 : 1 ≤ htH (fr.c L) (fr.c' L) / c₀
  hB1 : 1 ≤ htB (fr.c L) (fr.c' L) T / c₀
  δ0 : 0 < htδ (fr.c L) / c₀
  δB : htδ (fr.c L) / c₀ ≤ htB (fr.c L) (fr.c' L) T / c₀
  t : (T : ℝ) ^ d ≤ l * (htH (fr.c L) (fr.c' L) / c₀) * x
  Q0 : 0 ≤ cellHeightBound fr pa L T (Ideal.span {fr.e₁ * N} * den S ((fr.c L)⁻¹ * fr.c' L)) p
  Q : cellHeightBound fr pa L T (Ideal.span {fr.e₁ * N} * den S ((fr.c L)⁻¹ * fr.c' L)) p ≤
    (l * (htH (fr.c L) (fr.c' L) / c₀) * x) ^ 9
  A : C₁ * htH (fr.c L) (fr.c' L) * T * gnorm (pa.g p) ≤ (l * (htH (fr.c L) (fr.c' L) / c₀) * x) ^ 4
  a : finiteAbsOutside S (fr.c L).det ^ (-(1 / 2) : ℝ) ≤ l * (htH (fr.c L) (fr.c' L) / c₀) * x
  V0 : 0 ≤ (pa.u p / (T : ℝ) ^ (n * d)) ^ (-1 : ℝ) / htT (fr.c L) (fr.c' L) T (pa.g p)
  V : (pa.u p / (T : ℝ) ^ (n * d)) ^ (-1 : ℝ) / htT (fr.c L) (fr.c' L) T (pa.g p) ≤
    l ^ (n * d + 3) / (htB (fr.c L) (fr.c' L) T / c₀)
  hle : htH (fr.c L) (fr.c' L) / c₀ ≤ htB (fr.c L) (fr.c' L) T / c₀ * (l * x) ^ (2 * n)
  R : C₁ * htB (fr.c L) (fr.c' L) T * max 1 (gnorm (pa.g p)) ≤ l ^ 3 * (htB (fr.c L) (fr.c' L) T / c₀)

theorem majSizes_aux {n d : ℕ} {c₀ C₁ G E x Λ T H HB δ g HT u f e N q : ℝ} (hc0 : 0 < c₀)
    (hC1 : 1 ≤ C₁) (hC : C₁ ≤ G) (hc : c₀ ≤ G) (hc' : c₀⁻¹ ≤ G) (hE : E ≤ G) (he : e ≤ G)
    (hx : 1 ≤ x) (hT1 : 1 ≤ T) (hTt : T ≤ T ^ d) (ht : T ^ d ≤ E * x) (hN0 : 0 ≤ N)
    (hN : N ≤ E * x ^ 3) (hΛ : 2 ≤ Λ) (hg0 : 0 ≤ g) (hgΛ : g ≤ Λ) (hu : 0 < u) (huΛ : u⁻¹ ≤ Λ)
    (hH : c₀ ≤ H) (hδ : c₀ ≤ δ) (hδB : δ ≤ HB) (hδH : δ ≤ H)
    (hBT : HB * T ^ (n * d) ≤ C₁ * g ^ (n * d) * HT) (hHB : H ≤ HB * T ^ (2 * n * d))
    (hq0 : 0 ≤ q) (he0 : 0 ≤ e) (hden : q ≤ C₁ * δ) (hf0 : 0 < f) (hf : f⁻¹ ≤ C₁ * δ) {l W : ℝ}
    (hl : l = G * Λ) (hW : W = l * (H / c₀) * x) :
    1 ≤ H / c₀ ∧ 1 ≤ HB / c₀ ∧ 0 < δ / c₀ ∧ δ / c₀ ≤ HB / c₀ ∧ T ^ d ≤ W ∧
      0 ≤ H * T ^ d * (e * N * q) * g ∧ H * T ^ d * (e * N * q) * g ≤ W ^ 9 ∧
      C₁ * H * T * g ≤ W ^ 4 ∧ f ^ (-(1 / 2) : ℝ) ≤ W ∧ 0 ≤ (u / T ^ (n * d)) ^ (-1 : ℝ) / HT ∧
      (u / T ^ (n * d)) ^ (-1 : ℝ) / HT ≤ l ^ (n * d + 3) / (HB / c₀) ∧
      H / c₀ ≤ HB / c₀ * (l * x) ^ (2 * n) ∧ C₁ * HB * max 1 g ≤ l ^ 3 * (HB / c₀) := by
  have hG : 1 ≤ G := hC1.trans hC
  have hh1 : 1 ≤ H / c₀ := (one_le_div hc0).2 hH
  have hB1 : 1 ≤ HB / c₀ := (one_le_div hc0).2 (hδ.trans hδB)
  have hGl : G ≤ l := by nlinarith
  have hΛl : Λ ≤ l := by nlinarith
  have hl1 : 1 ≤ l := hG.trans hGl
  have hH0 : 0 ≤ H := by linarith
  have hHB0 : 0 < HB := by linarith
  have hδ0 : 0 < δ := by linarith
  have hlx : l * x ≤ W := by
    calc l * x = l * 1 * x := by ring
      _ ≤ l * (H / c₀) * x := by gcongr
      _ = W := hW.symm
  have hlW : l ≤ W := le_trans (by nlinarith) hlx
  have hxW : x ≤ W := le_trans (by nlinarith) hlx
  have hW1 : 1 ≤ W := hl1.trans hlW
  have hEx : E * x ≤ l * x := by gcongr; linarith
  have htW : T ^ d ≤ W := ht.trans (hEx.trans hlx)
  have hHW : H ≤ W := by
    calc H = c₀ * (H / c₀) * 1 := by field_simp
      _ ≤ l * (H / c₀) * x := by gcongr; linarith
      _ = W := hW.symm
  clear hW hl
  have hCW : C₁ ≤ W := by linarith
  have hgW : g ≤ W := by linarith
  have hCδ : C₁ * δ ≤ W ^ 2 := by rw [sq]; gcongr; linarith
  have hq : e * N * q ≤ W ^ 6 := by
    have h1 : N ≤ W ^ 3 := by
      calc N ≤ E * x * x * x := by linarith
        _ ≤ W * W * W := by gcongr; exact hEx.trans hlx
        _ = _ := by ring
    calc _ ≤ W * W ^ 3 * W ^ 2 := by
          gcongr
          · linarith
          · exact hden.trans hCδ
      _ = _ := by ring
  have hTn : (0 : ℝ) < T ^ (n * d) := by positivity
  have hHT : 0 < HT := by
    by_contra hneg
    have h1 : 0 ≤ C₁ * g ^ (n * d) := by positivity
    have := mul_nonpos_of_nonneg_of_nonpos h1 (not_lt.1 hneg)
    have := mul_pos hHB0 hTn
    linarith
  refine ⟨hh1, hB1, by positivity, by gcongr, htW, by positivity, ?_, ?_, ?_, by positivity,
    ?_, ?_, ?_⟩
  · calc _ ≤ W * W * W ^ 6 * W := by gcongr
      _ = _ := by ring
  · calc _ ≤ W * W * W * W := by gcongr; linarith
      _ = _ := by ring
  · rw [Real.rpow_neg hf0.le, ← Real.inv_rpow hf0.le]
    calc _ ≤ (W ^ 2) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (hf.trans hCδ) (by norm_num)
      _ = W := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
  · rw [Real.rpow_neg_one, div_le_div_iff₀ hHT (by positivity), inv_div]
    calc T ^ (n * d) / u * (HB / c₀) = (HB * T ^ (n * d)) * (u⁻¹ * c₀⁻¹) := by ring
      _ ≤ (C₁ * g ^ (n * d) * HT) * (l * l) := by gcongr <;> linarith
      _ ≤ (l * l ^ (n * d) * HT) * (l * l) := by gcongr <;> linarith
      _ = _ := by ring
  · rw [div_mul_eq_mul_div]
    gcongr
    refine hHB.trans ?_
    rw [mul_comm (2 * n) d, pow_mul]
    gcongr
    exact ht.trans hEx
  · calc C₁ * HB * max 1 g = C₁ * c₀ * max 1 g * (HB / c₀) := by field_simp
      _ ≤ l * l * l * (HB / c₀) := by
          gcongr
          · linarith
          · linarith
          · exact max_le hl1 (by linarith)
      _ = _ := by ring

theorem majSizes {fr : Frames S n 𝓛} (pa : Params F n P) {d : ℕ} (hd : Module.finrank ℚ F = d)
    {c₀ C₁ G E x Λ : ℝ} (h : Lemma41 fr d c₀ C₁) (hC : C₁ ≤ G) (hc : c₀ ≤ G) (hc' : c₀⁻¹ ≤ G)
    (hE : E ≤ G) (he : nrm fr.e₁ ≤ G) {T : ℕ} {N : 𝓞 F} (hx : 1 ≤ x) (hT : 1 ≤ T)
    (ht : (T : ℝ) ^ d ≤ E * x) (hN : nrm N ≤ E * x ^ 3) (hΛ : 2 ≤ Λ) (L : 𝓛)
    (hL : (fr.c L).det ≠ 0) (p : P) (hp : pa.parameterSizeBound p ≤ Λ) :
    CellSizes fr pa d c₀ C₁ (G * Λ) x T N L p Λ := by
  have hc0 := h.c₀_pos
  have hC1 := h.one_le_C
  have hG : 1 ≤ G := hC1.trans hC
  have hgc := h.gnorm_ge _ (pa.g_unit p)
  have hu := pa.u_pos p
  have hu' := inv_pos.2 hu
  have hg0 : 0 ≤ gnorm (pa.g p) := by linarith
  have hgΛ : gnorm (pa.g p) ≤ Λ := by unfold Params.parameterSizeBound at hp; linarith
  have huΛ : (pa.u p)⁻¹ ≤ Λ := by unfold Params.parameterSizeBound at hp; linarith
  have hH := h.H_ge L
  have hδ := h.δ_ge L hL
  have hδB := h.δ_le_B L T hT
  have hδH := h.δ_le_H L
  have hBT := h.B_le_T L T _ hT (pa.g_unit p)
  have hHB := h.H_le_B L T hT
  have hden := h.den_le L hL
  obtain ⟨hf0, hf⟩ := h.abs_finite_det L hL
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hd1 : 1 ≤ d := hd ▸ finrank_pos'
  have hTt : (T : ℝ) ≤ (T : ℝ) ^ d := le_self_pow₀ hT1 (by omega)
  have hQ : cellHeightBound fr pa L T (Ideal.span {fr.e₁ * N} * den S ((fr.c L)⁻¹ * fr.c' L)) p =
      htH (fr.c L) (fr.c' L) * (T : ℝ) ^ d * (nrm fr.e₁ * nrm N *
        Ideal.absNorm (den S ((fr.c L)⁻¹ * fr.c' L))) * gnorm (pa.g p) := by
    unfold cellHeightBound
    rw [hd, map_mul, Nat.cast_mul, ← nrm_eq_absNorm, nrm_mul]
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ :=
    majSizes_aux hc0 hC1 hC hc hc' hE he hx hT1 hTt ht (nrm_nonneg N) hN hΛ hg0 hgΛ hu huΛ hH hδ
      hδB hδH hBT hHB (Nat.cast_nonneg _) (nrm_nonneg _) hden hf0 hf rfl rfl
  exact ⟨a1, a2, a3, a4, a5, hQ ▸ a6, hQ ▸ a7, a8, a9, a10, a11, a12, a13⟩
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

theorem pointwise_le_height_rpow_mul_archimedeanBracket_rpow [IsTotallyReal F] {fr : Frames S n 𝓛} {pa : Params F n P} {d : ℕ}
    (hd : Module.finrank ℚ F = d) {c₀ C₁ C₂ l x Λ b₀ b α ς w : ℝ} {K T : ℕ} {N : 𝓞 F} {L : 𝓛}
    {p p₀ : P} (h41 : Lemma41 fr d c₀ C₁) (z : CellSizes fr pa d c₀ C₁ l x T N L p Λ)
    (z₀ : CellSizes fr pa d c₀ C₁ l x T N L p₀ Λ) (hT1 : 1 ≤ T) (hL : (fr.c L).det ≠ 0)
    (hl1 : 1 ≤ l) (hx : 1 ≤ x) (hΛ : 2 ≤ Λ) (hΛl : Λ ≤ l) (hnl : (n : ℝ) ≤ l) (hb₀ : 0 ≤ b₀)
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hς : 2 * K + 2 * α ≤ ς) (y : Fin n → F) (cB : ℂ) (hw0 : 0 ≤ w)
    (hw : cB ≠ 0 → w = |C₂| * (l * (htH (fr.c L) (fr.c' L) / c₀) * x) ^
      (n * b₀ + 1 + 9 * b + 9 * d * (n * d + 1)) * l ^ ((n * d + 3 : ℝ) * ς + 4 * K) *
      (htB (fr.c L) (fr.c' L) T / c₀) ^ (-α) *
      archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p₀) (-(fr.c L *ᵥ y)) ^ (-(n * d + 1 : ℝ)))
    (hC₂ : ‖cB‖ ≤ C₂ * ((pa.u p / (T : ℝ) ^ (n * d)) ^ (-1 : ℝ) /
      htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς *
      cellHeightBound fr pa L T (Ideal.span {fr.e₁ * N} * den S ((fr.c L)⁻¹ * fr.c' L)) p ^ b *
      archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) (-(fr.c L *ᵥ y)) ^ (-(K + (n * d + 1) : ℝ))) :
    ∃ R : ℝ, 1 ≤ R ∧
      (∀ (σ : RPl F) j k, |σ (((fr.c L)⁻¹ * fr.c' L) j k)| / (T : ℝ) ^ 2 ≤ R) ∧
      (∀ (σ : RPl F) j, |σ (y j)| / T ≤ R) ∧
      ((T : ℝ) ^ d) ^ (n * b₀) * finiteAbsOutside S (fr.c L).det ^ (-(1 / 2) : ℝ) * ‖cB‖ * (Λ * R) ^ K ≤
        w * (htδ (fr.c L) / c₀) ^ (-ς / 2) := by
  have hc0 := h41.c₀_pos
  have hB := one_le_archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) (-(fr.c L *ᵥ y))
  have hB₀ := one_le_archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p₀) (-(fr.c L *ᵥ y))
  have hhB := z.hB1
  have hh := z.h1
  have hl3 : 1 ≤ l ^ 3 * (htB (fr.c L) (fr.c' L) T / c₀) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl1) hhB
  have hCB : 0 ≤ C₁ * htB (fr.c L) (fr.c' L) T := by
    have := h41.one_le_C
    have := (one_le_div hc0).1 hhB
    exact mul_nonneg (by linarith) (by linarith)
  refine ⟨l ^ 3 * (htB (fr.c L) (fr.c' L) T / c₀) *
    archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) (-(fr.c L *ᵥ y)), one_le_mul_of_one_le_of_one_le hl3 hB,
    fun σ j k => ?_, fun σ j => ?_, ?_⟩
  · refine (h41.β_le L T σ j k hT1 hL).trans (le_trans ?_
      (z.R.trans (le_mul_of_one_le_right (by linarith) hB)))
    exact le_mul_of_one_le_right hCB (le_max_left _ _)
  · refine (h41.y_le_B L T _ y σ j hT1 (pa.g_unit p) hL).trans ?_
    refine mul_le_mul (le_trans ?_ z.R) (realPlaceEuclideanNorm_le_archimedeanBracket _ _ _ _ _ _) (realPlaceEuclideanNorm_nonneg _ _ _ _ _ _)
      (by linarith)
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hCB
  have hδ := z.δ0
  by_cases h0 : cB = 0
  · simp only [h0, norm_zero, mul_zero, zero_mul]
    exact mul_nonneg hw0 (by positivity)
  rw [hw h0]
  have hW : 1 ≤ l * (htH (fr.c L) (fr.c' L) / c₀) * x :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl1 hh) hx
  have hnW : (n : ℝ) ≤ l * (htH (fr.c L) (fr.c' L) / c₀) * x :=
    hnl.trans ((le_mul_of_one_le_right (by linarith) hh).trans
      (le_mul_of_one_le_right (by positivity) hx))
  have hcmp := archimedeanBracket_le_pow_finrank_mul h41 L hT1 (pa.g_unit p) (pa.g_unit p₀) z.A z₀.A
    (k := (l * (htH (fr.c L) (fr.c' L) / c₀) * x) ^ 9) (one_le_pow₀ hW)
    (by
      generalize l * (htH (fr.c L) (fr.c' L) / c₀) * x = W at hW hnW
      calc _ ≤ W * W ^ 4 * W ^ 4 := by gcongr
        _ = _ := by ring) (-(fr.c L *ᵥ y))
  rw [hd, ← pow_mul, ← Real.rpow_natCast] at hcmp
  push_cast at hcmp
  refine mul_pow_le_majorant_rpow_prod (m₁ := n * d + 3) hW hl1 hhB hδ z.δB hB (by linarith) hcmp (by positivity)
    (Real.rpow_le_rpow (by positivity) z.t (by positivity))
    (Real.rpow_nonneg (h41.abs_finite_det L hL).1.le _) z.a (abs_nonneg _) (norm_nonneg _)
    (hC₂.trans ?_) z.V0 (by exact_mod_cast z.V) z.Q0
    (by exact_mod_cast z.Q) (by positivity) ?_ hb (by positivity) hα hς
  · have h1 := z.V0
    have h2 := z.Q0
    gcongr
    exact le_abs_self _
  · rw [show l ^ (4 : ℝ) = l * l ^ 3 by rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]; ring]
    calc _ ≤ l * (l ^ 3 * (htB (fr.c L) (fr.c' L) T / c₀) *
          archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) (-(fr.c L *ᵥ y))) := by gcongr
      _ = _ := by ring
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

theorem majorant_exists_uncurry {ι κ : Type} (g : ι → κ → ℝ) :
    ∃ w : ι × κ → ℝ, ∀ L y, w (L, y) = g L y := ⟨fun i => g i.1 i.2, fun _ _ => rfl⟩

theorem summable_prod_and_tsum_le_of_fiber_tsum_le {ι κ : Type} (w : ι × κ → ℝ) (v : ι → ℝ) (h0 : ∀ i, 0 ≤ w i)
    (h1 : ∀ i, Summable fun y => w (i, y)) (h2 : ∀ i, ∑' y, w (i, y) ≤ v i) (hv : Summable v) :
    Summable w ∧ ∑' i, w i ≤ ∑' i, v i := by
  have h3 : Summable fun i => ∑' y, w (i, y) :=
    hv.of_nonneg_of_le (fun i => tsum_nonneg fun y => h0 _) h2
  have h4 : Summable w := (summable_prod_of_nonneg h0).2 ⟨h1, h3⟩
  exact ⟨h4, h4.tsum_prod.trans_le (h3.tsum_le_tsum h2 hv)⟩

theorem summable_cell_majorant_and_tsum_le {F : Type} [Field F] {n : ℕ} {c : Matrix (Fin n) (Fin n) F} (hc : c.det ≠ 0)
    (A : (Fin n → F) → Prop) (f : (Fin n → F) → ℝ) (hf : ∀ y, 0 ≤ f y)
    {l h x hB β γ s m C Cc Q q : ℝ} {q' : ℕ} (hq : q = q')
    (hs : (Summable fun y : {y // A y} => f y) ∧ ∑' y : {y // A y}, f y ≤ Cc * Q ^ q')
    (hl : 1 ≤ l) (hh : 1 ≤ h) (hx : 1 ≤ x) (hhB : 1 ≤ hB) (hβ : 0 ≤ β) (hs0 : 0 ≤ s)
    (hQ0 : 0 ≤ Q) (hQ : Q ≤ (l * h * x) ^ 9) (hle : h ≤ hB * (l * x) ^ (2 * n))
    (hγ : γ = β + 9 * q + 2 * n * (β + 9 * q + s)) :
    (Summable fun y => |C| * (l * h * x) ^ β * l ^ m * hB ^ (-(β + 9 * q + s)) *
      {y | A y}.indicator f (-(c *ᵥ y))) ∧
    ∑' y, |C| * (l * h * x) ^ β * l ^ m * hB ^ (-(β + 9 * q + s)) *
      {y | A y}.indicator f (-(c *ᵥ y)) ≤ |C| * |Cc| * l ^ (m + γ) * x ^ γ * h ^ (-s) := by
  obtain ⟨h1, h2⟩ := tsum_indicator_neg_mulVec_le hc {y | A y} f hf hs.1
  refine ⟨h1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  refine le_trans ?_ (majorant_rpow_prod_le_height_rpow_neg (e := 2 * n) hl hh hx hhB hβ hs0 (hq ▸ Nat.cast_nonneg _)
    (abs_nonneg C) (abs_nonneg Cc) hQ0 (by exact_mod_cast hQ) (by exact_mod_cast hle) hγ)
  refine mul_le_mul_of_nonneg_left (h2.trans (hs.2.trans ?_)) (by positivity)
  rw [hq, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)

theorem maj (hc : StCount) : CellMajorantBound := by
  intro n d b₀ b hn hb₀ hb
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = n * b₀ + 1 + 9 * b + 9 * d * (n * d + 1) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = 2 * n ^ 2 * d + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 2 * n * d := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = β + 9 * q + 2 * n * (β + 9 * q + s) := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  refine ⟨2 * (β + 9 * q + s), γ, by positivity, hγ0, fun K ς hς => ?_⟩
  have hς0 : 0 ≤ ς := le_trans (by positivity) hς
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (n * d + 3 : ℝ) * ς + 4 * K := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  refine ⟨m + γ, by positivity, ?_⟩
  intro F _ _ _ S hd 𝓛 P _ fr pa cB c₀ C₁ E h42 h41
  obtain ⟨-, ⟨Cs, hCs⟩, hbd⟩ := h42
  obtain ⟨C₂, hC₂⟩ := hbd (K + (n * d + 1)) (by positivity)
  obtain ⟨Cc, hCc⟩ := hc F S n 𝓛 P fr pa Cs hn
  rw [hd] at hCc hC₂
  obtain ⟨G, hG1, hG2, hG3, hG4, hG5, hG6⟩ : ∃ G : ℝ, C₁ ≤ G ∧ c₀ ≤ G ∧ c₀⁻¹ ≤ G ∧ E ≤ G ∧
      nrm fr.e₁ ≤ G ∧ (n : ℝ) ≤ G :=
    ⟨max (max (max C₁ c₀) (max c₀⁻¹ E)) (max (nrm fr.e₁) n), by simp, by simp, by simp, by simp,
      by simp, by simp⟩
  have hc0 := h41.c₀_pos
  have hG : 1 ≤ G := h41.one_le_C.trans hG1
  have hHpos : ∀ L, 0 < htH (fr.c L) (fr.c' L) := fun L => hc0.trans_le (h41.H_ge L)
  have hSH : Summable fun L => (htH (fr.c L) (fr.c' L) / c₀) ^ (-s) := by
    refine (h41.summable.div_const (c₀ ^ (-s))).congr fun L => ?_
    rw [Real.div_rpow (hHpos L).le hc0.le, hs]
  have hSH0 : ∀ L, 0 ≤ (htH (fr.c L) (fr.c' L) / c₀) ^ (-s) := fun L => by
    have := hHpos L; positivity
  refine ⟨|C₂| * |Cc| * G ^ (m + γ) * ∑' L, (htH (fr.c L) (fr.c' L) / c₀) ^ (-s),
    mul_nonneg (by positivity) (tsum_nonneg hSH0), ?_⟩
  intro x T N hx hT ht hN hNx Λ p₀ hΛ hp₀
  have hT1 := hT.one_le
  have hsz := fun (L : {L // (fr.c L).det ≠ 0}) p hp =>
    majSizes pa hd h41 hG1 hG2 hG3 hG4 hG5 hx hT1 ht hNx hΛ L.1 L.2 p hp
  obtain ⟨l, hl⟩ : ∃ l, l = G * Λ := ⟨_, rfl⟩
  rw [← hl] at hsz
  have hGl : G ≤ l := hl ▸ le_mul_of_one_le_right (zero_le_one.trans hG) (one_le_two.trans hΛ)
  have hΛl : Λ ≤ l := hl ▸ le_mul_of_one_le_left (zero_le_two.trans hΛ) hG
  have hl1 : 1 ≤ l := hG.trans hGl
  have hqne : ∀ L : {L // (fr.c L).det ≠ 0},
      Ideal.span {fr.e₁ * N} * den S ((fr.c L)⁻¹ * fr.c' L) ≠ ⊥ := fun L =>
    mul_ne_zero (mt Ideal.span_singleton_eq_bot.1 (mul_ne_zero fr.e₁_prime.1 hN)) (h41.den_ne L L.2)
  obtain ⟨w, hw⟩ : ∃ w : InvertibleFrameVectorIndex fr → ℝ, ∀ L y, w (L, y) =
      |C₂| * (l * (htH (fr.c L) (fr.c' L) / c₀) * x) ^ β * l ^ m *
        (htB (fr.c L) (fr.c' L) T / c₀) ^ (-(β + 9 * q + s)) *
      {y : Fin n → F | (∀ a ∈ Ideal.span {fr.e₁ * N} * den S ((fr.c L)⁻¹ * fr.c' L), ∀ i,
        (a : F) * y i ∈ SIntegerRing₂ S) ∧ ∀ v ∈ S, ∀ i, finitePlaceAbs₂ v (y i) ≤ Cs}.indicator
        (fun y => archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p₀) y ^ (-(n * d + 1 : ℝ))) (-(fr.c L *ᵥ y)) :=
    majorant_exists_uncurry _
  have hf0 : ∀ L y, 0 ≤ archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p₀) y ^ (-(n * d + 1 : ℝ)) := fun L y =>
    Real.rpow_nonneg (zero_le_one.trans (one_le_archimedeanBracket _ _ _ _ _)) _
  have hw0 : ∀ i, 0 ≤ w i := by
    rintro ⟨L, y⟩
    have h1 := (hsz L p₀ hp₀).h1
    have h2 := (hsz L p₀ hp₀).hB1
    rw [hw]
    exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun y _ => hf0 _ y) _)
  have hcell : ∀ L, (Summable fun y => w (L, y)) ∧ ∑' y, w (L, y) ≤
      |C₂| * |Cc| * l ^ (m + γ) * x ^ γ * (htH (fr.c L) (fr.c' L) / c₀) ^ (-s) := fun L => by
    have z := hsz L p₀ hp₀
    simp only [hw]
    exact summable_cell_majorant_and_tsum_le L.2 _ _ (hf0 L) (by rw [hq]; push_cast; rfl) (hCc L T _ p₀ hT (hqne L)) hl1
      z.h1 hx z.hB1 hβ0 hs0 z.Q0 z.Q z.hle hγ
  have hSH' : Summable fun L : {L // (fr.c L).det ≠ 0} =>
      (htH (fr.c L) (fr.c' L) / c₀) ^ (-s) := hSH.comp_injective Subtype.val_injective
  have hsum := summable_prod_and_tsum_le_of_fiber_tsum_le w _ hw0 (fun L => (hcell L).1) (fun L => (hcell L).2)
    (hSH'.mul_left _)
  refine ⟨w, hw0, hsum.1, hsum.2.trans ?_, ?_⟩
  · rw [tsum_mul_left, hl, Real.mul_rpow (by linarith) (by linarith)]
    have := tsum_comp_le_tsum_of_inj hSH hSH0
      (Subtype.val_injective (p := fun L => (fr.c L).det ≠ 0))
    calc _ ≤ |C₂| * |Cc| * (G ^ (m + γ) * Λ ^ (m + γ)) * x ^ γ *
          ∑' L, (htH (fr.c L) (fr.c' L) / c₀) ^ (-s) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  rintro ⟨L, y⟩ p hp hy
  have hmem := mul_neg_mulVec_mem_sIntegerRing fr L N _ y hy
  refine pointwise_le_height_rpow_mul_archimedeanBracket_rpow hd h41 (hsz L p hp) (hsz L p₀ hp₀) hT1 L.2 hl1 hx hΛ hΛl (hG6.trans hGl) hb₀ hb
    (α := β + 9 * q + s) (by positivity) hς y _ (hw0 (L, y)) (fun h0 => ?_)
    (hC₂ L T _ _ p hT (hqne L) hmem)
  rw [hw, Set.indicator_of_mem, ← hβ, ← hm]
  exact ⟨hmem, (hCs L T _ p hT h0).2⟩
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

theorem tsum_split {𝓛 V : Type} (f : 𝓛 × V → ℂ) (X : 𝓛) (B : 𝓛 → ℝ) (hB : Summable B)
    (h0 : ∀ L, 0 ≤ B L) (hf : ∀ L, Summable fun y => ‖f (L, y)‖)
    (hle : ∀ L, L ≠ X → ∑' y, ‖f (L, y)‖ ≤ B L) :
    ‖∑' Ly, f Ly - ∑' y, f (X, y)‖ ≤ ∑' L, B L := by
  classical
  have h1 : Summable fun L => ∑' y, ‖f (L, y)‖ := by
    refine Summable.of_norm_bounded_eventually hB ?_
    refine Filter.eventually_cofinite.2 ((Set.finite_singleton X).subset fun L hL => ?_)
    by_contra hne
    apply hL
    rw [Real.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
    exact hle L hne
  have h2 : Summable fun Ly => ‖f Ly‖ :=
    (summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨hf, h1⟩
  have h3 : Summable f := h2.of_norm
  rw [h3.tsum_prod, h3.prod.tsum_eq_add_tsum_ite X, add_sub_cancel_left]
  refine tsum_of_norm_bounded hB.hasSum fun L => ?_
  split_ifs with h
  · simpa using h0 L
  · exact (norm_tsum_le_tsum_norm (hf L)).trans (hle L h)

theorem cell_real {x HA H Q D Λ C c₀ K k ς b s : ℝ} (hx : 0 < x) (hc : 0 < c₀) (hH : c₀ ≤ H)
    (hA : H ≤ HA) (hD : 0 < D) (hA' : c₀ * D ^ 2 ≤ HA) (hΛ : 0 < Λ) (hC : 0 < C)
    (hxA : x * HA ≤ C * Λ ^ k) (hQ : 0 < Q) (hK : 0 < K) (hQK : Q ≤ K * H * D ^ 4 * Λ)
    (hς : 0 ≤ ς) (hb : 0 ≤ b) (hs : 2 * (b + s) ≤ ς) :
    x ^ ς * Q ^ b ≤ C ^ ς * K ^ b * c₀ ^ (b + s - ς) * Λ ^ (k * ς + b) * D ^ (4 * b - ς) *
      H ^ (-s) := by
  have hH0 : 0 < H := hc.trans_le hH
  have hA0 : 0 < HA := hH0.trans_le hA
  have l1 := Real.log_le_log hc hH
  have l2 := Real.log_le_log hH0 hA
  have l3 := Real.log_le_log (by positivity) hA'
  have l4 := Real.log_le_log (by positivity) hxA
  have l5 := Real.log_le_log hQ hQK
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at l3
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hΛ] at l4
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at l5
  simp only [Real.rpow_def_of_pos, hx, hQ, hC, hK, hc, hΛ, hD, hH0, ← Real.exp_add,
    Real.exp_le_exp]
  push_cast at l3 l5
  have m1 := mul_le_mul_of_nonneg_left l4 hς
  have m2 := mul_le_mul_of_nonneg_left l2 hς
  have m3 := mul_le_mul_of_nonneg_left l3 hς
  have m4 := mul_le_mul_of_nonneg_left l5 hb
  have m5 := mul_le_mul_of_nonneg_left l1 (by linarith : 0 ≤ ς / 2 - b - s)
  linarith

variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

theorem cell_sum [IsTotallyReal F] (hc : StCount) (hn : 1 ≤ n) {fr : Frames S n 𝓛}
    {pa : Params F n P} {c₀ C ς b : ℝ} (h : Lemma41 fr (Module.finrank ℚ F) c₀ C)
    {aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ} {cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ}
    (h43 : FrameIndicatorProperties fr aA) (h42 : Lemma42 fr pa 1 ς b cA) :
    ∃ (e₀ : 𝓞 F) (C₁ : ℝ), e₀ ≠ 0 ∧ 0 ≤ C₁ ∧ ∀ L T N r' p, IsPrimeToExceptionalSet S T → PrimeTo S N →
      (∀ i, (N : F) * r' i ∈ SIntegerRing₂ S) →
      (Summable fun y => ‖aA L r' N y * cA L T y p‖) ∧ ∑' y, ‖aA L r' N y * cA L T y p‖ ≤
        C₁ * ((pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) / htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς *
          cellHeightBound fr pa L T (Ideal.span {e₀ * N}) p ^ (b + 2 * n * Module.finrank ℚ F)) := by
  obtain ⟨-, e₀, C₃, he₀, h43⟩ := h43
  obtain ⟨-, ⟨Cs, hCs⟩, h42⟩ := h42
  obtain ⟨C₂, h42⟩ := h42 (n * Module.finrank ℚ F + 1) (by positivity)
  obtain ⟨C₄, hc⟩ := hc F S n 𝓛 P fr pa Cs hn
  refine ⟨e₀, |C₃| * |C₂| * |C₄|, he₀.1, by positivity, fun L T N r' p hT hN hr => ?_⟩
  have hq : Ideal.span {e₀ * N} ≠ ⊥ := by simp [he₀.1, hN.1]
  obtain ⟨hs, hle⟩ := hc L T _ p hT hq
  have hQ : 0 < cellHeightBound fr pa L T (Ideal.span {e₀ * N}) p :=
    lt_of_lt_of_le (pow_pos h.c₀_pos 2) (h.sq_le_cellHeightBound pa L hT.one_le hq p)
  have hx : 0 ≤ (pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) /
      htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς := by
    have := pa.u_pos p
    have : 0 ≤ htT (fr.c L) (fr.c' L) T (pa.g p) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    positivity
  have hw : ∀ y, 0 ≤ archimedeanBracket (fr.c L) (fr.c' L) T (pa.g p) y ^ (-(n * Module.finrank ℚ F + 1 : ℝ)) :=
    fun y => Real.rpow_nonneg (zero_le_one.trans (one_le_bracket _ _ _ _ _)) _
  obtain ⟨h1, h2⟩ := tsum_le_of_inj hs hw id Function.injective_id
    (fun y => ‖aA L r' N y * cA L T y p‖) (fun _ => norm_nonneg _)
    (a := |C₃| * (|C₂| * (pa.u p / (T : ℝ) ^ (n * Module.finrank ℚ F) /
      htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς * cellHeightBound fr pa L T (Ideal.span {e₀ * N}) p ^ b))
    (by positivity) fun y hy => by
      obtain ⟨ha, hcA⟩ := mul_ne_zero_iff.1 (norm_ne_zero_iff.1 hy)
      obtain ⟨s1, s2⟩ := h43 L r' N N y hN hN dvd_rfl hr
      have hm : ∀ a ∈ Ideal.span {e₀ * N}, ∀ i, (a : F) * y i ∈ SIntegerRing₂ S := fun a ha' i => by
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha'
        have := mul_mem (coe_ringOfIntegers_mem_sIntegerRing (S := S) c) (s1 ha i)
        simpa [mul_assoc] using this
      refine ⟨⟨hm, (hCs L T y p hT hcA).2⟩, ?_⟩
      have s3 := h42 L T _ y p hT hq hm
      rw [Real.rpow_one] at s3
      rw [div_self (nrm_pos hN.1).ne', Real.one_rpow, mul_one] at s2
      rw [norm_mul, mul_assoc]
      refine mul_le_mul (s2.trans (le_abs_self _)) (s3.trans ?_) (norm_nonneg _) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_abs_self _) hx) (Real.rpow_nonneg hQ.le _)) (hw y)
  refine ⟨h1, h2.trans ?_⟩
  have e : cellHeightBound fr pa L T (Ideal.span {e₀ * N}) p ^ (b + 2 * n * Module.finrank ℚ F) =
      cellHeightBound fr pa L T (Ideal.span {e₀ * N}) p ^ b *
      cellHeightBound fr pa L T (Ideal.span {e₀ * N}) p ^ (2 * n * Module.finrank ℚ F) := by
    rw [Real.rpow_add hQ]; norm_cast
  rw [e]
  refine (mul_le_mul_of_nonneg_left (hle.trans (mul_le_mul_of_nonneg_right (le_abs_self C₄)
    (by positivity))) (by positivity)).trans (le_of_eq (by ring))
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

theorem tail_bound {α : Type} (Y : α → Prop) (w : α → ℝ) (hw0 : ∀ x, 0 ≤ w x)
    (hw : Summable fun y : {y // Y y} => w y) (f : α → ℂ) (r : α) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, x ≠ r → f x ≠ 0 → Y x ∧ ‖f x‖ ≤ K * w x) :
    ‖f r - ∑' x, f x‖ ≤ K * ∑' y : {y // Y y}, w y := by
  classical
  have h1 : HasSum (Set.indicator {y | Y y} w) (∑' y : {y // Y y}, w y) :=
    hasSum_subtype_iff_indicator.1 hw.hasSum
  have hb : ∀ x, ‖(if x = r then 0 else f x)‖ ≤ K * Set.indicator {y | Y y} w x := fun x => by
    have h0 : 0 ≤ K * Set.indicator {y | Y y} w x :=
      mul_nonneg hK (Set.indicator_nonneg (fun a _ => hw0 a) _)
    split_ifs with hx
    · simpa using h0
    · by_cases hf : f x = 0
      · simpa [hf] using h0
      · rw [Set.indicator_of_mem (show x ∈ {y | Y y} from (h x hx hf).1)]; exact (h x hx hf).2
  have h2 : Summable fun x => if x = r then 0 else f x :=
    Summable.of_norm_bounded (h1.mul_left K).summable hb
  have h3 : HasSum f (∑' x, (if x = r then 0 else f x) + f r) := by
    convert h2.hasSum.add (hasSum_ite_eq r (f r)) using 1
    funext x; split_ifs with hx <;> simp [hx]
  rw [h3.tsum_eq, sub_add_cancel_right, norm_neg]
  exact tsum_of_norm_bounded (h1.mul_left K) hb

variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)}

theorem far [IsTotallyReal F] {D a : 𝓞 F} (hD : PrimeTo S D) (ha : PrimeTo S a) {z : F}
    (hz : z ∈ SIntegerRing₂ S) (h0 : z ≠ 0) {Cs B : ℝ} (hCs : 0 ≤ Cs)
    (hS : ∀ v ∈ S, finitePlaceAbs₂ v ((D : F) * a * z) ≤ Cs) (hB : ∀ σ : RPl F, |σ ((D : F) * a * z)| ≤ B) :
    nrm D ≤ Cs ^ S.card * B ^ Module.finrank ℚ F := by
  have h1 := le_prod_abs hz h0 (Cs := Cs) fun v hv => by
    have := hS v hv
    rwa [finitePlaceAbs₂_mul, finitePlaceAbs₂_mul, hD.absValue_eq_one_of_primeTo hv, ha.absValue_eq_one_of_primeTo hv, one_mul, one_mul] at this
  obtain ⟨σ, hσ⟩ := exists_root_le_abs ((D : F) * a * z)
  have h2 := hσ.trans (pow_le_pow_left₀ (abs_nonneg _) (hB σ) _)
  simp only [map_mul, abs_mul, Finset.prod_mul_distrib, ← nrm_eq_prod] at h2
  have h3 := one_le_nrm ha.1
  have h4 := nrm_nonneg D
  have h5 : 0 ≤ ∏ σ : RPl F, |σ z| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  calc nrm D = nrm D * 1 * 1 := by ring
    _ ≤ nrm D * nrm a * (Cs ^ S.card * ∏ σ : RPl F, |σ z|) := by gcongr
    _ = Cs ^ S.card * (nrm D * nrm a * ∏ σ : RPl F, |σ z|) := by ring
    _ ≤ _ := by gcongr

theorem cell_bound_pow_prod_eq {Λ N A₁ A₂ A₃ ς b : ℝ} {k m d : ℕ} (hΛ : 0 < Λ) (hN : 0 < N) (h1 : 0 ≤ A₁)
    (h2 : 0 ≤ A₂) (h3 : 0 ≤ A₃) :
    (A₁ * Λ ^ k) ^ ς * (A₂ * N * Λ) ^ b * (A₃ * Λ ^ d / N) ^ (ς + b + m) * (A₂ * N * Λ) ^ m =
      A₁ ^ ς * A₂ ^ b * A₃ ^ (ς + b + m) * A₂ ^ m *
        Λ ^ (k * ς + b + d * (ς + b + m) + m) * N ^ (-ς) := by
  rw [Real.mul_rpow h1 (by positivity), Real.mul_rpow (by positivity) hΛ.le,
    Real.mul_rpow h2 hN.le, Real.div_rpow (by positivity) hN.le, Real.mul_rpow h3 (by positivity),
    Real.rpow_add hΛ, Real.rpow_add hΛ, Real.rpow_add hΛ, Real.rpow_natCast_mul hΛ.le,
    Real.rpow_natCast_mul hΛ.le, Real.rpow_natCast, Real.rpow_add hN, Real.rpow_add hN,
    Real.rpow_natCast, Real.rpow_neg hN.le, mul_pow, mul_pow]
  have := Real.rpow_pos_of_pos hN ς
  have := Real.rpow_pos_of_pos hN b
  field_simp

theorem cell_bound_of_height_bounds_of_count (h41 : StLemma41) (hc : StCount) : StCellX := by
  intro n d b hn hb ς hς
  refine ⟨(n * d + 1 : ℕ) * ς + b + d * (ς + b + (2 * n * d : ℕ)) + (2 * n * d : ℕ), by positivity,
    fun F _ _ _ S hd 𝓛 P _ fr pa aA cA ϱ' h43 h42 hϱ i₀ => ?_⟩
  subst hd
  set d := Module.finrank ℚ F with hd
  obtain ⟨c₀, C, h⟩ := h41 F S n 𝓛 fr hn
  obtain ⟨-, ⟨Cs, hCs⟩, h42⟩ := h42
  obtain ⟨Cc, hCc⟩ := hc F S n 𝓛 P fr pa Cs hn
  set s : ℝ := ς + b + (2 * n * d : ℕ) with hs
  have hs0 : 0 ≤ s := by positivity
  obtain ⟨C₁, hC₁⟩ := h42 (n * d + 1 + d * s) (by positivity)
  obtain ⟨Q, hQ⟩ := Finite.bddAbove_range fun v : S => (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀
  set H := htH (fr.c fr.X) (fr.c' fr.X) with hH
  have hc₀ := h.c₀_pos
  have hC := h.one_le_C
  have hH0 : 0 < H := hc₀.trans_le (h.H_ge _)
  set Cs' := max 0 (max Cs Q)
  have hCs' : 0 ≤ Cs' := le_max_left _ _
  set A₃ := Cs' ^ S.card * (1 + C * H) ^ d with hA₃
  refine ⟨|C₁| * |Cc| * ((C / c₀) ^ ς * H ^ b * A₃ ^ s * H ^ (2 * n * d)), by positivity,
    fun D ν T hD hν hT _ Λ p hΛ hp ζ hζ => ?_⟩
  have hT0 : (T : F) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.1 hT.one_le
  have hD0 := hD.coe_ne_zero
  have hN := (hD.mul hT).mul hν
  have hg0 := hc₀.trans_le (h.gnorm_ge _ (pa.g_unit p))
  have hu := pa.u_pos p
  have hui := inv_pos.2 hu
  have hg : gnorm (pa.g p) ≤ Λ := by unfold Params.parameterSizeBound at hp; linarith
  have huΛ : pa.u p ≤ Λ := by unfold Params.parameterSizeBound at hp; linarith
  have hnD := nrm_pos hD.1
  set r : Fin n → F := fun i => (ζ i : F) / D with hr
  set f : (Fin n → F) → ℂ := fun x => aA fr.X (fun i => (ζ i : F) / D / T) (D * (T : 𝓞 F) * ν)
    (fun i => x i / T) * cA fr.X 1 x p with hf
  have e1 : ϱ' T * ∑' y : Fin n → F, aA fr.X (fun i => (ζ i : F) / D / T) (D * (T : 𝓞 F) * ν) y *
      cA fr.X T y p = ∑' x, f x := by
    rw [← tsum_mul_left, ← (Equiv.piCongrRight fun _ : Fin n => Equiv.divRight₀ (T : F) hT0).tsum_eq]
    refine tsum_congr fun x => ?_
    simp only [hf]
    rw [hϱ T hT x p, mul_left_comm]; rfl
  have e2 : cA fr.X 1 r p = f r := by
    simp only [hf]
    rw [(h43.1 _ _ _ hN).1 fun i => ⟨0, zero_mem _, by simp [hr]⟩, one_mul]
  have hq : (Ideal.span {D} : Ideal (𝓞 F)) ≠ ⊥ := by simpa using hD.1
  have hbq : cellHeightBound fr pa fr.X 1 (Ideal.span {D}) p ≤ H * nrm D * Λ := by
    rw [cellHeightBound, ← nrm_eq_absNorm, Nat.cast_one, one_pow, mul_one]; gcongr
  have hbq0 : 0 ≤ cellHeightBound fr pa fr.X 1 (Ideal.span {D}) p := (sq_nonneg _).trans (h.sq_le_cellHeightBound pa _ le_rfl hq p)
  have hht : (pa.u p / ((1 : ℕ) : ℝ) ^ (n * d)) ^ (1 : ℝ) / htT (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) ≤
      C / c₀ * Λ ^ (n * d + 1) := by
    have h1 := (h.H_ge _).trans ((h.H_le_A fr.X 1 le_rfl).trans (h.A_le_T _ 1 _ le_rfl (pa.g_unit p)))
    rw [Nat.cast_one, one_pow, mul_one] at h1
    have h2 : 0 < htT (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) :=
      (mul_pos_iff_of_pos_left (by positivity)).1 (hc₀.trans_le h1)
    rw [Nat.cast_one, one_pow, div_one, Real.rpow_one, div_le_iff₀ h2, div_mul_eq_mul_div,
      div_mul_eq_mul_div, le_div_iff₀ hc₀, pow_succ]
    calc pa.u p * c₀ ≤ Λ * (C * Λ ^ (n * d) * htT (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p)) := by
          refine mul_le_mul huΛ (h1.trans ?_) hc₀.le (by linarith)
          gcongr
      _ = _ := by ring
  have hht0 : 0 ≤ (pa.u p / ((1 : ℕ) : ℝ) ^ (n * d)) ^ (1 : ℝ) /
      htT (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) :=
    div_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
  obtain ⟨hsum, hle⟩ := hCc fr.X 1 (Ideal.span {D}) p isPrimeToExceptionalSet_one hq
  rw [e1, e2]
  refine (tail_bound _ (fun y => archimedeanBracket (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) y ^ (-(n * d + 1 : ℝ)))
    (fun x => Real.rpow_nonneg (zero_le_one.trans (one_le_bracket _ _ _ _ _)) _) hsum f r
    (K := |C₁| * ((C / c₀ * Λ ^ (n * d + 1)) ^ ς * (H * nrm D * Λ) ^ b * (A₃ * Λ ^ d / nrm D) ^ s))
    (by positivity) fun x hx hfx => ?_).trans ?_
  · have hmem : ∀ i, ∃ z ∈ SIntegerRing₂ S, x i / T = (ζ i : F) / D / T + (D * (T : 𝓞 F) * ν : 𝓞 F) * z := by
      by_contra hcon
      exact hfx (by simp only [hf]; rw [(h43.1 _ _ _ hN).2 hcon, zero_mul])
    have hfx' : f x = cA fr.X 1 x p := by simp only [hf]; rw [(h43.1 _ _ _ hN).1 hmem, one_mul]
    choose z hz hxz using hmem
    have hxz' : ∀ i, x i - r i = (D : F) * ((T : 𝓞 F) * ν * T : 𝓞 F) * z i := fun i => by
      have := hxz i
      simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, hr] at this hD0 ⊢
      field_simp at this ⊢
      linear_combination this
    have hxS := (hCs _ _ _ _ isPrimeToExceptionalSet_one (hfx' ▸ hfx)).2
    have hY : ∀ a ∈ Ideal.span {D}, ∀ i, (a : F) * x i ∈ SIntegerRing₂ S := fun a ha i => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [ico_mul, mul_assoc, sub_eq_iff_eq_add.1 (hxz' i), mul_add]
      refine mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (add_mem (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _)
        (mul_mem (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (coe_ringOfIntegers_mem_sIntegerRing _)) (hz i))) ?_)
      simp only [hr]; rw [mul_div_cancel₀ _ hD0]; exact (ζ i).2
    refine ⟨⟨hY, hxS⟩, ?_⟩
    set B := archimedeanBracket (fr.c fr.X) (fr.c' fr.X) 1 (pa.g p) x with hB
    have hB1 : 1 ≤ B := one_le_bracket _ _ _ _ _
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hz0 : z i ≠ 0 := fun h0 => hi (sub_eq_zero.1 (by rw [hxz', h0, mul_zero]))
    have hfar := far hD ((PrimeTo.mul hT hν).mul hT) (hz i) hz0 hCs' (B := (1 + C * H) * Λ * B)
      (fun v hv => ?_) fun σ => ?_
    · have hBs : B ^ (-(d * s)) ≤ (A₃ * Λ ^ d / nrm D) ^ s := by
        rw [Real.rpow_neg (by linarith), Real.rpow_natCast_mul (by linarith),
          ← Real.inv_rpow (by positivity)]
        refine Real.rpow_le_rpow (by positivity) ?_ hs0
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hnD, one_mul]
        refine hfar.trans_eq ?_
        rw [hA₃, mul_pow, mul_pow]; ring
      rw [hfx']
      refine (hC₁ _ 1 _ x p isPrimeToExceptionalSet_one hq hY).trans ?_
      rw [← hB, neg_add, Real.rpow_add (by linarith)]
      calc _ ≤ |C₁| * (C / c₀ * Λ ^ (n * d + 1)) ^ ς * (H * nrm D * Λ) ^ b *
            (B ^ (-(n * d + 1 : ℝ)) * (A₃ * Λ ^ d / nrm D) ^ s) := by
            gcongr; exact le_abs_self _
        _ = _ := by ring
    · rw [← hxz']
      refine (finitePlaceAbs₂_sub_le v _ _).trans (max_le (le_max_of_le_right (le_max_of_le_left (hxS v hv i)))
        (le_max_of_le_right (le_max_of_le_right ?_)))
      rw [finitePlaceAbs_eq_norm_embedding]
      exact (hζ.2 i ⟨v, hv⟩).trans (hQ ⟨⟨v, hv⟩, rfl⟩)
    · rw [← hxz', map_sub]
      have h1 := h.abs_realPlace_le_mul_archimedeanBracket_sub_one fr.X le_rfl (pa.g_unit p) x σ i
      rw [Nat.cast_one, mul_one, ← hB, ← hH] at h1
      have h2 : |σ (r i)| ≤ Λ :=
        ((norm_le_pi_norm ((emb S r).1 i) σ).trans (norm_le_pi_norm (emb S r).1 i)).trans hζ.1
      have h3 : C * H * gnorm (pa.g p) * (B - 1) ≤ C * H * Λ * B := by gcongr; linarith
      have h4 : Λ ≤ Λ * B := le_mul_of_one_le_right (by linarith) hB1
      refine (abs_sub _ _).trans ?_
      nlinarith
  · have h1 : Cc * cellHeightBound fr pa fr.X 1 (Ideal.span {D}) p ^ (2 * n * d) ≤
        |Cc| * (H * nrm D * Λ) ^ (2 * n * d) := by gcongr; exact le_abs_self _
    refine (mul_le_mul_of_nonneg_left (hle.trans h1) (by positivity)).trans_eq ?_
    have := cell_bound_pow_prod_eq (Λ := Λ) (N := nrm D) (A₁ := C / c₀) (A₂ := H) (A₃ := A₃) (ς := ς) (b := b)
      (k := n * d + 1) (m := 2 * n * d) (d := d) (by linarith) hnD (by positivity) hH0.le
      (by positivity)
    rw [← hs] at this
    linear_combination |C₁| * |Cc| * this
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ} {𝓛 P : Type}
  [TopologicalSpace P]

theorem cell_ne_X {fr : Frames S n 𝓛} {pa : Params F n P} {c₀ C ς b s E Λ : ℝ} {d : ℕ}
    (hd : Module.finrank ℚ F = d) (h : Lemma41 fr d c₀ C) (hς : 0 ≤ ς) (hb : 0 ≤ b)
    (hs : 2 * (b + s) ≤ ς) (hE : 1 ≤ E) {e₀ D ν : 𝓞 F} (he : e₀ ≠ 0) (hD : D ≠ 0) (hν : ν ≠ 0)
    (hνD : nrm ν ≤ nrm D) {T : ℕ} (hT : 1 ≤ T) (h1 : nrm D ≤ (T : ℝ) ^ d)
    (h2 : (T : ℝ) ^ d ≤ E * nrm D) {p : P} (hΛ : pa.parameterSizeBound p ≤ Λ) {L : 𝓛} (hL : L ≠ fr.X) :
    (pa.u p / (T : ℝ) ^ (n * d) / htT (fr.c L) (fr.c' L) T (pa.g p)) ^ ς *
      cellHeightBound fr pa L T (Ideal.span {e₀ * (D * (T : 𝓞 F) * ν)}) p ^ b ≤
      C ^ ς * (E ^ 2 * nrm e₀) ^ b * c₀ ^ (b + s - ς) * Λ ^ ((n * d + 1 : ℝ) * ς + b) *
        nrm D ^ (4 * b - ς) * htH (fr.c L) (fr.c' L) ^ (-s) := by
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  have hu := pa.u_pos p
  have hg := h0.trans_le (h.gnorm_ge _ (pa.g_unit p))
  have hu' := inv_pos.2 hu
  have hgΛ : gnorm (pa.g p) ≤ Λ := by unfold Params.parameterSizeBound at hΛ; linarith
  have huΛ : pa.u p ≤ Λ := by unfold Params.parameterSizeBound at hΛ; linarith
  have hΛ0 : 0 < Λ := hu.trans_le huΛ
  have hH := h.H_ge L
  have hH0 := h0.trans_le hH
  have hA := h.H_le_A L T hT
  have hAT := h.A_le_T L T _ hT (pa.g_unit p)
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have hD0 := nrm_pos hD
  have he0 := nrm_pos he
  have hν0 := nrm_pos hν
  have hHT : 0 < htT (fr.c L) (fr.c' L) T (pa.g p) :=
    (mul_pos_iff_of_pos_left (by positivity)).1 ((hH0.trans_le hA).trans_le hAT)
  have hT' : (T : 𝓞 F) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.1 hT
  refine cell_real (HA := htA (fr.c L) (fr.c' L) T) (by positivity) h0 hH hA hD0 ?_ hΛ0
    (by linarith) ?_ (lt_of_lt_of_le (pow_pos h0 2) (h.sq_le_cellHeightBound pa L hT (by simp [he, hD, hν, hT']) p))
    (by positivity) ?_ hς hb hs
  · refine le_trans ?_ (h.A_ge L T hT hL)
    rw [mul_comm 2 d, pow_mul]; gcongr
  · calc _ ≤ pa.u p / (T : ℝ) ^ (n * d) / htT (fr.c L) (fr.c' L) T (pa.g p) *
          (C * gnorm (pa.g p) ^ (n * d) * (T : ℝ) ^ (n * d) * htT (fr.c L) (fr.c' L) T (pa.g p)) :=
          mul_le_mul_of_nonneg_left hAT (by positivity)
      _ = C * (gnorm (pa.g p) ^ (n * d) * pa.u p) := by field_simp
      _ ≤ C * (Λ ^ (n * d) * Λ) := by gcongr
      _ = _ := by rw [← pow_succ]; norm_cast
  · rw [cellHeightBound, ← nrm_eq_absNorm, nrm_mul, nrm_mul, nrm_mul, nrm_natCast, hd]
    calc _ ≤ htH (fr.c L) (fr.c' L) * (E * nrm D) * (nrm e₀ * (nrm D * (E * nrm D) * nrm D)) * Λ := by
          gcongr
      _ = _ := by ring

theorem aside (h41 : StLemma41) (hc : StCount) (hX : StCellX) : StAside := by
  intro n d b₀ b hn hb₀ hb
  refine ⟨2 * (b + 2 * n * d + (2 * n ^ 2 * d + 1)), n * b₀ + 4 * (b + 2 * n * d), by positivity,
    fun ς hς => ?_⟩
  have hς0 : 0 ≤ ς := le_trans (by positivity) hς
  obtain ⟨M₁, hM₁, hX⟩ := hX n d b hn hb ς hς0
  refine ⟨M₁ + ((n * d + 1 : ℝ) * ς + (b + 2 * n * d)), by positivity, ?_⟩
  intro F _ _ _ S hd 𝓛 P _ fr pa aA cA ϱ' h43 h42 hϱ E i₀
  obtain ⟨C₁, hC₁, hX⟩ := hX F S hd 𝓛 P fr pa aA cA ϱ' h43 h42 (fun T hT => (hϱ T hT).2) i₀
  obtain ⟨c₀, C, h⟩ := h41 F S n 𝓛 fr hn
  obtain ⟨e₀, C₂, he₀, hC₂, hcell⟩ := cell_sum hc hn h h43 h42
  rw [hd] at h hcell hϱ
  obtain ⟨E', hE', hEE⟩ : ∃ E' : ℝ, 1 ≤ E' ∧ E ≤ E' := ⟨max 1 E, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, hK⟩ : ∃ K, K = C₂ * (C ^ ς * (E' ^ 2 * nrm e₀) ^ (b + 2 * n * d) *
    c₀ ^ (b + 2 * n * d + (2 * n ^ 2 * d + 1) - ς)) := ⟨_, rfl⟩
  have h0 := h.c₀_pos
  have hC := h.one_le_C
  have hK0 : 0 ≤ K := by have := nrm_pos he₀; rw [hK]; positivity
  have hH : ∀ L, 0 ≤ htH (fr.c L) (fr.c' L) ^ (-(2 * n ^ 2 * d + 1 : ℝ)) := fun L =>
    Real.rpow_nonneg (h0.le.trans (h.H_ge L)) _
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑' L, htH (fr.c L) (fr.c' L) ^ (-(2 * n ^ 2 * d + 1 : ℝ)) := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := hZ ▸ tsum_nonneg hH
  refine ⟨C₁ + E' ^ (n * b₀) * K * Z, fun D ν T hD hν hνD hT h1 h2 Λ p hΛ hp ζ hζ => ?_⟩
  have hD1 := one_le_nrm hD.1
  have h2' : (T : ℝ) ^ d ≤ E' * nrm D := h2.trans (by gcongr)
  have hN : PrimeTo S (D * (T : 𝓞 F) * ν) := (hD.mul hT).mul hν
  have hr : ∀ i, ((D * (T : 𝓞 F) * ν : 𝓞 F) : F) * ((ζ i : F) / D / T) ∈ SIntegerRing₂ S := fun i => by
    have h3 := hD.coe_ne_zero
    have h4 : (T : F) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.1 hT.one_le
    have : ((D * (T : 𝓞 F) * ν : 𝓞 F) : F) * ((ζ i : F) / D / T) = (ν : F) * ζ i := by
      push_cast; field_simp
    rw [this]; exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing ν) (ζ i).2
  obtain ⟨W, hW⟩ : ∃ W, W = K * Λ ^ ((n * d + 1 : ℝ) * ς + (b + 2 * n * d)) *
    nrm D ^ (4 * (b + 2 * n * d) - ς) := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by linarith
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hsplit := tsum_split (fun Ly : 𝓛 × (Fin n → F) =>
      aA Ly.1 (fun i => (ζ i : F) / D / T) (D * (T : 𝓞 F) * ν) Ly.2 * cA Ly.1 T Ly.2 p) fr.X
    (fun L => W * htH (fr.c L) (fr.c' L) ^ (-(2 * n ^ 2 * d + 1 : ℝ))) (h.summable.mul_left W)
    (fun L => mul_nonneg hW0 (hH L)) (fun L => (hcell L T _ _ p hT hN hr).1) fun L hL => by
      refine (hcell L T _ _ p hT hN hr).2.trans ((mul_le_mul_of_nonneg_left
        (cell_ne_X hd h hς0 (by positivity) hς hE' he₀ hD.1 hν.1 hνD hT.one_le h1 h2' hp hL)
        hC₂).trans (le_of_eq ?_))
      rw [hW, hK]; ring
  rw [tsum_mul_left, ← hZ] at hsplit
  have hXX := hX D ν T hD hν hT h1 Λ p hΛ hp ζ hζ
  have hρ : ‖ϱ' T‖ ≤ E' ^ (n * b₀) * nrm D ^ (n * b₀) := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact (hϱ T hT).1.trans (Real.rpow_le_rpow (by positivity) h2' (by positivity))
  have tri : ∀ c r A B : ℂ, ‖c - r * A‖ ≤ ‖c - r * B‖ + ‖r‖ * ‖A - B‖ := fun c r A B => by
    rw [← norm_mul, show c - r * A = (c - r * B) - r * (A - B) by ring]; exact norm_sub_le _ _
  refine (tri _ _ _ _).trans ((add_le_add hXX (mul_le_mul hρ hsplit (norm_nonneg _)
    (by positivity))).trans ?_)
  rw [add_mul, add_mul]
  refine add_le_add ?_ ?_
  · refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith)
      (le_add_of_nonneg_right (by positivity))) hC₁) (Real.rpow_le_rpow_of_exponent_le hD1 ?_)
      (by positivity) (by positivity)
    have : 0 ≤ n * b₀ + 4 * (b + 2 * n * d) := by positivity
    linarith
  · have e : nrm D ^ (n * b₀ + 4 * (b + 2 * n * d) - ς) =
        nrm D ^ (n * b₀) * nrm D ^ (4 * (b + 2 * n * d) - ς) := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    have e2 : Λ ^ ((n * d + 1 : ℝ) * ς + (b + 2 * n * d)) ≤
        Λ ^ (M₁ + ((n * d + 1 : ℝ) * ς + (b + 2 * n * d))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_add_of_nonneg_left hM₁)
    rw [e, hW]
    calc _ = E' ^ (n * b₀) * K * Z * Λ ^ ((n * d + 1 : ℝ) * ς + (b + 2 * n * d)) *
          (nrm D ^ (n * b₀) * nrm D ^ (4 * (b + 2 * n * d) - ς)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e2 (by positivity))
          (by positivity)

theorem aside' (h41 : StLemma41) : StAside := aside h41 (stCount h41) (cell_bound_of_height_bounds_of_count h41 (stCount h41))
end CellEstimates
end
end
