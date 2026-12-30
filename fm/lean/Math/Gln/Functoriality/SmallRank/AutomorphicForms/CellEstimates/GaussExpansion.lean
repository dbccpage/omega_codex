import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Statement
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

def StT : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePrime F)), ∃ E : ℝ, ∀ x : ℝ, 1 ≤ x →
    ∃ T : ℕ, IsPrimeToExceptionalSet S T ∧ x ≤ (T : ℝ) ^ Module.finrank ℚ F ∧ (T : ℝ) ^ Module.finrank ℚ F ≤ E * x

def StAside : Prop :=
  ∀ (n d : ℕ) (b₀ b : ℝ), 1 ≤ n → 0 ≤ b₀ → 0 ≤ b → ∃ b' b'' : ℝ, 0 ≤ b'' ∧
    ∀ ς : ℝ, b' ≤ ς → ∃ M : ℝ, 0 ≤ M ∧
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → ∀ (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛)
      (pa : Params F n P) (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ)
      (cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ) (ϱ' : ℕ → ℂ), FrameIndicatorProperties fr aA → Lemma42 fr pa 1 ς b cA →
      (∀ T, IsPrimeToExceptionalSet S T → ‖ϱ' T‖ ≤ ((T : ℝ) ^ Module.finrank ℚ F) ^ (n * b₀) ∧
        ∀ r p, cA fr.X 1 r p = ϱ' T * cA fr.X T (fun i => r i / T) p) →
      ∀ (E : ℝ) (i₀ : ℕ), ∃ C : ℝ, ∀ (D ν : 𝓞 F) (T : ℕ), PrimeTo S D → PrimeTo S ν →
        nrm ν ≤ nrm D → IsPrimeToExceptionalSet S T → nrm D ≤ (T : ℝ) ^ d → (T : ℝ) ^ d ≤ E * nrm D →
        ∀ Λ p, 2 ≤ Λ → pa.parameterSizeBound p ≤ Λ → ∀ ζ : Fin n → SIntegerRing₂ S,
          emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
          ‖cA fr.X 1 (fun i => (ζ i : F) / D) p - ϱ' T * ∑' Ly : 𝓛 × (Fin n → F),
              aA Ly.1 (fun i => (ζ i : F) / D / T) (D * (T : 𝓞 F) * ν) Ly.2 * cA Ly.1 T Ly.2 p‖
            ≤ C * Λ ^ M * nrm D ^ (b'' - ς)

end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

def StCellX : Prop :=
  ∀ (n d : ℕ) (b : ℝ), 1 ≤ n → 0 ≤ b → ∀ ς : ℝ, 0 ≤ ς → ∃ M : ℝ, 0 ≤ M ∧
    ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S : Finset (FinitePrime F)),
      Module.finrank ℚ F = d → ∀ (𝓛 P : Type) [TopologicalSpace P] (fr : Frames S n 𝓛)
      (pa : Params F n P) (aA : 𝓛 → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ)
      (cA : 𝓛 → ℕ → (Fin n → F) → P → ℂ) (ϱ' : ℕ → ℂ), FrameIndicatorProperties fr aA → Lemma42 fr pa 1 ς b cA →
      (∀ T, IsPrimeToExceptionalSet S T → ∀ r p, cA fr.X 1 r p = ϱ' T * cA fr.X T (fun i => r i / T) p) →
      ∀ i₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D ν : 𝓞 F) (T : ℕ), PrimeTo S D → PrimeTo S ν →
        IsPrimeToExceptionalSet S T → nrm D ≤ (T : ℝ) ^ d →
        ∀ Λ p, 2 ≤ Λ → pa.parameterSizeBound p ≤ Λ → ∀ ζ : Fin n → SIntegerRing₂ S,
          emb S (fun i => (ζ i : F) / D) ∈ box S n i₀ Λ →
          ‖cA fr.X 1 (fun i => (ζ i : F) / D) p - ϱ' T * ∑' y : Fin n → F,
              aA fr.X (fun i => (ζ i : F) / D / T) (D * (T : 𝓞 F) * ν) y * cA fr.X T y p‖
            ≤ C * Λ ^ M * nrm D ^ (-ς)
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F]

theorem nrm_nonneg (a : 𝓞 F) : 0 ≤ nrm a := abs_nonneg _
theorem nrm_mul (a b : 𝓞 F) : nrm (a * b) = nrm a * nrm b := by simp [nrm, abs_mul]
theorem nrm_one : nrm (1 : 𝓞 F) = 1 := by simp [nrm]
theorem nrm_pow (a : 𝓞 F) (k : ℕ) : nrm (a ^ k) = nrm a ^ k := by simp [nrm, abs_pow]
theorem nrm_eq_absNorm (a : 𝓞 F) : nrm a = (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  rw [Ideal.absNorm_span_singleton, nrm, Nat.cast_natAbs, Int.cast_abs]
theorem nrm_eq_card (a : 𝓞 F) : nrm a = (Nat.card (𝓞 F ⧸ Ideal.span {a}) : ℝ) := by
  rw [nrm_eq_absNorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
theorem nrm_natCast (m : ℕ) : nrm (m : 𝓞 F) = (m : ℝ) ^ Module.finrank ℚ F := by
  have : (m : 𝓞 F) = algebraMap ℤ (𝓞 F) (m : ℤ) := by simp
  rw [nrm, this, Algebra.norm_algebraMap, RingOfIntegers.rank]; simp
theorem one_le_nrm {a : 𝓞 F} (ha : a ≠ 0) : 1 ≤ nrm a := by
  have : Algebra.norm ℤ a ≠ 0 := by simpa using ha
  rw [nrm, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
theorem nrm_pos {a : 𝓞 F} (ha : a ≠ 0) : 0 < nrm a := lt_of_lt_of_le one_pos (one_le_nrm ha)
theorem nrm_unit (u : (𝓞 F)ˣ) : nrm (u : 𝓞 F) = 1 := by
  rw [nrm_eq_absNorm, Ideal.span_singleton_eq_top.2 u.isUnit]; simp
theorem absNorm_le_nrm {I : Ideal (𝓞 F)} {a : 𝓞 F} (ha : a ≠ 0) (h : a ∈ I) :
    (Ideal.absNorm I : ℝ) ≤ nrm a := by
  rw [nrm_eq_absNorm]
  have h1 := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).2 h)
  have h2 : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; simpa using ha
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero h2) h1
theorem one_le_absNorm {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) : (1 : ℝ) ≤ Ideal.absNorm I := by
  have : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  exact_mod_cast Nat.pos_of_ne_zero this
theorem finrank_pos' : 1 ≤ Module.finrank ℚ F := Module.finrank_pos

def realEquiv [IsTotallyReal F] : RPl F ≃ (F →+* ℂ) where
  toFun σ := Complex.ofRealHom.comp σ
  invFun φ := (IsTotallyReal.complexEmbedding_isReal φ).embedding
  left_inv σ := by ext x; rfl
  right_inv φ := by ext x; exact (IsTotallyReal.complexEmbedding_isReal φ).coe_embedding_apply x
theorem card_realPlaces_eq_finrank₂ [IsTotallyReal F] : Fintype.card (RPl F) = Module.finrank ℚ F := by
  rw [← Embeddings.card F ℂ]; exact Fintype.card_congr realEquiv
instance nonempty_RPl [IsTotallyReal F] : Nonempty (RPl F) := by
  rw [← Fintype.card_pos_iff, card_realPlaces_eq_finrank₂]; exact finrank_pos'
theorem prod_abs_eq_norm [IsTotallyReal F] (x : F) :
    ∏ σ : RPl F, |σ x| = |((Algebra.norm ℚ x : ℚ) : ℝ)| := by
  have h := congr_arg (‖·‖) (Algebra.norm_eq_prod_embeddings ℚ ℂ x)
  simp only [eq_ratCast, Complex.norm_ratCast, norm_prod] at h
  rw [h]
  refine Fintype.prod_equiv (realEquiv.trans (RingHom.equivRatAlgHom F ℂ)) _ _ fun σ => ?_
  simp [realEquiv, RingHom.equivRatAlgHom_apply]
theorem nrm_eq_prod [IsTotallyReal F] (a : 𝓞 F) : nrm a = ∏ σ : RPl F, |σ (a : F)| := by
  rw [prod_abs_eq_norm, nrm, ← Algebra.coe_norm_int]; simp
theorem exists_one_le_abs [IsTotallyReal F] {a : 𝓞 F} (ha : a ≠ 0) :
    ∃ σ : RPl F, 1 ≤ |σ (a : F)| := by
  by_contra h
  push Not at h
  have h1 := one_le_nrm ha
  rw [nrm_eq_prod] at h1
  have := Finset.prod_lt_prod_of_nonempty₀ (s := Finset.univ) (f := fun σ : RPl F => |σ (a : F)|)
    (g := fun _ => (1 : ℝ)) (fun σ _ => by simpa using ha) (fun σ _ => h σ) Finset.univ_nonempty
  simp only [Finset.prod_const_one] at this
  linarith
theorem exists_root_le_abs [IsTotallyReal F] (x : F) :
    ∃ σ : RPl F, ∏ τ : RPl F, |τ x| ≤ |σ x| ^ Module.finrank ℚ F := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun σ : RPl F => |σ x|)
    Finset.univ_nonempty
  refine ⟨σ, ?_⟩
  rw [← card_realPlaces_eq_finrank₂, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hσ

theorem finitePlaceAbs_eq_norm_embedding (v : FinitePrime F) (x : F) : finitePlaceAbs₂ v x = ‖FinitePlace.embedding v x‖ := (FinitePlace.norm_embedding v x).symm
theorem finitePlaceAbs₂_nonneg (v : FinitePrime F) (x : F) : 0 ≤ finitePlaceAbs₂ v x := by rw [finitePlaceAbs_eq_norm_embedding]; exact norm_nonneg _
theorem finitePlaceAbs₂_pos (v : FinitePrime F) {x : F} (hx : x ≠ 0) : 0 < finitePlaceAbs₂ v x := AbsoluteValue.pos _ hx
theorem finitePlaceAbs₂_zero (v : FinitePrime F) : finitePlaceAbs₂ v (0 : F) = 0 := map_zero (NumberField.HeightOneSpectrum.adicAbv F v)
theorem finitePlaceAbs₂_one (v : FinitePrime F) : finitePlaceAbs₂ v (1 : F) = 1 := map_one (NumberField.HeightOneSpectrum.adicAbv F v)
theorem finitePlaceAbs₂_neg (v : FinitePrime F) (x : F) : finitePlaceAbs₂ v (-x) = finitePlaceAbs₂ v x := AbsoluteValue.map_neg _ x
theorem finitePlaceAbs₂_mul (v : FinitePrime F) (x y : F) : finitePlaceAbs₂ v (x * y) = finitePlaceAbs₂ v x * finitePlaceAbs₂ v y := map_mul (NumberField.HeightOneSpectrum.adicAbv F v) x y
theorem finitePlaceAbs₂_pow (v : FinitePrime F) (x : F) (k : ℕ) : finitePlaceAbs₂ v (x ^ k) = finitePlaceAbs₂ v x ^ k := map_pow (NumberField.HeightOneSpectrum.adicAbv F v) x k
theorem finitePlaceAbs₂_inv (v : FinitePrime F) (x : F) : finitePlaceAbs₂ v x⁻¹ = (finitePlaceAbs₂ v x)⁻¹ := map_inv₀ (NumberField.HeightOneSpectrum.adicAbv F v) x
theorem finitePlaceAbs₂_div (v : FinitePrime F) (x y : F) : finitePlaceAbs₂ v (x / y) = finitePlaceAbs₂ v x / finitePlaceAbs₂ v y := map_div₀ (NumberField.HeightOneSpectrum.adicAbv F v) x y
theorem finitePlaceAbs₂_add_le (v : FinitePrime F) (x y : F) : finitePlaceAbs₂ v (x + y) ≤ max (finitePlaceAbs₂ v x) (finitePlaceAbs₂ v y) := NumberField.HeightOneSpectrum.adicAbv_add_le_max F v x y
theorem finitePlaceAbs₂_sub_le (v : FinitePrime F) (x y : F) : finitePlaceAbs₂ v (x - y) ≤ max (finitePlaceAbs₂ v x) (finitePlaceAbs₂ v y) := by
  rw [sub_eq_add_neg, ← finitePlaceAbs₂_neg v y]; exact finitePlaceAbs₂_add_le v x (-y)
theorem finitePlaceAbs₂_sum_le (v : FinitePrime F) {ι : Type*} (s : Finset ι) (f : ι → F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, finitePlaceAbs₂ v (f i) ≤ C) : finitePlaceAbs₂ v (∑ i ∈ s, f i) ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [finitePlaceAbs₂_zero] using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (finitePlaceAbs₂_add_le _ _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))
theorem finitePlaceAbs₂_int_le_one (v : FinitePrime F) (a : 𝓞 F) : finitePlaceAbs₂ v (a : F) ≤ 1 := by rw [finitePlaceAbs_eq_norm_embedding]; exact FinitePlace.norm_le_one F v a
theorem finitePlaceAbs₂_int_eq_one_iff (v : FinitePrime F) (a : 𝓞 F) : finitePlaceAbs₂ v (a : F) = 1 ↔ a ∉ v.asIdeal := by
  rw [finitePlaceAbs_eq_norm_embedding]; exact FinitePlace.norm_eq_one_iff_notMem F v a
theorem absValue_lt_one_iff_mem_asIdeal (v : FinitePrime F) (a : 𝓞 F) : finitePlaceAbs₂ v (a : F) < 1 ↔ a ∈ v.asIdeal := by
  rw [finitePlaceAbs_eq_norm_embedding]; exact FinitePlace.norm_lt_one_iff_mem F v a
theorem absValue_le_one_iff_valuation_le_one (v : FinitePrime F) (x : F) : finitePlaceAbs₂ v x ≤ 1 ↔ v.valuation F x ≤ 1 := by
  rw [finitePlaceAbs₂, NumberField.HeightOneSpectrum.adicAbv_def,
    ← WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)]
  norm_cast
theorem absValue_hasFiniteMulSupport {x : F} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePrime F => finitePlaceAbs₂ v x := by
  have := (FinitePlace.hasFiniteMulSupport hx).preimage
    (FinitePlace.equivHeightOneSpectrum (K := F)).symm.injective.injOn
  refine this.subset fun v hv => ?_
  simpa [FinitePlace.equivHeightOneSpectrum_symm_apply, finitePlaceAbs_eq_norm_embedding] using hv
theorem exists_absValue_pow_mul_le_one (T : Finset (FinitePrime F)) (y : F) (h : ∀ v ∈ T, finitePlaceAbs₂ v y < 1)
    (c : FinitePrime F → ℝ) : ∃ k : ℕ, ∀ v ∈ T, finitePlaceAbs₂ v y ^ k * c v ≤ 1 := by
  have : ∀ᶠ k : ℕ in Filter.atTop, ∀ v ∈ T, finitePlaceAbs₂ v y ^ k * c v ≤ 1 := by
    rw [Filter.eventually_all_finset]
    intro v hv
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (finitePlaceAbs₂_nonneg v y) (h v hv)).mul_const (c v)
    rw [zero_mul] at this
    exact this.eventually (eventually_le_nhds one_pos)
  exact this.exists

variable {S : Finset (FinitePrime F)}
theorem mem_sIntegerRing_iff_finitePlaceAbs_le_one (x : F) : x ∈ SIntegerRing₂ S ↔ ∀ v ∉ S, finitePlaceAbs₂ v x ≤ 1 := by
  simp only [absValue_le_one_iff_valuation_le_one]; rfl
theorem coe_ringOfIntegers_mem_sIntegerRing (a : 𝓞 F) : (a : F) ∈ SIntegerRing₂ S := (SIntegerRing₂ S).algebraMap_mem a
theorem exists_integer_of_absValue_le_one {x : F} (h : ∀ v, finitePlaceAbs₂ v x ≤ 1) : ∃ a : 𝓞 F, (a : F) = x := 
  HeightOneSpectrum.mem_integers_of_valuation_le_one F x fun v => (absValue_le_one_iff_valuation_le_one v x).1 (h v)
theorem exists_ringOfIntegers_eq_of_mem_sIntegerRing {x : F} (hx : x ∈ SIntegerRing₂ S) (h : ∀ v ∈ S, finitePlaceAbs₂ v x ≤ 1) :
    ∃ a : 𝓞 F, (a : F) = x := 
  exists_integer_of_absValue_le_one fun v => by
    by_cases hv : v ∈ S
    exacts [h v hv, (mem_sIntegerRing_iff_finitePlaceAbs_le_one x).1 hx v hv]
theorem exists_clear (S : Finset (FinitePrime F)) (Cs : ℝ) : ∃ m : ℕ, 1 ≤ m ∧ ∀ x ∈ SIntegerRing₂ S,
    (∀ v ∈ S, finitePlaceAbs₂ v x ≤ Cs) → ∃ a : 𝓞 F, (a : F) = m * x := by
  let m₀ : ℕ := ∏ v ∈ S, Ideal.absNorm v.asIdeal
  have h0 : 1 ≤ m₀ := Finset.one_le_prod' fun v _ =>
    (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have h1 : ∀ v ∈ S, finitePlaceAbs₂ v ((m₀ : 𝓞 F) : F) < 1 := fun v hv => by
    rw [absValue_lt_one_iff_mem_asIdeal]
    obtain ⟨c, hc⟩ : Ideal.absNorm v.asIdeal ∣ m₀ := Finset.dvd_prod_of_mem _ hv
    rw [hc, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  obtain ⟨k, hk⟩ := exists_absValue_pow_mul_le_one S _ h1 fun _ => Cs
  refine ⟨m₀ ^ k, Nat.one_le_pow _ _ h0, fun x hx hS => exists_ringOfIntegers_eq_of_mem_sIntegerRing
    (mul_mem (natCast_mem _ _) hx) fun v hv => ?_⟩
  have := hk v hv
  rw [finitePlaceAbs₂_mul, Nat.cast_pow, finitePlaceAbs₂_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (hS v hv) (pow_nonneg (finitePlaceAbs₂_nonneg _ _) _)) ?_
  simpa using this
theorem exists_den (x : F) : ∃ m : ℕ, 1 ≤ m ∧ ∃ a : 𝓞 F, (a : F) = m * x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  have hb0 := nonZeroDivisors.ne_zero hb
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {b}))
  refine ⟨Ideal.absNorm (Ideal.span {b}), ?_, c * a, ?_⟩
  · have := one_le_nrm hb0
    rw [nrm_eq_absNorm] at this; exact_mod_cast this
  · have h2 : ((Ideal.absNorm (Ideal.span {b}) : ℕ) : F) = (c : F) * (b : F) := by
      have := congr_arg (algebraMap (𝓞 F) F) hc
      simpa using this.symm
    have hb1 : (b : F) ≠ 0 := by simpa using hb0
    rw [h2]; simp only [RingOfIntegers.coe_eq_algebraMap, map_mul] at *; field_simp

theorem PrimeTo.ne_zero {a : 𝓞 F} (h : PrimeTo S a) : a ≠ 0 := h.1
theorem PrimeTo.coe_ne_zero {a : 𝓞 F} (h : PrimeTo S a) : (a : F) ≠ 0 := by simpa using h.1
theorem PrimeTo.absValue_eq_one_of_primeTo {a : 𝓞 F} (h : PrimeTo S a) {v : FinitePrime F} (hv : v ∈ S) :
    finitePlaceAbs₂ v (a : F) = 1 := (finitePlaceAbs₂_int_eq_one_iff v a).2 (h.2 v hv)
theorem primeTo_one : PrimeTo S (1 : 𝓞 F) := ⟨one_ne_zero, fun v _ h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩
theorem PrimeTo.mul {a b : 𝓞 F} (ha : PrimeTo S a) (hb : PrimeTo S b) : PrimeTo S (a * b) := 
  ⟨mul_ne_zero ha.1 hb.1, fun v hv h => (v.isPrime.mem_or_mem h).elim (ha.2 v hv) (hb.2 v hv)⟩
theorem PrimeTo.pow {a : 𝓞 F} (ha : PrimeTo S a) (k : ℕ) : PrimeTo S (a ^ k) := by
  induction k with
  | zero => simpa using primeTo_one
  | succ k ih => rw [pow_succ]; exact ih.mul ha
theorem PrimeTo.unit_mul {a : 𝓞 F} (ha : PrimeTo S a) (u : (𝓞 F)ˣ) : PrimeTo S (u * a) := 
  PrimeTo.mul ⟨u.ne_zero, fun v _ h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)⟩ ha
theorem IsPrimeToExceptionalSet.one_le {T : ℕ} (h : IsPrimeToExceptionalSet S T) : 1 ≤ T := Nat.pos_of_ne_zero fun h0 => h.1 (by simp [h0])
theorem isPrimeToExceptionalSet_one : IsPrimeToExceptionalSet S 1 := by simpa [IsPrimeToExceptionalSet] using primeTo_one
theorem IsPrimeToExceptionalSet.pow {T : ℕ} (h : IsPrimeToExceptionalSet S T) (k : ℕ) : IsPrimeToExceptionalSet S (T ^ k) := by simpa [IsPrimeToExceptionalSet] using PrimeTo.pow h k
theorem exists_prime_isPrimeToExceptionalSet (S : Finset (FinitePrime F)) : ∃ l : ℕ, l.Prime ∧ IsPrimeToExceptionalSet S l := by
  obtain ⟨l, hl, hp⟩ := Nat.exists_infinite_primes (∑ v ∈ S, Ideal.absNorm v.asIdeal + 1)
  refine ⟨l, hp, by exact_mod_cast hp.ne_zero, fun v hv h => ?_⟩
  have h1 : Ideal.absNorm v.asIdeal < l :=
    lt_of_le_of_lt (Finset.single_le_sum (f := fun v : FinitePrime F => Ideal.absNorm v.asIdeal)
      (fun _ _ => Nat.zero_le _) hv) hl
  have h2 : Nat.Coprime l (Ideal.absNorm v.asIdeal) := (Nat.coprime_of_lt_prime
    (by have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega) h1 hp)
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 h2).map (Int.castRingHom (𝓞 F))
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  simp only [map_natCast]
  exact add_mem (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem _))
theorem exists_primeTo_den (S : Finset (FinitePrime F)) (x : F) :
    ∃ D : 𝓞 F, PrimeTo S D ∧ (D : F) * x ∈ SIntegerRing₂ S := by
  classical
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨1, primeTo_one, by simp⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · obtain ⟨m, hm, a, ha⟩ := exists_den x
    refine ⟨m, ⟨by exact_mod_cast Nat.pos_iff_ne_zero.1 hm, by simp⟩, ?_⟩
    have : ((m : 𝓞 F) : F) = m := by simp
    rw [this, ← ha]; exact coe_ringOfIntegers_mem_sIntegerRing a
  let T := (absValue_hasFiniteMulSupport hx).toFinset \ S
  obtain ⟨y, hy⟩ := IsDedekindDomain.exists_forall_sub_mem_ideal (s := S ∪ T)
    (fun v : FinitePrime F => v.asIdeal) (fun _ => 1) (fun v _ => v.prime)
    (fun v _ w _ h h' => h (HeightOneSpectrum.ext h')) (fun v => if v.1 ∈ S then 1 else 0)
  have hS : ∀ v ∈ S, y ∉ v.asIdeal := fun v hv h => by
    have := hy v (Finset.mem_union_left _ hv)
    simp only [hv, if_true, pow_one] at this
    apply v.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]; simpa using sub_mem h this
  have hP : PrimeTo S y := ⟨fun h => hS v₀ hv₀ (by simp [h]), hS⟩
  have hT : ∀ v ∈ T, finitePlaceAbs₂ v (y : F) < 1 := fun v hv => by
    have := hy v (Finset.mem_union_right _ hv)
    have hv' : v ∉ S := (Finset.mem_sdiff.1 hv).2
    rw [absValue_lt_one_iff_mem_asIdeal]; simpa [hv'] using this
  obtain ⟨k, hk⟩ := exists_absValue_pow_mul_le_one T _ hT fun v => finitePlaceAbs₂ v x
  refine ⟨y ^ k, hP.pow k, (mem_sIntegerRing_iff_finitePlaceAbs_le_one _).2 fun v hv => ?_⟩
  by_cases hvT : v ∈ T
  · rw [finitePlaceAbs₂_mul]; simpa [finitePlaceAbs₂_pow] using hk v hvT
  · have : finitePlaceAbs₂ v x = 1 := by
      by_contra h; exact hvT (Finset.mem_sdiff.2 ⟨(Set.Finite.mem_toFinset _).2 h, hv⟩)
    rw [finitePlaceAbs₂_mul, this, mul_one]; exact finitePlaceAbs₂_int_le_one _ _

open Classical in
theorem finiteAbsOutside_eq_finprod (x : F) : finiteAbsOutside S x = ∏ᶠ v : FinitePrime F, if v ∈ S then 1 else finitePlaceAbs₂ v x := by
  unfold finiteAbsOutside
  congr 1; ext v; by_cases h : v ∈ S <;> simp [h]
open Classical in
theorem finiteAbsOutside_support {x : F} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePrime F => if v ∈ S then 1 else finitePlaceAbs₂ v x :=
  (absValue_hasFiniteMulSupport hx).subset fun v hv => by
    by_cases h : v ∈ S <;> simp_all
theorem prod_S_mul_finiteAbsOutside (S : Finset (FinitePrime F)) {x : F} (hx : x ≠ 0) :
    (∏ v ∈ S, finitePlaceAbs₂ v x) * finiteAbsOutside S x = |((Algebra.norm ℚ x : ℚ) : ℝ)|⁻¹ := by
  classical
  have h := FinitePlace.prod_eq_inv_abs_norm hx
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, ← finitePlaceAbs_eq_norm_embedding, Rat.cast_inv,
    Rat.cast_abs] at h
  have h1 : ∏ v ∈ S, finitePlaceAbs₂ v x = ∏ᶠ v : FinitePrime F, if v ∈ S then finitePlaceAbs₂ v x else 1 := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := S)]
    · exact Finset.prod_congr rfl fun v hv => by simp [hv]
    · intro v hv; by_contra h; simp_all
  rw [← h, h1, finiteAbsOutside_eq_finprod, ← finprod_mul_distrib _ (finiteAbsOutside_support hx)]
  · congr 1; ext v; split_ifs <;> simp
  · exact S.finite_toSet.subset fun v hv => by by_contra h; simp_all
theorem finiteAbsOutside_pos {x : F} (hx : x ≠ 0) : 0 < finiteAbsOutside S x := by
  rw [finiteAbsOutside_eq_finprod]
  exact finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) fun v => by
    split_ifs; exacts [one_pos, finitePlaceAbs₂_pos v hx]
theorem finiteAbsOutside_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : finiteAbsOutside S (x * y) = finiteAbsOutside S x * finiteAbsOutside S y := by
  rw [finiteAbsOutside_eq_finprod, finiteAbsOutside_eq_finprod, finiteAbsOutside_eq_finprod,
    ← finprod_mul_distrib (finiteAbsOutside_support hx) (finiteAbsOutside_support hy)]
  congr 1; ext v; split_ifs <;> simp [finitePlaceAbs₂_mul]
theorem finiteAbsOutside_le_one {x : F} (hx : x ∈ SIntegerRing₂ S) (h0 : x ≠ 0) : finiteAbsOutside S x ≤ 1 := by
  rw [finiteAbsOutside_eq_finprod]
  exact (finprod_induction (fun t : ℝ => 0 ≤ t ∧ t ≤ 1) ⟨zero_le_one, le_rfl⟩
    (fun _ _ h h' => ⟨mul_nonneg h.1 h'.1, mul_le_one₀ h.2 h'.1 h'.2⟩) fun v => by
    split_ifs with h
    exacts [⟨zero_le_one, le_rfl⟩, ⟨finitePlaceAbs₂_nonneg _ _, (mem_sIntegerRing_iff_finitePlaceAbs_le_one x).1 hx v h⟩]).2
theorem product_formula [IsTotallyReal F] (S : Finset (FinitePrime F)) {x : F} (hx : x ≠ 0) :
    (∏ σ : RPl F, |σ x|) * (∏ v ∈ S, finitePlaceAbs₂ v x) * finiteAbsOutside S x = 1 := by
  rw [mul_assoc, prod_S_mul_finiteAbsOutside S hx, prod_abs_eq_norm]
  have : ((Algebra.norm ℚ x : ℚ) : ℝ) ≠ 0 := by simpa using hx
  exact mul_inv_cancel₀ (abs_ne_zero.2 this)
theorem PrimeTo.finiteAbsOutside_eq {a : 𝓞 F} (h : PrimeTo S a) : finiteAbsOutside S (a : F) = (nrm a)⁻¹ := by
  have := prod_S_mul_finiteAbsOutside S h.coe_ne_zero
  rw [Finset.prod_eq_one fun v hv => h.absValue_eq_one_of_primeTo hv, one_mul] at this
  rw [this, nrm, ← Algebra.coe_norm_int]; simp
theorem le_prod_abs [IsTotallyReal F] {x : F} (hx : x ∈ SIntegerRing₂ S) (h0 : x ≠ 0) {Cs : ℝ}
    (h : ∀ v ∈ S, finitePlaceAbs₂ v x ≤ Cs) : 1 ≤ Cs ^ S.card * ∏ σ : RPl F, |σ x| := by
  have h1 := product_formula S h0
  have h2 := finiteAbsOutside_le_one hx h0
  have h3 : ∏ v ∈ S, finitePlaceAbs₂ v x ≤ Cs ^ S.card := by
    rw [← Finset.prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => finitePlaceAbs₂_nonneg _ _) h
  have h4 : 0 ≤ ∏ σ : RPl F, |σ x| := Finset.prod_nonneg fun _ _ => abs_nonneg _
  have h5 : 0 ≤ ∏ v ∈ S, finitePlaceAbs₂ v x := Finset.prod_nonneg fun _ _ => finitePlaceAbs₂_nonneg _ _
  calc (1 : ℝ) = _ := h1.symm
    _ ≤ (∏ σ : RPl F, |σ x|) * (∏ v ∈ S, finitePlaceAbs₂ v x) * 1 := by gcongr
    _ ≤ (∏ σ : RPl F, |σ x|) * Cs ^ S.card * 1 := by gcongr
    _ = _ := by ring
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates

theorem card_sep_le {κ : Type} [Fintype κ] (s : Set (κ → ℝ)) {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 ≤ R)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ i, ρ ≤ |x i - y i|) (x₀ : κ → ℝ)
    (hb : ∀ x ∈ s, ∀ i, |x i - x₀ i| ≤ R) :
    s.Finite ∧ (s.ncard : ℝ) ≤ (2 * R / ρ + 2) ^ Fintype.card κ := by
  classical
  let f : (κ → ℝ) → κ → ℤ := fun x i => ⌊(x i - x₀ i + R) / ρ⌋
  have hinj : Set.InjOn f s := fun x hx y hy h => by
    by_contra hne
    obtain ⟨i, hi⟩ := hsep x hx y hy hne
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congr_fun h i)
    rw [← sub_div, abs_div, abs_of_pos hρ, div_lt_one hρ] at h1
    have : x i - x₀ i + R - (y i - x₀ i + R) = x i - y i := by ring
    rw [this] at h1; linarith
  let B : Finset (κ → ℤ) := Fintype.piFinset fun _ => Finset.Icc 0 ⌊2 * R / ρ⌋
  have hmaps : ∀ x ∈ s, f x ∈ (B : Set (κ → ℤ)) := fun x hx => by
    simp only [B, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro i
    have := abs_le.1 (hb x hx i)
    exact ⟨Int.floor_nonneg.2 (div_nonneg (by linarith) hρ.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)⟩
  refine ⟨Set.Finite.of_finite_image (B.finite_toSet.subset (Set.image_subset_iff.2 hmaps)) hinj, ?_⟩
  have h1 := Set.ncard_le_ncard_of_injOn f hmaps hinj B.finite_toSet
  rw [Set.ncard_coe_finset, Fintype.card_piFinset] at h1
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, sub_zero] at h1
  refine le_trans (Nat.cast_le.2 h1) ?_
  rw [Nat.cast_pow]
  have h0 : 0 ≤ ⌊2 * R / ρ⌋ := Int.floor_nonneg.2 (by positivity)
  gcongr
  have h2 : (((⌊2 * R / ρ⌋ + 1).toNat : ℕ) : ℝ) = ((⌊2 * R / ρ⌋ + 1 : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  rw [h2]; push_cast; linarith [Int.floor_le (2 * R / ρ)]

theorem summable_int_one {s : ℝ} (hs : 1 < s) : Summable fun k : ℤ => (1 + |(k : ℝ)|) ^ (-s) := by
  have h : Summable fun k : ℕ => (1 + (k : ℝ)) ^ (-s) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -s < -1))
    simpa [add_comm] using this
  exact Summable.of_nat_of_neg (by simpa using h) (by simpa using h)

theorem summable_pi_prod (f : ℤ → ℝ) (h0 : ∀ k, 0 ≤ f k) (hf : Summable f) (κ : Type) [Fintype κ] :
    Summable fun k : κ → ℤ => ∏ i, f (k i) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : κ, ∑' k, f k)
    (fun k => Finset.prod_nonneg fun _ _ => h0 _) fun u => ?_
  let A : Finset ℤ := u.biUnion fun k => Finset.univ.image k
  calc ∑ k ∈ u, ∏ i, f (k i) ≤ ∑ k ∈ Fintype.piFinset fun _ : κ => A, ∏ i, f (k i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
          fun _ _ _ => Finset.prod_nonneg fun _ _ => h0 _
        rw [Fintype.mem_piFinset]
        exact fun i => Finset.mem_biUnion.2 ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    _ = ∏ _i : κ, ∑ k ∈ A, f k := (Finset.prod_univ_sum _ _).symm
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => h0 _)
        fun _ _ => hf.sum_le_tsum _ fun _ _ => h0 _

theorem norm_uncurry {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → κ → ℝ) :
    ‖Function.uncurry x‖ = ‖x‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j =>
      (norm_le_pi_norm (x j.1) j.2).trans (norm_le_pi_norm x j.1)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm (Function.uncurry x) (i, j)

theorem summable_int_pi (κ : Type) [Fintype κ] {t : ℝ} (ht : (Fintype.card κ : ℝ) < t) :
    Summable fun k : κ → ℤ => (1 + ‖k‖) ^ (-t) := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact Summable.of_finite
  have hN : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  set s := t / Fintype.card κ with hs
  have hs1 : 1 < s := by rw [hs, lt_div_iff₀ hN]; linarith
  have h1 : Summable fun k : ℤ => (1 + |(k : ℝ)|) ^ (-s) := summable_int_one hs1
  have h2 := summable_pi_prod (fun k : ℤ => (1 + |(k : ℝ)|) ^ (-s)) (fun k => by positivity) h1 κ
  refine h2.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have : -t = ∑ _i : κ, -s := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs]; field_simp
  rw [this, Real.rpow_sum_of_pos (by positivity)]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
  have := norm_le_pi_norm k i
  rw [Int.norm_eq_abs] at this; linarith

theorem tsum_sep_le (κ : Type) [Fintype κ] {t : ℝ} (ht : (Fintype.card κ : ℝ) < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (α : Type) (x : α → κ → ℝ), (∀ a b, a ≠ b → ∃ i, 1 ≤ |x a i - x b i|) →
      (Summable fun a => (1 + ‖x a‖) ^ (-t)) ∧ ∑' a, (1 + ‖x a‖) ^ (-t) ≤ C := by
  have ht0 : 0 < t := lt_of_le_of_lt (Nat.cast_nonneg _) ht
  have hs := (summable_int_pi κ ht).mul_left ((2 : ℝ) ^ t)
  refine ⟨∑' k : κ → ℤ, 2 ^ t * (1 + ‖k‖) ^ (-t), tsum_nonneg fun _ => by positivity, fun α x h => ?_⟩
  let f : α → κ → ℤ := fun a i => ⌊x a i⌋
  have hinj : Function.Injective f := fun a b hab => by
    by_contra hne
    obtain ⟨i, hi⟩ := h a b hne
    have := Int.abs_sub_lt_one_of_floor_eq_floor (congr_fun hab i)
    linarith
  have hle : ∀ a, (1 + ‖x a‖) ^ (-t) ≤ 2 ^ t * (1 + ‖f a‖) ^ (-t) := fun a => by
    have h1 : ‖f a‖ ≤ 1 + ‖x a‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      have h2 := norm_le_pi_norm (x a) i
      rw [Real.norm_eq_abs] at h2
      have h3 := abs_le.1 h2
      rw [Int.norm_eq_abs, abs_le]
      constructor <;> linarith [Int.floor_le (x a i), Int.lt_floor_add_one (x a i)]
    have h4 : (1 + ‖x a‖) ^ (-t) ≤ ((1 + ‖f a‖) / 2) ^ (-t) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_nonneg (x a)]) (by linarith)
    refine h4.trans (le_of_eq ?_)
    rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    field_simp
  have hsum : Summable fun a => (1 + ‖x a‖) ^ (-t) :=
    (hs.comp_injective hinj).of_nonneg_of_le (fun _ => by positivity) hle
  exact ⟨hsum, hsum.tsum_le_tsum_of_inj f hinj (fun _ _ => by positivity) hle hs⟩

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]

theorem lattice_sep {ι : Type} {m : ℕ} (hm : 1 ≤ m) {y z : ι → F}
    (hy : ∀ i, ∃ a : 𝓞 F, (a : F) = m * y i) (hz : ∀ i, ∃ a : 𝓞 F, (a : F) = m * z i) (h : y ≠ z) :
    ∃ (i : ι) (σ : RPl F), 1 ≤ |m * σ (y i) - m * σ (z i)| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  obtain ⟨a, ha⟩ := hy i
  obtain ⟨b, hb⟩ := hz i
  have hm' : (m : F) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.1 hm
  have hab : a - b ≠ 0 := fun h => hi (mul_left_cancel₀ hm' (by rw [← ha, ← hb, sub_eq_zero.1 h]))
  obtain ⟨σ, hσ⟩ := exists_one_le_abs hab
  refine ⟨i, σ, ?_⟩
  have : ((a - b : 𝓞 F) : F) = m * y i - m * z i := by rw [← ha, ← hb]; simp
  simpa [this] using hσ

theorem card_box_le {ι : Type} [Fintype ι] {m : ℕ} (hm : 1 ≤ m) {R : ℝ} (hR : 0 ≤ R)
    (x₀ : ι → RPl F → ℝ) :
    {y : ι → F | (∀ i, ∃ a : 𝓞 F, (a : F) = m * y i) ∧ ∀ i (σ : RPl F), |σ (y i) - x₀ i σ| ≤ R}.Finite ∧
    ({y : ι → F | (∀ i, ∃ a : 𝓞 F, (a : F) = m * y i) ∧
        ∀ i (σ : RPl F), |σ (y i) - x₀ i σ| ≤ R}.ncard : ℝ) ≤
      (2 * R * m + 2) ^ (Fintype.card ι * Module.finrank ℚ F) := by
  set s := {y : ι → F | (∀ i, ∃ a : 𝓞 F, (a : F) = m * y i) ∧
    ∀ i (σ : RPl F), |σ (y i) - x₀ i σ| ≤ R}
  let f : (ι → F) → ι × RPl F → ℝ := fun y j => j.2 (y j.1)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hinj : Function.Injective f := fun y z h => funext fun i =>
    (Classical.arbitrary (RPl F)).injective (congr_fun h (i, _))
  have := card_sep_le (f '' s) (ρ := (m : ℝ)⁻¹) (by positivity) hR ?_ (fun j => x₀ j.1 j.2) ?_
  · rw [Set.ncard_image_of_injective _ hinj, Fintype.card_prod, card_realPlaces_eq_finrank₂, div_inv_eq_mul] at this
    exact ⟨this.1.of_finite_image hinj.injOn, this.2⟩
  · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hne
    obtain ⟨i, σ, h⟩ := lattice_sep hm hy.1 hz.1 fun h => hne (by rw [h])
    refine ⟨(i, σ), ?_⟩
    rw [← mul_sub, abs_mul, abs_of_pos hm'] at h
    rw [inv_le_iff_one_le_mul₀' hm']; exact h
  · rintro _ ⟨y, hy, rfl⟩ j; exact hy.2 _ _

theorem tsum_lattice_le (ι : Type) [Fintype ι] {t : ℝ}
    (ht : (Fintype.card ι * Module.finrank ℚ F : ℝ) < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      (Summable fun y : {y : ι → F // ∀ i, ∃ a : 𝓞 F, (a : F) = m * y i} =>
        (1 + m * ‖(fun i (σ : RPl F) => σ (y.1 i) : ι → RPl F → ℝ)‖) ^ (-t)) ∧
      ∑' y : {y : ι → F // ∀ i, ∃ a : 𝓞 F, (a : F) = m * y i},
        (1 + m * ‖(fun i (σ : RPl F) => σ (y.1 i) : ι → RPl F → ℝ)‖) ^ (-t) ≤ C := by
  obtain ⟨C, hC, h⟩ := tsum_sep_le (ι × RPl F) (t := t)
    (by rw [Fintype.card_prod, card_realPlaces_eq_finrank₂]; exact_mod_cast ht)
  refine ⟨C, hC, fun m hm => ?_⟩
  have := h {y : ι → F // ∀ i, ∃ a : 𝓞 F, (a : F) = m * y i} (fun y j => m * j.2 (y.1 j.1))
    fun y z hne => by
      obtain ⟨i, σ, h⟩ := lattice_sep hm y.2 z.2 fun h => hne (Subtype.ext h)
      exact ⟨(i, σ), h⟩
  have he : ∀ y : ι → F, ‖(fun j : ι × RPl F => (m : ℝ) * j.2 (y j.1))‖ =
      m * ‖(fun i (σ : RPl F) => σ (y i) : ι → RPl F → ℝ)‖ := fun y => by
    have : (fun j : ι × RPl F => (m : ℝ) * j.2 (y j.1)) =
      (m : ℝ) • Function.uncurry (fun i (σ : RPl F) => σ (y i)) := rfl
    rw [this, norm_smul, norm_uncurry]; simp
  simpa only [he] using this

theorem linearIndependent_realPlace_integralBasis : LinearIndependent ℝ
    fun (i : Module.Free.ChooseBasisIndex ℤ (𝓞 F)) (σ : RPl F) =>
      σ ((RingOfIntegers.basis F i : 𝓞 F) : F) := by
  have h := (canonicalEmbedding.latticeBasis F).linearIndependent.restrict_scalars' ℝ
  let φ : (RPl F → ℝ) →ₗ[ℝ] ((F →+* ℂ) → ℂ) :=
    { toFun := fun x τ => (x (realEquiv.symm τ) : ℂ)
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
  refine LinearIndependent.of_comp φ ?_
  convert h using 1
  ext i τ
  obtain ⟨σ, rfl⟩ := realEquiv.surjective τ
  simp only [φ, Function.comp, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply,
    canonicalEmbedding.latticeBasis_apply, canonicalEmbedding.apply_at, integralBasis_apply]
  rfl

theorem exists_rbasis : ∃ B : Module.Basis (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) ℝ (RPl F → ℝ),
    (∀ i σ, B i σ = σ ((RingOfIntegers.basis F i : 𝓞 F) : F)) ∧
    ∀ (a : 𝓞 F) i, B.repr (fun σ => σ (a : F)) i = ((RingOfIntegers.basis F).repr a i : ℝ) := by
  have hc : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 F)) = Module.finrank ℝ (RPl F → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, card_realPlaces_eq_finrank₂, ← Module.finrank_eq_card_chooseBasisIndex,
      RingOfIntegers.rank]
  let B := basisOfLinearIndependentOfCardEqFinrank' _ (linearIndependent_realPlace_integralBasis (F := F)) hc
  have hB : ∀ i σ, B i σ = σ ((RingOfIntegers.basis F i : 𝓞 F) : F) := fun i σ => by simp [B]
  refine ⟨B, hB, fun a i => ?_⟩
  have : (fun σ : RPl F => σ (a : F)) = ∑ j, ((RingOfIntegers.basis F).repr a j : ℝ) • B j := by
    ext σ
    conv_lhs => rw [← (RingOfIntegers.basis F).sum_repr a]
    simp [hB, map_sum]
  rw [this, B.repr_sum_self]

theorem exists_near_int : ∃ C : ℝ, 1 ≤ C ∧ ∀ x : RPl F → ℝ, ∃ a : 𝓞 F,
    ∀ σ : RPl F, |σ (a : F) - x σ| ≤ C := by
  obtain ⟨B, hB, -⟩ := exists_rbasis (F := F)
  refine ⟨1 + ∑ i, ‖B i‖, by simp [Finset.sum_nonneg], fun x => ?_⟩
  refine ⟨∑ i, ⌊B.repr x i⌋ • RingOfIntegers.basis F i, fun σ => ?_⟩
  have h1 : x σ = ∑ i, B.repr x i * B i σ := by
    conv_lhs => rw [← B.sum_repr x]
    simp
  have h2 : σ ((∑ i, ⌊B.repr x i⌋ • RingOfIntegers.basis F i : 𝓞 F) : F) =
      ∑ i, (⌊B.repr x i⌋ : ℝ) * B i σ := by simp [hB, map_sum]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun i _ => ?_)
    (le_add_of_nonneg_left zero_le_one))
  rw [← sub_mul, abs_mul]
  refine le_trans (mul_le_of_le_one_left (abs_nonneg _) ?_) (norm_le_pi_norm (B i) σ)
  rw [abs_le]; constructor <;>
    linarith [Int.floor_le (B.repr x i), Int.lt_floor_add_one (B.repr x i)]

theorem exists_near_rep : ∃ C : ℝ, 1 ≤ C ∧ ∀ (I : Ideal (𝓞 F)), I ≠ ⊥ → ∀ (b : 𝓞 F)
    (x : RPl F → ℝ), ∃ a : 𝓞 F, a - b ∈ I ∧
    ∀ σ : RPl F, |σ (a : F) - x σ| ≤ C * Ideal.absNorm I := by
  obtain ⟨C, hC, h⟩ := exists_near_int (F := F)
  refine ⟨C, hC, fun I hI b x => ?_⟩
  have hN := one_le_absNorm hI
  obtain ⟨a, ha⟩ := h fun σ => (x σ - σ (b : F)) / Ideal.absNorm I
  refine ⟨b + Ideal.absNorm I * a, by simpa using I.mul_mem_right a (Ideal.absNorm_mem I), fun σ => ?_⟩
  have : σ ((b + Ideal.absNorm I * a : 𝓞 F) : F) - x σ =
      (σ (a : F) - (x σ - σ (b : F)) / Ideal.absNorm I) * Ideal.absNorm I := by
    have : (Ideal.absNorm I : ℝ) ≠ 0 := by linarith
    simp; field_simp; ring
  rw [this, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Ideal.absNorm I)]
  gcongr; exact ha σ
end CellEstimates
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def Per (M : 𝓞 F) (φ : (Fin n → 𝓞 F) → ℂ) : Prop := ∀ z w, φ (z + M • w) = φ z

def red (M : 𝓞 F) : (Fin n → 𝓞 F) →+ (Fin n → 𝓞 F ⧸ Ideal.span {M}) :=
  (Ideal.Quotient.mk (Ideal.span {M})).toAddMonoidHom.compLeft (Fin n)

theorem red_out (M : 𝓞 F) (q : Fin n → 𝓞 F ⧸ Ideal.span {M}) : red M (fun i => (q i).out) = q := by
  funext i; exact Ideal.Quotient.mk_out (q i)

theorem Per.congr {M : 𝓞 F} {φ : (Fin n → 𝓞 F) → ℂ} (h : Per M φ) {z z' : Fin n → 𝓞 F}
    (hz : red M z = red M z') : φ z = φ z' := by
  have : ∀ i, ∃ w, w * M = z i - z' i := fun i =>
    Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 (congrFun hz i))
  choose w hw using this
  rw [← h z' w]
  congr 1; funext i; simp [mul_comm M, hw]

theorem Per.mul {M : 𝓞 F} {φ : (Fin n → 𝓞 F) → ℂ} (h : Per M φ) (M' : 𝓞 F) : Per (M * M') φ :=
  fun z w => by rw [mul_smul]; exact h _ _

theorem finite_quot {M : 𝓞 F} (hM : M ≠ 0) : Finite (𝓞 F ⧸ Ideal.span {M}) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (by simpa using hM)

theorem avg_hom {A B : Type} [AddCommGroup A] [AddCommGroup B] [Finite A] [Finite B] (π : A →+ B)
    (hπ : Function.Surjective π) (h : B → ℂ) :
    (∑ᶠ a, h (π a)) / Nat.card A = (∑ᶠ b, h b) / Nat.card B := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hf : ∀ b, (Finset.univ.filter fun a => π a = b).card =
      (Finset.univ.filter fun a => π a = 0).card := fun b =>
    AddMonoidHom.card_fiber_eq_of_mem_range π (hπ b) (hπ 0)
  set c := (Finset.univ.filter fun a => π a = 0).card with hc
  have key : ∀ h : B → ℂ, ∑ a, h (π a) = c * ∑ b, h b := fun h => by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := π), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => h b) fun a ha => by rw [(Finset.mem_filter.1 ha).2]]
    rw [Finset.sum_const, hf, nsmul_eq_mul]
  have hc0 : (c : ℂ) ≠ 0 := by
    have : 0 < c := Finset.card_pos.2 ⟨0, by simp⟩
    exact_mod_cast this.ne'
  have k1 := key fun _ => 1
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at k1
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, key, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, k1, mul_div_mul_left _ _ hc0]

theorem avgMod_mul {M M' : 𝓞 F} (hM : M ≠ 0) (hM' : M' ≠ 0) {φ : (Fin n → 𝓞 F) → ℂ}
    (h : Per M φ) : avgMod (M * M') φ = avgMod M φ := by
  have := finite_quot hM
  have := finite_quot (mul_ne_zero hM hM')
  have hle : Ideal.span {M * M'} ≤ Ideal.span {M} :=
    Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right _ _)
  let π : (Fin n → 𝓞 F ⧸ Ideal.span {M * M'}) →+ (Fin n → 𝓞 F ⧸ Ideal.span {M}) :=
    (Ideal.Quotient.factor hle).toAddMonoidHom.compLeft (Fin n)
  have hπ : ∀ z, π (red (M * M') z) = red M z := fun z => by funext i; rfl
  have hs : Function.Surjective π := fun q => ⟨red _ fun i => (q i).out, by rw [hπ, red_out]⟩
  rw [avgMod, avgMod, ← avg_hom π hs fun q => φ fun i => (q i).out]
  congr 1
  refine finsum_congr fun q => h.congr ?_
  rw [red_out, ← hπ, red_out]

theorem mean_eq {M : 𝓞 F} (hM : M ≠ 0) {φ : (Fin n → 𝓞 F) → ℂ} (h : Per M φ) :
    mean φ = avgMod M φ := by
  have he : ∃ M : 𝓞 F, M ≠ 0 ∧ ∀ z w, φ (z + M • w) = φ z := ⟨M, hM, h⟩
  rw [mean, dif_pos he, ← avgMod_mul he.choose_spec.1 hM he.choose_spec.2, mul_comm,
    avgMod_mul hM he.choose_spec.1 h]

theorem avgMod_add {M : 𝓞 F} (hM : M ≠ 0) {φ : (Fin n → 𝓞 F) → ℂ} (h : Per M φ)
    (a : Fin n → 𝓞 F) : avgMod M (fun z => φ (z + a)) = avgMod M φ := by
  have := finite_quot hM
  rw [avgMod, avgMod, ← finsum_comp_equiv (Equiv.addRight (red M a))
    (f := fun q : Fin n → 𝓞 F ⧸ Ideal.span {M} => φ fun i => (q i).out)]
  congr 1
  refine finsum_congr fun q => h.congr ?_
  rw [map_add, red_out, red_out]; rfl

theorem avgMod_const_mul {M : 𝓞 F} (hM : M ≠ 0) (c : ℂ) (φ : (Fin n → 𝓞 F) → ℂ) :
    avgMod M (fun z => c * φ z) = c * avgMod M φ := by
  have := finite_quot hM
  have := Fintype.ofFinite (Fin n → 𝓞 F ⧸ Ideal.span {M})
  simp only [avgMod, finsum_eq_sum_of_fintype, ← Finset.mul_sum, mul_div_assoc]

theorem avgMod_sum {M : 𝓞 F} (hM : M ≠ 0) {ι : Type} (s : Finset ι) (φ : ι → (Fin n → 𝓞 F) → ℂ) :
    avgMod M (fun z => ∑ i ∈ s, φ i z) = ∑ i ∈ s, avgMod M (φ i) := by
  have := finite_quot hM
  have := Fintype.ofFinite (Fin n → 𝓞 F ⧸ Ideal.span {M})
  simp only [avgMod, finsum_eq_sum_of_fintype, ← Finset.sum_div]
  rw [Finset.sum_comm]

theorem sum_norm_avgMod_le {M : 𝓞 F} (hM : M ≠ 0) {ι : Type} (s : Finset ι)
    (φ : ι → (Fin n → 𝓞 F) → ℂ) (h : ∀ z, ∑ i ∈ s, ‖φ i z‖ ≤ 1) :
    ∑ i ∈ s, ‖avgMod M (φ i)‖ ≤ 1 := by
  have := finite_quot hM
  have := Fintype.ofFinite (Fin n → 𝓞 F ⧸ Ideal.span {M})
  simp only [avgMod, finsum_eq_sum_of_fintype, norm_div, Complex.norm_natCast, ← Finset.sum_div]
  rw [div_le_one (by exact_mod_cast Nat.card_pos)]
  refine (Finset.sum_le_sum fun i _ => norm_sum_le _ _).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun q _ => h _).trans ?_
  simp

theorem avgMod_ne_zero {M : 𝓞 F} {φ : (Fin n → 𝓞 F) → ℂ} (h : avgMod M φ ≠ 0) : ∃ z, φ z ≠ 0 := by
  by_contra hc
  push Not at hc
  simp [avgMod, hc] at h

theorem norm_mean_le {φ : (Fin n → 𝓞 F) → ℂ} (h : ∀ z, ‖φ z‖ ≤ 1) : ‖mean φ‖ ≤ 1 := by
  rw [mean]
  split_ifs with he
  · simpa using sum_norm_avgMod_le he.choose_spec.1 {()} (fun _ => φ) (by simpa using h)
  · simp
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

omit [NumberField F] in
theorem ico_add (a b : 𝓞 F) : ((a + b : 𝓞 F) : F) = a + b := rfl
omit [NumberField F] in
theorem ico_mul (a b : 𝓞 F) : ((a * b : 𝓞 F) : F) = a * b := rfl

theorem exists_common_den {ι : Type} [Fintype ι] (x : ι → F) :
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ i, (a : F) * x i ∈ SIntegerRing₂ S := by
  classical
  choose D hD hx using fun i => exists_primeTo_den S (x i)
  refine ⟨∏ i, D i, Finset.prod_ne_zero_iff.2 fun i _ => (hD i).1, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), RingOfIntegers.coe_eq_algebraMap, map_mul,
    mul_assoc]
  exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (hx i)

theorem den_ne_bot (S : Finset (FinitePrime F)) (β : Matrix (Fin n) (Fin n) F) : den S β ≠ ⊥ := by
  obtain ⟨a, ha, h⟩ := exists_common_den (S := S) fun ij : Fin n × Fin n => β ij.1 ij.2
  exact (Submodule.ne_bot_iff _).2 ⟨a, fun i j => h (i, j), ha⟩

theorem den_le_den_smul (ν : 𝓞 F) (β : Matrix (Fin n) (Fin n) F) :
    den S β ≤ den S ((ν : F) • β) := fun a ha i j => by
  rw [Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (ha i j)

theorem sIntegers_exists_integer_add_mul {q : F} (hq : q ∈ SIntegerRing₂ S) {M : 𝓞 F} (hM : M ≠ 0) :
    ∃ q₀ : 𝓞 F, ∃ q' ∈ SIntegerRing₂ S, q = q₀ + M * q' := by
  obtain ⟨D, hD, hDM⟩ := exists_primeTo_den S (M : F)⁻¹
  have hM' : (M : F) ≠ 0 := by exact_mod_cast hM
  let J : Ideal (𝓞 F) :=
    { carrier := {s | ∃ a : 𝓞 F, (a : F) = s * q}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ico_add, ico_add, ha, hb, add_mul]⟩
      smul_mem' := fun c s ⟨a, ha⟩ => ⟨c * a, by rw [smul_eq_mul, ico_mul, ico_mul, ha, mul_assoc]⟩ }
  have : J ⊔ Ideal.span {D} = ⊤ := by
    by_contra hne
    obtain ⟨w, hw, hle⟩ := Ideal.exists_le_maximal _ hne
    have hDw : D ∈ w := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self D))
    let v : FinitePrime F := ⟨w, hw.isPrime, fun h => hD.1 (by simpa [h] using hDw)⟩
    have hv : v ∉ S := fun h => hD.2 v h hDw
    obtain ⟨a, s, has⟩ := v.exists_primeCompl_mul_eq_of_integer q
      ((absValue_le_one_iff_valuation_le_one v q).1 ((mem_sIntegerRing_iff_finitePlaceAbs_le_one q).1 hq v hv))
    exact s.2 (hle (Ideal.mem_sup_left (⟨a, by rw [mul_comm]; exact has.symm⟩ : (s : 𝓞 F) ∈ J)))
  obtain ⟨s, ⟨a, ha⟩, t, ht, h1⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 this)
  obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton'.1 ht
  refine ⟨a, u * ((D : F) * (M : F)⁻¹) * q, mul_mem (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) hDM) hq, ?_⟩
  have h2 : (s : F) + u * D = 1 := by exact_mod_cast congrArg (fun x : 𝓞 F => (x : F)) h1
  rw [ha]
  field_simp
  linear_combination (-q) * h2

def toSIntegers (S : Finset (FinitePrime F)) (z : Fin n → 𝓞 F) : Fin n → SIntegerRing₂ S := fun i => ⟨z i, coe_ringOfIntegers_mem_sIntegerRing _⟩

theorem sIntegers_vec_exists_integer_add_smul (ζ : Fin n → SIntegerRing₂ S) {M : 𝓞 F} (hM : M ≠ 0) :
    ∃ (z : Fin n → 𝓞 F) (ζ' : Fin n → SIntegerRing₂ S), ζ = toSIntegers S z + M • ζ' := by
  choose z q hq h using fun i => sIntegers_exists_integer_add_mul (ζ i).2 hM
  refine ⟨z, fun i => ⟨q i, hq i⟩, funext fun i => Subtype.ext ?_⟩
  rw [h i]
  simp [toSIntegers, Algebra.smul_def]

theorem pow_eq_one_of_mem_cond {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ} {m : 𝓞 F}
    (h : m ∈ cond θ) (ζ : Fin n → SIntegerRing₂ S) : θ ζ ^ Ideal.absNorm (Ideal.span {m}) = 1 := by
  have h1 : ((Ideal.absNorm (Ideal.span {m}) : ℕ) : 𝓞 F) ∈ cond θ :=
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 h) : Ideal.span {m} ≤ cond θ) (Ideal.absNorm_mem _)
  rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul (𝓞 F)]
  exact h1 ζ

theorem absNorm_span_ne {m : 𝓞 F} (hm : m ≠ 0) : Ideal.absNorm (Ideal.span {m}) ≠ 0 := by
  rw [Ne, Ideal.absNorm_eq_zero_iff]; simpa using hm

theorem finite_cond (S : Finset (FinitePrime F)) (n : ℕ) {m : 𝓞 F} (hm : m ≠ 0) :
    {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ | m ∈ cond θ}.Finite := by
  have := finite_quot hm
  have hfin : {x : ℂ | x ^ Ideal.absNorm (Ideal.span {m}) = 1}.Finite := by
    refine (Polynomial.nthRoots (Ideal.absNorm (Ideal.span {m})) (1 : ℂ)).toFinset.finite_toSet.subset
      fun x hx => ?_
    exact Multiset.mem_toFinset.2
      ((Polynomial.mem_nthRoots (Nat.pos_of_ne_zero (absNorm_span_ne hm))).2 hx)
  refine Set.Finite.of_finite_image
    (f := fun θ (q : Fin n → 𝓞 F ⧸ Ideal.span {m}) => θ (toSIntegers S fun i => (q i).out))
    ((Set.Finite.pi' fun _ => hfin).subset ?_) ?_
  · rintro _ ⟨θ, hθ, rfl⟩ q
    exact pow_eq_one_of_mem_cond hθ _
  · intro θ hθ θ' hθ' h
    have per : ∀ θ : AddChar (Fin n → SIntegerRing₂ S) ℂ, m ∈ cond θ → Per m fun z => θ (toSIntegers S z) := by
      intro θ hθ z w
      have : toSIntegers S (z + m • w) = toSIntegers S z + m • toSIntegers S w := by
        funext i; apply Subtype.ext; simp [toSIntegers, Algebra.smul_def]
      simp only [this, AddChar.map_add_eq_mul]
      rw [hθ, mul_one]
    ext ζ
    obtain ⟨z, ζ', rfl⟩ := sIntegers_vec_exists_integer_add_smul ζ hm
    rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hθ, hθ',
      (per θ hθ).congr (red_out m (red m z)).symm, (per θ' hθ').congr (red_out m (red m z)).symm]
    exact congrArg (· * 1) (congrFun h (red m z))

theorem isOfFinOrder_of_mem_cond {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ} {m : 𝓞 F} (hm : m ≠ 0)
    (h : m ∈ cond θ) : IsOfFinOrder θ :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero (absNorm_span_ne hm), by
    ext ζ; rw [AddChar.pow_apply, pow_eq_one_of_mem_cond h, AddChar.one_apply]⟩

theorem norm_char_of_mem_cond {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ} {m : 𝓞 F} (hm : m ≠ 0)
    (h : m ∈ cond θ) (ζ : Fin n → SIntegerRing₂ S) : ‖θ ζ‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (pow_eq_one_of_mem_cond h ζ) (absNorm_span_ne hm)

theorem finite_theta (S : Finset (FinitePrime F)) (n : ℕ) (ν : 𝓞 F) (Z : ℝ) :
    {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ | ∃ β : Matrix (Fin n) (Fin n) F, β.IsSymm ∧
      den S ((ν : F) • β) ≤ cond θ ∧ (Ideal.absNorm (den S β) : ℝ) ≤ Z}.Finite := by
  refine (finite_cond S n (m := ((⌊Z⌋₊).factorial : ℕ))
    (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))).subset ?_
  rintro θ ⟨β, -, h1, h2⟩
  have h0 : Ideal.absNorm (den S β) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact den_ne_bot S β
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero h0) (Nat.le_floor h2)
  rw [Set.mem_ofPred_eq, hc, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ (h1 (den_le_den_smul ν β (Ideal.absNorm_mem _)))

theorem isOfFinOrder_of_den_le {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ} {β : Matrix (Fin n) (Fin n) F}
    (h : den S β ≤ cond θ) : IsOfFinOrder θ := by
  obtain ⟨a, ha, h0⟩ := (Submodule.ne_bot_iff _).1 (den_ne_bot S β)
  exact isOfFinOrder_of_mem_cond h0 (h ha)

theorem Psi.R_add (ψ : Psi S) (x₁ y₁ : RPl F → ℝ) (x₂ y₂ : (v : S) → v.1.adicCompletion F) :
    ψ.R (x₁ + y₁) (x₂ + y₂) = ψ.R x₁ x₂ * ψ.R y₁ y₂ := by
  simp only [Psi.R, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add,
    Complex.exp_add, AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

theorem Psi.norm_R (ψ : Psi S) (x₁ : RPl F → ℝ) (x₂ : (v : S) → v.1.adicCompletion F) :
    ‖ψ.R x₁ x₂‖ = 1 := by
  rw [Psi.R, norm_mul, Circle.norm_coe, mul_one, ← Complex.norm_exp_ofReal_mul_I
    (2 * Real.pi * ∑ σ, ψ.α σ * x₁ σ)]
  congr 2; push_cast; ring

theorem Psi.f_add (ψ : Psi S) (a b : F) : ψ.f (a + b) = ψ.f a * ψ.f b := by
  rw [Psi.f, Psi.f, Psi.f, ← mul_inv, ← Psi.R_add]
  congr 2 <;> funext _ <;> simp

theorem Psi.norm_f (ψ : Psi S) (a : F) : ‖ψ.f a‖ = 1 := by rw [Psi.f, norm_inv, ψ.norm_R, inv_one]

theorem Psi.f_zero (ψ : Psi S) : ψ.f 0 = 1 := by
  have h := ψ.f_add 0 0
  have h0 : ψ.f 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [ψ.norm_f]; exact one_ne_zero)
  rw [add_zero] at h
  exact (mul_eq_left₀ h0).1 h.symm

theorem Psi.Good.f_add_mem {ψ : Psi S} (hψ : ψ.Good) (a : F) {b : F} (hb : b ∈ SIntegerRing₂ S) :
    ψ.f (a + b) = ψ.f a := by rw [ψ.f_add, hψ.1 b hb, mul_one]

theorem Psi.Good.of_int {ψ : Psi S} (hψ : ψ.Good) {x : F} (h : ∀ t : 𝓞 F, ψ.f (x * t) = 1) :
    ∀ q ∈ SIntegerRing₂ S, ψ.f (x * q) = 1 := fun q hq => by
  obtain ⟨M, hM, hx⟩ := exists_primeTo_den S x
  obtain ⟨q₀, q', hq', rfl⟩ := sIntegers_exists_integer_add_mul hq hM.1
  rw [mul_add, hψ.f_add_mem _ (by rw [← mul_assoc, mul_comm x]; exact mul_mem hx hq'), h]
end CellEstimates
end
end
section
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

theorem bil_mem {β : Matrix (Fin n) (Fin n) F} {a : 𝓞 F} (ha : a ∈ den S β) {u v : Fin n → F}
    (hu : ∀ i, u i ∈ SIntegerRing₂ S) (hv : ∀ i, v i ∈ SIntegerRing₂ S) : (a : F) * (u ⬝ᵥ β *ᵥ v) ∈ SIntegerRing₂ S := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  have : (a : F) * (u i * (β i j * v j)) = u i * (a * β i j) * v j := by ring
  rw [this]
  exact mul_mem (mul_mem (hu i) (ha i j)) (hv j)

omit [NumberField F] in
theorem bil_symm {β : Matrix (Fin n) (Fin n) F} (h : β.IsSymm) (u v : Fin n → F) :
    u ⬝ᵥ β *ᵥ v = v ⬝ᵥ β *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, h.eq, dotProduct_comm]

def vF (z : Fin n → 𝓞 F) : Fin n → F := fun i => z i

omit [NumberField F] in
theorem integralVectorCoe_add_smul (z w : Fin n → 𝓞 F) (c : 𝓞 F) : vF (z + c • w) = vF z + (c : F) • vF w := rfl

def thetaZ (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (ν : 𝓞 F) (z : Fin n → 𝓞 F) :
    AddChar (Fin n → SIntegerRing₂ S) ℂ where
  toFun ζ := ψ.f (ν * (vF z ⬝ᵥ β *ᵥ fun i => (ζ i : F)))
  map_zero_eq_one' := by
    have : (fun i => ((0 : Fin n → SIntegerRing₂ S) i : F)) = 0 := rfl
    rw [this, mulVec_zero, dotProduct_zero, mul_zero, ψ.f_zero]
  map_add_eq_mul' ζ ζ' := by
    have : (fun i => ((ζ + ζ') i : F)) = (fun i => (ζ i : F)) + fun i => (ζ' i : F) := rfl
    rw [this, mulVec_add, dotProduct_add, mul_add, ψ.f_add]

theorem thetaZ_apply (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (ν : 𝓞 F) (z : Fin n → 𝓞 F)
    (ζ : Fin n → SIntegerRing₂ S) : thetaZ ψ β ν z ζ = ψ.f (ν * (vF z ⬝ᵥ β *ᵥ fun i => (ζ i : F))) := rfl

theorem den_le_cond_thetaZ {ψ : Psi S} (hψ : ψ.Good) (β : Matrix (Fin n) (Fin n) F) (ν : 𝓞 F)
    (z : Fin n → 𝓞 F) : den S ((ν : F) • β) ≤ cond (thetaZ ψ β ν z) := fun a ha ζ => by
  have : (fun i => ((a • ζ) i : F)) = (a : F) • fun i => (ζ i : F) := by
    funext i; simp [Algebra.smul_def]
  rw [thetaZ_apply, this]
  refine hψ.1 _ ?_
  have h := bil_mem ha (u := vF z) (v := fun i => (ζ i : F)) (fun i => coe_ringOfIntegers_mem_sIntegerRing _) fun i => (ζ i).2
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul] at h
  rw [mulVec_smul, dotProduct_smul, smul_eq_mul, mul_left_comm]
  exact h

theorem thetaZ_add {ψ : Psi S} (hψ : ψ.Good) {β : Matrix (Fin n) (Fin n) F} (ν : 𝓞 F) {a : 𝓞 F}
    (ha : a ∈ den S β) (z w : Fin n → 𝓞 F) :
    thetaZ ψ β ν (z + (2 * a) • w) = thetaZ ψ β ν z := by
  ext ζ
  rw [thetaZ_apply, thetaZ_apply, integralVectorCoe_add_smul, add_dotProduct, mul_add, smul_dotProduct, smul_eq_mul,
    ico_mul, mul_assoc]
  exact hψ.f_add_mem _ (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _)
    (bil_mem ha (fun i => coe_ringOfIntegers_mem_sIntegerRing _) fun i => (ζ i).2)))

def quadraticAdditiveCharacter (ψ : Psi S) (β : Matrix (Fin n) (Fin n) F) (N : 𝓞 F) (y : Fin n → F)
    (z : Fin n → 𝓞 F) : ℂ := ψ.f ((N : F) ^ 2 * (vF z ⬝ᵥ β *ᵥ vF z) / 2 + N * (vF z ⬝ᵥ y))

theorem quadraticAdditiveCharacter_add_two_mul_smul {ψ : Psi S} (hψ : ψ.Good) {β : Matrix (Fin n) (Fin n) F} (hβ : β.IsSymm)
    (N : 𝓞 F) (y : Fin n → F) {a : 𝓞 F} (ha : a ∈ den S β) (z w : Fin n → 𝓞 F) :
    quadraticAdditiveCharacter ψ β N y (z + (2 * a) • w) = ψ.f (2 * N * a * (vF w ⬝ᵥ y)) * quadraticAdditiveCharacter ψ β N y z := by
  have h1 := bil_mem ha (u := vF z) (v := vF w) (fun i => coe_ringOfIntegers_mem_sIntegerRing _) fun i => coe_ringOfIntegers_mem_sIntegerRing _
  have h2 := bil_mem ha (u := vF w) (v := vF w) (fun i => coe_ringOfIntegers_mem_sIntegerRing _) fun i => coe_ringOfIntegers_mem_sIntegerRing _
  have h3 : ((2 * N ^ 2 : 𝓞 F) : F) * ((a : F) * (vF z ⬝ᵥ β *ᵥ vF w)) +
      ((2 * N ^ 2 * a : 𝓞 F) : F) * ((a : F) * (vF w ⬝ᵥ β *ᵥ vF w)) ∈ SIntegerRing₂ S :=
    add_mem (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) h1) (mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) h2)
  rw [quadraticAdditiveCharacter, quadraticAdditiveCharacter, ← ψ.f_add, ← hψ.f_add_mem (2 * (N : F) * a * _ + _) h3, integralVectorCoe_add_smul]
  congr 1
  simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, bil_symm hβ (vF w) (vF z), RingOfIntegers.coe_eq_algebraMap,
    map_mul, map_pow, map_ofNat]
  ring

theorem gauss_expand (ψ : Psi S) (hψ : ψ.Good) : ∃ e₀ : 𝓞 F, PrimeTo S e₀ ∧
    ∀ (n : ℕ) (β : Matrix (Fin n) (Fin n) F) (D ν : 𝓞 F) (T : ℕ) (y : Fin n → F),
      β.IsSymm → D ≠ 0 → T ≠ 0 → ∃ gh : AddChar (Fin n → SIntegerRing₂ S) ℂ → ℂ,
        (∀ θ, gh θ ≠ 0 → den S ((ν : F) • β) ≤ cond θ ∧
          ∀ a ∈ den S β, ∀ i, ((e₀ * (D * (T : 𝓞 F) * ν) * a : 𝓞 F) : F) * y i ∈ SIntegerRing₂ S) ∧
        (∀ Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ), ∑ θ ∈ Θ, ‖gh θ‖ ≤ 1) ∧
        ∀ Θ : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ), (∀ θ, gh θ ≠ 0 → θ ∈ Θ) →
          ∀ ζ : Fin n → SIntegerRing₂ S,
            gauss ψ β (fun i => (ζ i : F) / D / T) (D * (T : 𝓞 F) * ν) y =
              ((nrm (D * (T : 𝓞 F) * ν) : ℂ) ^ n)⁻¹ *
                ψ.f ((fun i => (ζ i : F) / D) ⬝ᵥ (β *ᵥ fun i => (ζ i : F) / D) / (2 * (T : F) ^ 2) +
                  (fun i => (ζ i : F) / D) ⬝ᵥ y / T) * ∑ θ ∈ Θ, θ ζ * gh θ := by
  classical
  obtain ⟨e, he, hψe⟩ := hψ.2
  obtain ⟨e₂, he₂, h2⟩ := exists_primeTo_den S (2 : F)⁻¹
  refine ⟨e * e₂, he.mul he₂, fun n β D ν T y hβ hD hT => ?_⟩
  set N : 𝓞 F := D * (T : 𝓞 F) * ν with hN
  obtain ⟨a₁, ha₁, ha₁0⟩ := (Submodule.ne_bot_iff _).1 (den_ne_bot S β)
  obtain ⟨a₂, ha₂0, ha₂⟩ := exists_common_den (S := S) y
  have ha₀ : a₁ * a₂ ∈ den S β := Ideal.mul_mem_right _ _ ha₁
  have hM : 2 * (a₁ * a₂) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero ha₁0 ha₂0)
  let Φ : AddChar (Fin n → SIntegerRing₂ S) ℂ → (Fin n → 𝓞 F) → ℂ := fun θ z =>
    if thetaZ ψ β ν z = θ then quadraticAdditiveCharacter ψ β N y z else 0
  have hΦ : ∀ θ, ∀ a ∈ den S β, ∀ z w,
      Φ θ (z + (2 * a) • w) = ψ.f (2 * N * a * (vF w ⬝ᵥ y)) * Φ θ z := fun θ a ha z w => by
    simp only [Φ, thetaZ_add hψ ν ha, quadraticAdditiveCharacter_add_two_mul_smul hψ hβ N y ha, mul_ite, mul_zero]
  have h1 : ∀ w, ψ.f (2 * N * (a₁ * a₂ : 𝓞 F) * (vF w ⬝ᵥ y)) = 1 := fun w => by
    refine hψ.1 _ ?_
    simp only [dotProduct, Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    have : (2 : F) * N * (a₁ * a₂ : 𝓞 F) * (vF w i * y i) =
        ((2 * N * a₁ * w i : 𝓞 F) : F) * (a₂ * y i) := by
      simp only [vF, RingOfIntegers.coe_eq_algebraMap, map_mul, map_ofNat]; ring
    rw [this]
    exact mul_mem (coe_ringOfIntegers_mem_sIntegerRing _) (ha₂ i)
  have hper : ∀ θ, Per (2 * (a₁ * a₂)) (Φ θ) := fun θ z w => by rw [hΦ θ _ ha₀, h1, one_mul]
  have hex : ∀ θ, avgMod (2 * (a₁ * a₂)) (Φ θ) ≠ 0 → ∃ z, thetaZ ψ β ν z = θ := fun θ h => by
    obtain ⟨z, hz⟩ := avgMod_ne_zero h
    exact ⟨z, by by_contra hc; exact hz (if_neg hc)⟩
  refine ⟨fun θ => avgMod (2 * (a₁ * a₂)) (Φ θ), fun θ h => ⟨?_, fun a ha i => ?_⟩,
    fun Θ => sum_norm_avgMod_le hM Θ Φ fun z => ?_, fun Θ hΘ ζ => ?_⟩
  · obtain ⟨z, rfl⟩ := hex θ h
    exact den_le_cond_thetaZ hψ β ν z
  · have h3 : ∀ t : 𝓞 F, ψ.f (2 * N * a * y i * t) = 1 := fun t => by
      have h4 := avgMod_add hM (hper θ) ((2 * a) • Pi.single i t)
      simp only [hΦ θ a ha] at h4
      rw [avgMod_const_mul hM, mul_eq_right₀ h] at h4
      rw [← h4]
      have : vF (Pi.single i t) = Pi.single i (t : F) := by
        funext j; by_cases hj : j = i <;> simp [vF, hj]
      rw [this, single_dotProduct]
      congr 1; ring
    have h5 := mul_mem h2 (hψe _ (hψ.of_int h3))
    convert h5 using 1
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]
    field_simp
  · simp only [Φ, apply_ite norm, norm_zero, quadraticAdditiveCharacter, ψ.norm_f, Finset.sum_ite_eq]
    split_ifs <;> norm_num
  · have hT' : (T : F) ≠ 0 := Nat.cast_ne_zero.2 hT
    have hD' : (D : F) ≠ 0 := by exact_mod_cast hD
    set r : Fin n → F := fun i => (ζ i : F) / D with hr
    set c := ψ.f (r ⬝ᵥ (β *ᵥ r) / (2 * (T : F) ^ 2) + r ⬝ᵥ y / T)
    obtain ⟨Θ', hΘ'⟩ : ∃ Θ' : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ), ∀ z, thetaZ ψ β ν z ∈ Θ' :=
      ⟨(finite_cond S n ha₁0).toFinset, fun z => (Set.Finite.mem_toFinset _).2
        (den_le_cond_thetaZ hψ β ν z (den_le_den_smul ν β ha₁))⟩
    have key : (fun z : Fin n → 𝓞 F =>
        ψ.f ((fun i => (ζ i : F) / D / T + N * z i) ⬝ᵥ (β *ᵥ fun i => (ζ i : F) / D / T + N * z i) / 2 +
          (fun i => (ζ i : F) / D / T + N * z i) ⬝ᵥ y)) =
        fun z => ∑ θ ∈ Θ', (c * θ ζ) * Φ θ z := by
      funext z
      simp only [Φ, mul_ite, mul_zero, Finset.sum_ite_eq, if_pos (hΘ' z), thetaZ_apply, quadraticAdditiveCharacter, c,
        ← ψ.f_add]
      have e1 : (fun i => (ζ i : F) / D / T + N * z i) = (T : F)⁻¹ • r + (N : F) • vF z := by
        funext i; simp only [hr, vF, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have e2 : (fun i => (ζ i : F)) = (D : F) • r := by
        funext i; simp only [hr, Pi.smul_apply, smul_eq_mul]; field_simp
      have e3 : (N : F) = D * T * ν := by
        simp only [hN, RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast]
      rw [e1, e2]
      congr 1
      simp only [mulVec_add, add_dotProduct, dotProduct_add, mulVec_smul, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, bil_symm hβ r (vF z), e3]
      field_simp
      ring
    rw [gauss, key, mean_eq hM (fun z w => by simp only [hper _ z w]), avgMod_sum hM, mul_assoc]
    congr 1
    simp only [avgMod_const_mul hM, Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
    · intro θ _ h
      have : avgMod (2 * (a₁ * a₂)) (Φ θ) = 0 := not_not.1 (mt (hΘ θ) h)
      rw [this, mul_zero, mul_zero]
    · intro θ _ h
      have : avgMod (2 * (a₁ * a₂)) (Φ θ) = 0 := by
        by_contra hc
        obtain ⟨z, rfl⟩ := hex θ hc
        exact h (hΘ' z)
      rw [this, mul_zero, mul_zero]
end CellEstimates
end
end
section
open NumberField
namespace CellEstimates

theorem stT : StT := by
  intro F _ _ S
  obtain ⟨l, hl, hg⟩ := exists_prime_isPrimeToExceptionalSet S
  set d := Module.finrank ℚ F
  have hd : 1 ≤ d := finrank_pos'
  have h1 : (1 : ℝ) < (l : ℝ) ^ d := one_lt_pow₀ (by exact_mod_cast hl.one_lt) (by omega)
  refine ⟨(l : ℝ) ^ d, fun x hx => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hx h1
  refine ⟨l ^ (k + 1), hg.pow _, ?_, ?_⟩
  · push_cast; rw [← pow_mul, mul_comm, pow_mul]; exact hk2.le
  · push_cast; rw [← pow_mul, mul_comm, pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left hk1 (by positivity)
end CellEstimates
end
