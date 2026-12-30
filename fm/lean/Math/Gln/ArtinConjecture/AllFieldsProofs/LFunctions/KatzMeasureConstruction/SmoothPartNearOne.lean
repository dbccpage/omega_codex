import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LinearForm
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele.PadicEmbeddings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzTestFunctionSplitting
open ArtinAllFieldsProofs.Z

theorem tendsto_pow_one {F : Type} [NormedField F] [IsUltrametricDist F] {y : F} {M : ℕ}
    (hy : ‖y - 1‖ < 1) (hM : ‖(M : F)‖ < 1) : Tendsto (fun j : ℕ => y ^ M ^ j) atTop (𝓝 1) := by
  have hp : ∀ z : F, ‖z - 1‖ < 1 → ∀ i : ℕ, ‖z ^ i - 1‖ ≤ ‖z - 1‖ := fun z hz i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show z ^ (i + 1) - 1 = (z ^ i - 1) * z + (z - 1) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
      have : ‖z‖ ≤ 1 := by simpa [hz.le] using IsUltrametricDist.norm_add_le_max (z - 1) 1
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) this).trans ih
  let c := max ‖(M : F)‖ ‖y - 1‖
  have hc : c < 1 := max_lt hM hy
  have step : ∀ j, ‖y ^ M ^ j - 1‖ ≤ c ^ j * ‖y - 1‖ := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ M, pow_mul]
      have l1 : ‖y ^ M ^ j - 1‖ ≤ ‖y - 1‖ := hp y hy _
      generalize y ^ M ^ j = z at ih l1 ⊢
      rw [← geom_sum_mul, norm_mul, pow_succ' c, mul_assoc]
      refine mul_le_mul ?_ ih (norm_nonneg _) ((norm_nonneg _).trans (le_max_left _ _))
      have : ∑ i ∈ Finset.range M, z ^ i = ∑ i ∈ Finset.range M, (z ^ i - 1) + (M : F) := by simp
      rw [this]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
        ((IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans (le_max_right _ _))
          fun i _ => ((hp z (l1.trans_lt hy) i).trans l1).trans (le_max_right _ _))) (le_max_left _ _))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) step
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg _).trans (le_max_left _ _)) hc).mul_const ‖y - 1‖)

theorem eq_one_of_tendsto {F : Type} [NormedField F] [IsUltrametricDist F] {z : F} {M : ℕ}
    (hz : ‖z - 1‖ < 1) (hM : ‖(M : F)‖ = 1) (h : Tendsto (fun j : ℕ => z ^ M ^ j) atTop (𝓝 1)) : z = 1 := by
  have hp : ∀ w : F, ‖w - 1‖ < 1 → ∀ i : ℕ, ‖w ^ i - 1‖ ≤ ‖w - 1‖ := fun w hw i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show w ^ (i + 1) - 1 = (w ^ i - 1) * w + (w - 1) by ring]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
      have : ‖w‖ ≤ 1 := by simpa [hw.le] using IsUltrametricDist.norm_add_le_max (w - 1) 1
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) this).trans ih
  have e : ∀ j, ‖z ^ M ^ j - 1‖ = ‖z - 1‖ := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ M, pow_mul]
      generalize z ^ M ^ j = w at ih ⊢
      have hs : ‖∑ i ∈ Finset.range M, (w ^ i - 1)‖ < ‖(M : F)‖ := hM.symm ▸
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (w - 1))
          fun i _ => hp w (ih.trans_lt hz) i).trans_lt (ih.trans_lt hz)
      have : ∑ i ∈ Finset.range M, w ^ i = ∑ i ∈ Finset.range M, (w ^ i - 1) + (M : F) := by simp
      rw [← geom_sum_mul, norm_mul, this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hs.ne,
        max_eq_right hs.le, hM, one_mul, ih]
  rw [tendsto_iff_norm_sub_tendsto_zero] at h
  simp only [e] at h
  exact sub_eq_zero.1 (norm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h))

variable {K : Type} [Field K] [NumberField K]

def comb (B : Set (FinitePlaceType K)) (u : (FiniteAdeles₆ K)ˣ) : (FiniteAdeles₆ K)ˣ where
  val := ArtinSoluble.Z.K.idem B * u.val + ArtinSoluble.Z.K.idem Bᶜ
  inv := ArtinSoluble.Z.K.idem B * u.inv + ArtinSoluble.Z.K.idem Bᶜ
  val_inv := by
    refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
    have e : ArtinSoluble.Z.K.Ad.ev w u.val * ArtinSoluble.Z.K.Ad.ev w u.inv = 1 :=
      ((map_mul _ _ _).symm.trans (congrArg (ArtinSoluble.Z.K.Ad.ev w) u.val_inv)).trans (map_one _)
    rw [map_mul, map_add, map_add, map_mul, map_mul, map_one]
    by_cases h : w ∈ B <;> simpa [ArtinSoluble.Z.K.Ad.ev_idem, h] using e
  inv_val := by
    refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
    have e : ArtinSoluble.Z.K.Ad.ev w u.inv * ArtinSoluble.Z.K.Ad.ev w u.val = 1 :=
      ((map_mul _ _ _).symm.trans (congrArg (ArtinSoluble.Z.K.Ad.ev w) u.inv_val)).trans (map_one _)
    rw [map_mul, map_add, map_add, map_mul, map_mul, map_one]
    by_cases h : w ∈ B <;> simpa [ArtinSoluble.Z.K.Ad.ev_idem, h] using e

theorem comb_apply (B : Set (FinitePlaceType K)) (u : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) :
    (comb B u).val w = if w ∈ B then u.val w else 1 := by
  change ArtinSoluble.Z.K.Ad.ev w (ArtinSoluble.Z.K.idem B * u.val + ArtinSoluble.Z.K.idem Bᶜ) = _
  rw [map_add, map_mul]
  by_cases h : w ∈ B <;> simp [ArtinSoluble.Z.K.Ad.ev_idem, h] <;> rfl

theorem units_ext {u v : (FiniteAdeles₆ K)ˣ} (h : ∀ w, u.val w = v.val w) : u = v :=
  Units.ext (ArtinSoluble.Z.K.Ad.ev_ext h)

theorem mul_apply' (u v : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) : (u * v).val w = u.val w * v.val w := rfl

theorem one_apply' (w : FinitePlaceType K) : (1 : (FiniteAdeles₆ K)ˣ).val w = 1 := rfl

theorem apply_ne (u : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) : u.val w ≠ 0 := fun h => by
  have := congrArg (ArtinSoluble.Z.K.Ad.ev w) u.val_inv
  rw [map_mul, map_one, show ArtinSoluble.Z.K.Ad.ev w u.val = 0 from h, zero_mul] at this
  exact zero_ne_one this

theorem inv_apply' (u : (FiniteAdeles₆ K)ˣ) (w : FinitePlaceType K) : (u⁻¹).val w = (u.val w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← mul_apply', inv_mul_cancel, one_apply'])

theorem tendsto_comb (B : Set (FinitePlaceType K)) (u : (FiniteAdeles₆ K)ˣ) {M : ℕ} (h1 : ∀ w ∈ B, ‖u.val w - 1‖ < 1)
    (h2 : ∀ w ∈ B, ‖(M : w.adicCompletion K)‖ < 1) :
    Tendsto (fun j : ℕ => (comb B u) ^ M ^ j) atTop (𝓝 1) := by
  have key : ∀ x : FiniteAdeles₆ K, (∀ w, x w = 1 ∨ (w ∈ B ∧ ‖x w - 1‖ < 1)) →
      Tendsto (fun j : ℕ => x ^ M ^ j) atTop (𝓝 1) := fun x hx => by
    have hi : x ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K := fun w => by
      change Valued.v (x w) ≤ 1
      refine Valued.toNormedField.norm_le_one_iff.1 ?_
      rcases hx w with h | ⟨-, h⟩
      · exact le_of_eq ((congrArg norm h).trans norm_one)
      · exact by simpa [h.le] using IsUltrametricDist.norm_add_le_max (x w - 1) 1
    have := ((ArtinSoluble.Z.K.Ad.continuous_str (k := K)).tendsto fun _ => ⟨1, one_mem _⟩).comp
      (f := fun (j : ℕ) (w : FinitePlaceType K) => (⟨(x ^ M ^ j) w, pow_mem hi _ w⟩ :
        (HeightOneSpectrum.adicCompletionIntegers K w : Set (w.adicCompletion K))))
      (x := atTop) (tendsto_pi_nhds.2 fun w => tendsto_subtype_rng.2 (show Tendsto (fun j : ℕ => (x w) ^ M ^ j) atTop (𝓝 1) from ?_))
    · exact this
    rcases hx w with h | ⟨hw, h⟩
    · simp [h]
    · exact tendsto_pow_one h (h2 w hw)
  rw [Units.isEmbedding_embedProduct.isInducing.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds ?_ ?_
  · simp only [Function.comp_def, Units.embedProduct_apply, Units.val_pow_eq_pow_val]
    refine key _ fun w => ?_
    rw [comb_apply]; split_ifs with h
    exacts [.inr ⟨h, h1 w h⟩, .inl rfl]
  · simp only [Function.comp_def, Units.embedProduct_apply, ← inv_pow, Units.val_pow_eq_pow_val]
    refine (MulOpposite.continuous_op.tendsto _).comp (key _ fun w => ?_)
    rw [inv_apply', comb_apply]; split_ifs with h
    · refine .inr ⟨h, ?_⟩
      have n1 : ‖u.val w‖ = 1 := by
        have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u.val w - 1) (y := 1) (by simpa using (h1 w h).ne)
        simpa [(h1 w h).le] using this
      rw [show (u.val w)⁻¹ - 1 = -((u.val w)⁻¹ * (u.val w - 1)) by field_simp [apply_ne u w]; ring, norm_neg, norm_mul, norm_inv, n1]
      simpa using h1 w h
    · exact .inl inv_one

theorem not_dvd_absNorm {p : ℕ} (hp : p.Prime) {w : FinitePlaceType K} (h : (p : 𝓞 K) ∉ w.asIdeal) :
    ¬ p ∣ Ideal.absNorm w.asIdeal := fun d => by
  have := Fintype.ofFinite (𝓞 K ⧸ w.asIdeal)
  have : Fact p.Prime := ⟨hp⟩
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at d
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p d
  have h0 : x ≠ 0 := fun e => hp.one_lt.ne' (by simpa [e] using hx.symm)
  have h1 : (p : 𝓞 K ⧸ w.asIdeal) * x = 0 := by rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have := w.isMaximal
  exact h (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using (mul_eq_zero.1 h1).resolve_right h0))

theorem isOpen_unit : IsOpen {u : (FiniteAdeles₆ K)ˣ | ∀ w, Valued.v (u.val w) = 1} := by
  have : {u : (FiniteAdeles₆ K)ˣ | ∀ w, Valued.v (u.val w) = 1} =
      {u | u.val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K} ∩ {u | (u⁻¹).val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K} := Set.ext fun u => by
    refine ⟨fun h => ⟨fun w => (h w).le, fun w => ?_⟩, fun ⟨a, b⟩ w => le_antisymm (a w) ?_⟩
    · change Valued.v ((u⁻¹).val w) ≤ 1
      simp [inv_apply', h w]
    · have hb : Valued.v ((u⁻¹).val w) ≤ 1 := b w
      rw [inv_apply', map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using apply_ne u w))] at hb
      exact hb
  rw [this]
  exact (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage Units.continuous_val).inter
    (ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂.preimage Units.continuous_coe_inv)

theorem isCompact_unit : IsCompact {u : (FiniteAdeles₆ K)ˣ | u.val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K ∧ (u⁻¹).val ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K} :=
  Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.prod (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.image MulOpposite.continuous_op)) |>.of_isClosed_subset
    ((ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.isClosed.preimage Units.continuous_val).inter
      (ArtinSoluble.Z.K.Ad.isCompact_integral_finiteAdeles.isClosed.preimage Units.continuous_coe_inv))
    fun u hu => ⟨hu.1, _, hu.2, rfl⟩

end ArtinAllFieldsLemmas.KatzTestFunctionSplitting
