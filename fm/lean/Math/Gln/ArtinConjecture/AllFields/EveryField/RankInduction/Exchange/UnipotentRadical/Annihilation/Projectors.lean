import Mathlib
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
open Filter Topology Function Matrix

def line {A B : Type} [CommRing A] [Ring B] [Algebra A B] {e : B} (h : e * e = e) : Aˣ →* Bˣ := Units.map
  ⟨⟨fun a => 1 + (a - 1) • e, by simp⟩, fun a b => by simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_smul_comm, h]; module⟩

theorem val_line {A B : Type} [CommRing A] [Ring B] [Algebra A B] {e : B} (h : e * e = e) (a : Aˣ) : (line h a).val = 1 + (a.1 - 1) • e := rfl

theorem pow_dvd_pow_sub {B : Type} [Ring B] {p e m : ℕ} (d : p ^ e ∣ m) {u : B} (h : (p : B) ∣ u - 1) : (p : B) ^ e ∣ u ^ m - 1 := by
  obtain ⟨⟨m, rfl⟩, c, h⟩ := And.intro d h
  have := ((pow_dvd_pow _ e.le_succ).trans (dvd_sub_pow_of_dvd_sub (R := Polynomial ℤ) (p := p) (a := (p : Polynomial ℤ) * (Polynomial.X : Polynomial ℤ) + 1) (b := 1) (by simp) e)).trans (sub_dvd_pow_sub_pow _ _ m)
  simpa [← h, pow_mul] using _root_.map_dvd (Polynomial.aeval c) this

variable {F ι κ : Type} [NormedField F] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

structure IsProj (l : ι → ℕ) (I : Finset ι) (P : Matrix ι ι F) : Prop where
  idem : P * P = P
  tri : P.BlockTriangular l
  int : ∀ i j, l i = l j → ‖P i j‖ ≤ 1
  diagonalEq : ∀ i, P i i = if i ∈ I then 1 else 0

theorem exists_isProj (l : ι → ℕ) {Y : Matrix ι κ F} {Z : Matrix κ ι F} (h : Z * Y = 1) :
    ∃ (I : Finset ι) (T : Matrix κ ι F), IsProj l I (Y * T) ∧ T * Y = 1 ∧ I.card = Fintype.card κ ∧ ∀ i, ∀ j ∉ I, (Y * T) i j = 0 := by
  have ne : ∃ σ : κ → ι, (Y.submatrix σ id).det ≠ 0 := by
    by_contra! z
    have := (detRowAlternating (R := F) (n := κ)).toMultilinearMap.map_sum fun k i => Z k i • Y i
    replace this := this.trans (Finset.sum_eq_zero fun σ _ => (MultilinearMap.map_smul_univ ..).trans (smul_eq_zero_of_right _ (z σ)))
    exact one_ne_zero ((det_one.symm.trans (congrArg det (h.symm.trans (by ext; simp [mul_apply])))).trans this)
  obtain ⟨σ, ne : _ ≠ _, mx⟩ := Set.exists_max_image {σ : κ → ι | (Y.submatrix σ id).det ≠ 0} (fun σ => toLex (∑ k, l (σ k), ‖(Y.submatrix σ id).det‖)) (Set.toFinite _) ne
  have inj : Injective σ := fun a b e => not_not.1 fun n => ne (det_zero_of_row_eq n (by ext; simp [e]))
  set D := Y.submatrix σ id
  have cr (j k) : (Y.submatrix (update σ k j) id).det = (Y * D⁻¹) j k * D.det := by
    rw [← smul_eq_mul, ← det_updateRow_sum]
    congr 1; ext a b
    by_cases e : a = k
    · simp [e, ← mul_apply, nonsing_inv_mul_cancel_right D Y ne.isUnit]
    · simp [e, D]
  have le (j k) (n : (Y * D⁻¹) j k ≠ 0) : l j < l (σ k) ∨ l j = l (σ k) ∧ ‖(Y * D⁻¹) j k‖ ≤ 1 := by
    have := Prod.Lex.toLex_le_toLex.1 (mx _ ((cr j k).trans_ne (mul_ne_zero n ne)))
    have e : ∑ a ∈ {k}ᶜ, l (update σ k j a) = ∑ a ∈ {k}ᶜ, l (σ a) := Finset.sum_congr rfl (by simp +contextual)
    simpa [cr, Fintype.sum_eq_add_sum_compl k, e, ne] using this
  let T := D⁻¹ * (1 : Matrix ι ι F).submatrix σ id
  have one : T * Y = 1 := by rw [Matrix.mul_assoc, ← nonsing_inv_mul D ne.isUnit]; congr 1; ext; simp [mul_apply, one_apply, D]
  have col (i k) : (Y * T) i (σ k) = (Y * D⁻¹) i k := by rw [← Matrix.mul_assoc, mul_apply]; simp [one_apply, inj.eq_iff]
  have off (i j) (n : j ∉ Finset.univ.image σ) : (Y * T) i j = 0 := by
    rw [← Matrix.mul_assoc, mul_apply]; simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at n; simp [n]
  replace le (i j) (n : (Y * T) i j ≠ 0) : l i < l j ∨ l i = l j ∧ ‖(Y * T) i j‖ ≤ 1 := by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 (not_not.1 (mt (off i j) n))
    rw [col] at n ⊢; exact le i k n
  refine ⟨_, T, ⟨by rw [Matrix.mul_assoc, ← Matrix.mul_assoc T, one, Matrix.one_mul], fun i j lt => not_not.1 fun n => (le i j n).elim lt.asymm (lt.ne' ·.1),
    fun i j e => (eq_or_ne ((Y * T) i j) 0).elim (fun z => by simp [z]) fun n => ((le i j n).resolve_left e.not_lt).2, fun i => ?_⟩, one, Finset.card_image_of_injective _ inj, off⟩
  split_ifs with m
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 m
    exact (col _ k).trans ((congrFun₂ (mul_nonsing_inv D ne.isUnit) k k).trans (one_apply_eq k))
  · exact off i i m

theorem eventually_line {O : Set (GL ι F)} (o : O ∈ 𝓝 1) : ∀ᶠ x : Fˣ in 𝓝 1, ∀ (P : Matrix ι ι F) (h : P * P = P), (∀ i j, ‖P i j‖ ≤ 1) → line h x ∈ O := by
  let T := {P : Matrix ι ι F // P * P = P ∧ ∀ i j, ‖P i j‖ ≤ 1}
  have (u : Fˣ → F) (c : Continuous u) (e : u 1 = 1) : Tendsto (fun x : Fˣ × T => 1 + (u x.1 - 1) • x.2.1) (𝓝 1 ×ˢ ⊤) (𝓝 1) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => by
      simpa using ((tendsto_sub_nhds_zero_iff.2 ((c.tendsto' 1 1 e).comp (tendsto_fst (g := (⊤ : Filter T))))).zero_mul_isBoundedUnder_le
        (g := fun x : Fˣ × T => x.2.1 i j) (isBoundedUnder_of ⟨1, fun x => x.2.2.2 i j⟩)).const_add ((1 : Matrix ι ι F) i j)
  have t : Tendsto (fun x : Fˣ × T => line x.2.2.1 x.1) (𝓝 1 ×ˢ ⊤) (𝓝 1) := Units.isInducing_embedProduct.tendsto_nhds_iff.2
    ((this _ Units.continuous_val rfl).prodMk_nhds ((MulOpposite.continuous_op.tendsto _).comp (this _ Units.continuous_coe_inv rfl)))
  exact (t.eventually_mem o).curry.mono fun x k P a b => k ⟨P, a, b⟩

theorem eventually_roots [IsUltrametricDist F] [CompleteSpace F] [CharZero F] {p q m : ℕ} (p0 : p ≠ 0) (lt : ‖(p : F)‖ < 1) (q0 : q ≠ 0) (m0 : m ≠ 0) {𝒴 : Set Fˣ} (h : 𝒴 ∈ 𝓝 1) :
    ∀ᶠ r in atTop, ∀ x : Fˣ, ‖x.1 - 1‖ < ‖(p : F)‖ → ∃ y ∈ 𝒴, ∃ z ∈ 𝒴, y ^ m = x ^ p ^ r ∧ (y ^ m).1 = q * ((z ^ m).1 - 1) + 1 := by
  let _ := NontriviallyNormedField.ofNormNeOne ⟨(p : F), mod_cast p0, lt.ne⟩
  have a : ∀ᶠ x : F in 𝓝 1, ∃ y ∈ 𝒴, (y ^ m).1 = x := by
    rw [← one_pow (M := F) m, ← (hasStrictDerivAt_pow m (1 : F)).map_nhds_eq (by simpa), ← Units.val_one, ← Units.isOpenEmbedding_val.map_nhds_eq, eventually_map, eventually_map]
    exact mem_of_superset h fun y k => ⟨y, k, rfl⟩
  have t : Tendsto (fun x : F => (x - 1) / q + 1) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨ε, pos, k⟩ := Metric.eventually_nhds_iff.1 (a.and (t.eventually a))
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) lt).eventually_lt_const pos] with r l x hx
  obtain ⟨O, hO⟩ : ∃ O : Subring F, ∀ x, x ∈ O ↔ ‖x‖ ≤ 1 := ⟨(NormedField.valuation (K := F)).integer, fun _ => Iff.rfl⟩
  obtain ⟨c, e⟩ := pow_dvd_pow_sub (B := O) (dvd_refl (p ^ r)) (u := p * ⟨(x.1 - 1) / p, (hO _).2 (by rw [norm_div]; exact div_le_one_of_le₀ hx.le (norm_nonneg _))⟩ + 1) (by simp)
  replace e : x.1 ^ p ^ r - 1 = p ^ r * c.1 := by simpa [mul_div_cancel₀, p0] using congrArg Subtype.val e
  obtain ⟨⟨y, u, v⟩, z, w, s⟩ := k (y := x.1 ^ p ^ r) (by rw [dist_eq_norm, e, norm_mul, norm_pow]; exact (mul_le_of_le_one_right (by positivity) ((hO _).1 c.2)).trans_lt l)
  exact ⟨y, u, z, w, Units.ext v, by rw [v, s]; simp [mul_div_cancel₀, q0]⟩

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
