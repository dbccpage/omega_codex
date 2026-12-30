import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonzeroRowStatements

noncomputable section
namespace ProPGrothendieck.SeriesGrowthTranscendence
open PowerSeries Filter
section
variable {C : Type} [NormedField C]

theorem nonneg_of_series_bounded {r M : ℝ} {f : C⟦X⟧} (H : Bd r M f) : 0 ≤ M := by
  have := H 0
  rw [pow_zero, mul_one] at this
  exact (norm_nonneg _).trans this

theorem series_bounded_mono {r r' M M' : ℝ} {f : C⟦X⟧} (H : Bd r M f) (h0 : 0 ≤ r') (hr : r' ≤ r) (hM : M ≤ M') :
    Bd r' M' f := fun k =>
  le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hr k) (norm_nonneg _)) ((H k).trans hM)

theorem series_bounded_zero {r M : ℝ} (hM : 0 ≤ M) : Bd r M (0 : C⟦X⟧) := fun k => by simpa using hM

theorem series_bounded_one {r : ℝ} : Bd r 1 (1 : C⟦X⟧) := fun k => by
  rw [coeff_one]
  split_ifs with hk
  · simp [hk]
  · simp

theorem series_bounded_neg {r M : ℝ} {f : C⟦X⟧} (H : Bd r M f) : Bd r M (-f) := fun k => by
  simpa using H k

theorem series_bounded_smul {r M : ℝ} {f : C⟦X⟧} (c : C) (H : Bd r M f) : Bd r (‖c‖ * M) (c • f) := fun k => by
  rw [coeff_smul, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (H k) (norm_nonneg _)

theorem bd_smul_le {r M : ℝ} {f : C⟦X⟧} {c : C} (hc : ‖c‖ ≤ 1) (H : Bd r M f) : Bd r M (c • f) :=
  fun k => (series_bounded_smul c H k).trans (mul_le_of_le_one_left (nonneg_of_series_bounded H) hc)

theorem bd_rescale_neg {r M : ℝ} {f : C⟦X⟧} (H : Bd r M f) : Bd r M (rescale (-1) f) := fun k => by
  rw [coeff_rescale, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact H k

theorem series_bounded_of_X_pow_mul {r M : ℝ} {g : C⟦X⟧} (hr : 0 < r) (e : ℕ) (H : Bd r M (X ^ e * g)) : Bd r (M / r ^ e) g := fun k => by
  have := H (k + e)
  rw [coeff_X_pow_mul, pow_add, ← mul_assoc] at this
  exact (le_div_iff₀ (pow_pos hr e)).2 this

variable [IsUltrametricDist C]

theorem norm_add_mul_le_ultrametric {a b : C} {w M : ℝ} (hw : 0 ≤ w) (ha : ‖a‖ * w ≤ M) (hb : ‖b‖ * w ≤ M) : ‖a + b‖ * w ≤ M := by
  refine (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max a b) hw).trans ?_
  rcases le_total ‖a‖ ‖b‖ with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem norm_add_mul_lt_ultrametric {a b : C} {w M : ℝ} (hw : 0 ≤ w) (ha : ‖a‖ * w < M) (hb : ‖b‖ * w < M) : ‖a + b‖ * w < M :=
  (norm_add_mul_le_ultrametric hw (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt ha hb)

theorem norm_sum_mul_le_ultrametric {ι : Type} (s : Finset ι) (a : ι → C) {w M : ℝ} (hw : 0 ≤ w) (hM : 0 ≤ M)
    (H : ∀ i ∈ s, ‖a i‖ * w ≤ M) : ‖∑ i ∈ s, a i‖ * w ≤ M :=
  Finset.sum_induction a (fun x => ‖x‖ * w ≤ M) (fun _ _ => norm_add_mul_le_ultrametric hw) (by simpa using hM) H

theorem norm_sum_mul_lt_ultrametric {ι : Type} (s : Finset ι) (a : ι → C) {w M : ℝ} (hw : 0 ≤ w) (hM : 0 < M)
    (H : ∀ i ∈ s, ‖a i‖ * w < M) : ‖∑ i ∈ s, a i‖ * w < M :=
  Finset.sum_induction a (fun x => ‖x‖ * w < M) (fun _ _ => norm_add_mul_lt_ultrametric hw) (by simpa using hM) H

theorem series_bounded_add {r M : ℝ} {f g : C⟦X⟧} (hr : 0 ≤ r) (hf : Bd r M f) (hg : Bd r M g) : Bd r M (f + g) := fun k => by
  rw [map_add]
  exact norm_add_mul_le_ultrametric (pow_nonneg hr k) (hf k) (hg k)

theorem series_bounded_sub {r M : ℝ} {f g : C⟦X⟧} (hr : 0 ≤ r) (hf : Bd r M f) (hg : Bd r M g) : Bd r M (f - g) := by
  rw [sub_eq_add_neg]
  exact series_bounded_add hr hf (series_bounded_neg hg)

theorem series_bounded_sum {ι : Type} (s : Finset ι) (f : ι → C⟦X⟧) {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (H : ∀ i ∈ s, Bd r M (f i)) : Bd r M (∑ i ∈ s, f i) :=
  Finset.sum_induction f (Bd r M) (fun _ _ => series_bounded_add hr) (series_bounded_zero hM) H

omit [IsUltrametricDist C] in
theorem norm_coeff_mul_coeff_mul_pow (r : ℝ) (f g : C⟦X⟧) {k : ℕ} {x : ℕ × ℕ} (hx : x ∈ Finset.HasAntidiagonal.antidiagonal k) :
    ‖coeff x.1 f * coeff x.2 g‖ * r ^ k = (‖coeff x.1 f‖ * r ^ x.1) * (‖coeff x.2 g‖ * r ^ x.2) := by
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, norm_mul, pow_add]
  ring

theorem series_bounded_mul {r M N : ℝ} {f g : C⟦X⟧} (hr : 0 ≤ r) (hf : Bd r M f) (hg : Bd r N g) : Bd r (M * N) (f * g) := fun k => by
  rw [coeff_mul]
  refine norm_sum_mul_le_ultrametric _ _ (pow_nonneg hr k) (mul_nonneg (nonneg_of_series_bounded hf) (nonneg_of_series_bounded hg)) fun x hx => ?_
  rw [norm_coeff_mul_coeff_mul_pow r f g hx]
  exact mul_le_mul (hf _) (hg _) (by positivity) (nonneg_of_series_bounded hf)

theorem bd_one_mul {r N : ℝ} {f g : C⟦X⟧} (hr : 0 ≤ r) (hf : Bd r 1 f) (hg : Bd r N g) : Bd r N (f * g) := by
  simpa using series_bounded_mul hr hf hg

theorem series_bounded_pow {r M : ℝ} {f : C⟦X⟧} (hr : 0 ≤ r) (hf : Bd r M f) (k : ℕ) : Bd r (M ^ k) (f ^ k) := by
  induction k with
  | zero => simpa using series_bounded_one
  | succ k ih => rw [pow_succ, pow_succ]; exact series_bounded_mul hr ih hf

theorem series_bounded_prod {ι : Type} (s : Finset ι) (f : ι → C⟦X⟧) (M : ι → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (H : ∀ i ∈ s, Bd r (M i) (f i)) : Bd r (∏ i ∈ s, M i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using series_bounded_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact series_bounded_mul hr (H a (by simp)) (ih fun i hi => H i (by simp [hi]))

theorem norm_natCast_eq_one_of_coprime₂ {p m : ℕ} (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) (hm : Nat.Coprime m p) : ‖(m : C)‖ = 1 := by
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one C m) (not_lt.1 fun hlt => ?_)
  have hp1 : ‖(p : C)‖ < 1 := by
    rw [hn]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hm)
  have h1 : (a : C) * m + (b : C) * p = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → C) hab
  have h2 := norm_add_mul_lt_ultrametric (a := (a : C) * m) (b := (b : C) * p) (w := 1) (M := 1) zero_le_one
    (by
      rw [mul_one, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one C a)).trans_lt hlt)
    (by
      rw [mul_one, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one C b)).trans_lt hp1)
  simp [h1] at h2

theorem norm_natCast_eq_inv_pow_padicValNat₄ {p m : ℕ} (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) (hm : m ≠ 0) :
    ‖(m : C)‖ = (p : ℝ)⁻¹ ^ padicValNat p m := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self m p]
  rw [Nat.cast_mul, norm_mul, norm_natCast_eq_one_of_coprime₂ hp hn (Nat.coprime_ordCompl hp hm).symm, mul_one, Nat.cast_pow, norm_pow, hn,
    Nat.factorization_def m hp]

theorem norm_factorial_inv_le_pow {p : ℕ} (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) (k : ℕ) :
    ‖((k.factorial : ℕ) : C)⁻¹‖ ≤ (p : ℝ) ^ k := by
  have := Fact.mk hp
  rw [norm_inv, norm_natCast_eq_inv_pow_padicValNat₄ hp hn k.factorial_ne_zero, inv_pow, inv_inv]
  exact pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (padicValNat_factorial_le p k)

variable [CharZero C]

omit [IsUltrametricDist C] in
theorem coeff_expSeries₂ (u : C) (k : ℕ) : coeff k (ex u) = u ^ k * ((k.factorial : ℕ) : C)⁻¹ := by
  rw [ex, coeff_rescale, coeff_exp]
  simp

omit [IsUltrametricDist C] in
theorem expSeries_add₂ (u v : C) : ex (u + v) = ex u * ex v := (exp_mul_exp_eq_exp_add u v).symm

omit [IsUltrametricDist C] in
theorem expSeries_zero₃ : ex (0 : C) = 1 := by simp [ex]

omit [IsUltrametricDist C] in
theorem expSeries_pow (u : C) (k : ℕ) : ex u ^ k = ex (k * u) := by
  induction k with
  | zero => simp [expSeries_zero₃]
  | succ k ih => rw [pow_succ, ih, ← expSeries_add₂]; push_cast; ring_nf

omit [IsUltrametricDist C] in
theorem expSeries_sum₂ {ι : Type} (s : Finset ι) (u : ι → C) : ex (∑ i ∈ s, u i) = ∏ i ∈ s, ex (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expSeries_zero₃]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, expSeries_add₂, ih]

omit [IsUltrametricDist C] in
theorem growth_rescale_ex (c u : C) : rescale c (ex u) = ex (u * c) := rescale_rescale _ _ _

theorem series_bounded_expSeries {p : ℕ} (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {u : C} {r : ℝ} (hr : 0 ≤ r)
    (hu : ‖u‖ * r * p ≤ 1) : Bd r 1 (ex u) := fun k => by
  rw [coeff_expSeries₂, norm_mul, norm_pow]
  calc ‖u‖ ^ k * ‖((k.factorial : ℕ) : C)⁻¹‖ * r ^ k ≤ ‖u‖ ^ k * (p : ℝ) ^ k * r ^ k := by
        gcongr
        exact norm_factorial_inv_le_pow hp hn k
    _ = (‖u‖ * r * p) ^ k := by ring
    _ ≤ 1 := pow_le_one₀ (by positivity) hu

theorem bd_ex_small {p : ℕ} (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) {u : C} (hu : ‖u‖ ≤ 1) :
    Bd (p ^ 2 : ℝ)⁻¹ 1 (ex u) := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  refine series_bounded_expSeries hp hn (by positivity) ?_
  have : ‖u‖ * (p ^ 2 : ℝ)⁻¹ * p = ‖u‖ / p := by field_simp
  rw [this]
  exact (div_le_one (by linarith)).2 (hu.trans h1)

theorem bd_ex_q {p : ℕ} (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) (n : ℕ) {u : C} (hu : ‖u‖ ≤ 1) :
    Bd (p ^ n : ℝ) 1 (ex ((p : C) ^ (n + 2) * u)) := by
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
  refine series_bounded_expSeries hp hn (by positivity) ?_
  have : ‖(p : C) ^ (n + 2) * u‖ * (p ^ n : ℝ) * p = ‖u‖ / p := by
    rw [norm_mul, norm_pow, hn, inv_pow]; field_simp; ring
  rw [this]
  exact (div_le_one (by linarith)).2 (hu.trans h1)
end

section
variable {p : ℕ} {h : ℕ} {C : Type} [NormedField C] [Algebra Ab C]

def monomialCharacter (C : Type) [NormedField C] [Algebra Ab C] (a : Ix h → ℕ) (ζ : Ix h → Ab) : C := algebraMap Ab C (∏ i, ζ i ^ a i)

theorem torsion_tuples_finite (hp : p.Prime) (m : ℕ) : (PrimePowerTorsionTuples (h := h) p m).Finite := by
  have h1 : {z : Ab | z ^ p ^ m = 1}.Finite := by
    refine (Polynomial.nthRootsFinset (p ^ m) (1 : Ab)).finite_toSet.subset fun z hz => ?_
    exact (Polynomial.mem_nthRootsFinset (pow_pos hp.pos m) 1).2 hz
  exact Set.Finite.pi' fun _ : Ix h => h1

theorem torsion_tuple_apply_ne_zero (hp : p.Prime) {m : ℕ} {ζ : Ix h → Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) (i : Ix h) : ζ i ≠ 0 := fun h0 => by
  have := hζ i
  rw [h0, zero_pow (pow_pos hp.pos m).ne'] at this
  exact zero_ne_one this

theorem torsion_tuple_mul_mem {m : ℕ} {ζ η : Ix h → Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) (hη : η ∈ PrimePowerTorsionTuples p m) : ζ * η ∈ PrimePowerTorsionTuples p m := fun i => by
  rw [Pi.mul_apply, mul_pow, hζ i, hη i, one_mul]

theorem torsion_tuple_inv_mem {m : ℕ} {ζ : Ix h → Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) : ζ⁻¹ ∈ PrimePowerTorsionTuples p m := fun i => by
  rw [Pi.inv_apply, inv_pow, hζ i, inv_one]

theorem norm_torsion_tuple_apply (hp : p.Prime) {m : ℕ} {ζ : Ix h → Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) (i : Ix h) : ‖algebraMap Ab C (ζ i)‖ = 1 := by
  have : ‖algebraMap Ab C (ζ i)‖ ^ p ^ m = 1 := by rw [← norm_pow, ← map_pow, hζ i, map_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_pos hp.pos m).ne').1 this

theorem norm_monomialCharacter (hp : p.Prime) {m : ℕ} (a : Ix h → ℕ) {ζ : Ix h → Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) : ‖monomialCharacter C a ζ‖ = 1 := by
  simp [monomialCharacter, norm_torsion_tuple_apply hp hζ]

theorem monomialCharacter_add (a b : Ix h → ℕ) (ζ : Ix h → Ab) : monomialCharacter C (a + b) ζ = monomialCharacter C a ζ * monomialCharacter C b ζ := by
  simp [monomialCharacter, pow_add, Finset.prod_mul_distrib]

theorem monomialCharacter_mul (a : Ix h → ℕ) (ζ η : Ix h → Ab) : monomialCharacter C a (ζ * η) = monomialCharacter C a ζ * monomialCharacter C a η := by
  simp [monomialCharacter, mul_pow, Finset.prod_mul_distrib]

theorem monomialCharacter_inv₂ (hp : p.Prime) {m : ℕ} (a : Ix h → ℕ) {ζ : Ix h → Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) :
    monomialCharacter C a ζ⁻¹ = monomialCharacter C ((p ^ m - 1) • a) ζ := by
  unfold monomialCharacter
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, pow_mul, Pi.inv_apply]
  congr 1
  refine inv_eq_of_mul_eq_one_left ?_
  rw [← pow_succ, Nat.sub_add_cancel (pow_pos hp.pos m), hζ i]

theorem orth_to (hp : p.Prime) (m : ℕ) (a : Ix h → ℕ) (i : Ix h) (hi : ¬ p ^ m ∣ a i) :
    ∑ ζ ∈ (torsion_tuples_finite (h := h) hp m).toFinset, monomialCharacter C a ζ = 0 := by
  classical
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  obtain ⟨μ, hμ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ab (p ^ m)
  set η : Ix h → Ab := Function.update 1 i μ with hη
  have hηT : η ∈ PrimePowerTorsionTuples p m := fun j => by
    by_cases hj : j = i
    · subst hj; simpa [hη] using hμ.pow_eq_one
    · simp [hη, hj]
  have hc : monomialCharacter C a η = algebraMap Ab C (μ ^ a i) := by
    unfold monomialCharacter
    rw [Finset.prod_eq_single i]
    · simp [hη]
    · intro j _ hj; simp [hη, hj]
    · simp
  have hne : monomialCharacter C a η ≠ 1 := by
    rw [hc, ← map_one (algebraMap Ab C)]
    exact fun e => hi ((hμ.pow_eq_one_iff_dvd _).1 ((algebraMap Ab C).injective e))
  have hinv : η⁻¹ * η = 1 := by funext j; simp [torsion_tuple_apply_ne_zero hp hηT j]
  have key : ∑ ζ ∈ (torsion_tuples_finite (h := h) hp m).toFinset, monomialCharacter C a (η * ζ) =
      ∑ ζ ∈ (torsion_tuples_finite (h := h) hp m).toFinset, monomialCharacter C a ζ := by
    refine Finset.sum_nbij' (η * ·) (η⁻¹ * ·) ?_ ?_ ?_ ?_ ?_
    · intro ζ hζ; simpa using torsion_tuple_mul_mem hηT (by simpa using hζ)
    · intro ζ hζ; simpa using torsion_tuple_mul_mem (torsion_tuple_inv_mem hηT) (by simpa using hζ)
    · intro ζ _; rw [← mul_assoc, hinv, one_mul]
    · intro ζ _; rw [← mul_assoc, mul_comm η, hinv, one_mul]
    · intro ζ _; rfl
  simp only [monomialCharacter_mul, ← Finset.mul_sum] at key
  by_contra h0
  exact hne (mul_right_cancel₀ h0 (key.trans (one_mul _).symm))

theorem sum_monomialCharacter_eq_ite [DecidableEq (Ix h → Ab)] (m : ℕ) {ζ : Ix h → Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) :
    ∑ b ∈ Fintype.piFinset fun _ : Ix h => Finset.range (p ^ m), monomialCharacter C b ζ =
      if ζ = 1 then ((p : C) ^ m) ^ Fintype.card (Ix h) else 0 := by
  unfold monomialCharacter
  rw [← map_sum, ← Finset.prod_univ_sum (fun _ : Ix h => Finset.range (p ^ m)) fun i j => ζ i ^ j]
  split_ifs with h1
  · subst h1; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h1
    rw [Finset.prod_eq_zero (Finset.mem_univ i), map_zero]
    rw [geom_sum_eq hi, hζ i, sub_self, zero_div]

variable [CharZero C]

theorem prod_dd_add_one_pow_eq_smul_expSeries (α : Ix h → C) (a : Ix h → ℕ) (ζ : Ix h → Ab) :
    ∏ i, (dd α ζ i + 1) ^ a i = monomialCharacter C a ζ • ex (∑ i, (a i : C) * α i) := by
  simp only [dd, sub_add_cancel, smul_pow, expSeries_pow, expSeries_sum₂, monomialCharacter, map_prod, map_pow]
  rw [Finset.prod_smul]

theorem tr_eq_expSeries_mul_sum (hp : p.Prime) (α : Ix h → C) (n : ℕ) (a : Ix h → ℕ) (F : (Ix h → Ab) → C⟦X⟧) :
    tr p α n a F = ex (∑ i, (a i : C) * α i) * ∑ ζ ∈ (torsion_tuples_finite (h := h) hp (n + 2)).toFinset, monomialCharacter C a ζ • F ζ := by
  rw [tr, finsum_mem_eq_finite_toFinset_sum _ (torsion_tuples_finite hp (n + 2)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun ζ _ => ?_
  rw [prod_dd_add_one_pow_eq_smul_expSeries, smul_mul_assoc, mul_smul_comm]

omit [CharZero C] in
theorem finite_fourier_inversion_torsion (hp : p.Prime) (m : ℕ) (F : (Ix h → Ab) → C⟦X⟧) {ζ : Ix h → Ab} (hζ : ζ ∈ PrimePowerTorsionTuples p m) :
    (((p : C) ^ m) ^ Fintype.card (Ix h)) • F ζ = ∑ b ∈ Fintype.piFinset fun _ : Ix h => Finset.range (p ^ m),
      monomialCharacter C b ζ⁻¹ • ∑ η ∈ (torsion_tuples_finite (h := h) hp m).toFinset, monomialCharacter C b η • F η := by
  classical
  simp only [Finset.smul_sum, smul_smul, ← monomialCharacter_mul]
  rw [Finset.sum_comm, Finset.sum_eq_single ζ]
  · rw [← Finset.sum_smul, sum_monomialCharacter_eq_ite m (torsion_tuple_mul_mem (torsion_tuple_inv_mem hζ) hζ), if_pos]
    funext j; simp [torsion_tuple_apply_ne_zero hp hζ j]
  · intro η hη hne
    rw [← Finset.sum_smul, sum_monomialCharacter_eq_ite m (torsion_tuple_mul_mem (torsion_tuple_inv_mem hζ) (by simpa using hη)), if_neg, zero_smul]
    intro e
    refine hne (funext fun j => ?_)
    have := congrFun e j
    simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply] at this
    exact ((inv_mul_eq_one₀ (torsion_tuple_apply_ne_zero hp hζ j)).1 this).symm
  · intro hn; exact absurd (by simpa using hζ) hn

omit [CharZero C] [Algebra Ab C] in
theorem norm_pairing_sum_le_one [IsUltrametricDist C] {α : Ix h → C} (hα : ‖α‖ ≤ 1) (a : Ix h → ℕ) : ‖∑ i, (a i : C) * α i‖ ≤ 1 := by
  have := norm_sum_mul_le_ultrametric Finset.univ (fun i => (a i : C) * α i) (w := 1) (M := 1) zero_le_one zero_le_one fun i _ => by
    rw [mul_one, norm_mul]
    exact mul_le_one₀ (IsUltrametricDist.norm_natCast_le_one C _) (norm_nonneg _) ((norm_le_pi_norm α i).trans hα)
  simpa using this
end
end ProPGrothendieck.SeriesGrowthTranscendence
