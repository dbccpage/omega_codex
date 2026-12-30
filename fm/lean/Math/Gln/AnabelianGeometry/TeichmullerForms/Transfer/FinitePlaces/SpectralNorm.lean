import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Spectral
open Polynomial

variable {R K L : Type} [CommRing R] [Field K] [Field L] {k : AbsoluteValue K ℝ} {w : AbsoluteValue L ℝ}
  {c : ℝ}

def Extends (φ : R → L) (u : AbsoluteValue R ℝ) (w : AbsoluteValue L ℝ) : Prop :=
  IsNonarchimedean w ∧ ∀ a, w (φ a) = u a

theorem sum_le {ι : Type*} {u : AbsoluteValue R ℝ} (hu : IsNonarchimedean u) (hc : 0 ≤ c) {s : Finset ι}
    {f : ι → R} (h : ∀ i ∈ s, u (f i) ≤ c) : u (∑ i ∈ s, f i) ≤ c :=
  Finset.sum_induction f (u · ≤ c) (fun _ _ ha hb => (hu _ _).trans (max_le ha hb)) (by simpa) h

theorem sum_lt {ι : Type*} (hw : IsNonarchimedean w) (hc : 0 < c) {s : Finset ι} {f : ι → L}
    (h : ∀ i ∈ s, w (f i) < c) : w (∑ i ∈ s, f i) < c :=
  Finset.sum_induction f (w · < c) (fun _ _ ha hb => (hw _ _).trans_lt (max_lt ha hb)) (by simpa) h

theorem natCast_le_of_dvd (hw : IsNonarchimedean w) {m n : ℕ} (h : m ∣ n) : w n ≤ w m := by
  obtain ⟨a, rfl⟩ := h
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (hw.apply_natCast_le_one (by simp) (by simp))

def restrict (w : AbsoluteValue L ℝ) (φ : K →+* L) : AbsoluteValue K ℝ := w.comp φ.injective

@[simp] theorem restrict_apply (φ : K →+* L) (a : K) : restrict w φ a = w (φ a) := rfl

theorem isNonarchimedean_restrict (hw : IsNonarchimedean w) (φ : K →+* L) :
    IsNonarchimedean (restrict w φ) := fun a b => by simpa only [restrict_apply, map_add] using hw _ _

theorem le_of_equation (hw : IsNonarchimedean w) (hc : 0 ≤ c) {n : ℕ} {a : ℕ → L} {b : L}
    (ha : ∀ i < n, w (a i) ≤ c ^ (n - i)) (h : b ^ n = ∑ i ∈ Finset.range n, a i * b ^ i) : w b ≤ c := by
  by_contra! hb
  have h0 := hc.trans_lt hb
  refine (sum_lt hw (pow_pos h0 n) (s := .range n) (f := fun i => a i * b ^ i) fun i hi => ?_).ne
    (by rw [← h, map_pow])
  rw [Finset.mem_range] at hi
  rw [map_mul, map_pow, ← pow_sub_mul_pow (w b) hi.le]
  exact mul_lt_mul_of_pos_right ((ha i hi).trans_lt (pow_lt_pow_left₀ hb hc (by omega))) (pow_pos h0 _)

theorem equation_of_monic {φ : R →+* L} {f : R[X]} (hf : f.Monic) {b : L} (h : f.eval₂ φ b = 0) :
    b ^ f.natDegree = ∑ i ∈ Finset.range f.natDegree, -φ (f.coeff i) * b ^ i := by
  rw [eval₂_eq_sum_range, Finset.sum_range_succ, hf.coeff_natDegree, map_one, one_mul] at h
  simp only [neg_mul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_right h

theorem root_le (hw : IsNonarchimedean w) (hc : 0 ≤ c) {φ : R →+* L} {f : R[X]} (hf : f.Monic) {b : L}
    (h : f.eval₂ φ b = 0) (ha : ∀ i, w (φ (f.coeff i)) ≤ c ^ (f.natDegree - i)) : w b ≤ c :=
  le_of_equation hw hc (fun i _ => by simpa using ha i) (equation_of_monic hf h)

theorem coeff_le [IsAlgClosed L] (hw : IsNonarchimedean w) (hc : 0 ≤ c) {φ : R →+* L} {f : R[X]}
    (hf : f.Monic) (h : ∀ b, f.eval₂ φ b = 0 → w b ≤ c) (i : ℕ) :
    w (φ (f.coeff i)) ≤ c ^ (f.natDegree - i) := by
  rcases lt_or_ge f.natDegree i with hi | hi
  · simpa [coeff_eq_zero_of_natDegree_lt hi] using pow_nonneg hc _
  rw [← coeff_map, coeff_eq_esymm_roots_of_splits (IsAlgClosed.splits _) (by rwa [hf.natDegree_map]),
    (hf.map φ).leadingCoeff, hf.natDegree_map]
  simp only [one_mul, map_mul, map_pow, AbsoluteValue.map_neg, map_one, one_pow]
  refine Multiset.sum_induction (w · ≤ c ^ (f.natDegree - i)) _
    (fun _ _ ha hb => (hw _ _).trans (max_le ha hb)) (by simpa using pow_nonneg hc _) fun a ha => ?_
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨hs, hn⟩ := Multiset.mem_powersetCard.1 hs
  rw [← hn, map_multiset_prod]
  simpa using Multiset.prod_map_le_prod_map₀ w (fun _ => c) (fun _ _ => w.nonneg _) fun b (hb : b ∈ s) =>
    h b (by simpa [eval_map] using isRoot_of_mem_roots (Multiset.mem_of_le hs hb))

theorem isNonarchimedean_trivial [DecidableEq L] :
    IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue L ℝ) := fun a b => by
  by_cases ha : a = 0
  · simp [ha]
  by_cases h : a + b = 0 <;> simp [ha, h]

theorem exists_extends_of_complete (E L : Type) [NontriviallyNormedField E] [CompleteSpace E]
    [IsUltrametricDist E] [Field L] [Algebra K E] [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap K L a) = ‖algebraMap K E a‖ := by
  let σ : L →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let w : AbsoluteValue (AlgebraicClosure E) ℝ :=
    @NormedField.toAbsoluteValue _ (spectralNorm.normedField E _)
  have hw : IsNonarchimedean w := isNonarchimedean_spectralNorm (K := E)
  refine ⟨restrict w σ, isNonarchimedean_restrict hw _, fun a => ?_⟩
  rw [restrict_apply, RingHom.coe_coe, σ.commutes, IsScalarTower.algebraMap_apply K E]
  exact spectralNorm_extends _

theorem exists_extends_norm (K L : Type) [NormedField K] [IsUltrametricDist K] (h : ∃ a : K, 1 < ‖a‖)
    [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] :
    ∃ w : AbsoluteValue L ℝ, IsNonarchimedean w ∧ ∀ a, w (algebraMap K L a) = ‖a‖ := by
  have hn (a : K) : ‖algebraMap K (UniformSpace.Completion K) a‖ = ‖a‖ := UniformSpace.Completion.norm_coe a
  let _ : NontriviallyNormedField (UniformSpace.Completion K) :=
    ⟨h.elim fun a ha => ⟨algebraMap K _ a, by rwa [hn]⟩⟩
  have : IsUltrametricDist (UniformSpace.Completion K) :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n => by
      rw [← map_natCast (algebraMap K _), hn]
      exact IsUltrametricDist.norm_natCast_le_one K n
  simpa only [hn] using exists_extends_of_complete (K := K) (UniformSpace.Completion K) L

theorem exists_extends (hk : IsNonarchimedean k) (L : Type) [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] : ∃ w, Extends (algebraMap K L) k w := by
  classical
  by_cases h : k.IsNontrivial
  · let _ := k.toNormedField
    have : IsUltrametricDist K := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm hk
    exact exists_extends_norm K L h.exists_abv_gt_one
  refine ⟨.trivial, isNonarchimedean_trivial, fun a => ?_⟩
  by_cases ha : a = 0
  · simp [ha]
  rw [AbsoluteValue.trivial_apply (by simpa), AbsoluteValue.not_isNontrivial_apply h ha]

theorem exists_extends_fractionRing [IsDomain R] {u : AbsoluteValue R ℝ} (hu : IsNonarchimedean u)
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] : ∃ k, Extends (algebraMap R K) u k := by
  let V : Valuation R NNReal :=
    { toFun a := ⟨u a, u.nonneg a⟩
      map_zero' := Subtype.ext u.map_zero
      map_one' := Subtype.ext u.map_one
      map_mul' a b := Subtype.ext (u.map_mul a b)
      map_add_le_max' a b := hu a b }
  have hV : nonZeroDivisors R ≤ V.supp.primeCompl := fun a ha h =>
    nonZeroDivisors.ne_zero ha (u.eq_zero.1 (congrArg NNReal.toReal h))
  let V' := V.extendToLocalization hV K
  have h (a b : K) : (V' (a + b) : ℝ) ≤ max (V' a : ℝ) (V' b) := mod_cast V'.map_add a b
  exact ⟨{ toFun a := V' a
           map_mul' := by simp
           nonneg' a := (V' a).2
           eq_zero' := by simp
           add_le' a b := (h a b).trans (max_le_add_of_nonneg (V' a).2 (V' b).2) }, h,
    fun a => congrArg NNReal.toReal (V.extendToLocalization_apply_map_apply hV K a)⟩

variable [Algebra K L] [Algebra.IsAlgebraic K L] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
  {w' : AbsoluteValue Ω ℝ}

theorem coeff_minpoly_le_of_embeddings (hw' : Extends (algebraMap K Ω) k w') {b : L}
    (h : ∀ σ : L →ₐ[K] Ω, w' (σ b) ≤ c) (i : ℕ) :
    k ((minpoly K b).coeff i) ≤ c ^ ((minpoly K b).natDegree - i) := by
  have hb := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) b)
  rw [← hw'.2]
  refine coeff_le hw'.1 ((w'.nonneg _).trans (h IsAlgClosed.lift)) hb (fun β hβ => ?_) i
  have : β ∈ (minpoly K b).rootSet Ω := mem_rootSet.2 ⟨hb.ne_zero, hβ⟩
  rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
  obtain ⟨σ, rfl⟩ := this
  exact h σ

theorem le_of_embeddings (hw' : Extends (algebraMap K Ω) k w') {b : L}
    (h : ∀ σ : L →ₐ[K] Ω, w' (σ b) ≤ c) (hw : Extends (algebraMap K L) k w) : w b ≤ c :=
  root_le hw.1 ((w'.nonneg _).trans (h IsAlgClosed.lift))
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) b)) (minpoly.aeval K b)
    fun i => (hw.2 _).trans_le (coeff_minpoly_le_of_embeddings hw' h i)

theorem coeff_minpoly_le (hk : IsNonarchimedean k) {b : L}
    (h : ∀ w, Extends (algebraMap K L) k w → w b ≤ c) (i : ℕ) :
    k ((minpoly K b).coeff i) ≤ c ^ ((minpoly K b).natDegree - i) := by
  obtain ⟨w', hw'⟩ := exists_extends hk (AlgebraicClosure K)
  exact coeff_minpoly_le_of_embeddings hw' (fun σ => h (restrict w' σ)
    ⟨isNonarchimedean_restrict hw'.1 _, fun a => by simpa using hw'.2 a⟩) i

end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Spectral
