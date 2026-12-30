import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Derivations
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Series
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.SeriesBounds

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
open MvPowerSeries

variable {σ τ Q K : Type} [CommRing Q] [CommRing K] {n p : ℕ} [Fact p.Prime]

variable (σ) in
def seriesOver (R : Subring Q) : Subring (MvPowerSeries σ Q) where
  carrier := {f | HasCoeffsIn R f}
  zero_mem' _ := R.zero_mem
  one_mem' d := by classical simp [coeff_one, ite_mem]
  neg_mem' h d := R.neg_mem (h d)
  add_mem' h k d := R.add_mem (h d) (k d)
  mul_mem' h k d := by
    classical
    rw [coeff_mul]
    exact sum_mem fun _ _ => mul_mem (h _) (k _)

section expand
variable (T : Q →+* MvPowerSeries τ K)

def expansionFun (f : MvPowerSeries σ Q) : MvPowerSeries τ (MvPowerSeries σ K) :=
  fun d m => coeff d (T (coeff m f))

theorem coeff_expansionFun (f : MvPowerSeries σ Q) (d m) :
    coeff m (coeff d (expansionFun T f)) = coeff d (T (coeff m f)) := rfl

theorem expansionFun_C (c : Q) : expansionFun T (C c : MvPowerSeries σ Q) = map C (T c) := by
  classical
  ext d m
  by_cases h : m = 0 <;> simp only [coeff_expansionFun, coeff_map, coeff_C, h, ↓reduceIte, map_zero]

def expansion : MvPowerSeries σ Q →+* MvPowerSeries τ (MvPowerSeries σ K) where
  toFun := expansionFun T
  map_zero' := by simpa using expansionFun_C (σ := σ) T 0
  map_one' := by simpa using expansionFun_C (σ := σ) T 1
  map_add' f h := by
    ext d m
    simp only [coeff_expansionFun, map_add]
  map_mul' f h := by
    classical
    ext d m
    simp only [coeff_expansionFun, coeff_mul, map_sum, map_mul]
    exact Finset.sum_comm

theorem coeff_expansion (f : MvPowerSeries σ Q) (d m) :
    coeff m (coeff d (expansion T f)) = coeff d (T (coeff m f)) := rfl

theorem expansion_C (c : Q) : expansion T (C c : MvPowerSeries σ Q) = map C (T c) := expansionFun_C T c

theorem coeff_mul_succ (f : MvPowerSeries σ Q) (k : ℕ) (d) :
    coeff d (f * ((k : MvPowerSeries σ Q) + 1)) = coeff d f * (k + 1) := by
  simpa using coeff_mul_C d f (k + 1)

theorem pderiv_coeff_expansion (f : MvPowerSeries σ Q) (d a) :
    pderiv a (coeff d (expansion T f)) = coeff d (expansion T (pderiv a f)) := by
  ext m
  simp only [coeff_pderiv, coeff_expansion, map_mul, map_add, map_natCast, map_one, coeff_mul_succ]

end expand

theorem norm_le_degree_mul {x : ℂ_[p]} {d : σ →₀ ℕ} {i : σ} {M : ℝ} (h : ‖x * (d i + 1)‖ ≤ M) :
    ‖x‖ ≤ ((d + Finsupp.single i 1).degree : ℕ) * M := by
  have h1 := Series.one_le_mul_norm_natCast (K := ℂ_[p]) p (d i).succ_ne_zero
  have h2 : ((d i + 1 : ℕ) : ℝ) ≤ ((d + Finsupp.single i 1).degree : ℕ) := by
    simpa using Finsupp.le_degree i d
  refine (le_mul_of_one_le_right (norm_nonneg x) h1).trans ?_
  rw [mul_left_comm, ← norm_mul]
  exact mul_le_mul h2 (by simpa using h) (norm_nonneg _) (Nat.cast_nonneg _)

variable [Algebra ℚ Q]

structure IsTaylorMap (R : Subring Q) (δ : Fin n → Derivation ℚ Q Q) (e : Q →+* ℂ_[p])
    (T : Q →+* MvPowerSeries (Fin n) ℂ_[p]) : Prop where
  constantCoeff_eq : ∀ c, constantCoeff (T c) = e c
  map_deriv : ∀ ν c, T (δ ν c) = pderiv ν (T c)
  deriv_mem : ∀ ν, ∀ c ∈ R, δ ν c ∈ R
  boundedBy : ∀ c ∈ R, BoundedBy 1 (T c)

theorem exists_derivation_monomial [Fintype σ] (D : Derivation ℚ Q Q) {S : Subring Q} {a : σ → Q}
    (ha : ∀ i, a i ∈ S) (hD : ∀ i, D (a i) ∈ S) (k : σ → ℕ) :
    ∃ b : σ → Q, (∀ i, b i ∈ S) ∧ D (∏ i, a i ^ k i) = ∑ i, k i • b i := by
  classical
  refine (Finset.prod_induction _ (fun x => x ∈ S ∧ ∃ b : σ → Q, (∀ i, b i ∈ S) ∧ D x = ∑ i, k i • b i)
    ?_ ⟨one_mem _, 0, by simp⟩ fun i _ => ⟨pow_mem (ha i) _, Pi.single i (a i ^ (k i - 1) * D (a i)), ?_⟩).2
  · rintro x y ⟨hx, b, hb, e⟩ ⟨hy, b', hb', e'⟩
    refine ⟨mul_mem hx hy, fun i => x * b' i + y * b i,
      fun i => add_mem (mul_mem hx (hb' i)) (mul_mem hy (hb i)), ?_⟩
    simp only [D.leibniz, e, e', smul_eq_mul, Finset.mul_sum, mul_smul_comm, smul_add,
      Finset.sum_add_distrib]
  · simp [Pi.single_apply, ite_mem, mul_mem (pow_mem (ha i) _) (hD i)]

theorem exists_coeff_subst_eq_sum [Fintype σ] {a : σ → MvPowerSeries τ K}
    (h0 : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ K) (m : τ →₀ ℕ) :
    ∀ᶠ s in Filter.atTop, coeff m (subst a f) = ∑ k ∈ s, coeff k f * coeff m (∏ i, a i ^ k i) := by
  have ha := hasSubst_of_constantCoeff_zero h0
  filter_upwards [Filter.eventually_ge_atTop (coeff_subst_finite ha f m).toFinset] with s hs
  rw [coeff_subst ha, finsum_eq_sum_of_support_toFinset_subset _ _ hs]
  simp

namespace IsTaylorMap
variable {R : Subring Q} {δ : Fin n → Derivation ℚ Q Q} {e : Q →+* ℂ_[p]}
  {T : Q →+* MvPowerSeries (Fin n) ℂ_[p]} (hT : IsTaylorMap R δ e T) {f : MvPowerSeries σ Q}
include hT

theorem constantCoeff_expansion : constantCoeff (expansion T f) = map e f :=
  ext fun m => hT.constantCoeff_eq (coeff m f)

theorem pderiv_expansion (ν : Fin n) : pderiv ν (expansion T f) = expansion T (mapDeriv (δ ν) f) := by
  ext d m
  simp only [coeff_pderiv, coeff_expansion, coeff_mul_succ, coeff_mapDeriv, hT.map_deriv]

theorem boundedBy_expansion (hf : HasCoeffsIn R f) (d) : BoundedBy 1 (coeff d (expansion T f)) :=
  fun m => hT.boundedBy _ (hf m) d

variable [Fintype σ]

theorem norm_coeff_mul_sub_le {x y : Q} {k : σ → ℕ} (hx : ∀ i, k i • x ∈ R)
    (hy : ∀ ν, ∃ b : σ → Q, (∀ i, b i ∈ R) ∧ δ ν y = ∑ i, k i • b i) (d : Fin n →₀ ℕ) :
    ‖coeff d (T (x * y)) - coeff d (T x) * e y‖ ≤ (d.degree : ℕ) := by
  rw [← coeff_mul_C, ← map_sub, map_mul, ← mul_sub, coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ⟨d₁, d₂⟩ hd => ?_
  obtain rfl : d₁ + d₂ = d := by simpa using hd
  obtain rfl | h := eq_or_ne d₂ 0
  · simp [hT.constantCoeff_eq]
  obtain ⟨ν, hν⟩ := Finsupp.ne_iff.1 h
  obtain ⟨d₂, rfl⟩ := exists_eq_add_single hν
  obtain ⟨b, hb, hδ⟩ := hy ν
  refine (norm_le_degree_mul (d := d₂) (i := ν) (M := 1) ?_).trans (by simp)
  rw [map_sub, coeff_C, ite_eq_right h, sub_zero, mul_assoc, ← coeff_pderiv, ← hT.map_deriv, hδ, map_sum,
    map_sum, Finset.mul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  simpa only [← norm_mul, map_nsmul, smul_mul_assoc, mul_smul_comm, mul_one] using
    mul_le_mul (hT.boundedBy _ (hx i) d₁) (hT.boundedBy _ (hb i) d₂) (norm_nonneg _) zero_le_one

theorem boundedBy_expansion_subst (hf : ∀ i, HasCoeffsIn R (pderiv i f)) {a : σ → MvPowerSeries τ Q}
    (h0 : ∀ i, constantCoeff (a i) = 0) (ha : ∀ i, HasCoeffsIn R (a i)) (d : Fin n →₀ ℕ) :
    BoundedBy (d.degree : ℕ)
      (coeff d (expansion T (subst a f)) - subst (fun i => map e (a i)) (coeff d (expansion T f))) := by
  intro m
  obtain ⟨s, h1, h2⟩ := ((exists_coeff_subst_eq_sum h0 f m).and (exists_coeff_subst_eq_sum
    (a := fun i => map e (a i)) (by simp [h0]) (coeff d (expansion T f)) m)).exists
  simp only [map_sub, coeff_expansion, h1, h2, map_sum, ← Finset.sum_sub_distrib, ← map_pow, ← map_prod,
    coeff_map]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
    hT.norm_coeff_mul_sub_le (k := k) (fun i => ?_) (fun ν => ?_) d
  · by_cases h : k i = 0
    · simp [h]
    obtain ⟨k, rfl⟩ := exists_eq_add_single h
    simpa [coeff_pderiv, mul_comm] using hf i k
  · obtain ⟨b, hb, h⟩ := exists_derivation_monomial (mapDeriv (δ ν)) (S := seriesOver τ R) ha
      (fun i m => hT.deriv_mem ν _ (ha i m)) k
    exact ⟨fun i => coeff m (b i), fun i => hb i m, by
      simp only [← coeff_mapDeriv, h, map_sum, map_nsmul]⟩

theorem boundedBy_coboundary {g : ℕ} {F : ThetaLaw Q g} {F₀ : ThetaLaw ℂ_[p] g} (hF : F.IsOver R)
    (h₀ : ∀ a, F₀.add a = map e (F.add a)) (i : Fin (g + g)) (d : Fin n →₀ ℕ) :
    BoundedBy ((d.degree : ℕ) + 1) (F₀.coboundary (coeff d (expansion T (F.quasiLog i)))) := by
  have hX (s : Fin g → Fin g ⊕ Fin g) := hT.boundedBy_expansion_subst (hF.pderiv_mem i)
    (a := fun a => X (s a)) (by simp) (fun _ _ => by simp [coeff_X, ite_mem]) d
  have h1 := ((hT.boundedBy_expansion_subst (hF.pderiv_mem i) hF.constantCoeff_add hF.add_mem d).sub
    (hX .inl)).sub (hX .inr)
  intro m
  convert norm_sub_le_of_le (h1 m) (hT.boundedBy_expansion (hF.coboundary_mem i) d m) using 1
  rw [← norm_neg]
  simp only [ThetaLaw.coboundary, left, right, map_sub, map_X, ← h₀]
  congr 1
  ring

end IsTaylorMap

end MainClauses.AnabelianReciprocity.ProP.Comparison.Transport
