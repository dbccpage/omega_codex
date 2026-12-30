import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.UnitFactorization.PowerFactorization
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section N
variable {K : Type} [NormedCommRing K] [IsUltrametricDist K] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
include hρ0 hρ1
theorem norm_mul_sub_one_le₄ {x y : K} (hx : ‖x - 1‖ ≤ ρ) (hy : ‖y - 1‖ ≤ ρ) : ‖x * y - 1‖ ≤ ρ := by
  have e : x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hx)) hy)
  exact (norm_mul_le _ _).trans ((mul_le_mul hx hy (norm_nonneg _) hρ0).trans (by nlinarith))
theorem norm_prod_sub_one_le₂ {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i ∈ s, ‖g i - 1‖ ≤ ρ) : ‖∏ i ∈ s, g i - 1‖ ≤ ρ := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, sub_self, norm_zero]; exact hρ0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact norm_mul_sub_one_le₄ hρ0 hρ1 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
theorem norm_pow_sub_one_le₅ {x : K} (hx : ‖x - 1‖ ≤ ρ) (n : ℕ) : ‖x ^ n - 1‖ ≤ ρ := by
  induction n with
  | zero => rw [pow_zero, sub_self, norm_zero]; exact hρ0
  | succ n ih => rw [pow_succ]; exact norm_mul_sub_one_le₄ hρ0 hρ1 ih hx
end N
theorem padicLog_one₂ {K : Type} [NormedCommRing K] (l : ℕ) : lo l (1 : K) = 0 := by
  unfold lo
  simp only [one_pow, sub_self, mul_zero]
  exact (tendsto_const_nhds (x := (0 : K))).limUnder_eq
section T
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
  (T : Subring S) (hT : IsClosed (T : Set S)) (hι : ∀ o, C.ι o ∈ T)
theorem padicLog_coe_subring (hN3 : N3) {l : ℕ} (hQ : (CoeffSubringSplitting C T hT hι).IsScaledPrimeInvertible l) (x : CoeffSubringSeries C T hT) (h1 : U1 (x : K)) :
    lo l (x : K) = ((lo l x : CoeffSubringSeries C T hT) : K) :=
  padicLog_coe_subring_of_tendsto C T hT hι l hQ x ((hN3 l _ _ hQ).1 x h1).1
theorem padicLog_mul_of_mem_subring (hN3 : N3) {l : ℕ} (hQ : (CoeffSubringSplitting C T hT hι).IsScaledPrimeInvertible l) {x y : K} (hx : x ∈ CoeffSubringSeries C T hT)
    (hy : y ∈ CoeffSubringSeries C T hT) (h1 : U1 x) (h2 : U1 y) (h12 : U1 (x * y)) : lo l (x * y) = lo l x + lo l y := by
  have e1 := padicLog_coe_subring C T hT hι hN3 hQ ⟨x, hx⟩ h1
  have e2 := padicLog_coe_subring C T hT hι hN3 hQ ⟨y, hy⟩ h2
  have e12 := padicLog_coe_subring C T hT hι hN3 hQ (⟨x, hx⟩ * ⟨y, hy⟩) h12
  have hm := ((hN3 l _ _ hQ).1 ⟨x, hx⟩ h1).2.2.2.2 ⟨y, hy⟩ h2
  simp only [Subring.coe_mul] at e12
  rw [e12, hm, Subring.coe_add, ← e1, ← e2]
theorem padicLog_pow_of_mem_subring (hN3 : N3) {l : ℕ} (hQ : (CoeffSubringSplitting C T hT hι).IsScaledPrimeInvertible l) [IsUltrametricDist K] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {x : K} (hx : x ∈ CoeffSubringSeries C T hT) (hn : ‖x - 1‖ ≤ ρ) (n : ℕ) : lo l (x ^ n) = n • lo l x := by
  induction n with
  | zero => rw [pow_zero, zero_smul, padicLog_one₂]
  | succ n ih =>
    rw [pow_succ, padicLog_mul_of_mem_subring C T hT hι hN3 hQ (Subring.pow_mem _ hx n) hx
      (lt_of_le_of_lt (norm_pow_sub_one_le₅ hρ0 hρ1.le hn n) hρ1) (lt_of_le_of_lt hn hρ1)
      (lt_of_le_of_lt (norm_mul_sub_one_le₄ hρ0 hρ1.le (norm_pow_sub_one_le₅ hρ0 hρ1.le hn n) hn) hρ1), ih, succ_nsmul]
theorem padicLog_prod_of_mem_subring (hN3 : N3) {l : ℕ} (hQ : (CoeffSubringSplitting C T hT hι).IsScaledPrimeInvertible l) [IsUltrametricDist K] {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) {ι : Type} (s : Finset ι) (g : ι → K) (hg : ∀ i ∈ s, g i ∈ CoeffSubringSeries C T hT ∧ ‖g i - 1‖ ≤ ρ) :
    lo l (∏ i ∈ s, g i) = ∑ i ∈ s, lo l (g i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, padicLog_one₂]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, g i ∈ CoeffSubringSeries C T hT ∧ ‖g i - 1‖ ≤ ρ := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have ga := hg a (Finset.mem_insert_self a s)
    have hp := norm_prod_sub_one_le₂ hρ0 hρ1.le s g fun i hi => (hs i hi).2
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicLog_mul_of_mem_subring C T hT hι hN3 hQ ga.1
      (Subring.prod_mem _ fun i hi => (hs i hi).1) (lt_of_le_of_lt ga.2 hρ1) (lt_of_le_of_lt hp hρ1)
      (lt_of_le_of_lt (norm_mul_sub_one_le₄ hρ0 hρ1.le ga.2 hp) hρ1), ih hs]
end T
section W
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}
  {S : Sv P r} {S' : Sv P r'} (W : DoubleSeries S S')
omit W in
theorem const_mem_rationalSeriesSubring₃ (t : ℂ_[l]) (ht : t ∈ k.1) : S.C.c t ∈ RationalSeriesSubring₃ S := fun j m => by
  show S.C.co (S.C.c t) j m ∈ k.1.toSubring
  rw [S.C.cs]; split_ifs
  · exact ht
  · exact k.1.toSubring.zero_mem
theorem integer_image_mem_of_const_mem (T : Subring S.K) (hT : ∀ t ∈ k.1, S.C.c t ∈ T) (o : IntegerSubring₃ k) : W.C.ι o ∈ T := by
  rw [W.ok.1]; exact hT o.1 (show o.1 ∈ k.1.toSubring from Subring.closure_le.2 (fun c hc => hc.1) o.2)
theorem PTs_QlW (hL3 : L3) (T : Subring S.K) (hTc : IsClosed (T : Set S.K)) (hTk : ∀ t ∈ k.1, S.C.c t ∈ T) :
    (CoeffSubringSplitting W.C T hTc (integer_image_mem_of_const_mem W T hTk)).IsScaledPrimeInvertible l := by
  have hp : l.Prime := Fact.out
  have hl0 : 0 < l := hp.pos
  have hsl : (l : S.K) * S.C.c (l : ℂ_[l])⁻¹ = 1 := by
    rw [← map_natCast S.C.c l, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero), map_one]
  have h3 := (hL3 r' (IntegerSubring₃ k) S.K W.K S'.D W.C).2.1 (S.C.c (l : ℂ_[l])⁻¹) 1
  exact coeffSubringSplitting_padic_condition W.C T hTc _ l hp _ (hTk _ (k.1.inv_mem (k.1.natCast_mem l))) hsl h3.1 h3.2.1
    (norm_natCast_mul_laurent W.C.toLr l hl0 (norm_natCast_mul_laurent S.C.toLr l hl0 (norm_prime_mul_padicComplex l)))
omit W in
theorem forall_const_mem_rationalSeriesSubring : ∀ t ∈ k.1, S.C.c t ∈ RationalSeriesSubring₃ S := fun t ht => const_mem_rationalSeriesSubring₃ t ht
omit W in
theorem const_mem_rationalPart_A (hL3 : L3) : ∀ t ∈ k.1, S.C.c t ∈ RationalPart S S.C.A := fun t ht =>
  Subring.mem_inf.2 ⟨((hL3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C).2.1 t 1).1, const_mem_rationalSeriesSubring₃ t ht⟩
omit W in
theorem const_mem_rationalPart_B (hL3 : L3) : ∀ t ∈ k.1, S.C.c t ∈ RationalPart S S.C.B := fun t ht =>
  Subring.mem_inf.2 ⟨((hL3 r (IntegerSubring₃ k) ℂ_[l] S.K S.D S.C).2.1 t 1).2.1, const_mem_rationalSeriesSubring₃ t ht⟩
theorem mem_series_rationalSeriesSubring_of_rationalPart (U : Subring S.K) (hU : IsClosed (U : Set S.K)) {x : W.K} (hx : x ∈ CoeffSubringSeries W.C (RationalPart S U) (isClosed_rationalPart S U hU)) :
    x ∈ CoeffSubringSeries W.C (RationalSeriesSubring₃ S) (isClosed_rationalSeriesSubring₂ S) := fun j m => (Subring.mem_inf.1 (hx j m)).2
end W
end PadicSections.G.LocalCurveModels.Q
