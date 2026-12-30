import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.BoundedLengthReduction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.PlaceCount
set_option autoImplicit false
open MeasureTheory Complex
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.CompactGroupHaarGrading
open ArtinGalois.AW ArtinGalois.AW.Places

lemma span_cont {V : Type} [Fintype V] {G : V → Type} [∀ v, TopologicalSpace (G v)] {d : V → ℕ}
    (e : ∀ v, Fin (d v) → G v → ℂ) (hc : ∀ v a, Continuous (e v a)) {A : Finset (∀ v, Fin (d v))}
    {F : (∀ v, G v) → ℂ} (hF : F ∈ Submodule.span ℂ (Set.range fun a : A => ProductBasisFunction e a.1)) : Continuous F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact continuous_finset_prod _ fun v _ => (hc v (a.1 v)).comp (continuous_apply v)
  | zero => exact continuous_const
  | add x y _ _ h1 h2 => exact h1.add h2
  | smul c x _ h => exact h.const_smul c

variable {B : Base} (W : TowerWithFamilies B)

lemma lpNorm_two_eq_sqrt_integral (f : W.K → ℂ) : W.integralLpNorm 2 f = Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂W.μK) := by
  simp [TowerWithFamilies.integralLpNorm, Real.sqrt_eq_rpow]

theorem sup_gen (hAx : B.toPlaces.HasBoundedNormMultiplicity) (hp : ∀ v, IsProbabilityMeasure (W.hμ v))
    (hi : ∀ v, (W.hμ v).IsMulLeftInvariant) :
    ∃ K, ∀ i l, 1 ≤ l → ∀ f ∈ W.LenK i l, ∀ g, ‖f g‖ ≤ K * l * W.integralLpNorm 2 f := by
  obtain ⟨M₀, hM₀⟩ := inv_sq_sum hAx
  set D := Fintype.card (EntryConjugateIndex W.n) with hD
  refine ⟨Real.exp (LocalSumConstant D * M₀ / 2), fun i l hl f hf g => ?_⟩
  have hq : ∀ v, 2 ≤ B.q v := hAx.1
  set L : ℕ := ⌈l⌉₊ with hLdef
  have hL : l ≤ L := Nat.le_ceil l
  have hfinV := places_finite hAx L
  set Vs : Finset B.V := hfinV.toFinset with hVsdef
  have hVs : ∀ p : B.P, (nm p : ℝ) ≤ l → pl p ∈ Vs := fun p hp' => by
    rw [hVsdef, Set.Finite.mem_toFinset]
    show B.q (pl p) ≤ L
    have h1 : B.q (pl p) ≤ nm p := Nat.le_self_pow (Nat.pos_iff_ne_zero.1 p.1.2.2.pos) _
    have h2 : (nm p : ℝ) ≤ L := hp'.trans hL
    exact h1.trans (by exact_mod_cast h2)
  choose d e j hj hon hsp hlay using fun v : Vs => basis W.n (B.split v.1) (W.hμ v.1) (hp v.1) (hi v.1) L
  obtain ⟨F, hF, hfF⟩ := exists_span_productBasis_of_boundedLength W i l L Vs hq hVs hL d e j hsp f hf
  have hce : ∀ (v : Vs) a, Continuous (e v a) := fun v a => continuous_of_mem_polynomialSpace ((Deg_eq _).le (hj v a).2)
  haveI : ∀ v : Vs, IsProbabilityMeasure (W.hμ v.1) := fun v => hp v.1
  haveI : ∀ v, IsProbabilityMeasure (W.hμ v) := hp
  have hFP := norm_sq_le_integral_mul_sum_productBasis (fun v : Vs => W.hμ v.1) hce hon (BoundedLengthMultiIndices Vs l d j) F hF (fun v => g v.1)
  have hFc : Continuous F := span_cont e hce hF
  have hint : ∫ x, ‖F x‖ ^ 2 ∂Measure.pi (fun v : Vs => W.hμ v.1) = ∫ x, ‖f x‖ ^ 2 ∂W.μK := by
    rw [TowerWithFamilies.μK, ← Measure.infinitePi_map_restrict,
      integral_map (Finset.measurable_restrict _).aemeasurable (hFc.norm.pow 2).aestronglyMeasurable]
    congr 1; funext x; rw [hfF]; rfl
  have hcnt : ∀ (v : Vs) (k : ℕ), ((Finset.univ.filter (j v · = k)).card : ℝ) ≤ (k + 1) ^ D := fun v k => by
    have h1 := ArtinGaloisProofs.LocalKernelBound.card_le (W.hμ v.1) (ArtinGalois.BalanceStatements.Deg W.n (B.split v.1)) (fun k => Deg_fin k) (e v) (hce v)
      (hon v) (j v) (fun a => (hj v a).2) k
    have h2 := Deg_rank (n := W.n) (sp := B.split v.1) k
    have h3 : (Finset.univ.filter (j v · = k)).card ≤ (k + 1) ^ D := h1.trans h2
    exact_mod_cast h3
  have hc0 : ∀ v : Vs, ((Finset.univ.filter (j v · = 0)).card : ℝ) ≤ 1 := fun v => by
    have h1 := ArtinGaloisProofs.LocalKernelBound.card_le (W.hμ v.1) (ArtinGalois.BalanceStatements.Deg W.n (B.split v.1)) (fun k => Deg_fin k) (e v) (hce v)
      (hon v) (j v) (fun a => (hj v a).2) 0
    have h2 : Module.finrank ℂ (ArtinGalois.BalanceStatements.Deg W.n (B.split v.1) 0) ≤ 1 := by
      show Module.finrank ℂ (Submodule.span ℂ {(1 : grp W.n (B.split v.1) → ℂ)}) ≤ 1
      exact (finrank_span_le_card ({1} : Set (grp W.n (B.split v.1) → ℂ))).trans (by simp)
    exact_mod_cast h1.trans h2
  have hloc : ∀ v : Vs, ∑ b, ‖e v b (g v.1)‖ ^ 2 / (((B.q v.1 : ℕ) : ℝ) ^ j v b) ^ 2 ≤
      1 + LocalSumConstant D / ((B.q v.1 : ℕ) : ℝ) ^ 2 := fun v =>
    loc_bound D (B.q v.1) (hq v.1) (d v) (e v) (j v) L (fun b => (hj v b).1) (hlay v) (hcnt v) (hc0 v) (g v.1)
  have hA : ∀ a ∈ BoundedLengthMultiIndices Vs l d j, ∏ v, ((B.q v.1 : ℕ) : ℝ) ^ j v (a v) ≤ l := fun a ha => by
    have := (Finset.mem_filter.1 ha).2
    push_cast at this
    exact this
  have hsA := sum_norm_sq_productBasis_le e j (fun v : Vs => B.q v.1) (fun v => hq v.1) l (BoundedLengthMultiIndices Vs l d j) hA (fun v => g v.1)
  have hT : ∑ v : Vs, 1 / ((B.q v.1 : ℕ) : ℝ) ^ 2 ≤ (M₀ : ℝ) := by
    rw [Finset.sum_coe_sort Vs (fun w => 1 / ((B.q w : ℕ) : ℝ) ^ 2)]; exact hM₀ Vs
  have hprod : ∏ v : Vs, ∑ b, ‖e v b (g v.1)‖ ^ 2 / (((B.q v.1 : ℕ) : ℝ) ^ j v b) ^ 2 ≤ Real.exp (LocalSumConstant D * M₀) :=
    (Finset.prod_le_prod₀ (fun v _ => Finset.sum_nonneg fun b _ => by positivity) fun v _ => hloc v).trans
      (prod_bound (LocalSumConstant D) (zero_le_CD D) Vs Finset.univ (fun v => B.q v.1) (fun v => hq v.1) M₀ hT)
  set I := ∫ x, ‖f x‖ ^ 2 ∂W.μK with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
  have hsq : ‖f g‖ ^ 2 ≤ (Real.exp (LocalSumConstant D * M₀ / 2) * l * Real.sqrt I) ^ 2 := by
    have e1 : Real.exp (LocalSumConstant D * M₀ / 2) ^ 2 = Real.exp (LocalSumConstant D * M₀) := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [mul_pow, mul_pow, Real.sq_sqrt hI0, e1, hfF g]
    rw [hint] at hFP
    calc ‖F (fun v => g v.1)‖ ^ 2 ≤ I * ∑ a ∈ BoundedLengthMultiIndices Vs l d j, ‖ProductBasisFunction e a (fun v => g v.1)‖ ^ 2 := hFP
      _ ≤ I * (l ^ 2 * Real.exp (LocalSumConstant D * M₀)) :=
          mul_le_mul_of_nonneg_left (hsA.trans (mul_le_mul_of_nonneg_left hprod (sq_nonneg l))) hI0
      _ = _ := by ring
  rw [lpNorm_two_eq_sqrt_integral]
  have hl0 : (0 : ℝ) ≤ l := by linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end ArtinGaloisProofs.CompactGroupHaarGrading
