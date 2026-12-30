import Gln.ArtinConjecture.GaloisFields.LFunctions.WeightFamilies.ExponentialSelection
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.TrivialBound
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.WeightFamilyTotal
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {h : ℕ}

def IsFiniteExponentialSumAbove (c : LineParameters h) (L : ℝ) (F : LineParameters h → ℂ) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (cx : N → ℂ) (ex : N → LineParameters h),
    (∀ x, L ≤ (ex x).1 + 2 * ∑ k, (ex x).2.1 k) ∧ ∀ t, F t = ∑ x, cx x * E c (ex x) t

theorem IsFiniteExponentialSumAbove.mul {c : LineParameters h} {L L' : ℝ} {F F' : LineParameters h → ℂ} : IsFiniteExponentialSumAbove c L F → IsFiniteExponentialSumAbove c L' F' → IsFiniteExponentialSumAbove c (L + L') fun t => F t * F' t := by
  rintro ⟨N, _, cx, ex, hL, hF⟩ ⟨N', _, cx', ex', hL', hF'⟩
  refine ⟨N × N', inferInstance, fun x => cx x.1 * cx' x.2, fun x => ex x.1 + ex' x.2, fun x => ?_, fun t => ?_⟩
  · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Finset.sum_add_distrib]
    linarith [hL x.1, hL' x.2]
  · simp only [hF, hF']
    rw [Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [E_add]
    ring

theorem IsFiniteExponentialSumAbove.one (c : LineParameters h) : IsFiniteExponentialSumAbove c 0 fun _ => 1 := ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => by simp, fun t => by simp [E_zero]⟩

theorem IsFiniteExponentialSumAbove.pow {c : LineParameters h} {L : ℝ} {F : LineParameters h → ℂ} (hF : IsFiniteExponentialSumAbove c L F) : ∀ n : ℕ, IsFiniteExponentialSumAbove c (n * L) fun t => F t ^ n
  | 0 => by simpa using IsFiniteExponentialSumAbove.one c
  | n + 1 => by simpa [pow_succ, add_mul] using (hF.pow n).mul hF

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ)

def cl (y' : ℝ) (u : ℂ) : LineParameters h := (y' + W.ι i - u.re, fun _ => 2 * y' + 2 * W.ι i, 3 * y' + W.ι i)

def ak (k : Fin h) (p : B.P) : ℂ := W.φ p * st (off W.S (dt B (ψ k))) (bar p)

def cs (σ : Equiv.Perm (Fin h)) : ℂ := if vdm then ((Equiv.Perm.sign σ : ℤ) : ℂ) else if σ = 1 then 1 else 0

def es (σ : Equiv.Perm (Fin h)) (k : Fin h) : ℕ := if vdm then (σ⁻¹ k : Fin h) else 0

theorem es_le_card (σ : Equiv.Perm (Fin h)) (k : Fin h) : es vdm σ k ≤ h := by
  unfold es; split
  · exact (σ⁻¹ k).isLt.le
  · exact Nat.zero_le h

theorem vandermonde_det_exp_eq_sum_prod (z : Fin h → ℂ) :
    (if vdm then (Matrix.vandermonde fun a => exp (z a)).det else 1) = ∑ σ, cs vdm σ * ∏ k, exp (z k) ^ es vdm σ k := by
  cases vdm
  · simp [cs, es]
  · simp only [if_true, cs, es, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Equiv.prod_comp σ (fun k => exp (z k) ^ ((σ⁻¹ k : Fin h) : ℕ))]
    simp [Matrix.vandermonde_apply]

def ew (e₄ : ℝ) (σ : Equiv.Perm (Fin h)) : LineParameters h :=
  (0, (fun k => -((j : ℝ) + es vdm σ k)), -(e₄ * Real.log (W.T i)))

def WeightFinitePart (e₄ y' : ℝ) (u : ℂ) (t : LineParameters h) : ℂ := ∑ σ, cs vdm σ * E (cl (h := h) W i y' u) (ew W i vdm j e₄ σ) t

theorem Sw_is_exponential_sum (e₄ y' : ℝ) (u : ℂ) :
    IsFiniteExponentialSumAbove (cl (h := h) W i y' u) (-(2 * (h * ((j : ℝ) + h)))) (WeightFinitePart (h := h) W i vdm j e₄ y' u) := by
  refine ⟨_, inferInstance, cs vdm, ew W i vdm j e₄, fun σ => ?_, fun t => rfl⟩
  have : ∑ k, ((j : ℝ) + es vdm σ k) ≤ ∑ _k : Fin h, ((j : ℝ) + h) :=
    Finset.sum_le_sum fun k _ => by
      have : (es vdm σ k : ℝ) ≤ h := by exact_mod_cast es_le_card vdm σ k
      linarith
  simp only [ew, Finset.sum_neg_distrib]
  simp at this ⊢
  linarith

theorem D_az_eq_dirichletSeriesProduct (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (c : LineParameters h)
    (ha : ∀ k, Summable fun p => ‖sh (ak W ψ k) (c.2.1 k : ℂ) p‖) (t : LineParameters h) :
    D W.φ (az W ψ fun k => (c.2.1 k : ℂ) + t.2.1 k * I) = DirichletSeriesProduct c (ak W ψ) t := by
  have hl : ∀ k, Summable fun p => sh (ak W ψ k) ((c.2.1 k : ℂ) + t.2.1 k * I) p := fun k =>
    Summable.of_norm ((ha k).congr fun p => by rw [sh_norm hM hP _ ((c.2.1 k : ℂ) + t.2.1 k * I) p]; simp)
  simp only [D, DirichletSeriesProduct, pr]
  rw [← Summable.tsum_finsetSum fun k _ => hl k]
  congr 1
  refine tsum_congr fun p => ?_
  simp only [az, Finset.sum_apply, Finset.mul_sum, sh, ((hM _ hP).1 p).2.1, ak]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem QGz_eq (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (hT : 0 < W.T i) (e₄ y' : ℝ) (ζ : ℝ → ℂ) (u : ℂ)
    (ha : ∀ k, Summable fun p => ‖sh (ak W ψ k) ((cl (h := h) W i y' u : LineParameters h).2.1 k : ℂ) p‖) (t : LineParameters h) :
    ArtinGalois.SelectionFamilyTruncation.QGz W i vdm ψ η j y' e₄ ζ u t = ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ *
      (wt (cl (h := h) W i y' u) ζ η t * (WeightFinitePart W i vdm j e₄ y' u t * DirichletSeriesProduct (cl (h := h) W i y' u) (ak W ψ) t)) := by
  have hz : ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t = fun k => ((cl (h := h) W i y' u : LineParameters h).2.1 k : ℂ) + t.2.1 k * I := rfl
  have hsw : ∀ σ, E (cl (h := h) W i y' u) (ew W i vdm j e₄ σ) t =
      (∏ k, exp ((j : ℂ) * ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t k)) * (∏ k, exp (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t k) ^ es vdm σ k) *
        ((W.T i ^ e₄ : ℝ) : ℂ) ^ ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t := fun σ => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.rpow_pos_of_pos hT e₄).ne'),
      ← Complex.ofReal_log (Real.rpow_pos_of_pos hT e₄).le, Real.log_rpow hT, hz]
    simp only [← Complex.exp_nat_mul, ← Finset.prod_mul_distrib, ← Complex.exp_add, ← Complex.exp_sum, E, ew,
      ArtinGalois.CoefficientwiseIntegralClaims.lα, cl]
    congr 1
    push_cast
    simp only [neg_mul, Finset.sum_neg_distrib, zero_mul, neg_zero, add_mul, Finset.sum_add_distrib]
    ring
  have hd : D W.φ (az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t)) = DirichletSeriesProduct (cl (h := h) W i y' u) (ak W ψ) t := by
    rw [hz]; exact D_az_eq_dirichletSeriesProduct W ψ hM hP _ ha t
  simp only [ArtinGalois.SelectionFamilyTruncation.QGz, kz, hd, WeightFinitePart, hsw, vandermonde_det_exp_eq_sum_prod, Finset.prod_mul_distrib, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [wt, ArtinGalois.CoefficientwiseIntegralClaims.lυ, ArtinGalois.CoefficientwiseIntegralClaims.lz, ArtinGalois.CoefficientwiseIntegralClaims.lα, cl]
  ring

theorem nm_cpow_neg_eq_exp (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (p : B.P) (z : ℂ) :
    (nm p : ℂ) ^ (-z) = exp (-((Real.log (nm p) : ℂ) * z)) :=
  cpow_exp _ (by have := ((hM _ hP).1 p).2.2.2; omega) z

theorem theta_ex (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (y' : ℝ) (u : ℂ) (p : B.P) :
    IsFiniteExponentialSumAbove (cl (h := h) W i y' u) (Real.log (nm p)) fun t => ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t p := by
  let L := Real.log (nm p)
  let e0 : Option (Fin h) → LineParameters h := fun o => o.elim (L, 0, 0) fun k => (-L, Pi.single k L, 0)
  let c0 : Option (Fin h) → ℂ := fun o =>
    o.elim (W.φ p * exp (-((L : ℂ) * u))) fun k => st (off W.S (dt B (ψ k))) p * exp ((L : ℂ) * u)
  have h1 : IsFiniteExponentialSumAbove (cl (h := h) W i y' u) L fun t => sh W.φ (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t) p +
      sh (az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t)) (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)) p := by
    refine ⟨Option (Fin h), inferInstance, c0, e0, fun o => ?_, fun t => ?_⟩
    · cases o <;> simp [e0] <;> linarith
    · rw [Fintype.sum_option]
      simp only [sh, az, Finset.sum_apply, Finset.sum_mul, nm_cpow_neg_eq_exp hM hP]
      congr 1
      · simp only [c0, e0, Option.elim, E, cl, ArtinGalois.CoefficientwiseIntegralClaims.lυ, mul_assoc, ← Complex.exp_add]
        simp [L]; left; congr 1; ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [c0, e0, Option.elim, E, cl, ArtinGalois.CoefficientwiseIntegralClaims.lυ, ArtinGalois.CoefficientwiseIntegralClaims.lz, mul_assoc, ← Complex.exp_add]
        simp [L, Pi.single_apply, apply_ite (Complex.ofReal), ite_mul]; left; congr 1; ring
  have h2 : IsFiniteExponentialSumAbove (cl (h := h) W i y' u) 0 fun t : LineParameters h => 1 - exp (-((L : ℂ) * ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t)) := by
    refine ⟨Bool, inferInstance, fun b => if b then 1 else -1, fun b => if b then 0 else (0, 0, L),
      fun b => by cases b <;> simp, fun t => ?_⟩
    simp [E, cl, ArtinGalois.CoefficientwiseIntegralClaims.lα, sub_eq_add_neg]
  convert h1.mul h2 using 2 with t
  · simp [L]
  · simp only [ArtinGalois.CoefficientwiseIntegralClaims.Θ, ArtinGalois.CoefficientwiseIntegralClaims.Θφ, ArtinGalois.CoefficientwiseIntegralClaims.Θψ, Pi.add_apply, Pi.sub_apply, sh, nm_cpow_neg_eq_exp hM hP p (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t), L]
    ring

theorem mono_ex (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hP : B.toPlaces.HasBoundedNormMultiplicity) (y' : ℝ) (u : ℂ) (μ : B.P →₀ ℕ) :
    IsFiniteExponentialSumAbove (cl (h := h) W i y' u) (Real.log (len μ)) fun t => mono (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) μ := by
  induction μ using Finsupp.induction with
  | zero => simpa [mono, len] using IsFiniteExponentialSumAbove.one (cl (h := h) W i y' u)
  | single_add p k μ _ _ ih =>
    obtain ⟨hlen, -, hmono⟩ := (hM _ hP).2.2.2.1 (Finsupp.single p k) μ
    have h0 : nm p ≠ 0 := by have := ((hM _ hP).1 p).2.2.2; omega
    have hμ : len μ ≠ 0 := by have := ((hM _ hP).2.2.2.1 μ μ).2.1; omega
    have e1 : len (Finsupp.single p k) = nm p ^ k := by simp [len, Finsupp.prod_single_index]
    have e2 : ∀ a : B.P → ℂ, mono a (Finsupp.single p k) = a p ^ k := fun a => by
      simp [mono, Finsupp.prod_single_index]
    rw [hlen, e1]
    push_cast
    rw [Real.log_mul (by positivity) (by exact_mod_cast hμ), Real.log_pow]
    simpa only [hmono, e2] using ((theta_ex W i ψ hM hP y' u p).pow k).mul ih

end ArtinGaloisProofs.WeightFamilyTotal
