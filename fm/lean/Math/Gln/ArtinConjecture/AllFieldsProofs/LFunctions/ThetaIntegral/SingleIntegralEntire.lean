import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.TestFunctionOnLattice
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.LatticeThetaDecay
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.ThetaIntegral.OrthantIntegralEntire
import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.DeformedThetaIntegrals
set_option autoImplicit false
noncomputable section
open NumberField Filter Topology MeasureTheory Matrix
open ArtinAllFieldsProofs.Z.X (gl1 pr1 gaussS gaussThetaIntegrandDetPow)
open ArtinSoluble.Z.K (Af Pl)
open ArtinSoluble.X.Katz (SquareMatrix₂)
open scoped Classical
namespace ArtinAllFieldsLemmas.DeformedThetaSumEntire

variable {K : Type} [Field K] [NumberField K] {Φ : Finset (K →+* ℂ)}

local instance instCountable_artinConjecture_1 : Countable K := (Module.finBasis ℚ K).equivFun.toEquiv.injective.countable

abbrev CycleCoordinateIndex (Φ : Finset (K →+* ℂ)) : Type := Φ × Fin 1 × Fin 1

def vec (x : K) : CycleCoordinateIndex Φ → ℂ := fun j => j.1.1 x

def sz (g : CycleCoordinateIndex Φ → Kˣ) (i : CycleCoordinateIndex Φ) (j : Φ) : ℝ := ‖j.1 (g i : K)‖ ^ 2

theorem sz_pos (g : CycleCoordinateIndex Φ → Kˣ) (i : CycleCoordinateIndex Φ) (j : Φ) : 0 < sz g i j := by
  have : j.1 (g i : K) ≠ 0 := (map_ne_zero _).2 (g i).ne_zero
  exact pow_pos (norm_pos_iff.2 this) 2

theorem metric_eq (g : Kˣ) :
    ArtinSoluble.L.Op.metric (.refl _) Φ ((1 : GL (Fin 1) K), gl1 g) = Matrix.diagonal fun j : CycleCoordinateIndex Φ => ((‖j.1.1 (g : K)‖ ^ 2 : ℝ) : ℂ) := by
  ext i j
  obtain ⟨σ, a, b⟩ := i
  obtain ⟨τ, a', b'⟩ := j
  fin_cases a; fin_cases b; fin_cases a'; fin_cases b'
  by_cases e : σ = τ
  · subst e
    simp [ArtinSoluble.L.Op.metric, gl1, Matrix.mul_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · simp [ArtinSoluble.L.Op.metric, e]

theorem getD_unitPairList (l : List Kˣ) (i : ℕ) : (pr1 l).getD i 1 = ((1 : GL (Fin 1) K), gl1 (l.getD i 1)) := by
  induction l generalizing i with
  | nil => simp [pr1]; rfl
  | cons a l ih => cases i with
    | zero => simp [pr1]
    | succ i => simpa [pr1] using ih i

def auxCountIdentity (φ : SquareMatrix₂ 1 (Af K) → ℂ) (Q : (K →+* ℂ) → MvPolynomial (Fin 1 × Fin 1) ℂ) : ArtinSoluble.Z.K.Frac (CycleCoordinateIndex Φ) := fun z u =>
  ∑ᶠ (l : GL (Fin 1) K) (_ : ∀ i : CycleCoordinateIndex Φ, z i = i.1.1 (l.val i.2.1 i.2.2)),
    ArtinSoluble.X.Katz.polynomialWeightFraction Φ φ Q l fun σ => .of fun i j => u (σ, j, i)

variable (φ : SquareMatrix₂ 1 (Af K) → ℂ) (d : (K →+* ℂ) → ℕ)

theorem frc_monomial_vec [Nonempty Φ] {x : K} (x0 : x ≠ 0) (u : CycleCoordinateIndex Φ → ℂ) :
    auxCountIdentity φ (fun σ => MvPolynomial.X (0, 0) ^ d σ) (vec x) u =
      φ (sc (algebraMap K (Af K) x)) * ∏ σ, (if h : σ ∈ Φ then u (⟨σ, h⟩, 0, 0) else σ x) ^ d σ := by
  unfold auxCountIdentity
  refine (finsum_eq_single _ (gl1 (Units.mk0 x x0)) fun l hl => finsum_eq_if.trans (if_neg fun e => hl ?_)).trans
    (finsum_eq_if.trans ((if_pos ?_).trans ?_))
  · apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    have := e (Classical.arbitrary Φ, 0, 0)
    simpa [vec, gl1] using ((Classical.arbitrary Φ).1.injective this).symm
  rotate_left
  · rw [ArtinSoluble.X.Katz.polynomialWeightFraction]
    congr 1
    · congr 1
      ext i j
      fin_cases i; fin_cases j
      simp [sc, gl1, ArtinGalois.Z.iK]
    · refine Finset.prod_congr rfl fun σ _ => ?_
      by_cases h : σ ∈ Φ <;> simp [h, ArtinSoluble.X.Katz.ev, gl1]
  · rintro ⟨j, a, b⟩
    fin_cases a; fin_cases b
    simp [vec, gl1]

theorem frc_eq_zero_of_forall_vec_ne [Nonempty Φ] (Q : (K →+* ℂ) → MvPolynomial (Fin 1 × Fin 1) ℂ) {z : CycleCoordinateIndex Φ → ℂ}
    (hz : ∀ x : K, vec x ≠ z) (u : CycleCoordinateIndex Φ → ℂ) : auxCountIdentity φ Q z u = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun l => finsum_eq_if.trans (if_neg fun e => hz (l.val 0 0) ?_)
  funext i
  obtain ⟨σ, a, b⟩ := i
  fin_cases a; fin_cases b
  exact (e _).symm

def poly (Φ : Finset (K →+* ℂ)) (d : (K →+* ℂ) → ℕ) : MvPolynomial (K →+* ℂ) ℂ :=
  (∏ σ, MvPolynomial.X (if σ ∈ Φ then ComplexEmbedding.conjugate σ else σ) ^ d σ) *
    ∏ j : CycleCoordinateIndex Φ, MvPolynomial.X (ComplexEmbedding.conjugate j.1.1)

def pref (g : CycleCoordinateIndex Φ → Kˣ) (t : CycleCoordinateIndex Φ → ℝ) : ℂ :=
  (Matrix.of fun i j : CycleCoordinateIndex Φ => (sz g i j.1 : ℂ)).det * ∏ σ, (if h : σ ∈ Φ then (hh (sz g) t ⟨σ, h⟩ : ℂ) else 1) ^ d σ

theorem sum_diag (g : CycleCoordinateIndex Φ → Kˣ) (t : CycleCoordinateIndex Φ → ℝ) :
    ∑ i, (t i : ℂ) • Matrix.diagonal (fun j : CycleCoordinateIndex Φ => (sz g i j.1 : ℂ)) = Matrix.diagonal fun j : CycleCoordinateIndex Φ => (hh (sz g) t j.1 : ℂ) := by
  ext a b
  by_cases e : a = b
  · subst e; simp [Matrix.sum_apply, hh]
  · simp [Matrix.sum_apply, e]

theorem gauss_eq [Nonempty Φ] (g : CycleCoordinateIndex Φ → Kˣ) (t : CycleCoordinateIndex Φ → ℝ) :
    ArtinSoluble.Z.K.gaussAt (fun i => Matrix.diagonal fun j : CycleCoordinateIndex Φ => (sz g i j.1 : ℂ))
      (auxCountIdentity φ fun σ => MvPolynomial.X (0, 0) ^ d σ) t =
    pref d g t * ∑' x : K, φ (sc (algebraMap K (Af K) x)) * (poly Φ d).eval (fun σ => σ x) * (Real.exp (-qf (sz g) t x) : ℂ) := by
  have inj : Function.Injective (vec (K := K) (Φ := Φ)) := fun a b e =>
    (Classical.arbitrary Φ).1.injective (congrFun e (Classical.arbitrary Φ, 0, 0))
  rw [ArtinSoluble.Z.K.gaussAt, sum_diag, ← inj.tsum_eq, ← tsum_mul_left]
  · refine tsum_congr fun x => ?_
    have det : (Matrix.of fun i => Matrix.diagonal (fun j : CycleCoordinateIndex Φ => (sz g i j.1 : ℂ)) *ᵥ star (vec x)).det =
        (Matrix.of fun i j : CycleCoordinateIndex Φ => (sz g i j.1 : ℂ)).det * ∏ j : CycleCoordinateIndex Φ, ComplexEmbedding.conjugate j.1.1 x := by
      rw [← Matrix.det_diagonal (d := fun j : CycleCoordinateIndex Φ => ComplexEmbedding.conjugate j.1.1 x), ← Matrix.det_mul]
      congr 1
      ext i j
      simp [Matrix.mulVec_diagonal, Matrix.mul_diagonal, vec, ComplexEmbedding.conjugate]
    rw [det]
    by_cases x0 : x = 0
    · subst x0
      have : ∏ j : CycleCoordinateIndex Φ, ComplexEmbedding.conjugate j.1.1 (0 : K) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ (Classical.arbitrary Φ, 0, 0)) (map_zero _)
      simp only [poly, map_mul, map_prod, MvPolynomial.eval_X, this, mul_zero, zero_mul]
    have he : Complex.exp (-ArtinSoluble.Z.K.herm (Matrix.diagonal fun j : CycleCoordinateIndex Φ => (hh (sz g) t j.1 : ℂ)) (vec x) (vec x)) =
        (Real.exp (-qf (sz g) t x) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      simp [ArtinSoluble.Z.K.herm, dotProduct, Matrix.mulVec_diagonal, qf, Fintype.sum_prod_type, vec]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_left_comm, Complex.mul_conj']
    rw [frc_monomial_vec φ d x0, he]
    simp only [pref, poly, map_mul, map_prod, map_pow, MvPolynomial.eval_X]
    have hp : (∏ σ : K →+* ℂ, (if h : σ ∈ Φ then (Matrix.diagonal (fun j : CycleCoordinateIndex Φ => (hh (sz g) t j.1 : ℂ)) *ᵥ star (vec x)) (⟨σ, h⟩, 0, 0) else σ x) ^ d σ) =
        (∏ σ, (if h : σ ∈ Φ then (hh (sz g) t ⟨σ, h⟩ : ℂ) else 1) ^ d σ) *
          ∏ σ, ((if σ ∈ Φ then ComplexEmbedding.conjugate σ else σ) x) ^ d σ := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun σ _ => ?_
      by_cases h : σ ∈ Φ <;> simp [h, Matrix.mulVec_diagonal, vec, mul_pow, ComplexEmbedding.conjugate]
    rw [hp]
    ring
  · intro z hz
    by_contra m
    refine hz ?_
    dsimp only
    rw [frc_eq_zero_of_forall_vec_ne φ _ (fun x e => m ⟨x, e⟩)]
    simp

def wt (g : CycleCoordinateIndex Φ → Kˣ) (t : CycleCoordinateIndex Φ → ℝ) : ℝ := ∏ j : CycleCoordinateIndex Φ, hh (sz g) t j.1

theorem pref_le [Nonempty Φ] (g : CycleCoordinateIndex Φ → Kˣ) {b : ℝ} {t : CycleCoordinateIndex Φ → ℝ} (ht : ∀ i, 0 < t i) (hb : ∀ j, hh (sz g) t j ≤ b * ∑ i, t i) :
    ‖pref d g t‖ ≤ ‖(Matrix.of fun i j : CycleCoordinateIndex Φ => (sz g i j.1 : ℂ)).det‖ * b ^ (∑ σ, if σ ∈ Φ then d σ else 0) *
      (∑ i, t i) ^ (∑ σ, if σ ∈ Φ then d σ else 0) := by
  rw [pref, norm_mul, norm_prod, mul_assoc, ← mul_pow, ← Finset.prod_pow_eq_pow_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => ?_) (norm_nonneg _)
  rw [norm_pow]
  by_cases h : σ ∈ Φ
  · rw [dif_pos h, if_pos h, Complex.norm_real, Real.norm_of_nonneg (metricCoefficient_nonneg (sz_pos g) ht _)]
    exact pow_le_pow_left₀ (metricCoefficient_nonneg (sz_pos g) ht _) (hb _) _
  · simp [h]

def ig (g : CycleCoordinateIndex Φ → Kˣ) (t : CycleCoordinateIndex Φ → ℝ) : ℂ := pref d g t *
    ∑' x : K, φ (sc (algebraMap K (Af K) x)) * (poly Φ d).eval (fun σ => σ x) * (Real.exp (-qf (sz g) t x) : ℂ)

theorem measurable_metricCoefficient (g : CycleCoordinateIndex Φ → Kˣ) (j : Φ) : Measurable fun t : CycleCoordinateIndex Φ → ℝ => hh (sz g) t j := by
  unfold hh
  exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _

theorem measurable_thetaIntegrand (g : CycleCoordinateIndex Φ → Kˣ) : Measurable (ig φ d g) := by
  have mq : ∀ x : K, Measurable fun t : CycleCoordinateIndex Φ → ℝ => qf (sz g) t x := fun x => by
    unfold qf
    exact Finset.measurable_sum _ fun j _ => (measurable_metricCoefficient g j).mul_const _
  refine Measurable.mul ?_ (Measurable.tsum fun x => measurable_const.mul (Complex.measurable_ofReal.comp (mq x).neg.exp))
  refine measurable_const.mul (Finset.measurable_prod _ fun σ _ => Measurable.pow_const ?_ _)
  by_cases h : σ ∈ Φ
  · simp only [h, dif_pos]; exact Complex.measurable_ofReal.comp (measurable_metricCoefficient g _)
  · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const

theorem gaussS_eq [Nonempty Φ] (g : CycleCoordinateIndex Φ → Kˣ) :
    gaussS (fun i => Matrix.diagonal fun j : CycleCoordinateIndex Φ => (sz g i j.1 : ℂ)) (auxCountIdentity φ fun σ => MvPolynomial.X (0, 0) ^ d σ) =
      fun s => ∫ t in {t : CycleCoordinateIndex Φ → ℝ | ∀ i, 0 < t i}, (wt g t : ℂ) ^ s * ig φ d g t := by
  funext s
  simp only [gaussS, gauss_eq, sum_diag, Matrix.det_diagonal, wt, Complex.ofReal_prod, ig]

set_option maxHeartbeats 800000 in
theorem differentiable_gaussS (full : ∀ σ : K →+* ℂ, σ ∈ Φ ∨ ComplexEmbedding.conjugate σ ∈ Φ) [Nonempty Φ] (g : CycleCoordinateIndex Φ → Kˣ)
    (f : K → ℂ) (hf : ∀ x, φ (sc (algebraMap K (Af K) x)) = f x)
    {M : ℕ} (M0 : M ≠ 0) (den : ∀ x : K, f x ≠ 0 → ∃ a : 𝓞 K, (a : K) = M * x)
    (zero : f 0 = 0) {B : ℝ} (bd : ∀ x : K, ‖f x‖ ≤ B)
    (kill : ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (u : ι → K), ∀ x, ∑ i, f (x + u i) = 0) :
    Differentiable ℂ (gaussS (fun i => Matrix.diagonal fun j : CycleCoordinateIndex Φ => (sz g i j.1 : ℂ))
      (auxCountIdentity φ fun σ => MvPolynomial.X (0, 0) ^ d σ)) := by
  have hc := sz_pos g
  obtain ⟨a, b, a0, b0, hab⟩ := exists_between hc
  have nn : ∀ t : CycleCoordinateIndex Φ → ℝ, (∀ i, 0 < t i) → 0 ≤ ∑ i, t i := fun t ht => Finset.sum_nonneg fun i _ => (ht i).le
  have mW : Measurable fun t : CycleCoordinateIndex Φ → ℝ => wt g t := by
    unfold wt
    exact Finset.measurable_prod _ fun j _ => measurable_metricCoefficient g j.1
  rw [gaussS_eq]
  refine differentiable_orth (lo := a ^ Fintype.card (CycleCoordinateIndex Φ)) (hi := b ^ Fintype.card (CycleCoordinateIndex Φ)) (q := Fintype.card (CycleCoordinateIndex Φ))
    mW (measurable_thetaIntegrand φ d g) (pow_pos a0 _) (fun t ht => ?_) fun N => ?_
  · have := nn t ht
    have pc : ∀ r : ℝ, r ^ Fintype.card (CycleCoordinateIndex Φ) = ∏ _j : CycleCoordinateIndex Φ, r := fun r => by rw [Finset.prod_const, Finset.card_univ]
    rw [← mul_pow, ← mul_pow, pc, pc, wt]
    exact ⟨Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => (hab t ht j.1).1,
      Finset.prod_le_prod₀ (fun j _ => metricCoefficient_nonneg hc ht _) fun j _ => (hab t ht j.1).2⟩
  obtain ⟨C, e, he, hC⟩ := theta hc f M0 den full zero bd kill (poly Φ d) N
  let D : ℕ := ∑ σ, if σ ∈ Φ then d σ else 0
  let p0 : ℝ := ‖(Matrix.of fun i j : CycleCoordinateIndex Φ => (sz g i j.1 : ℂ)).det‖ * b ^ D
  obtain ⟨K2, hK2⟩ : ∃ K2, ∀ x > (0 : ℝ), x ^ D * Real.exp (-e * x) ≤ K2 * Real.exp (-(e / 2) * x) :=
    ⟨D.factorial / (e / 2) ^ D, fun x hx => by
      have := Real.pow_div_factorial_le_exp (x := e / 2 * x) (by positivity) D
      rw [div_le_iff₀ (by positivity), mul_pow] at this
      rw [show -(e / 2) * x = e / 2 * x + -e * x by ring, Real.exp_add, ← mul_assoc, div_mul_eq_mul_div]
      refine mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).2 ?_) (Real.exp_nonneg _)
      linarith⟩
  refine ⟨p0 * |C| * K2, e / 2, by positivity, fun t ht => ?_⟩
  obtain ⟨x, hx, hb⟩ := hC t ht
  have S0 : 0 < ∑ i, t i := Finset.sum_pos (fun i _ => ht i) Finset.univ_nonempty
  have hp : ‖pref d g t‖ ≤ p0 * (∑ i, t i) ^ D := pref_le d g ht fun j => (hab t ht j).2
  calc ‖ig φ d g t‖ = ‖pref d g t‖ * ‖x‖ := by simp only [ig, hf, hx.tsum_eq, norm_mul]
    _ ≤ p0 * (∑ i, t i) ^ D * (|C| * (∑ i, t i) ^ N * Real.exp (-e * ∑ i, t i)) := by
      refine mul_le_mul hp (hb.trans ?_) (norm_nonneg _) ((norm_nonneg _).trans hp)
      gcongr; exact le_abs_self C
    _ = p0 * |C| * (∑ i, t i) ^ N * ((∑ i, t i) ^ D * Real.exp (-e * ∑ i, t i)) := by ring
    _ ≤ p0 * |C| * (∑ i, t i) ^ N * (K2 * Real.exp (-(e / 2) * ∑ i, t i)) := by
      refine mul_le_mul_of_nonneg_left (hK2 _ S0) ?_
      positivity
    _ = _ := by ring

end ArtinAllFieldsLemmas.DeformedThetaSumEntire
