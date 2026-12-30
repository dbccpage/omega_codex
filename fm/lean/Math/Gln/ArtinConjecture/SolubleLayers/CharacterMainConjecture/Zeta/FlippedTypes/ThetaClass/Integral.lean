import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.KuhnCycle.ThetaDecay
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GaussThetaCocycle

noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.ThetaClass
open Matrix MeasureTheory Z.K
variable {A J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

def metric (P : Matrix (Fin d) J ℂ) (h : Fin d → ℝ) : Matrix J J ℂ := Pᵀ * diagonal (fun s => (h s : ℂ)) * Pᵀᴴ

theorem metric_mulVec (P : Matrix (Fin d) J ℂ) (h l) : metric P h *ᵥ star l = (fun s => h s * star ((P *ᵥ l) s)) ᵥ* P := by
  rw [metric, ← mulVec_mulVec, ← mulVec_mulVec, ← star_vecMul, vecMul_transpose, mulVec_transpose]
  exact congrArg (· ᵥ* P) (funext (mulVec_diagonal _ _))

theorem herm_metric (P : Matrix (Fin d) J ℂ) (h l l') : herm (metric P h) l l' = ∑ s, (P *ᵥ l) s * (h s * star ((P *ᵥ l') s)) := by
  rw [herm, metric_mulVec, dotProduct_comm, ← dotProduct_mulVec, dotProduct_comm]; rfl

def term (z : A → Fin d → ℂ) (α : A → (Fin d → ℂ) → ℂ) (h : Fin d → ℝ) (x : A) : ℂ :=
  α x (fun s => h s * star (z x s)) * ∏ s, star (z x s) * Complex.exp (-(z x s * (h s * star (z x s))))

def integ (z : A → Fin d → ℂ) (V : Matrix (Fin d) (Fin d) ℝ) (α : A → (Fin d → ℂ) → ℂ) : ℂ :=
  ∫ t in {t : Fin d → ℝ | ∀ i, 0 < t i}, ∑' x, term z α (t ᵥ* V) x

theorem integ_smul (z : A → Fin d → ℂ) (V α) (c : ℂ) : integ z V (c • α) = c * integ z V α := by
  simp only [integ, term, Pi.smul_apply, smul_eq_mul, mul_assoc, tsum_mul_left, integral_const_mul]

theorem gauss_eq (o : Fin d ≃ J) (P : Matrix (Fin d) J ℂ) (V : Matrix (Fin d) (Fin d) ℝ) {em : A → J → ℂ} (inj : Function.Injective em)
    {α : Frac J} (supp : ∀ l ∉ Set.range em, ∀ u, α l u = 0) : gauss (fun a => metric P (V (o.symm a))) α =
      (P.submatrix id o).det * V.det * integ (P *ᵥ em ·) V fun x u => α (em x) (u ᵥ* P) := by
  rw [integ, ← integral_const_mul, ← (volume_measurePreserving_piCongrLeft (fun _ => ℝ) o).symm.setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _), gauss]
  refine congrArg₂ _ (congrArg _ (Set.ext fun t => o.surjective.forall)) (funext fun t => ?_)
  change _ = _ * ∑' x, term _ _ ((t ∘ o) ᵥ* V) x
  have sum : ∑ i, (t i : ℂ) • metric P (V (o.symm i)) = metric P ((t ∘ o) ᵥ* V) := by
    simp only [metric, ← Matrix.smul_mul _ _ Pᵀᴴ, ← Matrix.mul_smul Pᵀ, ← Matrix.sum_mul, ← Matrix.mul_sum, ← o.sum_comp]
    congr 2; ext i j; simp [Matrix.sum_apply, diagonal_apply, vecMul, dotProduct]
  rw [gaussAt, ← tsum_mul_left, ← inj.tsum_eq (Function.support_subset_iff'.2 fun l n => by simp [supp l n]), sum]
  refine tsum_congr fun x => ?_
  have : (Matrix.of fun i => metric P (V (o.symm i)) *ᵥ star (em x)).submatrix o o =
      Complex.ofRealHom.mapMatrix V * diagonal (star (P *ᵥ em x)) * P.submatrix id o := by
    ext i j; rw [Matrix.mul_apply]; simp [metric_mulVec, vecMul, dotProduct]
  rw [← det_submatrix_equiv_self o, this, det_mul, det_mul, ← RingHom.map_det, det_diagonal, metric_mulVec, herm_metric,
    ← Finset.sum_neg_distrib, Complex.exp_sum, term, Finset.prod_mul_distrib]
  simp only [Pi.star_apply, Complex.ofRealHom_eq_coe]; ring

theorem meas_pos : MeasurableSet {t : Fin d → ℝ | ∀ i, 0 < t i} := by
  rw [Set.setOf_forall]; exact .iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

def Ok (z : A → Fin d → ℂ) (V : Matrix (Fin d) (Fin d) ℝ) (α : A → (Fin d → ℂ) → ℂ) : Prop :=
  (∀ t : Fin d → ℝ, (∀ i, 0 < t i) → Summable (term z α (t ᵥ* V))) ∧ IntegrableOn (fun t => ∑' x, term z α (t ᵥ* V) x) {t | ∀ i, 0 < t i}

theorem integ_sum_smul {z : A → Fin d → ℂ} {V} {I : Type} (s : Finset I) (c : I → ℂ) {α : I → _} (h : ∀ i, Ok z V (α i)) :
    Ok z V (∑ i ∈ s, c i • α i) ∧ integ z V (∑ i ∈ s, c i • α i) = ∑ i ∈ s, c i * integ z V (α i) := by
  have k (t : Fin d → ℝ) (pos : ∀ i, 0 < t i) : HasSum (term z (∑ i ∈ s, c i • α i) (t ᵥ* V)) (∑ i ∈ s, c i * ∑' x, term z (α i) (t ᵥ* V) x) :=
    (hasSum_sum fun i _ => ((h i).1 t pos).hasSum.mul_left (c i)).congr_fun fun x => by simp [term, Finset.sum_mul, mul_assoc]
  refine ⟨⟨fun t p => (k t p).summable, IntegrableOn.congr_fun (integrable_finset_sum s fun i _ => (h i).2.const_mul (c i))
    (fun t p => (k t p).tsum_eq.symm) meas_pos⟩, ?_⟩
  rw [integ, setIntegral_congr_fun meas_pos fun t p => (k t p).tsum_eq, integral_finset_sum s fun i _ => (h i).2.const_mul (c i)]
  simp only [integral_const_mul, integ]

theorem ok_mul_mvPolynomial_eval [AddCommGroup A] [Countable A] {z : A →+ Fin (d + 1) → ℂ} {f} (a : KuhnCycle.Adm z f) {V : Matrix _ _ ℝ} (hV : ∀ i σ, 0 < V i σ)
    (Q : MvPolynomial (Fin (d + 1) ⊕ Fin (d + 1)) ℂ) : Ok z V fun x u => f x * Q.eval (Sum.elim u (star (z x))) := by
  refine (congrArg (Ok z V) ?_).mp (integ_sum_smul Q.support Q.coeff (α := fun m x u => f x * ∏ i, Sum.elim u (star (z x)) i ^ m i) fun m => ?_).1
  · funext x u; simp [MvPolynomial.eval_eq', Finset.mul_sum, mul_left_comm]
  have this (h) : term z (fun x u => f x * ∏ i, Sum.elim u (star (z x)) i ^ m i) h =
      fun x => f x * KuhnCycle.tm (fun s => m (.inl s)) (fun s => m (.inl s) + m (.inr s) + 1) h (z x) := funext fun x => by
    rw [term, mul_assoc, Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact congrArg _ (Finset.prod_congr rfl fun s _ => by simp only [Sum.elim_inl, Sum.elim_inr, Pi.star_apply]; ring)
  simp only [Ok, this]
  exact ⟨fun t p => a.summable _ _ (KuhnCycle.cone_pos hV p), (a.mellin _ _ hV).1⟩

end ArtinSoluble.C.Zeta.Flip.ThetaClass
