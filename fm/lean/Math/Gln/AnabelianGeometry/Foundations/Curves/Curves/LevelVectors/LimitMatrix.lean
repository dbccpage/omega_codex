import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.LevelVectors.Limit

open Matrix

noncomputable section

namespace PadicSections
namespace K

open PadicSections.B

theorem norm_padicInt_toPadicComplex₂ {q : ℕ} [Fact q.Prime] (x : ℤ_[q]) : ‖PadicIntToPadicComplex₇ (q := q) x‖ = ‖x‖ := by
  show _ = ‖(x : ℚ_[q])‖
  exact PadicComplex.norm_extends' (p := q) _

theorem padicIntVectorToPadicComplex_single {q : ℕ} [Fact q.Prime] {h : ℕ} (k : Fin h) :
    PadicSections.Y.PadicIntVectorToPadicComplex ((Pi.single k 1 : Fin h → ℤ_[q])) = (Pi.single k 1 : Fin h → ℂ_[q]) := by
  funext j
  by_cases hj : j = k
  · subst hj; simp [PadicSections.Y.PadicIntVectorToPadicComplex]
  · simp [PadicSections.Y.PadicIntVectorToPadicComplex, hj]

theorem mulVec_padicIntVector_single {q : ℕ} [Fact q.Prime] {h : ℕ} (P : Matrix (Fin h) (Fin h) ℂ_[q]) (k : Fin h) :
    P *ᵥ PadicSections.Y.PadicIntVectorToPadicComplex ((Pi.single k 1 : Fin h → ℤ_[q])) = fun i => P i k := by
  rw [padicIntVectorToPadicComplex_single]
  funext i
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

variable {q : ℕ} [Fact q.Prime] {E : Type} [Field E] {io : E →+* ℂ_[q]} {FZ Fb : Type} [Field FZ]
  [Algebra E FZ] [Field Fb] [Algebra (IsLocalRing.ResidueField ((PadicComplexInt q).comap io)) Fb]
  {G : V.GoodRed E ((PadicComplexInt q).comap io) FZ Fb} {h : ℕ}
variable {B : FormsClassesData io G h}


def UnitVectorColumnMatrix {q : ℕ} [Fact q.Prime] {h : ℕ} (p : (Fin h → ℤ_[q]) → Fin h → ℂ_[q]) :
    Matrix (Fin h) (Fin h) ℂ_[q] :=
  Matrix.of fun (i j : Fin h) => p ((Pi.single j 1 : Fin h → ℤ_[q])) i

theorem norm_mulVec_sub_sum_col_le_pow (P : Matrix (Fin h) (Fin h) ℂ_[q]) (hP : ∀ i j, ‖P i j‖ ≤ 1)
    (e : Fin h → ℤ_[q]) (m : ℕ) (a : Fin h → ℕ) (b : Fin h → ℤ_[q])
    (hb : ∀ j, e j - (a j : ℤ_[q]) = b j * (q : ℤ_[q]) ^ m) (i : Fin h) :
    ‖(P *ᵥ PadicSections.Y.PadicIntVectorToPadicComplex e) i - (∑ j, a j • fun i => P i j) i‖ ≤ ‖(q : ℂ_[q])‖ ^ m := by
  have e1 : (P *ᵥ PadicSections.Y.PadicIntVectorToPadicComplex e) i = ∑ j, P i j * PadicIntToPadicComplex₇ (q := q) (e j) := rfl
  have e2 : (∑ j, a j • fun i => P i j) i = ∑ j, P i j * (a j : ℂ_[q]) := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  rw [e1, e2, ← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro j _
  have e3 : PadicIntToPadicComplex₇ (q := q) (e j) - (a j : ℂ_[q]) = PadicIntToPadicComplex₇ (q := q) (b j) * (q : ℂ_[q]) ^ m := by
    rw [← map_natCast (PadicIntToPadicComplex₇ (q := q)), ← map_sub, hb j, map_mul, map_pow, map_natCast]
  rw [← mul_sub, e3, norm_mul, norm_mul, norm_pow, norm_padicInt_toPadicComplex₂]
  calc ‖P i j‖ * (‖b j‖ * ‖(q : ℂ_[q])‖ ^ m) ≤ 1 * (1 * ‖(q : ℂ_[q])‖ ^ m) := by
        gcongr
        · exact hP i j
        · exact PadicInt.norm_le_one _
    _ = ‖(q : ℂ_[q])‖ ^ m := by ring

theorem keyAt_unitVectorColumnMatrix_mulVec (H : LevelVectorLimitHypotheses B) (p : (Fin h → ℤ_[q]) → Fin h → ℂ_[q])
    (hp : ∀ e, (∀ j, ‖p e j‖ ≤ 1) ∧ ∀ m, B.KeyAt e m (p e)) (e : Fin h → ℤ_[q]) (m : ℕ) :
    B.KeyAt e m (UnitVectorColumnMatrix p *ᵥ PadicSections.Y.PadicIntVectorToPadicComplex e) := by
  obtain ⟨b, hb⟩ : ∃ b : Fin h → ℤ_[q], ∀ j,
      e j - ((PadicInt.appr (e j) m : ℕ) : ℤ_[q]) = b j * (q : ℤ_[q]) ^ m := by
    choose b hb using fun j => Ideal.mem_span_singleton'.1 (PadicInt.appr_spec m (e j))
    exact ⟨b, fun j => (hb j).symm⟩
  have hj : ∀ j : Fin h, B.KeyAt (PadicInt.appr (e j) m • (Pi.single j 1 : Fin h → ℤ_[q])) m
        (PadicInt.appr (e j) m • p ((Pi.single j 1 : Fin h → ℤ_[q]))) := fun j =>
    levelVector_nsmul H ((hp ((Pi.single j 1 : Fin h → ℤ_[q]))).2 m) (PadicInt.appr (e j) m)
  have hsum : B.KeyAt (∑ j, PadicInt.appr (e j) m • (Pi.single j 1 : Fin h → ℤ_[q])) m
      (∑ j, PadicInt.appr (e j) m • p ((Pi.single j 1 : Fin h → ℤ_[q]))) :=
    levelVector_sum H Finset.univ (fun j => PadicInt.appr (e j) m • (Pi.single j 1 : Fin h → ℤ_[q]))
      (fun j => PadicInt.appr (e j) m • p ((Pi.single j 1 : Fin h → ℤ_[q]))) (fun j _ => hj j)
  have hv : ∀ i, (∑ j, PadicInt.appr (e j) m • (Pi.single j 1 : Fin h → ℤ_[q])) i =
      ((PadicInt.appr (e i) m : ℕ) : ℤ_[q]) := by
    intro i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · rw [Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    · intro j _ hj
      rw [Pi.smul_apply, Pi.single_apply, if_neg (Ne.symm hj), smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hk := levelVector_of_congr_mod_pow H (e' := e) (fun i => ⟨-b i, by rw [hv i]; linear_combination -(hb i)⟩) hsum
  refine divisorLevelVector_of_norm_sub_le hk fun i => ?_
  exact norm_mulVec_sub_sum_col_le_pow _ (fun i j => (hp _).1 i) e m _ b hb i

end K
end PadicSections
