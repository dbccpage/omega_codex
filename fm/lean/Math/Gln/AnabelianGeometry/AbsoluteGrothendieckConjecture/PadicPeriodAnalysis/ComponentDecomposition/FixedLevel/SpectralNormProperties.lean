import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def levelQuotientSeminorm (n : ℕ) : RingSeminorm (S.A n ⊤) where
  toFun x := S.qnorm x
  map_zero' := by
    show S.qnorm ((0 : S.A n ⊤) : S.Ainf) = 0
    rw [ZeroMemClass.coe_zero]
    exact qnorm_zero₂ S
  add_le' x y := by
    show S.qnorm ((x + y : S.A n ⊤) : S.Ainf) ≤ S.qnorm x + S.qnorm y
    rw [AddMemClass.coe_add]
    exact (qnorm_add S (hasRep_of_mem S x.2) (hasRep_of_mem S y.2)).trans
      (max_le_add_of_nonneg (qnorm_nonneg S _) (qnorm_nonneg S _))
  neg' x := by
    show S.qnorm ((-x : S.A n ⊤) : S.Ainf) = S.qnorm x
    rw [NegMemClass.coe_neg]
    exact qnorm_neg₂ S _ (hasRep_of_mem S x.2)
  mul_le' x y := by
    show S.qnorm ((x * y : S.A n ⊤) : S.Ainf) ≤ S.qnorm x * S.qnorm y
    rw [MulMemClass.coe_mul]
    exact qnorm_mul S (hasRep_of_mem S x.2) (hasRep_of_mem S y.2)

theorem levelQuotientSeminorm_apply (n : ℕ) (x : S.A n ⊤) : levelQuotientSeminorm S n x = S.qnorm x := rfl

theorem levelQuotientSeminorm_one (n : ℕ) : levelQuotientSeminorm S n 1 ≤ 1 := by
  rw [levelQuotientSeminorm_apply, OneMemClass.coe_one]
  exact qnorm_one_le₂ S

theorem isNonarchimedean_levelQuotientSeminorm (n : ℕ) : IsNonarchimedean (levelQuotientSeminorm S n) := by
  intro x y
  simp only [levelQuotientSeminorm_apply, AddMemClass.coe_add]
  exact qnorm_add S (hasRep_of_mem S x.2) (hasRep_of_mem S y.2)

theorem snorm_eq (n : ℕ) (x : S.A n ⊤) :
    S.snorm x = smoothingFun (levelQuotientSeminorm S n) x := by
  unfold W4Base.snorm smoothingFun
  rw [← Equiv.iInf_comp Equiv.pnatEquivNat.symm]
  congr 1
  funext k
  rw [levelQuotientSeminorm_apply, SubmonoidClass.coe_pow]
  simp [Equiv.pnatEquivNat]

theorem rpow_aux {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : (a ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) = a := by
  rw [one_div, ← Nat.cast_succ]
  exact Real.pow_rpow_inv_natCast ha (Nat.succ_ne_zero k)

theorem snorm_nonneg₂ (x : S.Ainf) : 0 ≤ S.snorm x := by
  unfold W4Base.snorm
  exact Real.iInf_nonneg fun k => Real.rpow_nonneg (qnorm_nonneg S _) _

theorem snorm_add {n : ℕ} {x y : S.Ainf} (hx : x ∈ S.A n ⊤) (hy : y ∈ S.A n ⊤) :
    S.snorm (x + y) ≤ max (S.snorm x) (S.snorm y) := by
  have h := isNonarchimedean_smoothingFun (levelQuotientSeminorm S n) (levelQuotientSeminorm_one S n) (isNonarchimedean_levelQuotientSeminorm S n)
    ⟨x, hx⟩ ⟨y, hy⟩
  rw [← snorm_eq, ← snorm_eq, ← snorm_eq] at h
  simpa using h

theorem snorm_C_mul (c : Cp) {x : S.Ainf} (hx : hasRestrictedRepresentative S x) :
    S.snorm (S.mono 0 (C c) * x) = ‖c‖ * S.snorm x := by
  unfold W4Base.snorm
  rw [Real.mul_iInf_of_nonneg (norm_nonneg c)]
  congr 1
  funext k
  rw [mul_pow, mono_pow_eq_mono_nsmul, smul_zero, ← map_pow,
    qnorm_C_mul S _ (hasRep_pow S hx _), norm_pow,
    Real.mul_rpow (pow_nonneg (norm_nonneg c) _) (qnorm_nonneg S _),
    rpow_aux (norm_nonneg c)]

theorem gauss_eq_polyradiusGaussNorm (f : S.PS) : S.gauss f = polyradiusGaussNorm S.rad f := rfl

theorem gauss_pow_succ {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (k : ℕ) :
    S.gauss (f ^ (k + 1)) = S.gauss f ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ f (k + 1), gauss_eq_polyradiusGaussNorm,
      AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_mul (aedeca_rad_pos S) (Subring.mem_inf.1 (pow_mem hf _)).1
        (Subring.mem_inf.1 hf).1, ← gauss_eq_polyradiusGaussNorm, ← gauss_eq_polyradiusGaussNorm, ih]
    ring

theorem snorm_mono (hW : W4Norm S) (b : padicRationalSpace p S.h) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    S.snorm (S.mono b f) = S.gauss f := by
  unfold W4Base.snorm
  have : ∀ k : ℕ, S.qnorm (S.mono b f ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) = S.gauss f := by
    intro k
    rw [mono_pow_eq_mono_nsmul, qnorm_mono S hW _ (pow_mem hf _), gauss_pow_succ S hf,
      rpow_aux (gauss_nonneg₂ S f)]
  simp only [this, ciInf_const]

theorem spectralNormBasicProps_holds : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.spectralNormBasicProps S := by
  intro hW
  refine ⟨snorm_nonneg₂ S, fun n x hx y hy => snorm_add S hx hy,
    fun n x hx c => snorm_C_mul S c (hasRep_of_mem S hx),
    fun b f hf => snorm_mono S hW b hf⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel
