import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SupNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.QuotientNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.Statement

namespace AbsoluteGrothendieck.SenModuleBundle.Bd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm
  MvPowerSeries Finset

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def residueClassComponent (s : Finset (padicRationalSpace p S.h)) (F : padicRationalSpace p S.h → S.PS) (β : padicRationalSpace p S.h) : S.PS :=
  ∑ b ∈ s with classRepresentative S s b = β, F b * S.expLin (S.lin (b - β))

theorem sum_mono_eq_sum_residueClassComponent (s : Finset (padicRationalSpace p S.h)) (F : padicRationalSpace p S.h → S.PS) :
    ∑ b ∈ s, S.mono b (F b) =
      ∑ β ∈ s.image (classRepresentative S s), S.mono β (residueClassComponent S s F β) := by
  unfold residueClassComponent
  simp_rw [groupRingMonomial_sum]
  rw [← sum_fiberwise_of_maps_to (fun b hb => mem_image_of_mem (classRepresentative S s) hb)
    (fun b => S.mono b (F b))]
  refine sum_congr rfl fun β _ => sum_congr rfl fun b hb => ?_
  rw [mem_filter] at hb
  obtain ⟨hbs, hrep⟩ := hb
  have hu := (classRepresentative_spec S hbs).2
  rw [hrep] at hu
  rw [← groupRingMonomial_add_eq_mul_expLin S ((mem_smallExponents_iff S).2 hu) β, add_sub_cancel]

theorem residueClassComponent_mem (s : Finset (padicRationalSpace p S.h)) (F : padicRationalSpace p S.h → S.PS)
    (hF : ∀ b ∈ s, F b ∈ S.PolydiscTateAlgebra ⊤) (β : padicRationalSpace p S.h) : residueClassComponent S s F β ∈ S.PolydiscTateAlgebra ⊤ := by
  refine sum_mem fun b hb => ?_
  rw [mem_filter] at hb
  refine mul_mem (hF b hb.1) ?_
  have hu := (classRepresentative_spec S hb.1).2
  rw [hb.2] at hu
  exact Subring.mem_inf.2 ⟨isRestricted_expLin_of_small S hu, fun _ => Subfield.mem_top _⟩

theorem residueClassComponent_mul (s : Finset (padicRationalSpace p S.h)) (F : padicRationalSpace p S.h → S.PS) (φ : S.PS)
    (β : padicRationalSpace p S.h) : residueClassComponent S s (fun b => φ * F b) β = φ * residueClassComponent S s F β := by
  unfold residueClassComponent
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

theorem quotient_mk_eq_sum_mono (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    Ideal.Quotient.mk (Ideal.span S.rel) y = ∑ b ∈ y.coeff.support, S.mono b (y.coeff b) := by
  conv_lhs => rw [← AddMonoidAlgebra.ofCoeff_coeff y, ← Finsupp.sum_single y.coeff]
  rw [Finsupp.sum, AddMonoidAlgebra.ofCoeff_sum, map_sum]
  rfl

theorem gauss_mul_of_mem_OP₃ {f g : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (hg : g ∈ S.PolydiscTateAlgebra ⊤) :
    S.gauss (f * g) = S.gauss f * S.gauss g :=
  polyradiusGaussNorm_mul (aedeca_rad_pos S) (Subring.mem_inf.1 hf).1 (Subring.mem_inf.1 hg).1

theorem gauss_pow_of_mem_OP {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) (m : ℕ) : S.gauss (f ^ m) = S.gauss f ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    have h := (tateGaussNormBasic_thm (C' := Cp) (g := S.g) S.rad (aedeca_rad_pos S)).2.2.1 (1 : Cp)
    rw [map_one, norm_one] at h
    exact h
  | succ m ih => rw [pow_succ, gauss_mul_of_mem_OP₃ S (pow_mem hf m) hf, ih, pow_succ]

theorem mono0_pow (φ : S.PS) (m : ℕ) : S.mono 0 φ ^ m = S.mono 0 (φ ^ m) := by
  unfold W4Base.mono
  rw [← map_pow, AddMonoidAlgebra.single_pow, smul_zero]

theorem qnorm_ge (hW : W4Norm S) {φ : S.PS} (hφ : φ ∈ S.PolydiscTateAlgebra ⊤) {x : S.Ainf}
    (hx : (tateRepresentatives S x).Nonempty) : S.gauss φ * S.qnorm x ≤ S.qnorm (S.mono 0 φ * x) := by
  obtain ⟨y, hy, rfl⟩ := hx
  set s := y.coeff.support with hs
  set R := s.image (classRepresentative S s) with hR
  have hmem : ∀ β, residueClassComponent S s y.coeff β ∈ S.PolydiscTateAlgebra ⊤ :=
    residueClassComponent_mem S s y.coeff (fun b _ => hy b)
  have e1 : Ideal.Quotient.mk (Ideal.span S.rel) y =
      ∑ β ∈ R, S.mono β (residueClassComponent S s y.coeff β) := by
    rw [quotient_mk_eq_sum_mono S y, sum_mono_eq_sum_residueClassComponent]
  have e2 : S.mono 0 φ * Ideal.Quotient.mk (Ideal.span S.rel) y =
      ∑ β ∈ R, S.mono β (φ * residueClassComponent S s y.coeff β) := by
    rw [quotient_mk_eq_sum_mono S y, mul_sum]
    have : ∀ b ∈ s, S.mono 0 φ * S.mono b (y.coeff b) = S.mono b (φ * y.coeff b) := fun b _ => by
      rw [groupRingMonomial_mul, zero_add]
    rw [sum_congr rfl this, sum_mono_eq_sum_residueClassComponent]
    exact sum_congr rfl fun β _ => by rw [residueClassComponent_mul]
  rcases (gauss_nonneg₂ S φ).lt_or_eq with hpos | hzero
  · have hb : ∀ β ∈ R, S.gauss (residueClassComponent S s y.coeff β) ≤
        S.qnorm (S.mono 0 φ * Ideal.Quotient.mk (Ideal.span S.rel) y) / S.gauss φ := by
      intro β hβ
      rw [le_div_iff₀ hpos, mul_comm, ← gauss_mul_of_mem_OP₃ S hφ (hmem β), e2]
      exact aedeca_partA'_thm S hW R (fun β => φ * residueClassComponent S s y.coeff β)
        (classRepresentative_dist S s) (fun β _ => mul_mem hφ (hmem β)) β hβ
    have hq := tate_qnorm_sum_mono_le S R _ (fun β _ => hmem β)
      (div_nonneg (zero_le_qnorm S _) hpos.le) hb
    rw [← e1] at hq
    calc S.gauss φ * S.qnorm (Ideal.Quotient.mk (Ideal.span S.rel) y)
        ≤ S.gauss φ * (S.qnorm (S.mono 0 φ * Ideal.Quotient.mk (Ideal.span S.rel) y) /
            S.gauss φ) := mul_le_mul_of_nonneg_left hq hpos.le
      _ = _ := mul_div_cancel₀ _ hpos.ne'
  · rw [← hzero, zero_mul]
    exact zero_le_qnorm S _

theorem snorm_ge (hW : W4Norm S) {φ : S.PS} (hφ : φ ∈ S.PolydiscTateAlgebra ⊤) {x : S.Ainf}
    (hx : x ∈ tateRepresentableSubring S) : S.gauss φ * S.snorm x ≤ S.snorm (S.mono 0 φ * x) := by
  have hg := gauss_nonneg₂ S φ
  have hbdd : BddBelow (Set.range fun k : ℕ => S.qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact Real.rpow_nonneg (zero_le_qnorm S _) _⟩
  unfold W4Base.snorm
  refine le_ciInf fun k => ?_
  have h1 := ciInf_le hbdd k
  have hpow : (S.mono 0 φ * x) ^ (k + 1) = S.mono 0 (φ ^ (k + 1)) * x ^ (k + 1) := by
    rw [mul_pow, mono0_pow]
  have h2 := qnorm_ge S hW (pow_mem hφ (k + 1)) (tateRepresentableSubring_rep S (pow_mem hx (k + 1)))
  rw [gauss_pow_of_mem_OP S hφ] at h2
  have hq0 := zero_le_qnorm S (x ^ (k + 1))
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hroot : S.gauss φ = (S.gauss φ ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hg]
    rw [show ((k + 1 : ℕ) : ℝ) * (1 / ((k : ℝ) + 1)) = 1 by push_cast; field_simp, Real.rpow_one]
  rw [hpow]
  calc S.gauss φ * ⨅ k : ℕ, S.qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1))
      ≤ S.gauss φ * S.qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h1 hg
    _ = (S.gauss φ ^ (k + 1) * S.qnorm (x ^ (k + 1))) ^ (1 / ((k : ℝ) + 1)) := by
        rw [Real.mul_rpow (pow_nonneg hg _) hq0, ← hroot]
    _ ≤ _ := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hg _) hq0) h2 (by positivity)

theorem X_zero_mem_OP_top₂ : (X 0 : S.PS) ∈ S.PolydiscTateAlgebra ⊤ :=
  Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_monomial _ _ _, fun _ => Subfield.mem_top _⟩

theorem gauss_X0 : S.gauss (X 0) = ‖S.vr‖ :=
  ((tateGaussNormBasic_thm (C' := Cp) (g := S.g) S.rad (aedeca_rad_pos S)).2.2.2 0).trans
    (by simp [W4Base.rad])

theorem mulFunctionNormLowerBound_holds : mulFunctionNormLowerBound S := fun hW n _ hφ _ hx =>
  snorm_ge S hW hφ (A_le_R0 S n hx)

theorem mulVariableNormEq_holds : mulVariableNormEq S := by
  intro hW n x hx
  have hx0 := A_le_R0 S n hx
  have hm : S.mono 0 (X 0) ∈ tateRepresentableSubring S :=
    A_le_R0 S 0 (Subring.subset_closure ⟨0, zero_mem _, X 0, X_zero_mem_OP_top₂ S, rfl⟩)
  refine le_antisymm ?_ ?_
  · have hq : S.qnorm (S.mono 0 (X 0)) ≤ ‖S.vr‖ := by
      have := tate_qnorm_sum_mono_le S {0} (fun _ => X 0) (fun _ _ => X_zero_mem_OP_top₂ S)
        (norm_nonneg S.vr) (fun _ _ => (gauss_X0 S).le)
      simpa using this
    exact (snorm_mul_le S hm hx0).trans (mul_le_mul_of_nonneg_right
      ((tate_snorm_le_qnorm S _).trans hq) (snorm_nonneg S x))
  · have := snorm_ge S hW (X_zero_mem_OP_top₂ S) hx0
    rwa [gauss_X0] at this

end

end AbsoluteGrothendieck.SenModuleBundle.Bd
