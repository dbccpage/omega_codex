import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerExponentialLimit
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.LatticeQuotientFinite

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem small_of_closure {t : padicRationalSpace p S.h} (ht : t ∈ AddSubgroup.closure S.T) :
    ∀ j, S.rad j * ‖S.lin t j‖ < expConvergenceRadius p :=
  (aedeca_mem_small S).1 (aedeca_closure_le S ht)

theorem norm_Φexp {t : padicRationalSpace p S.h} (ht : t ∈ AddSubgroup.closure S.T) :
    ‖seriesToGaussField S (S.expLin (S.lin t))‖ = 1 := by
  have hs := small_of_closure S ht
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun j => S.rad j * ‖S.lin t j‖)
    Finset.univ_nonempty
  rw [norm_seriesMap_eq_polyradiusGaussNorm S (expLin_mem_tateAlgebra S _ hs)]
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_exp_gauss (S := S) _ hs i0 fun j => hi0 j (Finset.mem_univ j)

def gaussExpCharacter (n : ℕ) : Multiplicative ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) →* (polydiscGaussField S)ˣ where
  toFun t := Units.mk0 (seriesToGaussField S (S.expLin (S.lin (t.toAdd : S.lat n)))) (by
    intro h
    have := norm_Φexp S (AddSubgroup.mem_addSubgroupOf.1 t.toAdd.2)
    rw [h, norm_zero] at this; exact zero_ne_one this)
  map_one' := by
    ext
    simp only [toAdd_one, ZeroMemClass.coe_zero, Units.val_mk0, Units.val_one]
    rw [aedeca_lin_zero, aedeca_expLin_zero]
    simpa using seriesToGaussField_poly S 1
  map_mul' x y := by
    ext
    simp only [toAdd_mul, AddMemClass.coe_add, Units.val_mk0, Units.val_mul]
    have hx := small_of_closure S (AddSubgroup.mem_addSubgroupOf.1 x.toAdd.2)
    have hy := small_of_closure S (AddSubgroup.mem_addSubgroupOf.1 y.toAdd.2)
    rw [aedeca_lin_add, aedeca_expLin_add,
      seriesToGaussField_mul S (expLin_mem_tateAlgebra S _ hx) (expLin_mem_tateAlgebra S _ hy)]

theorem gaussExpCharacter_apply (n : ℕ) (t : (AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) :
    ((gaussExpCharacter S n (Multiplicative.ofAdd t) : (polydiscGaussField S)ˣ) : polydiscGaussField S) =
      seriesToGaussField S (S.expLin (S.lin ((t : S.lat n) : padicRationalSpace p S.h))) := rfl

theorem exists_isPrimitiveRoot_polydiscGaussField (k : ℕ) : ∃ ζ : polydiscGaussField S, IsPrimitiveRoot ζ (p ^ k) := by
  have : NeZero ((p ^ k : ℕ) : Cp) := ⟨by exact_mod_cast pow_ne_zero k hp.out.ne_zero⟩
  obtain ⟨ζ0, hζ0⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Cp (p ^ k)
  exact ⟨_, hζ0.map_of_injective (f := (polyToGaussField S).comp MvPolynomial.C)
    ((polyToGaussField S).comp MvPolynomial.C).injective⟩

theorem linearFormPoly_adm (lam : Fin S.g → Cp) : AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.isMultiaffineNoConst (linearFormPoly lam) := by
  have hc : ∀ I, (linearFormPoly lam).coeff I ≠ 0 → I.degree = 1 := by
    intro I hI
    have h1 := coeff_lin_pow' S lam 1 I
    rw [pow_one] at h1
    by_contra hd
    rw [if_neg hd] at h1
    exact hI h1
  refine ⟨fun I hI i => ?_, ?_⟩
  · have hd := hc I (MvPolynomial.mem_support_iff.1 hI)
    have : I i ≤ I.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (f := fun j => I j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · by_contra h
    have := hc 0 h
    rw [map_zero] at this
    exact zero_ne_one this

theorem le_norm_lin (lam : Fin S.g → Cp) (j : Fin S.g) :
    S.rad j * ‖lam j‖ ≤ ‖polyToGaussField S (linearFormPoly lam)‖ := by
  rw [norm_polynomialMap_eq_polyradiusGaussNorm]
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm (isRestricted_rad_coe_mvPolynomial S (linearFormPoly lam)) (Finsupp.single j 1)
  have hc : MvPowerSeries.coeff (Finsupp.single j 1)
      ((linearFormPoly lam : MvPolynomial (Fin S.g) Cp) : S.PS) = lam j := by
    rw [CompatibilityTheory.MvPolynomial.coeff_coe]
    have h1 := coeff_lin_pow' S lam 1 (Finsupp.single j 1)
    rw [pow_one, if_pos (Finsupp.degree_single j 1)] at h1
    rw [h1]
    have : ∀ i, ((Finsupp.single j 1 : Fin S.g →₀ ℕ) i).factorial = 1 := by
      intro i; rw [Finsupp.single_apply]; split_ifs <;> rfl
    simp only [this, Nat.cast_one, Finset.prod_const_one, div_one, Nat.factorial_one, one_mul]
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hij; rw [Finsupp.single_apply, if_neg (Ne.symm hij), pow_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hc, Finsupp.prod_single_index (by simp), pow_one, mul_comm] at h
  exact h

theorem pow_prime_ne_seriesMap_expLin (hW : W4Norm S) (a : padicRationalSpace p S.h) (ha : a ∉ AddSubgroup.closure S.T)
    (hpa : p • a ∈ AddSubgroup.closure S.T) (b : polydiscGaussField S) :
    b ^ p ≠ seriesToGaussField S (S.expLin (S.lin (p • a))) := by
  have hs := small_of_closure S hpa
  rw [seriesToGaussField_exp S _ hs]
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.expNotPthPower_thm Cp (polydiscGaussField S) p S.g hp.out (AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_padic S) S.rad
    (fun i => rad_pos₂ S i) (polyToGaussField S) (isGaussFieldOfPolydisc_polynomialMap S) _ (linearFormPoly_adm S _) ?_ ?_ b
  ·
    have hga : expConvergenceRadius p < S.gnorm a := by
      refine lt_of_le_of_ne (not_lt.1 fun h => ha (AddSubgroup.subset_closure h)) ?_
      exact fun h => hW.ne_expConvergenceRadius a h.symm
    have hgpa : S.gnorm (p • a) = S.gnorm a / p := by
      rw [AbsoluteGrothendieck.PadicPeriodAnalysis.R.gnorm_nsmul, AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.norm_prime_of_extendsPadicNorm (AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_padic S)]
      ring
    have hgn : S.gnorm (p • a) ≤ ‖polyToGaussField S (linearFormPoly (S.lin (p • a)))‖ := by
      unfold W4Base.gnorm
      have : Nonempty (Fin S.g) := ⟨0⟩
      exact ciSup_le (ι := Fin S.g) fun j => le_norm_lin S _ j
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
    calc AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius p / p = expConvergenceRadius p / p := rfl
      _ < S.gnorm a / p := div_lt_div_of_pos_right hga hp0
      _ = S.gnorm (p • a) := hgpa.symm
      _ ≤ _ := hgn
  · exact norm_linearFormPoly_lt_expConvergenceRadius S _ hs

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
