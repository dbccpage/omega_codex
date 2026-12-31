import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.LeafData

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem cc_expLin (S : W4Base p Cp G) (lam : Fin S.g → Cp) :
    constantCoeff (S.expLin lam) = 1 := by
  show (∏ i, lam i ^ (0 : Fin S.g →₀ ℕ) i / (((0 : Fin S.g →₀ ℕ) i).factorial : Cp)) = 1
  simp

def monoidAlgebraConstantEval (S : W4Base p Cp G) : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) →+* Cp :=
  AddMonoidAlgebra.liftNCRingHom (constantCoeff (σ := Fin S.g) (R := Cp)) 1
    (fun _ _ => Commute.all _ _)

theorem monoidAlgebraConstantEval_single (S : W4Base p Cp G) (a : padicRationalSpace p S.h) (f : S.PS) :
    monoidAlgebraConstantEval S (AddMonoidAlgebra.single a f) = constantCoeff f := by
  simp [monoidAlgebraConstantEval, AddMonoidAlgebra.liftNCRingHom_single]

theorem span_rel_le_ker_monoidAlgebraConstantEval (S : W4Base p Cp G) : Ideal.span S.rel ≤ RingHom.ker (monoidAlgebraConstantEval S) := by
  rw [Ideal.span_le]
  rintro x ⟨t, _, rfl⟩
  simp [RingHom.mem_ker, monoidAlgebraConstantEval_single, cc_expLin]

def ainfConstantTermEval (S : W4Base p Cp G) : S.Ainf →+* Cp :=
  Ideal.Quotient.lift (Ideal.span S.rel) (monoidAlgebraConstantEval S) fun _ ha => (span_rel_le_ker_monoidAlgebraConstantEval S) ha

theorem constantEval_mk (S : W4Base p Cp G) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    ainfConstantTermEval S (Ideal.Quotient.mk _ y) = monoidAlgebraConstantEval S y := Ideal.Quotient.lift_mk _ _ _

theorem constantEval_mono (S : W4Base p Cp G) (a : padicRationalSpace p S.h) (f : S.PS) :
    ainfConstantTermEval S (S.mono a f) = constantCoeff f := by
  unfold W4Base.mono
  rw [constantEval_mk, monoidAlgebraConstantEval_single]

def representativeRingHom (S : W4Base p Cp G) : AddMonoidAlgebra (S.PolydiscTateAlgebra ⊤) (padicRationalSpace p S.h) →+* S.Ainf :=
  (Ideal.Quotient.mk (Ideal.span S.rel)).comp
    (AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (S.PolydiscTateAlgebra ⊤).subtype)

theorem A_le_range_representativeRingHom (S : W4Base p Cp G) (n : ℕ) : S.A n ⊤ ≤ (representativeRingHom S).range := by
  unfold W4Base.A
  rw [Subring.closure_le]
  rintro x ⟨a, _, f, hf, rfl⟩
  refine ⟨AddMonoidAlgebra.single a ⟨f, hf⟩, ?_⟩
  simp [representativeRingHom, W4Base.mono]

theorem cc_le_gauss (S : W4Base p Cp G) (f : S.PS) (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    ‖constantCoeff f‖ ≤ S.gauss f := by
  have hr : MvPowerSeries.IsRestricted S.rad f := hf.1
  have hb : MvPowerSeries.HasGaussNorm (fun a : Cp => ‖a‖) S.rad f :=
    Filter.Tendsto.bddAbove_range_of_cofinite hr
  have := MvPowerSeries.le_gaussNorm (fun a : Cp => ‖a‖) S.rad f hb 0
  have h2 : ‖constantCoeff f‖ ≤ MvPowerSeries.gaussNorm (fun a : Cp => ‖a‖) S.rad f := by
    simpa using this
  exact h2

theorem gauss_nn' (S : W4Base p Cp G) (f : S.PS) : 0 ≤ S.gauss f :=
  MvPowerSeries.gaussNorm_nonneg _ _ _ (fun a => norm_nonneg a)

theorem repNorm_bdd (S : W4Base p Cp G) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)) :
    BddAbove (Set.range fun a => S.gauss (y.coeff a)) := by
  apply Set.Finite.bddAbove
  apply ((y.coeff.support.finite_toSet.image fun a => S.gauss (y.coeff a)).insert 0).subset
  rintro _ ⟨a, rfl⟩
  by_cases ha : a ∈ y.coeff.support
  · exact Set.mem_insert_of_mem _ ⟨a, ha, rfl⟩
  · rw [Finsupp.notMem_support_iff] at ha
    show S.gauss (y.coeff a) ∈ _
    rw [ha]
    exact Or.inl (by simp [W4Base.gauss])

theorem monoidAlgebraConstantEval_le (S : W4Base p Cp G) (y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h))
    (hy : ∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) : ‖monoidAlgebraConstantEval S y‖ ≤ S.repNorm y := by
  have hC : 0 ≤ S.repNorm y :=
    (gauss_nn' S (y.coeff 0)).trans (le_ciSup (repNorm_bdd S y) 0)
  have hsum : monoidAlgebraConstantEval S y = ∑ a ∈ y.coeff.support, constantCoeff (y.coeff a) := by
    conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single y]
    rw [map_finsuppSum]
    simp only [Finsupp.sum, monoidAlgebraConstantEval_single]
  rw [hsum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun a _ => ?_
  exact (cc_le_gauss S _ (hy a)).trans (le_ciSup (repNorm_bdd S y) a)

theorem norm_constantEval_le_qnorm (S : W4Base p Cp G) (z : S.Ainf) (hz : z ∈ (representativeRingHom S).range) :
    ‖ainfConstantTermEval S z‖ ≤ S.qnorm z := by
  obtain ⟨y', rfl⟩ := hz
  unfold W4Base.qnorm
  have : Nonempty {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) //
      (∀ a, y.coeff a ∈ S.PolydiscTateAlgebra ⊤) ∧ Ideal.Quotient.mk _ y = representativeRingHom S y'} :=
    ⟨⟨AddMonoidAlgebra.mapRingHom (padicRationalSpace p S.h) (S.PolydiscTateAlgebra ⊤).subtype y', fun a => by simp, rfl⟩⟩
  refine le_ciInf fun y => ?_
  have e : ainfConstantTermEval S (representativeRingHom S y') = monoidAlgebraConstantEval S y.1 := by
    rw [← constantEval_mk, y.2.2]
  rw [e]
  exact monoidAlgebraConstantEval_le S y.1 y.2.1

theorem norm_constantEval_le_snorm (S : W4Base p Cp G) (n : ℕ) (x : S.Ainf) (hx : x ∈ S.A n ⊤) :
    ‖ainfConstantTermEval S x‖ ≤ S.snorm x := by
  unfold W4Base.snorm
  refine le_ciInf fun k => ?_
  have hk : x ^ (k + 1) ∈ (representativeRingHom S).range := A_le_range_representativeRingHom S n (pow_mem hx _)
  have h1 := norm_constantEval_le_qnorm S _ hk
  rw [map_pow, norm_pow] at h1
  have hk0 : (k + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero k
  have e : (1 : ℝ) / ((k : ℝ) + 1) = ((k + 1 : ℕ) : ℝ)⁻¹ := by push_cast; ring
  rw [e]
  calc ‖ainfConstantTermEval S x‖ = (‖ainfConstantTermEval S x‖ ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (norm_nonneg _) hk0).symm
    _ ≤ S.qnorm (x ^ (k + 1)) ^ (((k + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h1 (by positivity)

def multiplicativePSeries (S : W4Base p Cp G) : Fin S.g → MvPowerSeries (Fin S.g) Cp :=
  fun i => (1 + X i) ^ p - 1

theorem X_mem_integralPowerSeries₃ (S : W4Base p Cp G) (i : Fin S.g) : (X i : MvPowerSeries (Fin S.g) Cp) ∈ S.integralPowerSeries := by
  intro I
  rw [coeff_X]
  split_ifs <;> simp

theorem multiplicativePSeries_int (S : W4Base p Cp G) (i : Fin S.g) (I : Fin S.g →₀ ℕ) :
    ‖coeff I (multiplicativePSeries S i)‖ ≤ 1 := by
  have : multiplicativePSeries S i ∈ S.integralPowerSeries :=
    sub_mem (pow_mem (add_mem (one_mem _) (X_mem_integralPowerSeries₃ S i)) _) (one_mem _)
  exact this I

theorem multiplicativePSeries_const (S : W4Base p Cp G) (i : Fin S.g) : constantCoeff (multiplicativePSeries S i) = 0 := by
  simp [multiplicativePSeries]

theorem multiplicativePSeries_lin (S : W4Base p Cp G) (i j : Fin S.g) :
    coeff (Finsupp.single j 1) (multiplicativePSeries S i) = if i = j then (p : Cp) else 0 := by
  have hsum : (1 + X i : MvPowerSeries (Fin S.g) Cp) ^ p =
      ∑ k ∈ Finset.range (p + 1), (X i) ^ k * (p.choose k : MvPowerSeries (Fin S.g) Cp) := by
    rw [add_comm, add_pow]
    simp
  unfold multiplicativePSeries
  rw [map_sub, hsum, map_sum, coeff_one]
  have hne : Finsupp.single j 1 ≠ (0 : Fin S.g →₀ ℕ) := by simp
  rw [if_neg hne, sub_zero]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single 1]
    · rw [pow_one, ← map_natCast (C (σ := Fin S.g) (R := Cp)), mul_comm, coeff_C_mul, coeff_X]
      simp
    · intro k _ hk
      rw [← map_natCast (C (σ := Fin S.g) (R := Cp)), mul_comm, coeff_C_mul, coeff_X_pow]
      rw [if_neg]
      · simp
      · intro h
        apply hk
        have := congrArg (fun f => f i) h
        simpa using this.symm
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by have := (Fact.out : p.Prime).one_lt; omega))
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← map_natCast (C (σ := Fin S.g) (R := Cp)), mul_comm, coeff_C_mul, coeff_X_pow]
    rw [if_neg]
    · simp
    · intro h
      have := congrArg (fun f => f j) h
      simp [hij] at this

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
