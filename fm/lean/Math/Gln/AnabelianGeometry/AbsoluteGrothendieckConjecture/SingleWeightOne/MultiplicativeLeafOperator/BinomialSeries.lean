import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialComposition.Composition

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

noncomputable section

section Ring

variable {K : Type} [CommRing K] {τ : Type}

theorem hasSubst_one_of {Q : MvPowerSeries τ K} [Finite τ] (hQ : constantCoeff Q = 0) :
    HasSubst (fun _ : Fin 1 => Q) :=
  hasSubst_of_constantCoeff_zero fun _ => hQ

theorem mvPowerSeries_subst_one {σ : Type} {a : σ → MvPowerSeries τ K} (ha : HasSubst a) :
    subst a (1 : MvPowerSeries σ K) = 1 := by
  rw [← coe_substAlgHom ha, map_one]

theorem constantCoeff_subst_of_constantCoeff_zero₂ {σ : Type} [Finite τ] {a : σ → MvPowerSeries τ K} (ha : HasSubst a)
    (ha0 : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ K) :
    constantCoeff (subst a f) = constantCoeff f := by
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  have h0 : constantCoeff (f - C (constantCoeff f)) = 0 := by simp
  conv_lhs => rw [e]
  rw [subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha ha0 h0, add_zero,
    constantCoeff_C]

end Ring

section Field

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharZero K]

theorem mvPowerSeries_ext_eval_nat {σ : Type} (Φ Ψ : MvPowerSeries σ (Polynomial K))
    (h : ∀ n : ℕ, MvPowerSeries.map (Polynomial.evalRingHom (n : K)) Φ =
      MvPowerSeries.map (Polynomial.evalRingHom (n : K)) Ψ) : Φ = Ψ := by
  refine MvPowerSeries.ext fun I => ?_
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : K)) Nat.cast_injective
  intro n
  have := congrArg (MvPowerSeries.coeff I) (h n)
  simpa [MvPowerSeries.coeff_map] using this

theorem bin_mul2 (ι : ℤ_[p] →+* K) (c : ℤ_[p]) :
    subst (fun _ : Fin 1 => ((1 + X 0) * (1 + X 1) - 1 : MvPowerSeries (Fin 2) K)) (padicBinomialSeries₂ ι c) =
      subst (fun _ : Fin 1 => (X 0 : MvPowerSeries (Fin 2) K)) (padicBinomialSeries₂ ι c) *
        subst (fun _ : Fin 1 => (X 1 : MvPowerSeries (Fin 2) K)) (padicBinomialSeries₂ ι c) := by
  set q : MvPowerSeries (Fin 2) (Polynomial K) := (1 + X 0) * (1 + X 1) - 1 with hq
  have hq0 : constantCoeff q = 0 := by simp [hq]
  have hs : HasSubst (fun _ : Fin 1 => q) := hasSubst_one_of hq0
  have hs0 : HasSubst (fun _ : Fin 1 => (X 0 : MvPowerSeries (Fin 2) (Polynomial K))) :=
    hasSubst_one_of (by simp)
  have hs1 : HasSubst (fun _ : Fin 1 => (X 1 : MvPowerSeries (Fin 2) (Polynomial K))) :=
    hasSubst_one_of (by simp)
  have key : subst (fun _ : Fin 1 => q) (polyBinomialSeries (Polynomial.X : Polynomial K)) =
      subst (fun _ : Fin 1 => (X 0 : MvPowerSeries (Fin 2) (Polynomial K)))
          (polyBinomialSeries (Polynomial.X : Polynomial K)) *
        subst (fun _ : Fin 1 => (X 1 : MvPowerSeries (Fin 2) (Polynomial K)))
          (polyBinomialSeries (Polynomial.X : Polynomial K)) := by
    apply mvPowerSeries_ext_eval_nat
    intro n
    rw [map_mul, MvPowerSeries.map_subst hs, MvPowerSeries.map_subst hs0,
      MvPowerSeries.map_subst hs1, map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ (n : ℤ_[p]) (by simp), padicBinomialSeries_natCast_eq_pow]
    have hq' : MvPowerSeries.map (Polynomial.evalRingHom (n : K)) q =
        (1 + X 0) * (1 + X 1) - 1 := by simp [hq]
    simp only [hq', map_X]
    have hsK : HasSubst (fun _ : Fin 1 => ((1 + X 0) * (1 + X 1) - 1 : MvPowerSeries (Fin 2) K)) :=
      hasSubst_one_of (by simp)
    have hsK0 : HasSubst (fun _ : Fin 1 => (X 0 : MvPowerSeries (Fin 2) K)) :=
      hasSubst_one_of (by simp)
    have hsK1 : HasSubst (fun _ : Fin 1 => (X 1 : MvPowerSeries (Fin 2) K)) :=
      hasSubst_one_of (by simp)
    rw [subst_pow hsK, subst_pow hsK0, subst_pow hsK1, subst_add hsK, subst_add hsK0,
      subst_add hsK1, subst_X hsK, subst_X hsK0, subst_X hsK1, mvPowerSeries_subst_one hsK,
      mvPowerSeries_subst_one hsK0, mvPowerSeries_subst_one hsK1, ← mul_pow]
    ring
  have := congrArg (MvPowerSeries.map (Polynomial.evalRingHom (ι c))) key
  rw [map_mul, MvPowerSeries.map_subst hs, MvPowerSeries.map_subst hs0,
    MvPowerSeries.map_subst hs1, map_polyBinomialSeries_eq_padicBinomialSeries ι _ _ c (by simp)] at this
  have hq' : MvPowerSeries.map (Polynomial.evalRingHom (ι c)) q = (1 + X 0) * (1 + X 1) - 1 := by
    simp [hq]
  simpa only [hq', map_X] using this

theorem binomialSeries_subst_mul {τ : Type} [Finite τ] (ι : ℤ_[p] →+* K) (c : ℤ_[p])
    {Q1 Q2 : MvPowerSeries τ K} (h1 : constantCoeff Q1 = 0) (h2 : constantCoeff Q2 = 0) :
    subst (fun _ : Fin 1 => (1 + Q1) * (1 + Q2) - 1) (padicBinomialSeries₂ ι c) =
      subst (fun _ : Fin 1 => Q1) (padicBinomialSeries₂ ι c) * subst (fun _ : Fin 1 => Q2) (padicBinomialSeries₂ ι c) := by
  have hQ : HasSubst (fun i : Fin 2 => if i = 0 then Q1 else Q2) :=
    hasSubst_of_constantCoeff_zero fun i => by split_ifs <;> assumption
  have key := congrArg (subst (fun i : Fin 2 => if i = 0 then Q1 else Q2)) (bin_mul2 ι c)
  have hA : HasSubst (fun _ : Fin 1 => ((1 + X 0) * (1 + X 1) - 1 : MvPowerSeries (Fin 2) K)) :=
    hasSubst_one_of (by simp)
  have hA0 : HasSubst (fun _ : Fin 1 => (X 0 : MvPowerSeries (Fin 2) K)) :=
    hasSubst_one_of (by simp)
  have hA1 : HasSubst (fun _ : Fin 1 => (X 1 : MvPowerSeries (Fin 2) K)) :=
    hasSubst_one_of (by simp)
  rw [subst_mul hQ, subst_comp_subst_apply hA hQ, subst_comp_subst_apply hA0 hQ,
    subst_comp_subst_apply hA1 hQ] at key
  have e0 : subst (fun i : Fin 2 => if i = 0 then Q1 else Q2) (X 0 : MvPowerSeries (Fin 2) K) = Q1 := by
    rw [subst_X hQ]; simp
  have e1 : subst (fun i : Fin 2 => if i = 0 then Q1 else Q2) (X 1 : MvPowerSeries (Fin 2) K) = Q2 := by
    rw [subst_X hQ]; simp
  have e2 : subst (fun i : Fin 2 => if i = 0 then Q1 else Q2)
      ((1 + X 0) * (1 + X 1) - 1 : MvPowerSeries (Fin 2) K) = (1 + Q1) * (1 + Q2) - 1 := by
    rw [subst_sub hQ, subst_mul hQ, subst_add hQ, subst_add hQ, e0, e1, mvPowerSeries_subst_one hQ]
  simpa only [e0, e1, e2] using key

theorem bin_prod {τ ι' : Type} [Finite τ] (ι : ℤ_[p] →+* K) (c : ℤ_[p]) (s : Finset ι')
    (Q : ι' → MvPowerSeries τ K) (hQ : ∀ k, constantCoeff (Q k) = 0) :
    subst (fun _ : Fin 1 => (∏ k ∈ s, (1 + Q k)) - 1) (padicBinomialSeries₂ ι c) =
      ∏ k ∈ s, subst (fun _ : Fin 1 => Q k) (padicBinomialSeries₂ ι c) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self]
    rw [show (fun _ : Fin 1 => (0 : MvPowerSeries τ K)) = 0 from rfl,
      subst_zero_eq_C_constantCoeff, constantCoeff_padicBinomialSeries_eq_one]
    simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk, ← ih]
    have h2 : constantCoeff ((∏ k ∈ s, (1 + Q k)) - 1) = 0 := by
      rw [map_sub, map_prod]; simp [hQ]
    have := binomialSeries_subst_mul ι c (hQ k) h2
    rwa [add_sub_cancel] at this

variable {h : ℕ}

def binomialPowerOver (ι : ℤ_[p] →+* K) (i : Fin h) (a : ℤ_[p]) : MvPowerSeries (Fin h) K :=
  subst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin h) K)) (padicBinomialSeries₂ ι a)

theorem hasSubst_const_X (i : Fin h) : HasSubst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin h) K)) :=
  hasSubst_one_of (by simp)

theorem binomialPowerOver_const (ι : ℤ_[p] →+* K) (i : Fin h) (a : ℤ_[p]) :
    constantCoeff (binomialPowerOver ι i a) = 1 := by
  unfold binomialPowerOver
  rw [constantCoeff_subst_of_constantCoeff_zero₂ (hasSubst_const_X i) (fun _ => by simp), constantCoeff_padicBinomialSeries_eq_one]

theorem binomialPowerOver_add (ι : ℤ_[p] →+* K) (i : Fin h) (a b : ℤ_[p]) :
    binomialPowerOver ι i (a + b) = binomialPowerOver ι i a * binomialPowerOver ι i b := by
  unfold binomialPowerOver
  rw [padicBinomialSeries_add_eq_mul, subst_mul (hasSubst_const_X i)]

theorem binomialPowerOver_sum (ι : ℤ_[p] →+* K) (i : Fin h) {ι' : Type} (s : Finset ι') (a : ι' → ℤ_[p]) :
    binomialPowerOver ι i (∑ k ∈ s, a k) = ∏ k ∈ s, binomialPowerOver ι i (a k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    unfold binomialPowerOver
    rw [padicBinomialSeries_zero_eq_one, mvPowerSeries_subst_one (hasSubst_const_X i)]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.prod_insert hk, binomialPowerOver_add, ih]

theorem binomialPowerOver_comp (ι : ℤ_[p] →+* K) (i : Fin h) (a c : ℤ_[p]) :
    subst (fun _ : Fin 1 => binomialPowerOver ι i a - 1) (padicBinomialSeries₂ ι c) = binomialPowerOver ι i (c * a) := by
  have e : binomialPowerOver ι i a - 1 =
      subst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin h) K)) (padicBinomialSeries₂ ι a - 1) := by
    unfold binomialPowerOver
    rw [subst_sub (hasSubst_const_X i), mvPowerSeries_subst_one (hasSubst_const_X i)]
  have hb : HasSubst (fun _ : Fin 1 => (padicBinomialSeries₂ ι a - 1 : MvPowerSeries (Fin 1) K)) :=
    hasSubst_padicBinomialSeries_sub_one ι a
  rw [e, ← subst_comp_subst_apply hb (hasSubst_const_X i), subst_padicBinomialSeries]
  rfl

def matrixSubstSeriesOver (ι : ℤ_[p] →+* K) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (i : Fin h) :
    MvPowerSeries (Fin h) K :=
  (∏ j, binomialPowerOver ι j (A i j)) - 1

theorem matrixSubstSeriesOver_const (ι : ℤ_[p] →+* K) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (i : Fin h) :
    constantCoeff (matrixSubstSeriesOver ι A i) = 0 := by
  unfold matrixSubstSeriesOver
  rw [map_sub, map_prod]
  simp [binomialPowerOver_const]

theorem matrixSubstSeriesOver_hasSubst (ι : ℤ_[p] →+* K) (A : Matrix (Fin h) (Fin h) ℤ_[p]) :
    HasSubst (matrixSubstSeriesOver ι A) :=
  hasSubst_of_constantCoeff_zero (matrixSubstSeriesOver_const ι A)

theorem subst_binomialPowerOver_eq_prod (ι : ℤ_[p] →+* K) (A : Matrix (Fin h) (Fin h) ℤ_[p]) (j : Fin h)
    (b : ℤ_[p]) :
    subst (matrixSubstSeriesOver ι A) (binomialPowerOver ι j b) = ∏ k, binomialPowerOver ι k (b * A j k) := by
  unfold binomialPowerOver
  rw [subst_comp_subst_apply (hasSubst_const_X j) (matrixSubstSeriesOver_hasSubst ι A),
    subst_X (matrixSubstSeriesOver_hasSubst ι A)]
  have e : matrixSubstSeriesOver ι A j = (∏ k, (1 + (binomialPowerOver ι k (A j k) - 1))) - 1 := by
    unfold matrixSubstSeriesOver
    simp
  rw [e, bin_prod ι b _ _ (fun k => by rw [map_sub, binomialPowerOver_const, map_one, sub_self])]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact binomialPowerOver_comp ι k (A j k) b

theorem matrixSubstSeriesOver_comp (ι : ℤ_[p] →+* K) (A B : Matrix (Fin h) (Fin h) ℤ_[p]) (i : Fin h) :
    subst (matrixSubstSeriesOver ι A) (matrixSubstSeriesOver ι B i) = matrixSubstSeriesOver ι (B * A) i := by
  have hs := matrixSubstSeriesOver_hasSubst ι A
  rw [show matrixSubstSeriesOver ι B i = (∏ j, binomialPowerOver ι j (B i j)) - 1 from rfl,
    show matrixSubstSeriesOver ι (B * A) i = (∏ j, binomialPowerOver ι j ((B * A) i j)) - 1 from rfl]
  rw [subst_sub hs, mvPowerSeries_subst_one hs, ← coe_substAlgHom hs, map_prod]
  simp only [coe_substAlgHom hs, subst_binomialPowerOver_eq_prod]
  rw [Finset.prod_comm]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, binomialPowerOver_sum]

end Field

section Zp

variable (p : ℕ) [Fact p.Prime] {h : ℕ}

def galoisSubstSeries (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) (i : Fin h) :
    padicIntMvPowerSeries p h :=
  (∏ j, onePlusXPadicPow p j (a σ i j)) - 1

def galoisSubst (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    padicIntMvPowerSeries p h :=
  subst (galoisSubstSeries p a σ) f

variable {p}

theorem galoisSubst_eq {act : padicInertiaSubgroup p →* (padicRationalSpace p h ≃ₗ[ℚ_[p]] padicRationalSpace p h)} (σ : padicInertiaSubgroup p) :
    latticeActionSubst p act σ = galoisSubst p (latticeActionMatrixEntry p act) σ := rfl

theorem map_padicBinomialPow_eq_subst {K : Type} [CommRing K] (φ : ℤ_[p] →+* K) (i : Fin h) (b : ℤ_[p]) :
    MvPowerSeries.map φ (onePlusXPadicPow p i b) =
      subst (fun _ : Fin 1 => (X i : MvPowerSeries (Fin h) K)) (padicBinomialSeries₂ φ b) := by
  unfold onePlusXPadicPow
  rw [MvPowerSeries.map_subst (hasSubst_one_of (by simp))]
  simp only [map_X]
  congr 1

theorem constantCoeff_padicBinomialPow_eq_one (i : Fin h) (b : ℤ_[p]) : constantCoeff (onePlusXPadicPow p i b) = 1 := by
  unfold onePlusXPadicPow
  rw [constantCoeff_subst_of_constantCoeff_zero₂ (hasSubst_one_of (by simp)) (fun _ => by simp),
    ← coeff_zero_eq_constantCoeff_apply, coeff_padicBinomialSeries]
  simp

theorem galoisSubstSeries_const (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) (i : Fin h) :
    constantCoeff (galoisSubstSeries p a σ i) = 0 := by
  unfold galoisSubstSeries
  rw [map_sub, map_prod]
  simp [constantCoeff_padicBinomialPow_eq_one]

theorem galoisSubstSeries_hasSubst (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) :
    HasSubst (galoisSubstSeries p a σ) :=
  hasSubst_of_constantCoeff_zero (galoisSubstSeries_const a σ)

theorem map_galoisSubstSeries {K : Type} [Field K] [CharZero K] (φ : ℤ_[p] →+* K)
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) (i : Fin h) :
    MvPowerSeries.map φ (galoisSubstSeries p a σ i) = matrixSubstSeriesOver φ (a σ) i := by
  unfold galoisSubstSeries matrixSubstSeriesOver
  rw [map_sub, map_prod, map_one]
  simp only [map_padicBinomialPow_eq_subst]
  rfl

theorem map_galoisSubst_eq_subst {K : Type} [Field K] [CharZero K] (φ : ℤ_[p] →+* K)
    (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    MvPowerSeries.map φ (galoisSubst p a σ f) = subst (matrixSubstSeriesOver φ (a σ)) (MvPowerSeries.map φ f) := by
  unfold galoisSubst
  rw [MvPowerSeries.map_subst (galoisSubstSeries_hasSubst a σ)]
  simp only [map_galoisSubstSeries]

theorem mvPowerSeries_map_injective {K : Type} [CommRing K] {φ : ℤ_[p] →+* K} (hφ : Function.Injective φ) :
    Function.Injective (MvPowerSeries.map (σ := Fin h) φ) := by
  intro f g hfg
  ext I
  apply hφ
  rw [← coeff_map, ← coeff_map, hfg]

theorem galoisSubst_mul (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) {σ τ : padicInertiaSubgroup p}
    (hστ : a (σ * τ) = a τ * a σ) (f : padicIntMvPowerSeries p h) :
    galoisSubst p a (σ * τ) f = galoisSubst p a σ (galoisSubst p a τ f) := by
  apply mvPowerSeries_map_injective (φ := (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p])) (fun _ _ h => Subtype.ext h)
  rw [map_galoisSubst_eq_subst, map_galoisSubst_eq_subst, map_galoisSubst_eq_subst,
    subst_comp_subst_apply (matrixSubstSeriesOver_hasSubst _ _) (matrixSubstSeriesOver_hasSubst _ _)]
  congr 1
  funext i
  rw [matrixSubstSeriesOver_comp, hστ]

theorem galoisSubst_ringHom (a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) :
    (galoisSubst p a σ : padicIntMvPowerSeries p h → padicIntMvPowerSeries p h) = substAlgHom (R := ℤ_[p]) (galoisSubstSeries_hasSubst a σ) :=
  (coe_substAlgHom (galoisSubstSeries_hasSubst a σ)).symm

end Zp

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
