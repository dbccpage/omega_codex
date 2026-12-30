module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Transcendence
public import Gln.AbcConjecture.NumberFields.Preliminaries.Algebra.LinearNormalization
public import Gln.AbcConjecture.NumberFields.Preliminaries.Analysis.JacobianIndependent
public import Gln.AbcConjecture.NumberFields.ThetaHeights.FrameJacobianBounds.LowerBound
public import Gln.AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

def modularRingC (g M : ℕ) : Subalgebra ℂ (BaseRing g) := Algebra.adjoin ℂ (modularRing g M : Set (BaseRing g))

structure ThetaNormalization (g M : ℕ) where
  coeff : BaseIndex g → Characteristic g M → ℚ
  algebraicIndependent : AlgebraicIndependent ℂ fun i => ∑ a, (coeff i a : ℂ) • thetaNull (g := g) M a
  integral : ∀ a, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (BaseIndex g) ℂ), 0 < m ∧ (∀ i, (Q i).IsHomogeneous i) ∧
    thetaNull M a ^ m + ∑ i ∈ Finset.range m,
      MvPolynomial.aeval (fun i => ∑ b, (coeff i b : ℂ) • thetaNull (g := g) M b) (Q (m - i)) * thetaNull M a ^ i = 0

def ThetaNormalization.form {M : ℕ} (N : ThetaNormalization g M) (i : BaseIndex g) : BaseRing g :=
  ∑ a, (N.coeff i a : ℂ) • thetaNull M a

private theorem isFormOfDegree_aeval {σ : Type*} (y : σ → BaseRing g) (hy : ∀ i, IsFormOfDegree 1 (y i))
    {P : MvPolynomial σ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) : IsFormOfDegree k (MvPolynomial.aeval y P) := by
  classical
  have hpow : ∀ i (e : ℕ), IsFormOfDegree e (y i ^ e) := by
    intro i e
    induction e with
    | zero => simpa using isFormOfDegree_algebraMap (g := g) 1
    | succ e ih => rw [pow_succ]; exact ih.mul (hy i)
  have hprod : ∀ (m : σ →₀ ℕ) (s : Finset σ), IsFormOfDegree (∑ i ∈ s, m i) (∏ i ∈ s, y i ^ m i) := by
    intro m s
    induction s using Finset.induction_on with
    | empty => simpa using isFormOfDegree_algebraMap (g := g) 1
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact (hpow a (m a)).mul ih
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_induction _ (IsFormOfDegree k) (fun _ _ ha hb => ha.add hb) (isFormOfDegree_zero k) ?_
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have h := (isFormOfDegree_algebraMap (g := g) (P.coeff m)).mul (hprod m m.support)
  rwa [zero_add, ← hP.degree_eq_sum_deg_support hm] at h

private theorem aeval_homogeneousComponent_thetaNull (M : ℕ) (P : MvPolynomial (Characteristic g M) ℂ)
    (hP : MvPolynomial.aeval (thetaNull (g := g) M) P = 0) (k : ℕ) :
    MvPolynomial.aeval (thetaNull (g := g) M) (MvPolynomial.homogeneousComponent k P) = 0 := by
  have hG : ∀ d, IsFormOfDegree d (MvPolynomial.aeval (thetaNull (g := g) M)
      (MvPolynomial.homogeneousComponent d P)) := fun d =>
    isFormOfDegree_aeval _ (isFormOfDegree_thetaNull M) (MvPolynomial.homogeneousComponent_isHomogeneous d P)
  have hs : ∑ d ∈ Finset.range (P.totalDegree + 1),
      MvPolynomial.aeval (thetaNull (g := g) M) (MvPolynomial.homogeneousComponent d P) = 0 := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hP]
  rcases lt_or_ge k (P.totalDegree + 1) with hk | hk
  · exact eq_zero_of_sum_isFormOfDegree hG hs k hk
  · rw [MvPolynomial.homogeneousComponent_eq_zero k P (by omega), map_zero]

private theorem card_le_of_monic {A J ι : Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Fintype ι]
    (y : J → A) {r : ℕ} (w : Fin r → A) (hw : ∀ i, w i ∈ Algebra.adjoin ℂ (Set.range y))
    (hint : ∀ j, ∃ (m : ℕ) (Q : ℕ → MvPolynomial (Fin r) ℂ),
      y j ^ m + ∑ i ∈ Finset.range m, MvPolynomial.aeval w (Q (m - i)) * y j ^ i = 0)
    (f : ι → J) (hf : AlgebraicIndependent ℂ fun s => y (f s)) : Fintype.card ι ≤ r := by
  classical
  set T := Algebra.adjoin ℂ (Set.range y)
  let y' : J → T := fun j => ⟨y j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let w' : Fin r → T := fun i => ⟨w i, hw i⟩
  let R := Algebra.adjoin ℂ (Set.range w')
  have hval : ∀ P, ((MvPolynomial.aeval w' P : T) : A) = MvPolynomial.aeval w P := fun P =>
    MvPolynomial.comp_aeval_apply (f := w') T.val P
  have hmem : ∀ P : MvPolynomial (Fin r) ℂ, MvPolynomial.aeval w' P ∈ R := fun P => by
    show _ ∈ Algebra.adjoin ℂ (Set.range w')
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have hyint : ∀ j, IsIntegral R (y' j) := by
    intro j
    obtain ⟨m, Q, hQ⟩ := hint j
    refine ⟨Polynomial.X ^ m + ∑ i : Fin m,
      Polynomial.C (⟨MvPolynomial.aeval w' (Q (m - i)), hmem _⟩ : R) * Polynomial.X ^ (i : ℕ),
      Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
    apply Subtype.val_injective
    rw [show ((0 : T) : A) = 0 from rfl, ← hQ, ← Fin.sum_univ_eq_sum_range (fun i => MvPolynomial.aeval w (Q (m - i)) * y j ^ i)]
    simp [Polynomial.eval₂_finsetSum, y', hval]
  have hall : Algebra.IsIntegral R T := by
    constructor
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact hyint j
    | algebraMap c =>
      show IsIntegral R (algebraMap ℂ T c)
      rw [IsScalarTower.algebraMap_apply ℂ R T]
      exact isIntegral_algebraMap
    | add x z hx hz ihx ihz => exact ihx.add ihz
    | mul x z hx hz ihx ihz => exact ihx.mul ihz
  have : Algebra.IsAlgebraic R T := Algebra.IsIntegral.isAlgebraic
  have h1 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w')
  have h2 : Cardinal.mk (Set.range w') ≤ Cardinal.mk (Fin r) := Cardinal.mk_range_le
  have h3 := (AlgebraicIndependent.of_comp T.val (x := fun s => y' (f s)) hf).cardinalMk_le_trdeg
  have h4 := h3.trans (h1.trans h2)
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_fin] at h4
  exact_mod_cast h4

private theorem exists_frame_algebraicIndependent_of_levelGood {M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    ∃ f : Frame g M, AlgebraicIndependent ℂ fun s => thetaNull (g := g) M (f s) := by
  obtain ⟨K, -, hlow⟩ := exists_exp_le_norm_frameJacobian_of_analyticGood g hL.pos_c
  obtain ⟨C, hC, hCτ⟩ := hlow M hL.pos hL.analyticGood
  obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
  obtain ⟨Γ, hΓ⟩ := hL.reducesTo le_rfl _ ht
  have hpos := (mul_pos hC (Real.exp_pos _)).trans_le (hCτ _ hΓ)
  obtain ⟨f, hf⟩ : ∃ f, frameJacobian M (Γ.act (siegelMatrix t)) f ≠ 0 := by
    by_contra! H
    have h0 : frameJacobian M (Γ.act (siegelMatrix t)) = 0 := funext H
    rw [h0, norm_zero] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨x, hx, hx1⟩ := exists_baseOpen hΓ.1 1
  have hform : frameForm M f ≠ 0 := by
    intro h0
    have h := frameForm_apply M f x
    rw [h0, hx, hx1, one_pow, one_mul] at h
    exact hf (h.symm.trans rfl)
  have hjac : smoothRing.jacobian (fun s => thetaNull (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hform
    rw [frameForm, modularJacobian, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (baseOpen g : Set (BaseIndex g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_setOf_siegel hx hy ha hb hab
  exact ⟨f, smoothRing.algebraicIndependent_of_jacobian_ne_zero hconv.isPreconnected hjac⟩

theorem nonempty_thetaNormalization_of_levelGood {M : ℕ} {c : ℝ} (hL : LevelGood g c M) :
    Nonempty (ThetaNormalization g M) := by
  classical
  have htr := modularTranscendence_of_levelGood hL
  obtain ⟨f, hf⟩ := exists_frame_algebraicIndependent_of_levelGood hL
  obtain ⟨r, l, hind, hint⟩ :=
    exists_linear_noetherNormalization (thetaNull (g := g) M) (aeval_homogeneousComponent_thetaNull M)
  have hle : r ≤ Fintype.card (BaseIndex g) := by
    have hmem : ∀ i, ∑ a, (l i a : ℂ) • thetaNull (g := g) M a ∈ modularRing g M := fun i =>
      Subalgebra.sum_mem _ fun a _ => by
        rw [Rat.cast_smul_eq_qsmul ℂ]
        exact Subalgebra.smul_mem _ (thetaNull_mem_modularRing M a) _
    let v : Fin r → modularRing g M := fun i => ⟨_, hmem i⟩
    have hq : AlgebraicIndependent ℚ v :=
      AlgebraicIndependent.of_comp (modularRing g M).val
        (hind.restrictScalars (K := ℂ) (algebraMap ℚ ℂ).injective)
    have h1 := hq.cardinalMk_le_trdeg.trans htr
    rw [Cardinal.mk_fintype, Fintype.card_fin] at h1
    exact_mod_cast h1
  have hge : Fintype.card (BaseIndex g) ≤ r := by
    refine card_le_of_monic (thetaNull (g := g) M) (fun i => ∑ j, (l i j : ℂ) • thetaNull (g := g) M j)
      (fun i => ?_) (fun j => ?_) f hf
    · exact Subalgebra.sum_mem _ fun a _ =>
        Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _
    · obtain ⟨m, Q, -, -, hQ⟩ := hint j
      exact ⟨m, Q, hQ⟩
  have hr : Fintype.card (BaseIndex g) = Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    omega
  let e : BaseIndex g ≃ Fin r := Fintype.equivOfCardEq hr
  refine ⟨⟨fun i a => l (e i) a, hind.comp e e.injective, fun a => ?_⟩⟩
  obtain ⟨m, Q, hm, hQ, hQe⟩ := hint a
  refine ⟨m, fun i => MvPolynomial.rename e.symm (Q i), hm, fun i => (hQ i).rename_isHomogeneous, ?_⟩
  rw [← hQe]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [MvPolynomial.aeval_rename, Function.comp_def, Equiv.apply_symm_apply]

theorem exists_thetaNormalization (h : ExactReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    Nonempty (ThetaNormalization g M) := by
  obtain ⟨c, M₀, hM₀⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hM0 h4 => nonempty_thetaNormalization_of_levelGood (hM₀ M hM hM0 h4)⟩

end AbcNumberFields.ThetaHeights
