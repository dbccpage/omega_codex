import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.NonCyclotomicExample.MovingRootOfP
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.SenData.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.BinomialSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.PointLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action

noncomputable section

open Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

namespace AbsoluteGrothendieck.SenDataFromTilt.Inst

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

open Classical in
def pthRootsOfP : Finset (PadicAlgCl p) := (X ^ p - C (p : PadicAlgCl p)).roots.toFinset

theorem mem_pthRootsOfP_iff (x : PadicAlgCl p) :
    x ∈ (pthRootsOfP : Finset (PadicAlgCl p)) ↔ x ^ p = (p : PadicAlgCl p) := by
  classical
  rw [pthRootsOfP, Multiset.mem_toFinset, mem_roots (X_pow_sub_C_ne_zero hp.out.pos _), IsRoot.def,
    eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]

theorem pthRootsOfP_map (σ : padicAbsGaloisGroup p) (x : PadicAlgCl p)
    (hx : x ∈ (pthRootsOfP : Finset (PadicAlgCl p))) : σ x ∈ (pthRootsOfP : Finset (PadicAlgCl p)) := by
  rw [mem_pthRootsOfP_iff] at hx ⊢
  rw [← map_pow, hx, map_natCast]

variable (p) in
def cardPthRootsOfP : ℕ := (pthRootsOfP (p := p)).card

variable (p) in
def pthRootsOfPEquiv : Fin (cardPthRootsOfP p) ≃ (pthRootsOfP (p := p)) := (pthRootsOfP (p := p)).equivFin.symm

theorem pthRootsOfPEquiv_inj {i j : Fin (cardPthRootsOfP p)}
    (h : (pthRootsOfPEquiv p j : PadicAlgCl p) = pthRootsOfPEquiv p i) : j = i :=
  (pthRootsOfPEquiv p).injective (Subtype.ext h)

variable (p) in
open Classical in
def rootPermutationMatrix (σ : padicInertiaSubgroup p) : Matrix (Fin (cardPthRootsOfP p)) (Fin (cardPthRootsOfP p)) (padicIntSeries p) :=
  Matrix.of fun i j =>
    if (σ : padicAbsGaloisGroup p) (pthRootsOfPEquiv p j : PadicAlgCl p) = (pthRootsOfPEquiv p i : PadicAlgCl p) then 1 else 0

theorem rootPermutationMatrix_eq_one (σ : padicInertiaSubgroup p)
    (hσ : ∀ x ∈ (pthRootsOfP : Finset (PadicAlgCl p)), (σ : padicAbsGaloisGroup p) x = x) : rootPermutationMatrix p σ = 1 := by
  refine Matrix.ext fun i j => ?_
  rw [rootPermutationMatrix, Matrix.of_apply, hσ _ (pthRootsOfPEquiv p j).2]
  by_cases h : i = j
  · subst h; simp
  · have h' : (pthRootsOfPEquiv p j : PadicAlgCl p) ≠ pthRootsOfPEquiv p i := fun h'' => h (pthRootsOfPEquiv_inj h'').symm
    simp [Matrix.one_apply_ne h, h']

theorem rootPermutationMatrix_one : rootPermutationMatrix p 1 = 1 :=
  rootPermutationMatrix_eq_one 1 fun x _ => by simp

theorem rootPermutationMatrix_mul (σ τ : padicInertiaSubgroup p) : rootPermutationMatrix p (σ * τ) = rootPermutationMatrix p σ * rootPermutationMatrix p τ := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  have hy := pthRootsOfP_map (τ : padicAbsGaloisGroup p) _ (pthRootsOfPEquiv p j).2
  rw [Finset.sum_eq_single ((pthRootsOfPEquiv p).symm ⟨_, hy⟩)]
  · simp only [rootPermutationMatrix, Matrix.of_apply, Equiv.apply_symm_apply, if_true, mul_one,
      Subgroup.coe_mul, AlgEquiv.mul_apply]
    rw [Equiv.apply_symm_apply]
    rfl
  · intro k _ hk
    have hne : ¬ ((τ : padicAbsGaloisGroup p) (pthRootsOfPEquiv p j) = pthRootsOfPEquiv p k) := by
      intro h
      apply hk
      have he : pthRootsOfPEquiv p k = ⟨_, hy⟩ := Subtype.ext h.symm
      rw [← he, Equiv.symm_apply_apply]
    simp only [rootPermutationMatrix, Matrix.of_apply, hne, if_false, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem binomialSubstPadicInt_ite_one_zero (a : ℤ_[p]) (c : Prop) [Decidable c] :
    binomialSubstPadicInt p a (if c then 1 else 0) = if c then 1 else 0 := by
  have h := AbsoluteGrothendieck.SenOperatorRankOne.Inst.hasSubst_binomialSeries_sub_one (p := p) a
  unfold binomialSubstPadicInt
  split_ifs
  · rw [← MvPowerSeries.substAlgHom_apply h, map_one]
  · rw [← MvPowerSeries.substAlgHom_apply h, map_zero]

theorem rootPermutationMatrix_map_sub (a : ℤ_[p]) (τ : padicInertiaSubgroup p) :
    (rootPermutationMatrix p τ).map (binomialSubstPadicInt p a) = rootPermutationMatrix p τ := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, rootPermutationMatrix, Matrix.of_apply]
  rw [binomialSubstPadicInt_ite_one_zero]

variable (p) in
def pthRootsOfPField : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] ((pthRootsOfP (p := p) : Finset (PadicAlgCl p)) : Set (PadicAlgCl p))

instance pthRootsOfPField_fd : FiniteDimensional ℚ_[p] (pthRootsOfPField p) :=
  IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

variable (p) in
def pthRootsFixingSubgroup : Subgroup (padicInertiaSubgroup p) := (pthRootsOfPField p).fixingSubgroup.comap (padicInertiaSubgroup p).subtype

theorem pthRootsFixingSubgroup_open : IsOpen (pthRootsFixingSubgroup p : Set (padicInertiaSubgroup p)) := by
  rw [pthRootsFixingSubgroup, Subgroup.coe_comap]
  exact (IntermediateField.fixingSubgroup_isOpen (pthRootsOfPField p)).preimage continuous_subtype_val

theorem rootPermutationMatrix_fix (σ : padicInertiaSubgroup p) (hσ : σ ∈ pthRootsFixingSubgroup p) : rootPermutationMatrix p σ = 1 := by
  apply rootPermutationMatrix_eq_one
  intro x hx
  have h1 := Subgroup.mem_comap.1 hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at h1
  exact h1 x (IntermediateField.subset_adjoin _ _ hx)

theorem cocycleFibre_rootPermutationMatrix_eq_one (σ : padicInertiaSubgroup p) (hσ : σ ∈ pthRootsFixingSubgroup p) (ζ : ℂ_[p]) (a : ℤ_[p]) :
    cocycleFibre p (fun _ => rootPermutationMatrix p σ) ζ a = 1 := by
  ext i j
  simp only [cocycleFibre, Matrix.map_apply, rootPermutationMatrix_fix σ hσ]
  rw [AbsoluteGrothendieck.SenOperatorRankOne.A.padicSeriesEval_eq, ← AbsoluteGrothendieck.SenOperatorRankOne.A.evC_one_apply]

theorem V'_fix (σ : padicInertiaSubgroup p) (hσ : σ ∈ pthRootsFixingSubgroup p) (ζ : ℂ_[p]) (a : ℤ_[p]) :
    cocycleDerivFibre p (fun _ => rootPermutationMatrix p σ) ζ a = 0 := by
  ext i j
  simp only [cocycleDerivFibre, Matrix.map_apply, rootPermutationMatrix_fix σ hσ, Matrix.zero_apply]
  rw [AbsoluteGrothendieck.SenOperatorRankOne.A.padicSeriesEval_eq, AbsoluteGrothendieck.SenOperatorRankOne.A.map_pderiv_padicIntSeries, AbsoluteGrothendieck.SenOperatorRankOne.A.pderiv_one_apply]
  simp [seriesEvalCp]

theorem matrix_one_map_inertia_smul (σ : padicInertiaSubgroup p) {n : Type} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℂ_[p]).map (fun x => σ • x) = 1 := by
  apply Matrix.map_one
  · exact smul_zero (σ : padicAbsGaloisGroup p)
  · exact smul_one (σ : padicAbsGaloisGroup p)

theorem isSenGaloisData_rootPermutationMatrix : isSenGaloisData p (cardPthRootsOfP p) ⊤ (rootPermutationMatrix p) := by
  refine ⟨by simp, rootPermutationMatrix_one, ?_, ?_, ?_⟩
  · intro σ _ τ _
    rw [rootPermutationMatrix_mul, rootPermutationMatrix_map_sub]
  · intro k
    filter_upwards [pthRootsFixingSubgroup_open.mem_nhds (one_mem (pthRootsFixingSubgroup p))] with σ hσ _ i j
    rw [rootPermutationMatrix_fix σ hσ, sub_self]
    exact zero_mem _
  · intro n ζ _
    refine ⟨pthRootsFixingSubgroup p ⊓ AbsoluteGrothendieck.SenOperatorRankOne.A.chiCongruenceSubgroup p n, ?_, le_top, fun σ hσ => hσ.2,
      ⟨1, fun _ => 0, isUnit_one, fun _ => zero_le_one, ?_⟩, 1,
      Sum.elim (fun _ => 0) (fun _ => 1), isUnit_one, ?_⟩
    · rw [Subgroup.coe_inf]
      exact pthRootsFixingSubgroup_open.inter (AbsoluteGrothendieck.SenOperatorRankOne.A.gam_open p n)
    · intro σ hσ
      rw [matrix_one_map_inertia_smul, mul_one, one_mul, senCocycleFibre, cocycleFibre_rootPermutationMatrix_eq_one σ hσ.1]
      simp
    · intro σ hσ
      rw [matrix_one_map_inertia_smul, mul_one, one_mul, senCocycleJetMatrix, cocycleFirstJetAction, cocycleFibre_rootPermutationMatrix_eq_one σ hσ.1,
        V'_fix σ hσ.1]
      ext (i | i) (j | j) <;> simp [Matrix.one_apply, Matrix.diagonal_apply]

theorem rootPermutationMatrix_not_factor_through_cyclotomic (hp3 : 3 ≤ p) : ∃ σ : padicInertiaSubgroup p, inertiaCyclotomicCharVal p σ = 1 ∧ rootPermutationMatrix p σ ≠ 1 := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) hp.out.pos
  have hπ : (a : ℂ_[p]) ^ p = p := by
    rw [PadicComplex.coe_eq, ← map_pow, ha, map_natCast]
  obtain ⟨σ, hχ, hσ⟩ := exists_cyclotomicChar_eq_one_and_smul_root_ne hp3 (a : ℂ_[p]) hπ
  refine ⟨σ, by rw [inertiaCyclotomicCharVal, hχ, Units.val_one], ?_⟩
  intro hU
  have haR : a ∈ (pthRootsOfP : Finset (PadicAlgCl p)) := (mem_pthRootsOfP_iff a).2 ha
  have hi : (pthRootsOfPEquiv p ((pthRootsOfPEquiv p).symm ⟨a, haR⟩) : PadicAlgCl p) = a := by simp
  have h1 := congrFun (congrFun hU ((pthRootsOfPEquiv p).symm ⟨a, haR⟩)) ((pthRootsOfPEquiv p).symm ⟨a, haR⟩)
  rw [rootPermutationMatrix, Matrix.of_apply, hi, Matrix.one_apply_eq] at h1
  have hfix : (σ : padicAbsGaloisGroup p) a = a := by
    by_contra h
    rw [if_neg h] at h1
    exact zero_ne_one h1
  apply hσ
  show (σ : padicAbsGaloisGroup p) • (a : ℂ_[p]) = a
  rw [padicAbsGalois_smul_coe, hfix]

theorem nonCyclotomicGaloisDataExample_holds : NonCyclotomicGaloisDataExample := by
  intro p _ hp3
  obtain ⟨σ, hχ, hU⟩ := rootPermutationMatrix_not_factor_through_cyclotomic hp3
  exact ⟨cardPthRootsOfP p, rootPermutationMatrix p, isSenGaloisData_rootPermutationMatrix, σ, hχ, hU⟩

end AbsoluteGrothendieck.SenDataFromTilt.Inst
