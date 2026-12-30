import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.CyclicIdentity
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.Basic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.InnerNilpotentPart.DerivativeBasics.FreeGroupCocycles

namespace AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.FirstOrderJetsCompleteCurves

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {B : ClosedSurfaceGroupGalois.L0.BaseAtEveryPrime p} (c : ClosedSurfaceGroupGalois.L0.CapAtEveryPrime p B)

theorem cuspGenerator_mem_cuspNormalSubgroup_atEveryPrime (i : Fin c.n) : c.x i ∈ (ClosedNormalSubgroupData.N : Subgroup c.F) :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨i, rfl⟩)

theorem mem_homsKillingCusps_of_one_cusp_atEveryPrime (h1 : c.n = 1) {φ : (⊤ : Subgroup c.F) → ℂ_[p]} (hφ : isContinuousHomToCp p ⊤ φ) : φ ∈ HomsKillingCusps p ⊤ := by
  let f : c.F → ℂ_[p] := fun y => φ ⟨y, trivial⟩
  have hf : ∀ u v, f (u * v) = f u + f v := fun u v => hφ.2 ⟨u, trivial⟩ ⟨v, trivial⟩
  let g : c.F →* Multiplicative ℂ_[p] := MonoidHom.mk' (fun y => Multiplicative.ofAdd (f y)) fun u v => by
    rw [hf, ofAdd_add]
  have hx := sum_commutator_cocycle_add_sum_cusp_eq_zero c.α c.β c.x h1 c.hyp.2.1.2.2.1 f (fun _ _ => 0) (by simpa using hf) (by simp)
  have hS : ClosedSurfaceGroupGalois.Up.L0.Rad c.x ≤ g.ker := Subgroup.topologicalClosure_minimal _
    (Subgroup.normalClosure_le_normal (by
      rintro _ ⟨i, rfl⟩
      have : Subsingleton (Fin c.n) := by rw [h1]; infer_instance
      rw [Fintype.sum_subsingleton _ i] at hx
      have h0 : f (c.x i) = 0 := by simpa using hx
      exact h0))
    (isClosed_eq (f := f) (g := fun _ => 0) (hφ.1.comp (continuous_id.subtype_mk _)) continuous_const)
  exact ⟨hφ, fun r hr => hS hr⟩

theorem senOperatorCyclicRelation_of_prime_atEveryPrime (p : ℕ) [Fact p.Prime] : SenOperatorCyclicRelationAtEveryPrime p := by
  intro B c T hT hO
  have hC := DepthThreeHypothesesOverSubgroupAtEveryPrime.cappedGroupContext_holds p B c
  have hV : (⊤ : Subgroup c.F).Normal := inferInstance
  have hVo : IsOpen ((⊤ : Subgroup c.F) : Set c.F) := isOpen_univ
  have hB := basicProperties_derivative_of_prime_atEveryPrime p B c T hT ⊤ ⟨hV, hVo, le_top⟩
  let X : ((⊤ : Subgroup c.F) → ℂ_[p]) → c.F → ℂ_[p] := xt p ⊤ 1
  have hX : ∀ φ (y : c.F), X φ y = φ ⟨y, trivial⟩ := fun φ y => xt_one_apply_coe φ ⟨y, trivial⟩
  have hXP : ∀ φ ∈ HomsKillingCusps p ⊤, X φ ∈ Pol p ⊤ 2 := fun φ hφ => (hB.ext φ hφ).1
  have hXm : ∀ φ ∈ HomsKillingCusps p ⊤, ∀ u v, X φ (u * v) = X φ u + X φ v := fun φ hφ u v => by
    rw [hX, hX, hX]; exact hφ.1.2 ⟨u, trivial⟩ ⟨v, trivial⟩
  have hXN : ∀ φ ∈ HomsKillingCusps p ⊤, ∀ r ∈ (ClosedNormalSubgroupData.N : Subgroup c.F), X φ r = 0 := fun φ hφ r hr => by
    rw [hX]; exact hφ.2 _ hr
  have cst : ∀ (j : ℕ) (a : ℂ_[p]), (fun _ : c.F => a) ∈ Pol p ⊤ (j + 1) := fun j a =>
    mem_polynomial_succ_of_differences continuous_const fun v _ => by
      simp only [sub_self]
      exact (polynomialFunctionSubmodule p (⊤ : Subgroup c.F) j).zero_mem
  refine ⟨fun φ hφ => mem_homsKillingCusps_of_one_cusp_atEveryPrime c hO.1 hφ, fun n φ ψ h => ?_, fun φ hφ ψ hψ κ hκ f1 f2 b1 b2 => ?_⟩
  · obtain ⟨f, hf, f1, e⟩ := exists_continuous_coboundary_eq_cocycle_atEveryPrime hC (fun u v => ∑ i, X (φ i) u * X (ψ i) v)
      (fun v => continuous_finsetSum _ fun i _ => (hXP _ (h i).1).1.mul continuous_const)
      (fun u => continuous_finsetSum _ fun i _ => continuous_const.mul (hXP _ (h i).2).1)
      (fun u => by simp [fun i => hXN _ (h i).2 1 (one_mem _)]) fun u v w => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [hXm _ (h i).1, hXm _ (h i).2]; ring
    refine ⟨f, mem_polynomial_succ_of_differences hf fun v _ => ?_, f1, fun u v => by simpa only [hX] using e u v⟩
    convert (show _ ∈ Pol p ⊤ 2 from (polynomialFunctionSubmodule p ⊤ 2).add_mem (cst 1 (f v))
      (Submodule.sum_mem _ fun i (_ : i ∈ Finset.univ) => (polynomialFunctionSubmodule p ⊤ 2).smul_mem (X (φ i) v) (hXP _ (h i).2))) using 1
    funext z
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e v z
  have h0 := ew_le_homSubmodule 0 hφ
  have h1 := ew_le_homSubmodule 0 hψ
  have h2 := ew_le_homSubmodule 1 hκ
  have e1 : ∀ u v, f1 (u * v) = f1 u + f1 v + X φ u * X ψ v := fun u v => by
    have := b1.2.2 ⟨u, trivial⟩ ⟨v, trivial⟩
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at this
    rw [hX, hX]; linear_combination this
  have e2 : ∀ u v, f2 (u * v) = f2 u + f2 v + X ψ u * X κ v := fun u v => by
    have := b2.2.2 ⟨u, trivial⟩ ⟨v, trivial⟩
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at this
    rw [hX, hX]; linear_combination this
  obtain ⟨f, hf, hf1, e⟩ := exists_continuous_coboundary_eq_cocycle_atEveryPrime hC (fun u v => X φ u * f2 v + f1 u * X κ v)
    (fun v => ((hXP _ h0).1.mul continuous_const).add (b1.1.1.mul continuous_const))
    (fun u => (continuous_const.mul b2.1.1).add (continuous_const.mul (hXP _ h2).1))
    (fun u => by simp [b2.2.1, hXN _ h2 1 (one_mem _)]) fun u v w => by
      rw [hXm _ h0, hXm _ h2, e1, e2]; ring
  have hP : f ∈ Pol p ⊤ 4 := mem_polynomial_succ_of_differences hf fun v _ => by
    convert (show _ ∈ Pol p ⊤ 3 from (polynomialFunctionSubmodule p ⊤ 3).add_mem (cst 2 (f v)) ((polynomialFunctionSubmodule p ⊤ 3).add_mem
      ((polynomialFunctionSubmodule p ⊤ 3).smul_mem (X φ v) b2.1) ((polynomialFunctionSubmodule p ⊤ 3).smul_mem (f1 v) (hB.mono 2 (hXP _ h2))))) using 1
    funext z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e v z
  have Fn' : ∀ {j : ℕ} {f : c.F → ℂ_[p]}, f ∈ Pol p ⊤ j → f ∈ Fn p (ac p c.ρ) := fun h => finiteFunction_of_mem_polynomial_atEveryPrime hC hT hV hVo h
  have key := derivative_leibniz_on_stable_sets_atEveryPrime hC.1.1 hT (· * ·) (fun σ y z => (inertiaAction_map_mul σ y z).symm) (S1 := Set.univ) (S2 := Set.univ)
    (H := ⊤) isOpen_univ (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (ι := Fin 2) (a := ![X φ, f1])
    (g := ![f2, X κ]) (Fin.forall_fin_two.2 ⟨Fn' (hXP _ h0), Fn' b1.1⟩)
    (Fin.forall_fin_two.2 ⟨Fn' b2.1, Fn' (hXP _ h2)⟩) (Fn' hP) (Fn' hP) (Fn' hP)
    fun y _ z _ => by simpa using e y z
  have t0 : T (X φ) = 0 := by simpa using senOperator_xt_one_of_mem_ew_atEveryPrime hC hT hV hVo hφ
  have t1 : T (X κ) = X κ := by simpa using senOperator_xt_one_of_mem_ew_atEveryPrime hC hT hV hVo hκ
  have n1 : ∀ u v, T f1 (u * v) = T f1 u + T f1 v := fun u v => by
    simpa using (hB.hom 0 0 1 _ _ f1 (by simpa using hφ) (by simpa using hψ) b1).2 ⟨u, trivial⟩ ⟨v, trivial⟩
  have hr := sum_commutator_cocycle_add_sum_cusp_eq_zero c.α c.β c.x hO.1 c.hyp.2.1.2.2.1 (fun y => T f y - f y)
    (fun u v => X φ u * (T f2 v - f2 v) + T f1 u * X κ v) (fun u v => by
      have k := key u trivial v trivial
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, t0, t1, Pi.zero_apply] at k
      linear_combination k - e u v) fun u u' v => by rw [hXm _ h0, n1]; ring
  have hx : ∀ i, T f (c.x i) - f (c.x i) = 0 := fun i => sub_eq_zero.2
    (derivative_apply_cusp_atEveryPrime hC.1.1 hC.1.2.1 hC.1.2.2.2.2.1 hT (hO.2 i) (Fn' hP) hf fun n => by
      induction n with
      | zero => simpa using hf1
      | succ n ih =>
        have := e (c.x i ^ n) (c.x i)
        simp only [hXN _ h0 _ (pow_mem (cuspGenerator_mem_cuspNormalSubgroup_atEveryPrime c i) n), hXN _ h2 _ (cuspGenerator_mem_cuspNormalSubgroup_atEveryPrime c i)] at this
        rw [pow_succ]
        push_cast
        linear_combination this + ih)
  simp only [hx, Finset.sum_const_zero, add_zero, hX] at hr
  rw [← hr, om, om, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [taAtEveryPrime, tbAtEveryPrime]
  ring

end

end AbsoluteGrothendieck.InnerNilpotentPart.DerivativeBasics
