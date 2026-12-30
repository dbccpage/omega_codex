import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open BaseChangeAndInduction.UnitarityOfLifts (od uu yy U NormalisedDualForm sa sa_spec unitaryNormalisation_unitary f_eq)
variable {K : Fld} [NumberField K]
theorem pole_order_sum_le_of_satake_eq (I : In) (A B : Isob K) (x : CF K) (ux : x.f.Unitary) (hEq : ∀ᶠ v in cofinite, satI A v = satI B v)
    (c : ℝ) (hc : ∀ π ∈ A, 1 ≤ c + yy π) :
    ∑ i : A.toEnumFinset, od (uu i.1.1) x.f ((c : ℂ) + ((yy i.1.1 : ℝ) : ℂ)) ≤
      ∑ m : B.toEnumFinset, od (uu m.1.1) x.f ((c : ℂ) + ((yy m.1.1 : ℝ) : ℂ)) := by
  have hG := I.glob
  have hE := I.exp
  have hP := I.part
  have gU : ∀ A : Isob K, ∀ᶠ w in cofinite, ∀ π ∈ A, ((uu π).loc w).Sph := fun A => by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have G := hEq.and ((gU A).and ((gU B).and (BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG x)))
  have fin := Filter.eventually_cofinite.1 G
  let S : Finset (Pl K) := fin.toFinset
  have hS : ∀ v ∉ S, _ := fun v hv => by
    by_contra h
    exact hv (fin.mem_toFinset.2 h)
  have mA : ∀ i : A.toEnumFinset, i.1.1 ∈ A := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have mB : ∀ i : B.toEnumFinset, i.1.1 ∈ B := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sA : ∀ i : A.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w ((hS w hw).2.1 _ (mA i))).1
  have sB : ∀ i : B.toEnumFinset, RankinSelbergTheory.Sat (uu i.1.1) S (sa hG (U i.1.1)) := fun i w hw =>
    (sa_spec hG (U i.1.1) w ((hS w hw).2.2.1 _ (mB i))).1
  have sX : RankinSelbergTheory.Sat x.f S (sa hG x) := fun w hw => (sa_spec hG x w (hS w hw).2.2.2).1
  let a : A.toEnumFinset → ℂ := fun i => ((yy i.1.1 : ℝ) : ℂ)
  let b : B.toEnumFinset → ℂ := fun m => ((yy m.1.1 : ℝ) : ℂ)
  choose F R dF dR nR nF pR H using fun i : A.toEnumFinset =>
    partial_lFunction_eq_entire_quotient hP (uu i.1.1) x.f S _ _ i.1.1.2 x.2 (unitaryNormalisation_unitary _) ux (sA i) sX ((c : ℂ) + a i)
  choose F' R' dF' dR' nR' nF' pR' H' using fun m : B.toEnumFinset =>
    partial_lFunction_eq_entire_quotient hP (uu m.1.1) x.f S _ _ m.1.1.2 x.2 (unitaryNormalisation_unitary _) ux (sB m) sX ((c : ℂ) + b m)
  let Y : ℝ := (∑ i : A.toEnumFinset, |yy i.1.1|) + ∑ m : B.toEnumFinset, |yy m.1.1|
  have y1 : ∀ i : A.toEnumFinset, |yy i.1.1| ≤ Y := fun i =>
    le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun i : A.toEnumFinset => |yy i.1.1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have y2 : ∀ m : B.toEnumFinset, |yy m.1.1| ≤ Y := fun m =>
    le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.single_le_sum (f := fun i : B.toEnumFinset => |yy i.1.1|) (fun _ _ => abs_nonneg _) (Finset.mem_univ m))
  have Y0 : 0 ≤ Y := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  let x₀ : ℝ := 1 + 2 * Y + |c|
  have h1 : ∀ s : ℂ, x₀ < s.re → ∀ i, 1 < (s + a i).re := fun s hs i => by
    have e1 := abs_le.1 (y1 i)
    have e3 := abs_nonneg c
    simp only [a, Complex.add_re, Complex.ofReal_re]
    simp only [x₀] at hs
    linarith [e1.1]
  have h2 : ∀ s : ℂ, x₀ < s.re → ∀ m, 1 < (s + b m).re := fun s hs m => by
    have e1 := abs_le.1 (y2 m)
    have e3 := abs_nonneg c
    simp only [b, Complex.add_re, Complex.ofReal_re]
    simp only [x₀] at hs
    linarith [e1.1]
  refine sum_order_le_of_quotient_prod_eq F R F' R' a b (c : ℂ) _ _ dF dR dF' dR' (fun i => nF i ?_) nR' x₀ ?_ (fun s hs i => pR i _ (h1 s hs i))
    (fun s hs m => pR' m _ (h2 s hs m)) fun s hs => ?_
  · simp only [a, Complex.add_re, Complex.ofReal_re]
    exact hc _ (mA i)
  · simp only [Complex.ofReal_re, x₀]
    linarith [le_abs_self c]
  · have L := hasProd_prod (s := Finset.univ) fun i _ => H i (s + a i) (h1 s hs i)
    have Rr := hasProd_prod (s := Finset.univ) fun m _ => H' m (s + b m) (h2 s hs m)
    refine HasProd.unique ?_ Rr
    convert L using 1
    funext v
    rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
    congr 1
    have g := hS v.1 v.2
    have e1 := eval_eq_prod_euler_factor hG hE A x v.1 g.2.1 g.2.2.2 s
    have e2 := eval_eq_prod_euler_factor hG hE B x v.1 g.2.2.1 g.2.2.2 s
    rw [g.1] at e1
    exact e2.symm.trans e1
theorem eq_of_unitary_part_eq_of_exponent_eq (m ρ : CF K) (hu : U m = U ρ) (hy : yy m = yy ρ) : m = ρ := by
  let T : ℝ → CF K → CF K := fun y π => cf (π.f.twAbs y) π.2
  have key : ∀ π : CF K, π = T (yy π) (U π) := fun π => Subtype.ext (by
    show (⟨π.rk, π.f⟩ : Σ n : ℕ, Cusp K (Fin n)) = ⟨π.rk, (uu π).twAbs (yy π)⟩
    rw [← f_eq π])
  exact (key m).trans ((by rw [hy, hu] : T (yy m) (U m) = T (yy ρ) (U ρ)).trans (key ρ).symm)
theorem exists_common_member_of_satake_eq (I : In) (A B : Isob K) (h : ∀ᶠ v in cofinite, satI A v = satI B v) (hA : A ≠ 0) : ∃ ρ ∈ A, ρ ∈ B := by
  obtain ⟨ρ, hρ, hmin⟩ := Finset.exists_min_image A.toFinset yy (by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hA
    exact ⟨a, Multiset.mem_toFinset.2 ha⟩)
  have hρ' : ρ ∈ A := Multiset.mem_toFinset.1 hρ
  have O := pole_order_sum_le_of_satake_eq I A B (NormalisedDualForm ρ) (unitaryNormalisation_unitary ρ).dual h (1 - yy ρ) fun π hπ => by
    have := hmin π (Multiset.mem_toFinset.2 hπ)
    linarith
  have idx : (ρ, 0) ∈ A.toEnumFinset := (Multiset.mem_toEnumFinset _ _).2 (Multiset.count_pos.2 hρ')
  have one : od (uu ρ) (NormalisedDualForm ρ).f (((1 - yy ρ : ℝ) : ℂ) + ((yy ρ : ℝ) : ℂ)) = 1 := by
    have e : (((1 - yy ρ : ℝ) : ℂ) + ((yy ρ : ℝ) : ℂ)) = ((1 : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    have := BaseChangeAndInduction.UnitarityOfLifts.poleOrder_one (U ρ) (NormalisedDualForm ρ)
    rw [if_pos (by simp [dualI, U, NormalisedDualForm])] at this
    exact this
  have L := Finset.single_le_sum (f := fun i : A.toEnumFinset => od (uu i.1.1) (NormalisedDualForm ρ).f (((1 - yy ρ : ℝ) : ℂ) + ((yy i.1.1 : ℝ) : ℂ)))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨(ρ, 0), idx⟩ : A.toEnumFinset))
  have pos : (∑ m : B.toEnumFinset, od (uu m.1.1) (NormalisedDualForm ρ).f (((1 - yy ρ : ℝ) : ℂ) + ((yy m.1.1 : ℝ) : ℂ))) ≠ 0 := by
    have : 1 ≤ ∑ i : A.toEnumFinset, od (uu i.1.1) (NormalisedDualForm ρ).f (((1 - yy ρ : ℝ) : ℂ) + ((yy i.1.1 : ℝ) : ℂ)) := by
      refine le_trans (le_of_eq one.symm) L
    omega
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero pos
  have h' : (((1 - yy ρ : ℝ) : ℂ) + ((yy m.1.1 : ℝ) : ℂ)).re = 1 ∧ RankinSelbergTheory.Du (uu m.1.1) (NormalisedDualForm ρ).f (((1 - yy ρ : ℝ) : ℂ) + ((yy m.1.1 : ℝ) : ℂ)).im := by
    by_contra hc
    exact hm (if_neg hc)
  obtain ⟨h1, h2⟩ := h'
  have him : (((1 - yy ρ : ℝ) : ℂ) + ((yy m.1.1 : ℝ) : ℂ)).im = 0 := by simp
  rw [him] at h2
  have e : dualI {U m.1.1} = {NormalisedDualForm ρ} := (BaseChangeAndInduction.UnitarityOfLifts.dual_shift_zero_iff_isobaricDual_eq (U m.1.1) (NormalisedDualForm ρ)).1 h2
  have e' : dualI {U ρ} = {NormalisedDualForm ρ} := by simp [dualI, U, NormalisedDualForm]
  have eU : U m.1.1 = U ρ := by
    have := congrArg dualI (e.trans e'.symm)
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual] at this
    exact Multiset.singleton_inj.1 this
  have ey : yy m.1.1 = yy ρ := by
    simp only [Complex.add_re, Complex.ofReal_re] at h1
    linarith
  exact ⟨ρ, hρ', eq_of_unitary_part_eq_of_exponent_eq m.1.1 ρ eU ey ▸ Multiset.mem_of_mem_toEnumFinset m.2⟩
theorem strongMultiplicityOneNonunitary_holds (I : In) : StrongMultiplicityOneNonunitary := by
  intro k _ A B h
  have add : ∀ (X Y : Isob k) v, satI (X + Y) v = satI X v + satI Y v := fun X Y v => by
    simp only [satI, Multiset.add_bind]
  have e : (A - B) + B = (B - A) + A := by
    have := Multiset.union_comm A B
    rwa [Multiset.union_def, Multiset.union_def] at this
  have h' : ∀ᶠ v in cofinite, satI (A - B) v = satI (B - A) v := h.mono fun v hv => by
    have := congrArg (fun X => satI X v) e
    simp only [add] at this
    rw [hv] at this
    exact add_right_cancel this
  have dis : ∀ ρ, ρ ∈ A - B → ρ ∈ B - A → False := fun ρ h1 h2 => by
    have c1 := Multiset.count_pos.2 h1
    have c2 := Multiset.count_pos.2 h2
    rw [Multiset.count_sub] at c1 c2
    omega
  have z1 : A - B = 0 := by
    by_contra hne
    obtain ⟨ρ, a, b⟩ := exists_common_member_of_satake_eq I _ _ h' hne
    exact dis ρ a b
  have z2 : B - A = 0 := by
    by_contra hne
    obtain ⟨ρ, a, b⟩ := exists_common_member_of_satake_eq I _ _ (h'.mono fun _ e => e.symm) hne
    exact dis ρ b a
  exact le_antisymm (tsub_eq_zero_iff_le.1 z1) (tsub_eq_zero_iff_le.1 z2)
end AutomorphicTensorProduct
