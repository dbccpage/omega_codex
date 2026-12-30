import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.WeightZero
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.ParameterOperations
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Twists
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.EulerProduct
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SatakeInversion
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexParameters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.GlobalFunctionalEquation
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.PoleContradiction
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace ParameterMultisetUniqueness
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open ArchimedeanWhittakerTheory.TemperednessPoleOrders (tn Sim)
theorem paramTensor_comm (X Y : Multiset (ℤ × ℂ)) : tn X Y = tn Y X := by
  have e : ∀ X Y : Multiset (ℤ × ℂ), tn X Y = X.bind fun x => Y.bind fun y => ({x + y} : Multiset (ℤ × ℂ)) := fun X Y => by
    simp only [tn, Multiset.bind_singleton]
  rw [e, e, Multiset.bind_bind]
  simp only [add_comm]
theorem prs_swap (X Y : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) : projectionDatum X Y c = projectionDatum Y X c := by
  show (tn X Y).count c = (tn Y X).count c
  rw [paramTensor_comm]
theorem prs_bind_left {ι : Type} (A : Multiset ι) (F : ι → Multiset (ℤ × ℂ)) (Y : Multiset (ℤ × ℂ)) (c : ℤ × ℂ) :
    projectionDatum (A.bind F) Y c = (A.map fun a => projectionDatum (F a) Y c).sum := by
  simp only [projectionDatum, Multiset.bind_assoc, Multiset.count_bind]
theorem pairCount_le_pairCount_tensor {X Y Z : Multiset (ℤ × ℂ)} (m : ((0 : ℤ), (0 : ℂ)) ∈ Z) (c : ℤ × ℂ) : projectionDatum X Y c ≤ projectionDatum (tn X Z) Y c := by
  obtain ⟨Z', rfl⟩ := Multiset.exists_cons_of_mem m
  have e : tn X (((0 : ℤ), (0 : ℂ)) ::ₘ Z') = X + tn X Z' := by
    have : tn X (((0 : ℤ), (0 : ℂ)) ::ₘ Z') = X.bind fun x => ({x} : Multiset (ℤ × ℂ)) + Z'.map (x + ·) := by
      refine Multiset.bind_congr fun x _ => ?_
      rw [Multiset.map_cons, Multiset.singleton_add]
      congr 1
      exact Prod.ext (by simp) (by simp)
    rw [this, Multiset.bind_add, Multiset.bind_singleton, Multiset.map_id']
    rfl
  rw [e]
  show _ ≤ (tn (X + tn X Z') Y).count c
  have : tn (X + tn X Z') Y = tn X Y + tn (tn X Z') Y := Multiset.add_bind _ _ _
  rw [this, Multiset.count_add]
  exact Nat.le_add_right _ _
theorem sum_swap {ι κ : Type} (s : Finset κ) (A : Multiset ι) (h : ι → κ → ℕ) :
    ∑ w ∈ s, (A.map fun a => h a w).sum = (A.map fun a => ∑ w ∈ s, h a w).sum := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp [Finset.sum_add_distrib, ih]
theorem ord_prod {ι : Type} (A : Multiset ι) (F : ι → ℂ → ℂ) (x : ℂ) (h : ∀ a ∈ A, AnalyticAt ℂ (F a) x) :
    analyticOrderAt (fun s => (A.map fun a => F a s).prod) x = (A.map fun a => analyticOrderAt (F a) x).sum ∧
      AnalyticAt ℂ (fun s => (A.map fun a => F a s).prod) x := by
  induction A using Multiset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero, analyticAt_const]
  | cons a A ih =>
    obtain ⟨i1, i2⟩ := ih fun b m => h b (Multiset.mem_cons_of_mem m)
    have ha := h a (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    refine ⟨?_, ha.mul i2⟩
    rw [← i1]
    exact analyticOrderAt_mul ha i2
theorem ord_shift (f : ℂ → ℂ) (x y : ℂ) : analyticOrderAt (fun s => f (s + y)) x = analyticOrderAt f (x + y) :=
  analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := fun s => s + y) (z₀ := x) (by fun_prop) (by simp)
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
open BaseChangeAndInduction.Ar ArchimedeanWhittakerTheory.TemperednessPoleOrders in
theorem exists_similar_param_snd_eq_zero {τ : Cusp k (Fin (2 * n + 1))} {l : ArithProgressionWeights k} (hw : τ.Wt (l.a n)) (hc : ∀ φ, l.c φ = 0) (φ) :
    ∃ Y, Sim (pE {cfT τ} φ) Y ∧ ((0 : ℤ), (0 : ℂ)) ∈ Y ∧ ∀ y ∈ Y, y.2 = 0 := by
  have val : ∀ φ, isobaricInfinitesimalCharacter {cfT τ} φ =
      Finset.univ.val.map fun i : Fin (2 * n + 1) => ((-(l.st φ * ((n : ℤ) - i)) : ℤ) : ℂ) := fun φ => by
    rw [isobaricInfinitesimalCharacter, Multiset.singleton_bind]
    refine (hw φ).2.trans (Multiset.map_congr rfl fun i _ => ?_)
    simp only [ArithProgressionWeights.a, hc, rhoB]; push_cast; ring
  refine ⟨Finset.univ.val.map fun i : Fin (2 * n + 1) => (2 * -(l.st φ * ((n : ℤ) - i)), 0), ⟨?_, ?_⟩,
    Multiset.mem_map.2 ⟨⟨n, by omega⟩, by simp, by simp⟩, Multiset.forall_mem_map_iff.2 fun i _ => rfl⟩
  · rw [← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, val, pz, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp]; push_cast; ring
  · rw [← infinitesimalCharacter_conjugate_embedding, val, antiholomorphicExponents, Multiset.map_map, l.st_conj]
    conv_lhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    have r : (n : ℤ) - (Fin.revPerm i : Fin _) = -((n : ℤ) - i) := by
      have := i.2
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    simp only [Function.comp, r]; push_cast; ring
end ParameterMultisetUniqueness
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
namespace TateFactorOrders
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct DirichletSeriesPositivity
open ArchimedeanWhittakerTheory.TemperednessPoleOrders (od tn Sim hasOrder_complexTateFactor embeddingParameter_eq_bind_complexParameter infinitesimalCharacter_conjugate_embedding)
open AutomorphicTensorProduct.Sl (complexGammaRatioOrder)
theorem oc_eq_zero_of_fst_ne_zero {x : ℝ} (x0 : 0 < x) (x1 : x < 1 / 2) {y : ℤ × ℂ} (b : |y.2.re| < 1 / 2) (h : y.1 ≠ 0) : complexGammaRatioOrder x y = 0 := by
  have a := abs_lt.1 b
  have l : (1 : ℝ) ≤ |(y.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h
  rw [complexGammaRatioOrder, pole_of_pos, pole_of_pos, sub_zero]
  · simp; linarith
  · simp [BaseChangeAndInduction.Ar.yv]; linarith
theorem oc_zero_eq_ite {x : ℝ} (x0 : 0 < x) (x1 : x < 1 / 2) {z : ℂ} (b : |z.re| < 1 / 2) : complexGammaRatioOrder x (0, z) = if z = -x then 1 else 0 := by
  have a := abs_lt.1 b
  rw [complexGammaRatioOrder, pole_of_pos (y := 1 - _ - _ + _) (by simp; linarith), sub_zero]
  simp only [BaseChangeAndInduction.Ar.yv, pole, Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero]
  by_cases e : z = -x
  · rw [if_pos e, if_pos ⟨0, by simp [e]⟩]
  · rw [if_neg e, if_neg]
    rintro ⟨j, hj⟩
    have r := congrArg Complex.re hj
    simp at r
    have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have : j = 0 := by
      by_contra c
      have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 c
      linarith
    subst this
    exact e (by simpa using eq_neg_of_add_eq_zero_right (by simpa using hj))
theorem archimedeanOrder_eq_ite {x : ℝ} (x0 : 0 < x) (x1 : x < 1 / 2) {y : ℤ × ℂ} (b : |y.2.re| < 1 / 2) :
    complexGammaRatioOrder x y = if y = (0, (-x : ℂ)) then 1 else 0 := by
  obtain ⟨l, z⟩ := y
  by_cases h : l = 0
  · subst h
    simp only [oc_zero_eq_ite x0 x1 b, Prod.mk.injEq, true_and]
  · rw [oc_eq_zero_of_fst_ne_zero x0 x1 b h, if_neg fun e => h (congrArg Prod.fst e)]
theorem archimedeanOrder_eq_count {x : ℝ} (x0 : 0 < x) (x1 : x < 1 / 2) {Y : Multiset (ℤ × ℂ)} (b : ∀ y ∈ Y, |y.2.re| < 1 / 2) :
    od x Y = Y.count (0, (-x : ℂ)) := by
  induction Y using Multiset.induction_on with
  | empty => simp [od]
  | cons a Y ih =>
    have e : od x (a ::ₘ Y) = complexGammaRatioOrder x a + od x Y := by simp [od]
    rw [e, ih fun y m => b y (Multiset.mem_cons_of_mem m), archimedeanOrder_eq_ite x0 x1 (b a (Multiset.mem_cons_self _ _)), Multiset.count_cons]
    by_cases h : a = (0, (-x : ℂ))
    · simp [h]; ring
    · simp [h, Ne.symm h]
theorem od_tn_eq_count {x : ℝ} (x0 : 0 < x) (x1 : x < 1 / 2) {N : ℕ} (i0 : Fin N) (c : Fin N → ℤ) (c0 : c i0 = 0)
    {Y : Multiset (ℤ × ℂ)} (b : ∀ y ∈ Y, |y.2.re| < 1 / 2) (h : ∀ i, i ≠ i0 → ∀ y ∈ Y, c i + y.1 ≠ 0) :
    od x (tn (Finset.univ.val.map fun i => (c i, (0 : ℂ))) Y) = Y.count (0, (-x : ℂ)) := by
  have e : od x (tn (Finset.univ.val.map fun i => (c i, (0 : ℂ))) Y) = ∑ i, od x (Y.map ((c i, (0 : ℂ)) + ·)) := by
    simp only [od, tn, Multiset.bind_map, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp]
    rfl
  rw [e, Finset.sum_eq_single i0 (fun i _ hi => ?_) (by simp), c0]
  · have : (Y.map (((0 : ℤ), (0 : ℂ)) + ·)) = Y := by
      conv_rhs => rw [← Multiset.map_id Y]
      exact Multiset.map_congr rfl fun y _ => by simp
    rw [show ((0 : ℤ), (0 : ℂ)) = 0 from rfl] at this ⊢
    rw [this]
    exact archimedeanOrder_eq_count x0 x1 b
  · simp only [od, Multiset.map_map, Function.comp]
    refine Multiset.sum_eq_zero fun a ha => ?_
    obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 ha
    exact oc_eq_zero_of_fst_ne_zero x0 x1 (by simpa using b y my) (by simpa using h i hi y my)
theorem ord_pair {N M : ℕ} (l : Fin N → ℤ) (z : Fin N → ℂ) (l' : Fin M → ℤ) (z' : Fin M → ℂ) (t : ℂ) :
    HasOrd (fun s => ∏ i, ∏ j, gC (l i + l' j) (z i + z' j) s) t
      (od t (tn (Finset.univ.val.map fun i => (l i, z i)) (Finset.univ.val.map fun j => (l' j, z' j)))) := by
  have e : od t (tn (Finset.univ.val.map fun i => (l i, z i)) (Finset.univ.val.map fun j => (l' j, z' j))) =
      (Finset.univ.val.map fun i => (Finset.univ.val.map fun j => complexGammaRatioOrder t (l i + l' j, z i + z' j)).sum).sum := by
    simp only [od, tn, Multiset.map_bind, Multiset.sum_bind, Multiset.bind_map, Multiset.map_map, Function.comp]
    rfl
  rw [e]
  exact HasOrd.prod Finset.univ.val _ _ t fun i => HasOrd.prod Finset.univ.val _ _ t fun j => hasOrder_complexTateFactor _ _ t
theorem ord_all {k : Fld} [NumberField k] {N M : ℕ} (l : CP k → Fin N → ℤ) (z : CP k → Fin N → ℂ) (l' : CP k → Fin M → ℤ)
    (z' : CP k → Fin M → ℂ) (t : ℂ) :
    HasOrd (fun s => ∏ w, ∏ i, ∏ j, gC (l w i + l' w j) (z w i + z' w j) s) t
      (∑ w, od t (tn (Finset.univ.val.map fun i => (l w i, z w i)) (Finset.univ.val.map fun j => (l' w j, z' w j)))) :=
  HasOrd.prod Finset.univ.val _ _ t fun w => ord_pair _ _ _ _ t
theorem ord_main {f fd a b Ee G : ℂ → ℂ} {t : ℂ} {D : ℕ} (df : Differentiable ℂ f) (dd : Differentiable ℂ fd)
    (db : Differentiable ℂ b) (b0 : b ≠ 0) (dE : Differentiable ℂ Ee) (hE : Ee t ≠ 0)
    (feq : ∀ s, f s * b s = a s * Ee s * fd (1 - s)) (hd : fd (1 - t) ≠ 0) (eG : MeromorphicEq (a / b) G) (oG : HasOrd G t D) :
    analyticOrderAt f t = D := by
  obtain ⟨z0, hz0⟩ : ∃ z, b z ≠ 0 := by
    by_contra h; push Not at h; exact b0 (funext h)
  have mb := BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire db hz0
  have e : MeromorphicEq f fun s => G s * (Ee s * fd (1 - s)) := (mb.ne.and eG).mono fun s h => by
    obtain ⟨h1, h2⟩ := h
    show f s = G s * (Ee s * fd (1 - s))
    rw [← h2, Pi.div_apply]
    field_simp
    linear_combination feq s
  have d1 : Differentiable ℂ fun s : ℂ => 1 - s := (differentiable_const 1).sub differentiable_id
  have o2 : HasOrd (fun s => Ee s * fd (1 - s)) t 0 :=
    hasOrd_zero ((dE.mul (dd.comp d1)).analyticAt t) (mul_ne_zero hE hd)
  have m := e.order t
  rw [(oG.mul o2).2, (df.analyticAt t).meromorphicOrderAt_eq] at m
  cases h : analyticOrderAt f t with
  | top => simp [h] at m
  | coe r =>
    rw [h] at m
    have : (r : ℤ) = D := by simpa using m
    exact_mod_cast this
variable {k : Fld} [NumberField k] [IsCMField k] {n : ℕ}
open BaseChangeAndInduction.Ar ArchimedeanWhittakerTheory.TemperednessPoleOrders in
theorem similar_param_of_weight {τ : Cusp k (Fin (2 * n + 1))} {l : ArithProgressionWeights k} (hw : τ.Wt (l.a n)) (hc : ∀ φ, l.c φ = 0) (φ) :
    Sim (pE {cfT τ} φ) (Finset.univ.val.map fun i : Fin (2 * n + 1) => (2 * -(l.st φ * ((n : ℤ) - i)), (0 : ℂ))) := by
  have val : ∀ φ, isobaricInfinitesimalCharacter {cfT τ} φ =
      Finset.univ.val.map fun i : Fin (2 * n + 1) => ((-(l.st φ * ((n : ℤ) - i)) : ℤ) : ℂ) := fun φ => by
    rw [isobaricInfinitesimalCharacter, Multiset.singleton_bind]
    refine (hw φ).2.trans (Multiset.map_congr rfl fun i _ => ?_)
    simp only [ArithProgressionWeights.a, hc, rhoB]; push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [← BaseChangeAndInduction.Ar.isobaricInfChar_eq_pPart, val, pz, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp]; push_cast; ring
  · rw [← infinitesimalCharacter_conjugate_embedding, val, antiholomorphicExponents, Multiset.map_map, l.st_conj]
    conv_lhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    have r : (n : ℤ) - (Fin.revPerm i : Fin _) = -((n : ℤ) - i) := by
      have := i.2
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    simp only [Function.comp, r]; push_cast; ring
end TateFactorOrders
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace InfiniteExponentShift
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open BaseChangeAndInduction.Ar (complexPlaceParameters)
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
variable {k : Fld} [NumberField k]
theorem one_unit {π : CF k} (u : π.f.Unitary) : AutomorphicTensorProduct.Unit ({π} : Isob k) := fun p m => by
  rw [Multiset.mem_singleton.1 m]; exact u
theorem sup_ne {l : SymmetricPowerDeduction.Loc} (H : l.Laws) {φ : l.Par} (h : φ ≠ 0) : SymmetricPowerDeduction.Loc.sup φ ≠ 0 := fun e => by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero h
  have m : (l.cu a.1, a.2 + (((l.len a.1 : ℝ) - 1) / 2 - ((0 : ℕ) : ℝ))) ∈ SymmetricPowerDeduction.Loc.sup φ :=
    Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 (H.len_pos _), rfl⟩⟩
  rw [e] at m
  exact Multiset.notMem_zero _ m
theorem par_ne (S : SupercuspidalCorrespondenceExists) (ρ : CF k) (v : AutomorphicTensorProduct.Pl k) : ρ.f.par (ptV k v) ≠ 0 := fun h => by
  have d := (LocalCoefficients.Det.parOps S _ (ptV k v) ρ.f).2.2.2.2.1
  rw [h] at d
  exact ρ.2.ne' (d.symm.trans SymmetricPowerDeduction.Loc.parameterDim_zero)
theorem finiteExponents_ne_zero (S : SupercuspidalCorrespondenceExists) (v : AutomorphicTensorProduct.Pl k) (ρ : CF k) : exF v ρ ≠ 0 := by
  simp only [exF, ne_eq, Multiset.map_eq_zero]
  exact sup_ne (LocalCoefficients.wlf.laws _) (par_ne S ρ v)
theorem finiteExponents_eq_unitaryPart_shift (S : SupercuspidalCorrespondenceExists) (v : AutomorphicTensorProduct.Pl k) (ρ : CF k) : exF v ρ = (exF v (U ρ)).map (· + yy ρ) := by
  have e : ρ.f.par (ptV k v) = SymmetricPowerDeduction.Loc.shift (yy ρ) ((U ρ).f.par (ptV k v)) :=
    (congrArg (fun f => Cusp.par (ptV k v) f) (BaseChangeAndInduction.UnitarityOfLifts.f_eq ρ)).trans
      ((LocalCoefficients.Det.parOps S _ (ptV k v) (uu ρ)).2.2.1 _)
  simp only [exF]
  rw [e, SymmetricPowerDeduction.Loc.sup_shift, SymmetricPowerDeduction.Loc.shift, Multiset.map_map, Multiset.map_map]
  rfl
theorem exF_eq_add_add_int_of_wTen (h3 : TotallyRealFunctoriality.T3F) (hk : IsTotallyRealOrCM₂ k) (v : AutomorphicTensorProduct.Pl k) (π ρ : CF k) (B : Isob k) (uπ : π.f.Unitary) (uρ : ρ.f.Unitary)
    (W : IsWeakTensorProduct₂ {π} {ρ} B) (σ : CF k) (hσ : σ ∈ B) (e : ℝ) (he : e ∈ exF v σ) :
    ∃ a ∈ exF v π, ∃ b ∈ exF v ρ, ∃ m : ℤ, e = a + b + m := by
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 he
  have H := LocalCoefficients.wlf.laws (ptV k v)
  have t := (h3 (ptV k v) {π} {ρ} B hk (one_unit uπ) (one_unit uρ) W).2
  have s1 : LocalLanglandsCorrespondence.parI (ptV k v) {π} = π.f.par (ptV k v) := Multiset.singleton_bind _ _
  have s2 : LocalLanglandsCorrespondence.parI (ptV k v) {ρ} = ρ.f.par (ptV k v) := Multiset.singleton_bind _ _
  rw [H.supTensor, s1, s2] at t
  have e0 := SymmetricPowerDeduction.Loc.sup_bind (l := locOf (ptV k v)) B fun π => π.f.par (ptV k v)
  have m1 : c ∈ SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) :=
    (show SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k v) B) = _ from e0) ▸ Multiset.mem_bind.2 ⟨σ, hσ, hc⟩
  rw [t] at m1
  obtain ⟨a, ha, m2⟩ := Multiset.mem_bind.1 m1
  obtain ⟨b, hb, m3⟩ := Multiset.mem_bind.1 m2
  obtain ⟨d, -, rfl⟩ := Multiset.mem_map.1 m3
  exact ⟨a.2, Multiset.mem_map_of_mem _ ha, b.2, Multiset.mem_map_of_mem _ hb, 0, by simp⟩
theorem inf_cases (In : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) [IsCMField k] (φ : k →+* ℂ) : ∃ (w : CP k) (g : ℤ × ℂ → ℂ),
    (∀ {n : ℕ} (f : Cusp k (Fin n)), f.inf φ = (f.parC w).map g) ∧
    (∀ (x : ℤ × ℂ) (y : ℝ), (g (x.1, x.2 + y)).re = (g x).re + y) ∧
    ∀ X Z B : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B →
      (complexPlaceParameters B w).map g = ((complexPlaceParameters X w).map g).bind fun p => ((complexPlaceParameters Z w).map g).map (p + ·) := by
  have hr : ¬ (InfinitePlace.mk φ).IsReal := InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  let w : CP k := ⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩
  by_cases e : φ = (InfinitePlace.mk φ).embedding
  · refine ⟨w, fun a => a.2 + (a.1 : ℂ) / 2, fun f => ?_, fun x y => ?_, fun X Z B uX uZ W => (CMBaseChange.ArchimedeanSeparation.inf_nu In M X Z B uX uZ W w).1⟩
    · rw [Cusp.inf, dif_neg hr, if_pos e]; rfl
    · simp; ring
  · refine ⟨w, fun a => a.2 - (a.1 : ℂ) / 2, fun f => ?_, fun x y => ?_, fun X Z B uX uZ W => (CMBaseChange.ArchimedeanSeparation.inf_nu In M X Z B uX uZ W w).2⟩
    · rw [Cusp.inf, dif_neg hr, if_neg e]; rfl
    · simp; ring
theorem infiniteExponents_eq_map_re {w : CP k} {g : ℤ × ℂ → ℂ} {φ : k →+* ℂ} (h : ∀ {n : ℕ} (f : Cusp k (Fin n)), f.inf φ = (f.parC w).map g) (ρ : CF k) :
    exI φ ρ = ((ρ.f.parC w).map g).map (·.re) := by
  rw [exI, h]
theorem infiniteExponents_ne_zero {w : CP k} {g : ℤ × ℂ → ℂ} {φ : k →+* ℂ} (h : ∀ {n : ℕ} (f : Cusp k (Fin n)), f.inf φ = (f.parC w).map g) (ρ : CF k) :
    exI φ ρ ≠ 0 := fun e => by
  have c := CMBaseChange.ArchimedeanSeparation.card_complexParameter LocalCoefficients.locInf ρ.f w
  rw [infiniteExponents_eq_map_re h] at e
  have c2 : Multiset.card (ρ.f.parC w) = 0 := by simpa using congrArg Multiset.card e
  exact ρ.2.ne' (c.symm.trans c2)
theorem infiniteExponents_eq_unitaryPart_shift {w : CP k} {g : ℤ × ℂ → ℂ} {φ : k →+* ℂ} (h : ∀ {n : ℕ} (f : Cusp k (Fin n)), f.inf φ = (f.parC w).map g)
    (hg : ∀ (x : ℤ × ℂ) (y : ℝ), (g (x.1, x.2 + y)).re = (g x).re + y) (ρ : CF k) :
    exI φ ρ = (exI φ (U ρ)).map (· + yy ρ) := by
  have e1 : ρ.f.parC w = ((U ρ).f.parC w).map fun x => (x.1, x.2 + (yy ρ : ℂ)) :=
    (congrArg (fun f => Cusp.parC f w) (BaseChangeAndInduction.UnitarityOfLifts.f_eq ρ)).trans (CMBaseChange.ArchimedeanSeparation.complexParameter_twAbs₂ LocalCoefficients.locInf _ _ w)
  rw [infiniteExponents_eq_map_re h, infiniteExponents_eq_map_re h, e1]
  simp only [Multiset.map_map, Function.comp]
  exact Multiset.map_congr rfl fun x _ => hg x _
theorem exI_eq_add_add_int_of_mem {w : CP k} {g : ℤ × ℂ → ℂ} {φ : k →+* ℂ} (h : ∀ {n : ℕ} (f : Cusp k (Fin n)), f.inf φ = (f.parC w).map g)
    {π ρ : CF k} {B : Isob k} (t : (complexPlaceParameters B w).map g = ((complexPlaceParameters {π} w).map g).bind fun p => ((complexPlaceParameters {ρ} w).map g).map (p + ·))
    (σ : CF k) (hσ : σ ∈ B) (e : ℝ) (he : e ∈ exI φ σ) :
    ∃ a ∈ exI φ π, ∃ b ∈ exI φ ρ, ∃ m : ℤ, e = a + b + m := by
  rw [infiniteExponents_eq_map_re h] at he
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 he
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hc
  have m : g x ∈ (complexPlaceParameters B w).map g := Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨σ, hσ, hx⟩)
  have s1 : complexPlaceParameters {π} w = π.f.parC w := Multiset.singleton_bind _ _
  have s2 : complexPlaceParameters {ρ} w = ρ.f.parC w := Multiset.singleton_bind _ _
  rw [t, s1, s2] at m
  obtain ⟨a, ha, m2⟩ := Multiset.mem_bind.1 m
  obtain ⟨b, hb, m3⟩ := Multiset.mem_map.1 m2
  refine ⟨a.re, ?_, b.re, ?_, 0, ?_⟩
  · rw [infiniteExponents_eq_map_re h]; exact Multiset.mem_map_of_mem _ ha
  · rw [infiniteExponents_eq_map_re h]; exact Multiset.mem_map_of_mem _ hb
  · rw [← m3]; simp
end InfiniteExponentShift
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace CyclicBaseChange
open InfiniteExponentShift
theorem invF (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (h3 : TotallyRealFunctoriality.T3F) : FiniteExponentInvariance := fun _ _ hk v =>
  ⟨finiteExponents_ne_zero S v, finiteExponents_eq_unitaryPart_shift S v, fun π ρ B uπ uρ W σ hσ e he => exF_eq_add_add_int_of_wTen h3 hk v π ρ B uπ uρ W σ hσ e he⟩
theorem invI (I : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) : InfiniteExponentInvariance := fun _ _ _ φ => by
  obtain ⟨w, g, h, hg, t⟩ := inf_cases I M φ
  exact ⟨infiniteExponents_ne_zero h, infiniteExponents_eq_unitaryPart_shift h hg, fun π ρ B uπ uρ W σ hσ e he =>
    exI_eq_add_add_int_of_mem h (t _ _ B (one_unit uπ) (one_unit uρ) W) σ hσ e he⟩
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace InverseLFactorOrders
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k]
theorem parameterLFactorInv_bind₂ {l : SymmetricPowerDeduction.Loc} {α : Type} (M : Multiset α) (f : α → l.Par) (s : ℂ) :
    ParameterLFactorInv (M.bind f) s = (M.map fun a => ParameterLFactorInv (f a) s).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih]
theorem dim_sup_le {x : Pt} {φ : Par x} {c : (locOf x).Irr × ℝ} (h : c ∈ sup φ) : (locOf x).dim c.1 ≤ parameterDim φ := by
  obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 h
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 m
  have h1 : (locOf x).dim a.1 ≤ parameterDim φ := Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ ha)
  refine le_trans ?_ h1
  show _ * (0 + 1) ≤ _ * (a.1.2 + 1)
  exact Nat.mul_le_mul_left _ (by omega)
theorem paramDim_singleton {l : SymmetricPowerDeduction.Loc} (a : l.Irr × ℝ) : parameterDim ({a} : l.Par) = l.dim a.1 := by simp [parameterDim]
theorem sc_par (S : SupercuspidalCorrespondenceExists) {N : ℕ} {τ : Cusp k (Fin N)} (hN : 0 < N) {u : AutomorphicTensorProduct.Pl k} (c : Cu (localComponentClass τ u)) :
    ∃ a0 e, τ.par (ptV k u) = {((a0, 0), e)} ∧ (locOf (ptV k u)).dim (a0, 0) = N := by
  have g := (LocalHarmonicAnalysis.locAll.1 k N τ u).1.1
  have sc : SCusp (τ.loc u) := LocalHarmonicAnalysis.LinkedSegments.Cu.sc (x := ptV k u) c
  obtain ⟨a, t, h⟩ := (((LocalCoefficients.recs S).1 (ptV k u)).sc (Fin N) (τ.loc u) ⟨⟨0, hN⟩⟩ g).1 sc
  refine ⟨a, t, h, ?_⟩
  have d : parameterDim (AutomorphicRepresentationsGL.rec' (ptV k u) (Fin N) (τ.loc u)) = N := (LocalCoefficients.Det.parOps S N (ptV k u) τ).2.2.2.2.1
  rw [h] at d
  exact (paramDim_singleton (l := locOf (ptV k u)) ((a, 0), t)).symm.trans d
theorem rk_lower (S : SupercuspidalCorrespondenceExists) (h3 : TotallyRealFunctoriality.T3F) (hk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) (u : AutomorphicTensorProduct.Pl k) {ρ c : CF k} {A : Isob k} (uρ : ρ.f.Unitary)
    (uc : c.f.Unitary) (W : IsWeakTensorProduct₂ {ρ} {c} A) {N : ℕ} {a0 e} (hc : c.f.par (ptV k u) = {((a0, 0), e)})
    (hN : (locOf (ptV k u)).dim (a0, 0) = N) {a : CF k} (ha : a ∈ A) : N ≤ ρ.rk * a.rk := by
  have H := LocalCoefficients.wlf.laws (ptV k u)
  have t := (h3 (ptV k u) {ρ} {c} A hk (InfiniteExponentShift.one_unit uρ) (InfiniteExponentShift.one_unit uc) W).2
  have s1 : LocalLanglandsCorrespondence.parI (ptV k u) {ρ} = ρ.f.par (ptV k u) := Multiset.singleton_bind _ _
  have s2 : LocalLanglandsCorrespondence.parI (ptV k u) {c} = c.f.par (ptV k u) := Multiset.singleton_bind _ _
  rw [H.supTensor, s1, s2] at t
  obtain ⟨y, hy⟩ := Multiset.exists_mem_of_ne_zero (InfiniteExponentShift.sup_ne H (InfiniteExponentShift.par_ne S a u))
  have e0 := SymmetricPowerDeduction.Loc.sup_bind (l := locOf (ptV k u)) A fun π => π.f.par (ptV k u)
  have m1 : y ∈ SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k u) A) :=
    (show SymmetricPowerDeduction.Loc.sup (LocalLanglandsCorrespondence.parI (ptV k u) A) = _ from e0) ▸ Multiset.mem_bind.2 ⟨a, ha, hy⟩
  rw [t] at m1
  obtain ⟨p, hp, b, hb, hm, -⟩ := SymmetricPowerDeduction.Loc.mem_tensorParameter.1 m1
  have hb1 : (locOf (ptV k u)).dim b.1 = N := by
    rw [hc] at hb
    obtain ⟨a', ha', m⟩ := Multiset.mem_bind.1 hb
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 m
    rw [Multiset.mem_singleton.1 ha']
    exact hN
  have fr := H.frob _ _ _ hm
  have d1 : (locOf (ptV k u)).dim b.1 ≤ (locOf (ptV k u)).dim ((locOf (ptV k u)).dual p.1) * (locOf (ptV k u)).dim y.1 := by
    rw [← H.dimTensor]
    exact Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ fr)
  rw [H.dim_dual, hb1] at d1
  have dp : (locOf (ptV k u)).dim p.1 ≤ ρ.rk := (dim_sup_le hp).trans_eq (LocalCoefficients.Det.parOps S _ (ptV k u) ρ.f).2.2.2.2.1
  have dy : (locOf (ptV k u)).dim y.1 ≤ a.rk := (dim_sup_le hy).trans_eq (LocalCoefficients.Det.parOps S _ (ptV k u) a.f).2.2.2.2.1
  exact d1.trans (Nat.mul_le_mul dp dy)
theorem isobaricParam_eq_tensor (S : SupercuspidalCorrespondenceExists) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (h3 : TotallyRealFunctoriality.T3F) (hk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) {ρ c : CF k} {A : Isob k} (uρ : ρ.f.Unitary)
    (uc : c.f.Unitary) (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakTensorProduct₂ {ρ} {c} A) (T : ∀ v, ∀ a ∈ c.f.par (ptV k v), a.2 = 0) (v : AutomorphicTensorProduct.Pl k) :
    LocalLanglandsCorrespondence.parI (ptV k v) A = tenP (ρ.f.par (ptV k v)) (c.f.par (ptV k v)) := by
  have S' := hs S
  have H := LocalCoefficients.wlf.laws (ptV k v)
  have t := (h3 (ptV k v) {ρ} {c} A hk (InfiniteExponentShift.one_unit uρ) (InfiniteExponentShift.one_unit uc) W).2
  have s1 : LocalLanglandsCorrespondence.parI (ptV k v) {ρ} = ρ.f.par (ptV k v) := Multiset.singleton_bind _ _
  have s2 : LocalLanglandsCorrespondence.parI (ptV k v) {c} = c.f.par (ptV k v) := Multiset.singleton_bind _ _
  rw [s1, s2] at t
  refine S'.1 _ _ _ (fun a ha => ?_) (fun a ha => ?_) t
  · obtain ⟨r, hr, m⟩ := Multiset.mem_bind.1 ha
    exact (S'.2 k r v (uA r hr)).1 a m
  · obtain ⟨a', ha', b, hb, -, e⟩ := SymmetricPowerDeduction.Loc.mem_tensorParameter.1 ha
    rw [e, T v b hb, add_zero]
    exact (S'.2 k ρ v uρ).1 a' ha'
theorem par_B (S : SupercuspidalCorrespondenceExists) (h3 : TotallyRealFunctoriality.T3F) (hk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) {π ρ : CF k} {B : Isob k} (uπ : π.f.Unitary) (uρ : ρ.f.Unitary)
    (W : IsWeakTensorProduct₂ {π} {ρ} B) {v : AutomorphicTensorProduct.Pl k} (s : SphI {π, ρ} v) (sB : SphI B v) :
    LocalLanglandsCorrespondence.parI (ptV k v) B = tenP (π.f.par (ptV k v)) (ρ.f.par (ptV k v)) := by
  have H := LocalCoefficients.wlf.laws (ptV k v)
  have t := (h3 (ptV k v) {π} {ρ} B hk (InfiniteExponentShift.one_unit uπ) (InfiniteExponentShift.one_unit uρ) W).2
  have s1 : LocalLanglandsCorrespondence.parI (ptV k v) {π} = π.f.par (ptV k v) := Multiset.singleton_bind _ _
  have s2 : LocalLanglandsCorrespondence.parI (ptV k v) {ρ} = ρ.f.par (ptV k v) := Multiset.singleton_bind _ _
  have U : ∀ c : CF k, (c.f.loc v).Sph → SymmetricPowerDeduction.Loc.Unr (c.f.par (ptV k v)) := fun c h =>
    (LocalCoefficients.Det.parOps S _ (ptV k v) c.f).2.2.2.2.2.1.1 h
  have b : SymmetricPowerDeduction.Loc.Unr (LocalLanglandsCorrespondence.parI (ptV k v) B) := SymmetricPowerDeduction.Loc.unr_bind.2 fun c m => U c (sB c m)
  rw [H.supTensor, s1, s2, Lc.sup_unr (U π (s π (by simp))), Lc.sup_unr (U ρ (s ρ (by simp))), Lc.sup_unr b] at t
  exact t
theorem loc_id (S : SupercuspidalCorrespondenceExists) {N : ℕ} (τ : Cusp k (Fin N)) (π ρ : CF k) (A B : Isob k) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k)
    (pa : LocalLanglandsCorrespondence.parI (ptV k v) A = tenP (ρ.f.par (ptV k v)) (τ.par (ptV k v)))
    (pb : LocalLanglandsCorrespondence.parI (ptV k v) B = tenP (π.f.par (ptV k v)) (ρ.f.par (ptV k v))) (s : ℂ) :
    ((twI χ A).map fun a => ParameterLFactorInv (tenP (a.f.par (ptV k v)) (π.f.par (ptV k v))) s).prod =
      (B.map fun σ => ParameterLFactorInv (tenP (τ.par (ptV k v)) (((uu σ).tw χ).par (ptV k v))) (s + yy σ)).prod := by
  have H := LocalCoefficients.wlf.laws (ptV k v)
  set c := parameterOfQuasicharacter (ptV k v) (χ.loc v) with hc
  have e1 : ∀ a : CF k, (a.f.tw χ).par (ptV k v) = tenP (a.f.par (ptV k v)) c := fun a =>
    (LocalCoefficients.Det.parOps S _ (ptV k v) a.f).2.1 χ
  have e2 : ∀ σ : CF k, ParameterLFactorInv (tenP (τ.par (ptV k v)) (((uu σ).tw χ).par (ptV k v))) (s + yy σ) =
      ParameterLFactorInv (tenP (τ.par (ptV k v)) (tenP (σ.f.par (ptV k v)) c)) s := fun σ => by
    have e : σ.f.par (ptV k v) = SymmetricPowerDeduction.Loc.shift (yy σ) ((U σ).f.par (ptV k v)) :=
      (congrArg (fun f => Cusp.par (ptV k v) f) (BaseChangeAndInduction.UnitarityOfLifts.f_eq σ)).trans
        ((LocalCoefficients.Det.parOps S _ (ptV k v) (uu σ)).2.2.1 _)
    have e3 : Cusp.par (ptV k v) ((uu σ).tw χ) = tenP (Cusp.par (ptV k v) (U σ).f) c :=
      (LocalCoefficients.Det.parOps S _ (ptV k v) (uu σ)).2.1 χ
    rw [e, SymmetricPowerDeduction.Loc.shift_tensorParameter, SymmetricPowerDeduction.Loc.tensorParameter_shift, SymmetricPowerDeduction.Loc.parameterLFactorInv_shift]
    exact congrArg (fun p => ParameterLFactorInv (tenP _ p) (s + yy σ)) e3
  have l1 : ((twI χ A).map fun a => ParameterLFactorInv (tenP (a.f.par (ptV k v)) (π.f.par (ptV k v))) s).prod =
      ParameterLFactorInv (tenP (tenP (LocalLanglandsCorrespondence.parI (ptV k v) A) c) (π.f.par (ptV k v))) s := by
    have dA : LocalLanglandsCorrespondence.parI (ptV k v) A = A.bind fun a => a.f.par (ptV k v) := rfl
    rw [dA, SymmetricPowerDeduction.Loc.bind_tensorParameter, SymmetricPowerDeduction.Loc.bind_tensorParameter, parameterLFactorInv_bind₂, twI, Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun a _ => by
      simp only [Function.comp]
      exact congrArg (fun p => ParameterLFactorInv (tenP p _) s) (e1 a))
  have l2 : (B.map fun σ => ParameterLFactorInv (tenP (τ.par (ptV k v)) (((uu σ).tw χ).par (ptV k v))) (s + yy σ)).prod =
      ParameterLFactorInv (tenP (τ.par (ptV k v)) (tenP (LocalLanglandsCorrespondence.parI (ptV k v) B) c)) s := by
    have dB : LocalLanglandsCorrespondence.parI (ptV k v) B = B.bind fun a => a.f.par (ptV k v) := rfl
    rw [dB, SymmetricPowerDeduction.Loc.bind_tensorParameter, SymmetricPowerDeduction.Loc.tensorParameter_bind, parameterLFactorInv_bind₂]
    exact congrArg _ (Multiset.map_congr rfl fun σ _ => e2 σ)
  rw [l1, l2, pa, pb]
  have a1 : tenP (tenP (tenP (ρ.f.par (ptV k v)) (τ.par (ptV k v))) c) (π.f.par (ptV k v)) =
      tenP (τ.par (ptV k v)) (tenP (ρ.f.par (ptV k v)) (tenP c (π.f.par (ptV k v)))) := by
    rw [H.tensorComm₂ (ρ.f.par (ptV k v)), H.tensorAssoc₂ _ c, H.tensorAssoc₂ (τ.par (ptV k v))]
  have a2 : tenP (tenP (π.f.par (ptV k v)) (ρ.f.par (ptV k v))) c =
      tenP (ρ.f.par (ptV k v)) (tenP c (π.f.par (ptV k v))) := by
    rw [H.tensorComm₂ (π.f.par (ptV k v)), H.tensorAssoc₂, H.tensorComm₂ (π.f.par (ptV k v))]
  rw [a1, a2]
end InverseLFactorOrders
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace InverseLFactorOrders
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n m : ℕ}
def IsEntireEulerProduct (u : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∃ x : ℝ, ∀ s : ℂ, x < s.re → HasProd (fun v => (u v s)⁻¹) (L s)
theorem IsEntireEulerProduct.uniq {u u' : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {L L' : ℂ → ℂ} (h : IsEntireEulerProduct u L) (h' : IsEntireEulerProduct u' L') (e : ∀ v s, u v s = u' v s) : L = L' := by
  obtain ⟨d, x, hx⟩ := h
  obtain ⟨d', y, hy⟩ := h'
  exact RankinSelbergTheory.C4.ext_lR d d' (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨max x y, fun s hs => (hx s ((le_max_left _ _).trans_lt hs)).unique (by
    simpa only [e] using hy s ((le_max_right _ _).trans_lt hs))⟩)
theorem IsEntireEulerProduct.shift {u : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {L : ℂ → ℂ} (h : IsEntireEulerProduct u L) (y : ℝ) :
    IsEntireEulerProduct (fun v s => u v (s + y)) fun s => L (s + y) := by
  obtain ⟨d, x, hx⟩ := h
  refine ⟨d.comp (differentiable_id.add_const _), x - y, fun s hs => hx _ ?_⟩
  simp only [Complex.add_re, Complex.ofReal_re]
  linarith
theorem IsEntireEulerProduct.bind {ι : Type} (A : Multiset ι) {u : ι → AutomorphicTensorProduct.Pl k → ℂ → ℂ} {L : ι → ℂ → ℂ} (h : ∀ a ∈ A, IsEntireEulerProduct (u a) (L a)) :
    IsEntireEulerProduct (fun v s => (A.map fun a => u a v s).prod) fun s => (A.map fun a => L a s).prod := by
  induction A using Multiset.induction_on with
  | empty => exact ⟨by simp, 0, fun s _ => by simp⟩
  | cons a A ih =>
    obtain ⟨d1, x, h1⟩ := h a (by simp)
    obtain ⟨d2, y, h2⟩ := ih fun b m => h b (by simp [m])
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨d1.mul d2, max x y, fun s hs => ?_⟩
    simpa only [mul_inv] using (h1 s ((le_max_left _ _).trans_lt hs)).mul (h2 s ((le_max_right _ _).trans_lt hs))
def uL (T : Finset (AutomorphicTensorProduct.Pl k)) (a : Cusp k (Fin n)) (b : Cusp k (Fin m)) (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : ℂ :=
  if v ∈ T then 1 else ParameterLFactorInv (tenP (a.par (ptV k v)) (b.par (ptV k v))) s
theorem evq_eq_parameterLFactorInv (I : In) (S : SupercuspidalCorrespondenceExists) {a : Cusp k (Fin n)} {b : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) {v : AutomorphicTensorProduct.Pl k}
    {P Pd ε} (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (a.loc v) (b.loc v) (ψv v) P Pd ε) (s : ℂ) :
    evq v P s = ParameterLFactorInv (tenP (a.par (ptV k v)) (b.par (ptV k v))) s := by
  obtain ⟨g, gn, G, -⟩ := I.glob k n a v hn
  obtain ⟨g', gn', -⟩ := I.glob k m b v hm
  exact (((LocalCoefficients.recs S).1 (ptV k v)).pair n m _ _ _ P Pd ε hn hm g g' G gn gn' L s).1
theorem isEntireEulerProduct_partial (I : In) (S : SupercuspidalCorrespondenceExists) (T : Finset (AutomorphicTensorProduct.Pl k)) {a : Cusp k (Fin n)} {b : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m)
    (ua : a.Unitary) (ub : b.Unitary) {P Pd ε} {f : ℂ → ℂ} (J : RankinSelbergTheory.AreFiniteLocalFactors a b P Pd ε) (d : Differentiable ℂ f) (l : RankinSelbergTheory.HasEulerProductFarRight P 1 f) :
    IsEntireEulerProduct (uL T a b) fun s => f s * ∏ v ∈ T, evq v (P v) s := by
  obtain ⟨x, hx⟩ := l
  refine ⟨d.mul (Differentiable.fun_finsetProd fun v _ => BaseChangeAndInduction.G.differentiable_evalQPow (x := ptV k v) (P v)), max x 1, fun s hs => ?_⟩
  obtain ⟨y, hy, e⟩ := hx s ((le_max_left _ _).trans_lt hs)
  have s1 : 1 < s.re := (le_max_right _ _).trans_lt hs
  have n0 : ∀ v ∈ T, evq v (P v) s ≠ 0 := fun v _ => ((I.exp k _ a v hn ua).2.1 _ b _ _ _ hm ub (J v) s s1.le).1
  have hT : HasProd (fun v => if v ∈ T then evq v (P v) s else 1) (∏ v ∈ T, evq v (P v) s) := by
    have : HasProd (fun v => if v ∈ T then evq v (P v) s else 1) (∏ v ∈ T, if v ∈ T then evq v (P v) s else 1) :=
      hasProd_prod_of_ne_finset_one fun v h => if_neg h
    rwa [Finset.prod_congr rfl fun v h => if_pos h] at this
  have e' : f s = y := by simpa using e
  show HasProd _ (f s * _)
  rw [e']
  convert hy.mul hT using 2 with v
  by_cases m : v ∈ T
  · simp only [uL, if_pos m, inv_one]
    exact (inv_mul_cancel₀ (n0 v m)).symm
  · simp only [uL, if_neg m, mul_one]
    rw [← evq_eq_parameterLFactorInv I S hn hm (J v) s]
    rfl
theorem ex_L (I : In) (S : SupercuspidalCorrespondenceExists) (T : Finset (AutomorphicTensorProduct.Pl k)) {a : Cusp k (Fin n)} {b : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m)
    (ua : a.Unitary) (ub : b.Unitary) (ne : n ≠ m) : ∃ L, IsEntireEulerProduct (uL T a b) L ∧ ∀ P Pd ε f, RankinSelbergTheory.AreFiniteLocalFactors a b P Pd ε → Differentiable ℂ f →
      RankinSelbergTheory.HasEulerProductFarRight P 1 f → ∀ s, L s = f s * ∏ v ∈ T, evq v (P v) s := by
  obtain ⟨P, Pd, ε, J⟩ := Ar.exists_jpss_factors I a b hn hm
  obtain ⟨f, d, -, l⟩ := (I.ent k _ _ a b P Pd ε hn hm ua ub J).1 fun t ⟨h, _⟩ => ne h
  exact ⟨_, isEntireEulerProduct_partial I S T hn hm ua ub J d l, fun P' Pd' ε' f' J' d' l' s =>
    congrFun ((isEntireEulerProduct_partial I S T hn hm ua ub J d l).uniq (isEntireEulerProduct_partial I S T hn hm ua ub J' d' l') fun _ _ => rfl) s⟩
end InverseLFactorOrders
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace TateFactorOrders
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open InverseLFactorOrders (IsEntireEulerProduct evq_eq_parameterLFactorInv)
variable {k : Fld} [NumberField k] {n m : ℕ}
def cj (f : ℂ → ℂ) (s : ℂ) : ℂ := conj (f (conj s))
theorem differentiable_conj_reflection {f : ℂ → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ (cj f) := fun s => by
  have := (h (conj s)).conj_conj
  have t : DifferentiableAt ℂ (fun x => conj (f (conj x))) s := by simpa [Function.comp_def] using this
  exact t
theorem EP_cj_of_EP {u : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {L : ℂ → ℂ} (h : IsEntireEulerProduct u L) : IsEntireEulerProduct (fun v => cj (u v)) (cj L) := by
  obtain ⟨d, x, hx⟩ := h
  refine ⟨differentiable_conj_reflection d, x, fun s hs => ?_⟩
  have e := (hx (conj s) (by simpa using hs)).map (starRingEnd ℂ) Complex.continuous_conj
  have e2 : (fun v => (cj (u v) s)⁻¹) = ⇑(starRingEnd ℂ) ∘ fun v => (u v (conj s))⁻¹ := funext fun v => by
    simp [cj, Function.comp]
  show HasProd _ (conj (L (conj s)))
  rw [e2]
  exact e
theorem eulerProduct_remove_finset (T : Finset (AutomorphicTensorProduct.Pl k)) {P : AutomorphicTensorProduct.Pl k → Polynomial ℂ} {f : ℂ → ℂ} (d : Differentiable ℂ f) (l : RankinSelbergTheory.HasEulerProductFarRight P 1 f)
    (nz : ∀ v ∈ T, ∀ s : ℂ, 1 ≤ s.re → evq v (P v) s ≠ 0) :
    IsEntireEulerProduct (fun v s => if v ∈ T then 1 else evq v (P v) s) fun s => f s * ∏ v ∈ T, evq v (P v) s := by
  obtain ⟨x, hx⟩ := l
  refine ⟨d.mul (Differentiable.fun_finsetProd fun v _ => BaseChangeAndInduction.G.differentiable_evalQPow (x := ptV k v) (P v)), max x 1, fun s hs => ?_⟩
  obtain ⟨y, hy, e⟩ := hx s ((le_max_left _ _).trans_lt hs)
  have s1 : 1 < s.re := (le_max_right _ _).trans_lt hs
  have hT : HasProd (fun v => if v ∈ T then evq v (P v) s else 1) (∏ v ∈ T, evq v (P v) s) := by
    have : HasProd (fun v => if v ∈ T then evq v (P v) s else 1) (∏ v ∈ T, if v ∈ T then evq v (P v) s else 1) :=
      hasProd_prod_of_ne_finset_one fun v h => if_neg h
    rwa [Finset.prod_congr rfl fun v h => if_pos h] at this
  have e' : f s = y := by simpa using e
  show HasProd _ (f s * _)
  rw [e']
  convert hy.mul hT using 2 with v
  by_cases m : v ∈ T
  · simp only [if_pos m, inv_one]
    exact (inv_mul_cancel₀ (nz v m s s1.le)).symm
  · simp only [if_neg m, mul_one]
    rfl
def E2 (A B : Multiset ℂ) (x : ℂ) : ℂ := (A.map fun a => (B.map fun b => 1 - a * b * x).prod).prod
theorem eul_E2 (α : Fin n → ℂ) (β : Fin m → ℂ) (x : ℂ) : RankinSelbergTheory.eul α β x = E2 (ms α) (ms β) x := by
  simp only [E2, ms, Multiset.map_map, Function.comp]
  rfl
theorem conj_E2 (A B : Multiset ℂ) (x : ℂ) : conj (E2 A B x) = E2 (A.map conj) (B.map conj) (conj x) := by
  simp only [E2, map_multiset_prod, Multiset.map_map, Function.comp, map_sub, map_mul, map_one]
theorem conj_q (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : conj ((SymplecticTransfer.qv v : ℂ) ^ (-(conj s))) = (SymplecticTransfer.qv v : ℂ) ^ (-s) := by
  have h := Complex.conj_cpow (SymplecticTransfer.qv v : ℂ) (-s) (by
    rw [Complex.arg_ofReal_of_nonneg (zero_le_one.trans (SymplecticTransfer.one_lt_residueCard₇ v).le)]; exact Real.pi_pos.ne)
  rw [Complex.conj_ofReal, map_neg] at h
  exact h.symm
theorem multiset_ofFun_inv (α : Fin n → ℂ) : ms α⁻¹ = (ms α).map (·⁻¹) := by
  simp only [ms, Multiset.map_map, Function.comp]; rfl
theorem cj_evq_eulP_eq_inv {v : AutomorphicTensorProduct.Pl k} {α : Fin n → ℂ} {β : Fin m → ℂ} (ha : (ms α).map conj = (ms α).map (·⁻¹))
    (hb : (ms β).map conj = (ms β).map (·⁻¹)) (s : ℂ) :
    cj (evq v (RankinSelbergTheory.rankinSelbergEulerPolynomial α β)) s = evq v (RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ β⁻¹) s := by
  rw [cj, AutomorphicTensorProduct.TensorLocalData.evq_eulP_eq_eul, AutomorphicTensorProduct.TensorLocalData.evq_eulP_eq_eul, eul_E2, eul_E2, conj_E2, conj_q, ha, hb, multiset_ofFun_inv, multiset_ofFun_inv]
theorem fd_ne (I : In) {a : Cusp k (Fin n)} {b : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (ua : a.Unitary) (ub : b.Unitary)
    {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors a b P Pd ε) {f fd : ℂ → ℂ} (df : Differentiable ℂ f) (lf : RankinSelbergTheory.HasEulerProductFarRight P 1 f) (dd : Differentiable ℂ fd)
    (ld : RankinSelbergTheory.HasEulerProductFarRight Pd 1 fd) {s : ℂ} (hs : conj s = s) (nz : ∀ v, evq v (P v) s ≠ 0) (h : f s ≠ 0) : fd s ≠ 0 := by
  obtain ⟨S1, α, ha⟩ := Ar.ex_sat I a hn
  obtain ⟨S2, β, hb⟩ := Ar.ex_sat I b hm
  set T := S1 ∪ S2
  have e1 := eulerProduct_remove_finset T df lf fun v _ s' h1 => ((I.exp k _ a v hn ua).2.1 _ b _ _ _ hm ub (J v) s' h1).1
  have e2 := eulerProduct_remove_finset T dd ld fun v _ s' h1 => ((I.exp k _ a v hn ua).2.1 _ b _ _ _ hm ub (J v) s' h1).2
  have E := (EP_cj_of_EP e1).uniq e2 fun v s' => by
    by_cases m' : v ∈ T
    · simp [cj, m']
    · simp only [if_neg m']
      have a' := ha v fun h => m' (Finset.mem_union_left _ h)
      have b' := hb v fun h => m' (Finset.mem_union_right _ h)
      obtain ⟨g, gn, G, -⟩ := I.glob k n a v hn
      obtain ⟨g', gn', -⟩ := I.glob k m b v hm
      obtain ⟨p1, p2, -⟩ := RankinSelbergTheory.le_unr hn hm g g' a' b' G.1 G.2 gn gn' (J v)
      have c1 := (I.exp k n a v hn ua).1 a'.1
      have c2 := (I.exp k m b v hm ub).1 b'.1
      rw [sat_of_hecke a'] at c1
      rw [sat_of_hecke b'] at c2
      have := cj_evq_eulP_eq_inv (v := v) c1.2 c2.2 s'
      rw [p1, p2]
      convert this using 1
  have e := congrFun E s
  intro z
  simp only [cj, hs, z, zero_mul, map_eq_zero, mul_eq_zero] at e
  exact e.elim h fun e' => (Finset.prod_ne_zero_iff.2 fun v _ => nz v) e'
theorem parameterLFactorInv_ne_zero₂ (x : Pt) {φ : Par x} {s : ℂ} (h : ∀ a ∈ φ, 0 < s.re + a.2) : ParameterLFactorInv φ s ≠ 0 := by
  refine Multiset.prod_ne_zero fun z => ?_
  obtain ⟨a, ha, e⟩ := Multiset.mem_map.1 z
  have p := h a ha
  have q0 := (LocalCoefficients.wlf.weil.phi x).2.2.1
  have q1 : (1 : ℝ) < x.q := by exact_mod_cast q0
  simp only [locOf] at e
  split_ifs at e with u
  · have n1 := IsUnramifiedIrreducible.norm LocalCoefficients.wlf.weil x u
    have w : 0 < (s + (a.2 : ℂ) + (a.1.2 : ℂ) / 2).re := by
      have : (0 : ℝ) ≤ a.1.2 := Nat.cast_nonneg _
      simp; linarith
    have e' := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.1 e)
    rw [norm_one, norm_mul, n1, one_mul, Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re] at e'
    have := Real.rpow_lt_one_of_one_lt_of_neg q1 (neg_lt_zero.2 w)
    linarith
  · exact one_ne_zero e
end TateFactorOrders
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace InverseLFactorOrders
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArchimedeanWhittakerTheory.TemperednessPoleOrders (od tn Ext Sim)
theorem od_tn_pos_of_mem {X Z : Multiset (ℤ × ℂ)} {t : ℝ} (b : ∀ x ∈ X, x.2.re < 1 / 2) (ht : t < 1 / 2) (m : ((0 : ℤ), -(t : ℂ)) ∈ X)
    (e : Ext 0 Z) : 0 < od t (tn X Z) := by
  refine ArchimedeanWhittakerTheory.TemperednessPoleOrders.tateProductOrder_pos (fun x hx => ?_) (Multiset.mem_bind.2 ⟨_, m, Multiset.mem_map.2 ⟨_, e.1, by simp⟩⟩)
  obtain ⟨y, my, h⟩ := Multiset.mem_bind.1 hx
  obtain ⟨z, mz, rfl⟩ := Multiset.mem_map.1 h
  have h1 := b y my
  have h2 := e.2 z mz
  simp only [Prod.snd_add, Complex.add_re, Complex.ofReal_re] at h2 ⊢
  linarith
theorem abs_re_complexParam_lt_half {k : Fld} [NumberField k] [IsCMField k] {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (u : π.Unitary) (w : CP k) :
    ∀ x ∈ π.parC w, |x.2.re| < 1 / 2 := fun x hx =>
  AutomorphicTensorProduct.ComplexGammaQuotient.abs_re_lt_half_of_mem_sum_parameter RankinSelbergTheory.Main.ms π hn u x (Multiset.mem_sum.2 ⟨w, Finset.mem_univ _, hx⟩)
end InverseLFactorOrders
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc InverseLFactorOrders
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArchimedeanWhittakerTheory.TemperednessPoleOrders (od tn Ext Sim weakTensor_of_isTensorAtGoodPlaces sim_pE_tn_of_WTen sim_tau exists_od_pos_of_od_bind_pos van embeddingParameter_eq_bind_complexParameter complexParameter_twist_eq_self)
theorem zeroX (C : AutomorphicTensorProduct.Core) (it : ArchimedeanWhittakerTheory.WeakTensorInfinitesimalCharacter) (pg : ArchimedeanWhittakerTheory.GammaZerosForceFiniteLZero) (tt : TwistsTempered) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (h3 : TotallyRealFunctoriality.T3F) (hs : TotallyRealFunctoriality.SmallExponentRigidity) : ZeroForcedByFormalParameter := by
  intro k _ _ hB n T π ρ B w ν t hp uπ uρ W rk sph h0 h1 mν mt l χ τ hl hχ tw
  have I := C.gl
  have O := own C
  have hk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := .inr inferInstance
  have uχ := Ar.unitary_hecke_of_finite_order hχ
  obtain ⟨z, tz⟩ := id tw
  have uτ : τ.Unitary := tz.1
  have Te := tt k n T l τ uτ (fun φ => (hl φ).2) tw
  have S' := hs S
  obtain ⟨A, hA⟩ := CMBaseChange.t1n I (finalT1 C) k hB {ρ} {cfT τ}
  have W' := weakTensor_of_isTensorAtGoodPlaces I hA
  have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ ({cfT τ} : Isob k) := by
    filter_upwards [sph_ev I {cfT τ}] with v hv
    exact ((S'.2 k (cfT τ) v uτ).2.2.2 (hv _ (Multiset.mem_singleton_self _))).1 fun a h => Te.1 v a h
  have uA : AutomorphicTensorProduct.Unit A := CMBaseChange.uni I k _ _ A (InfiniteExponentShift.one_unit uτ) (InfiniteExponentShift.one_unit uρ) tp (IsWeakTensorProduct₂.symm W')
  obtain ⟨u, hu⟩ := T.ne
  obtain ⟨a0, e0, hc, hN⟩ := sc_par S (Nat.succ_pos (2 * n)) (tw.cu hu)
  have nA : ∀ a ∈ A, π.rk < a.rk := fun a m => by
    by_contra c
    push Not at c
    have h1 := rk_lower S h3 hk u uρ uτ W' hc hN m
    have h2 : ρ.rk * a.rk ≤ ρ.rk * π.rk := Nat.mul_le_mul_left _ c
    rw [Nat.mul_comm ρ.rk π.rk] at h2
    omega
  have bρ := abs_re_complexParam_lt_half ρ.f ρ.2 uρ w
  have bπ := abs_re_complexParam_lt_half π.f π.2 uπ w
  have tl : t < 1 / 2 := by have := bρ _ mt; simp only [Complex.neg_re, Complex.ofReal_re, abs_neg] at this; exact (le_abs_self t).trans_lt this
  have νl : ν < 1 / 2 := by have := bπ _ mν; simp only [Complex.neg_re, Complex.ofReal_re, abs_neg] at this; exact (le_abs_self ν).trans_lt this
  obtain ⟨Z, sZ, eZ⟩ := sim_tau tz.2.2.1 (fun φ => (hl φ).1) w.1.embedding
  have o : 0 < od t (tn (pE {ρ} w.1.embedding) Z) := od_tn_pos_of_mem
    (by rw [embeddingParameter_eq_bind_complexParameter, Multiset.singleton_bind]; exact fun x m => (le_abs_self _).trans_lt (bρ x m)) tl
    (by rw [embeddingParameter_eq_bind_complexParameter, Multiset.singleton_bind]; exact mt) eZ
  rw [← ((sim_pE_tn_of_WTen it (InfiniteExponentShift.one_unit uρ) (InfiniteExponentShift.one_unit uτ) uA W' _).trans (Sim.rfl.tn sZ)).od, embeddingParameter_eq_bind_complexParameter] at o
  obtain ⟨a, ma, o⟩ := exists_od_pos_of_od_bind_pos o
  have o2 : 0 < od ν (π.f.parC w) := ArchimedeanWhittakerTheory.TemperednessPoleOrders.tateProductOrder_pos (fun x m => by
    have := (le_abs_self _).trans_lt (bπ x m); simp only [Complex.ofReal_re]; linarith) mν
  have V := van I pg (ρ := cf (a.f.tw χ) a.2) (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (uA a ma)) uπ (nA a ma)
    (by rwa [← complexParameter_twist_eq_self _ hχ] at o) o2
  have uA' := Ar.unit_tw uχ uA
  have rA' : ∀ a ∈ twI χ A, a.rk ≠ π.rk := fun a m => by
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
    exact (nA b mb).ne'
  have lt : ∀ σ ∈ B, σ.rk < 2 * n + 1 := fun σ m => by
    have h1 : σ.rk ≤ rank B := Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ m)
    have h2 := O.rk k _ _ _ W
    simp only [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton] at h2
    simp only [AutomorphicTensorProduct.rank] at h1
    omega
  have uB : ∀ σ : CF k, ((uu σ).tw χ).Unitary := fun σ => BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (BaseChangeAndInduction.UnitarityOfLifts.unitaryNormalisation_unitary σ)
  choose! L hL using fun a (m : a ∈ twI χ A) => ex_L I S T.S a.2 π.2 (uA' a m) uπ (rA' a m)
  choose! M hM using fun σ (m : σ ∈ B) => ex_L I S T.S (Nat.succ_pos (2 * n)) σ.2 uτ (uB σ) (lt σ m).ne'
  have E := (IsEntireEulerProduct.bind (twI χ A) fun a m => (hL a m).1).uniq (IsEntireEulerProduct.bind B fun σ m => (hM σ m).1.shift (yy σ)) fun v s => by
    by_cases m : v ∈ T.S
    · simp [uL, m]
    · simp only [uL, if_neg m]
      exact loc_id S τ π ρ A B χ v (isobaricParam_eq_tensor S hs h3 hk uρ uτ uA W' (fun v a h => Te.1 v a h) v)
        (par_B S h3 hk uπ uρ W (sph v m).1 (sph v m).2) s
  obtain ⟨P, Pd, ε, f, J, d, lf, zf⟩ := V
  have ma' : cf (a.f.tw χ) a.2 ∈ twI χ A := Multiset.mem_map_of_mem _ ma
  have z1 := (hL _ ma').2 P Pd ε f J d lf ((t : ℂ) + ν)
  rw [zf, zero_mul] at z1
  have e : ((twI χ A).map fun a => L a ((t : ℂ) + ν)).prod = (B.map fun σ => M σ ((t : ℂ) + ν + yy σ)).prod := congrFun E _
  rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, ma', z1⟩)] at e
  obtain ⟨σ, hσ, z2⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 e.symm)
  obtain ⟨Q, Qd, ε', JF⟩ := Ar.exists_jpss_factors I τ ((uu σ).tw χ) (Nat.succ_pos (2 * n)) σ.2
  obtain ⟨g, dg, -, lg⟩ := (I.ent k _ _ τ _ Q Qd ε' (Nat.succ_pos (2 * n)) σ.2 uτ (uB σ) JF).1 fun t ⟨h, _⟩ => (lt σ hσ).ne' h
  rw [(hM σ hσ).2 Q Qd ε' g JF dg lg, mul_eq_zero, Finset.prod_eq_zero_iff] at z2
  rcases z2 with h | ⟨v, m, h⟩
  · exact ⟨σ, hσ, g, ⟨Q, Qd, ε', JF, dg, lg⟩, by rw [← h]; congr 1; ring⟩
  · exfalso
    refine AutomorphicTensorProduct.Sl.evq_ne_zero_of_cuspidal_of_rank_lt I σ.2 (lt σ hσ) ?_ (Ar.le_symm I (Nat.succ_pos (2 * n)) σ.2 v (JF v)) _ h
    rcases Types.mem_S.1 m with b | b
    · exact tw.cu b
    · have := ((I.twC k n T l τ z τ z tz tz).2 _ b).2.1
      rwa [conjPlace_conjPlace₂] at this
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc InverseLFactorOrders ParameterMultisetUniqueness
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArchimedeanWhittakerTheory.TemperednessPoleOrders (od tn Ext Sim weakTensor_of_isTensorAtGoodPlaces sim_pE_tn_of_WTen sim_tau exists_od_pos_of_od_bind_pos van embeddingParameter_eq_bind_complexParameter complexParameter_twist_eq_self)
theorem zero_order_of_finite_part_vanishing (C : AutomorphicTensorProduct.Core) (it : ArchimedeanWhittakerTheory.WeakTensorInfinitesimalCharacter) (tz : FinitePartVanishesToPoleOrder) (tt : TwistsTempered) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (h3 : TotallyRealFunctoriality.T3F) (hs : TotallyRealFunctoriality.SmallExponentRigidity) : ZeroOrderAtHalf := by
  intro k _ _ hB n T π ρ B hp uπ uρ W rk sph bd l χ τ f hl hχ tw hf
  have I := C.gl
  have O := own C
  have hk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := .inr inferInstance
  have uχ := Ar.unitary_hecke_of_finite_order hχ
  obtain ⟨z, tzz⟩ := id tw
  have uτ : τ.Unitary := tzz.1
  have Te := tt k n T l τ uτ (fun φ => (hl φ).2) tw
  have S' := hs S
  obtain ⟨A, hA⟩ := CMBaseChange.t1n I (finalT1 C) k hB {ρ} {cfT τ}
  have W' := weakTensor_of_isTensorAtGoodPlaces I hA
  have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ ({cfT τ} : Isob k) := by
    filter_upwards [sph_ev I {cfT τ}] with v hv
    exact ((S'.2 k (cfT τ) v uτ).2.2.2 (hv _ (Multiset.mem_singleton_self _))).1 fun a h => Te.1 v a h
  have uA : AutomorphicTensorProduct.Unit A := CMBaseChange.uni I k _ _ A (InfiniteExponentShift.one_unit uτ) (InfiniteExponentShift.one_unit uρ) tp (IsWeakTensorProduct₂.symm W')
  obtain ⟨u, hu⟩ := T.ne
  obtain ⟨a0, e0, hc, hN⟩ := sc_par S (Nat.succ_pos (2 * n)) (tw.cu hu)
  have nA : ∀ a ∈ A, π.rk < a.rk := fun a m => by
    by_contra c
    push Not at c
    have h1 := rk_lower S h3 hk u uρ uτ W' hc hN m
    have h2 : ρ.rk * a.rk ≤ ρ.rk * π.rk := Nat.mul_le_mul_left _ c
    rw [Nat.mul_comm ρ.rk π.rk] at h2
    omega
  have pA : ∀ w : CP k, ∃ Z : Multiset (ℤ × ℂ), A.bind (fun a => a.f.parC w) = tn (ρ.f.parC w) Z ∧
      ((0 : ℤ), (0 : ℂ)) ∈ Z ∧ ∀ y ∈ Z, y.2 = 0 := fun w => by
    obtain ⟨Z, sZ, mZ, eZ⟩ := exists_similar_param_snd_eq_zero tzz.2.2.1 (fun φ => (hl φ).1) w.1.embedding
    have sm := (sim_pE_tn_of_WTen it (InfiniteExponentShift.one_unit uρ) (InfiniteExponentShift.one_unit uτ) uA W' w.1.embedding).trans (Sim.rfl.tn sZ)
    rw [embeddingParameter_eq_bind_complexParameter, embeddingParameter_eq_bind_complexParameter, Multiset.singleton_bind] at sm
    refine ⟨Z, smI _ _ (fun x m => ?_) sm.1 sm.2, mZ, eZ⟩
    rcases Multiset.mem_add.1 m with m | m
    · obtain ⟨a, ma, mx⟩ := Multiset.mem_bind.1 m
      exact abs_re_complexParam_lt_half a.f a.2 (uA a ma) w x mx
    · obtain ⟨y, my, m⟩ := Multiset.mem_bind.1 m
      obtain ⟨t, mt, rfl⟩ := Multiset.mem_map.1 m
      simpa [eZ t mt] using abs_re_complexParam_lt_half ρ.f ρ.2 uρ w y my
  have qA : ∀ a ∈ A, ∀ w, ∀ x ∈ a.f.parC w, |x.2.re| ≤ 1 / 4 := fun a ma w x mx => by
    obtain ⟨Z, e, -, eZ⟩ := pA w
    have m : x ∈ tn (ρ.f.parC w) Z := e ▸ Multiset.mem_bind.2 ⟨a, ma, mx⟩
    obtain ⟨y, my, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨t, mt, rfl⟩ := Multiset.mem_map.1 m
    simpa [eZ t mt] using (bd w).2 y my
  have cnt : ∀ w : CP k, projectionDatum (π.f.parC w) (ρ.f.parC w) (0, -1 / 2) ≤
      (A.map fun a => projectionDatum (a.f.parC w) (π.f.parC w) (0, -1 / 2)).sum := fun w => by
    obtain ⟨Z, e, mZ, -⟩ := pA w
    rw [← prs_bind_left, e, prs_swap]
    exact pairCount_le_pairCount_tensor mZ _
  have uA' := Ar.unit_tw uχ uA
  have rA' : ∀ a ∈ twI χ A, a.rk ≠ π.rk := fun a m => by
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
    exact (nA b mb).ne'
  have lt : ∀ σ ∈ B, σ.rk < 2 * n + 1 := fun σ m => by
    have h1 : σ.rk ≤ rank B := Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ m)
    have h2 := O.rk k _ _ _ W
    simp only [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton] at h2
    simp only [AutomorphicTensorProduct.rank] at h1
    omega
  have uB : ∀ σ : CF k, ((uu σ).tw χ).Unitary := fun σ => BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (BaseChangeAndInduction.UnitarityOfLifts.unitaryNormalisation_unitary σ)
  choose! L hL using fun a (m : a ∈ twI χ A) => ex_L I S T.S a.2 π.2 (uA' a m) uπ (rA' a m)
  choose! M hM using fun σ (m : σ ∈ B) => ex_L I S T.S (Nat.succ_pos (2 * n)) σ.2 uτ (uB σ) (lt σ m).ne'
  have E := (IsEntireEulerProduct.bind (twI χ A) fun a m => (hL a m).1).uniq (IsEntireEulerProduct.bind B fun σ m => (hM σ m).1.shift (yy σ)) fun v s => by
    by_cases m : v ∈ T.S
    · simp [uL, m]
    · simp only [uL, if_neg m]
      exact loc_id S τ π ρ A B χ v (isobaricParam_eq_tensor S hs h3 hk uρ uτ uA W' (fun v a h => Te.1 v a h) v)
        (par_B S h3 hk uπ uρ W (sph v m).1 (sph v m).2) s
  have oL : ∀ a ∈ A, ((∑ w, projectionDatum (a.f.parC w) (π.f.parC w) (0, -1 / 2) : ℕ) : ℕ∞) ≤
      analyticOrderAt (L (cf (a.f.tw χ) a.2)) (1 / 2) := fun a ma => by
    have ma' : cf (a.f.tw χ) a.2 ∈ twI χ A := Multiset.mem_map_of_mem _ ma
    have ua' := uA' _ ma'
    obtain ⟨P, Pd, ε, J⟩ := Ar.exists_jpss_factors I (a.f.tw χ) π.f a.2 π.2
    obtain ⟨g, d, -, lg⟩ := (I.ent k _ _ (a.f.tw χ) π.f P Pd ε a.2 π.2 ua' uπ J).1 fun t ⟨h, _⟩ => (nA a ma).ne' h
    have o := tz k _ _ (a.f.tw χ) π.f g π.2 (nA a ma) ua' uπ
      (fun w => ⟨by rw [complexParameter_twist_eq_self _ hχ]; exact qA a ma w, (bd w).1⟩) ⟨P, Pd, ε, J, d, lg⟩
    simp only [complexParameter_twist_eq_self _ hχ] at o
    have e : L (cf (a.f.tw χ) a.2) = fun s => g s * ∏ v ∈ T.S, evq v (P v) s :=
      funext fun s => (hL _ ma').2 P Pd ε g J d lg s
    have a1 : AnalyticAt ℂ g (1 / 2) := d.analyticAt _
    have a2 : AnalyticAt ℂ (fun s => ∏ v ∈ T.S, evq v (P v) s) (1 / 2) :=
      (Differentiable.fun_finsetProd fun v _ => BaseChangeAndInduction.G.differentiable_evalQPow (x := ptV k v) (P v)).analyticAt _
    rw [e]
    refine o.trans ?_
    rw [show (fun s => g s * ∏ v ∈ T.S, evq v (P v) s) = g * fun s => ∏ v ∈ T.S, evq v (P v) s from rfl,
      analyticOrderAt_mul a1 a2]
    exact le_self_add
  have oM : ∀ σ ∈ B, analyticOrderAt (fun s => M σ (s + yy σ)) (1 / 2) = analyticOrderAt (f σ) (1 / 2 + yy σ) := fun σ m => by
    obtain ⟨Q, Qd, ε', JF, dg, lg⟩ := hf σ m
    have e : M σ = f σ * fun s => ∏ v ∈ T.S, evq v (Q v) s := funext fun s => (hM σ m).2 Q Qd ε' (f σ) JF dg lg s
    have a1 : AnalyticAt ℂ (f σ) (1 / 2 + yy σ) := dg.analyticAt _
    have a2 : AnalyticAt ℂ (fun s => ∏ v ∈ T.S, evq v (Q v) s) (1 / 2 + yy σ) :=
      (Differentiable.fun_finsetProd fun v _ => BaseChangeAndInduction.G.differentiable_evalQPow (x := ptV k v) (Q v)).analyticAt _
    have nz : analyticOrderAt (fun s => ∏ v ∈ T.S, evq v (Q v) s) (1 / 2 + yy σ) = 0 := by
      refine a2.analyticOrderAt_eq_zero.2 (Finset.prod_ne_zero_iff.2 fun v mv => ?_)
      refine AutomorphicTensorProduct.Sl.evq_ne_zero_of_cuspidal_of_rank_lt I σ.2 (lt σ m) ?_ (Ar.le_symm I (Nat.succ_pos (2 * n)) σ.2 v (JF v)) _
      rcases Types.mem_S.1 mv with b | b
      · exact tw.cu b
      · have := ((I.twC k n T l τ z τ z tzz tzz).2 _ b).2.1
        rwa [conjPlace_conjPlace₂] at this
    rw [ord_shift, e, analyticOrderAt_mul a1 a2, nz, add_zero]
  have dL : ∀ a ∈ twI χ A, AnalyticAt ℂ (L a) (1 / 2) := fun a m => (hL a m).1.1.analyticAt _
  have dM : ∀ σ ∈ B, AnalyticAt ℂ (fun s => M σ (s + yy σ)) (1 / 2) := fun σ m =>
    ((hM σ m).1.shift (yy σ)).1.analyticAt _
  have e1 := (ord_prod (twI χ A) L (1 / 2) dL).1
  have e2 := (ord_prod B (fun σ s => M σ (s + yy σ)) (1 / 2) dM).1
  have e3 : (B.map fun σ => analyticOrderAt (f σ) (1 / 2 + yy σ)).sum = ((twI χ A).map fun a => analyticOrderAt (L a) (1 / 2)).sum := by
    rw [← e1, show (fun s => ((twI χ A).map fun a => L a s).prod) = fun s => (B.map fun σ => M σ (s + yy σ)).prod from E, e2]
    exact congrArg _ (Multiset.map_congr rfl fun σ m => (oM σ m).symm)
  rw [e3, twI, Multiset.map_map]
  have e4 : ∑ w, projectionDatum (π.f.parC w) (ρ.f.parC w) (0, -1 / 2) ≤ (A.map fun a => ∑ w, projectionDatum (a.f.parC w) (π.f.parC w) (0, -1 / 2)).sum := by
    rw [← sum_swap]
    exact Finset.sum_le_sum fun w _ => cnt w
  refine (Nat.cast_le.2 e4).trans ?_
  rw [Nat.cast_multiset_sum, Multiset.map_map]
  exact Multiset.sum_map_le_sum_map _ _ oL
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace TateFactorOrders
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl DirichletSeriesPositivity SymmetricPowerDeduction.Loc
open ArchimedeanWhittakerTheory.TemperednessPoleOrders (od tn Sim embeddingParameter_eq_bind_complexParameter complexParameter_twist_eq_self)
open InverseLFactorOrders (evq_eq_parameterLFactorInv abs_re_complexParam_lt_half)
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem eps_d (I : In) {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (w : AutomorphicTensorProduct.Pl k) : Differentiable ℂ (ε w) := by
  obtain ⟨g, ge, G, -⟩ := I.glob k n π w hn
  obtain ⟨g', ge', -⟩ := I.glob k m π' w hm
  obtain ⟨c, f, -, e⟩ := LocalHarmonicAnalysis.Ja.mono_LE g g' G.1 G.2 ge ge' (J w)
  have q0 : (SymplecticTransfer.qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zero_lt_one.trans (SymplecticTransfer.one_lt_residueCard₇ w)).ne'
  rw [show ε w = _ from funext e]
  exact ((differentiable_id.const_mul _).neg.const_cpow (.inl q0)).const_mul _
theorem eps_n (I : In) {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {P Pd ε} (hn : 0 < n) (hm : 0 < m)
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (w : AutomorphicTensorProduct.Pl k) (s : ℂ) : ε w s ≠ 0 := by
  obtain ⟨g, ge, G, -⟩ := I.glob k n π w hn
  obtain ⟨g', ge', -⟩ := I.glob k m π' w hm
  exact (LocalHarmonicAnalysis.Ja.mono_LE g g' G.1 G.2 ge ge' (J w)).ne s
theorem exists_induced_complexParam [IsTotallyComplex k] (π : Cusp k (Fin n)) : ∃ l z, RankinSelbergTheory.Ind π 0 0 l z ∧ ∀ w, π.parC w = Finset.univ.val.map fun i => (l w i, z w i) := by
  choose A _ hA hM using fun w => (((LocalHarmonicAnalysis.locAll.2.1 k n π).2 w).1 _).2 rfl
  have := AutomorphicTensorProduct.Sl.empty_case (k := k)
  exact ⟨fun w i => (A w i).1, fun w i => (A w i).2, ⟨fun w => isEmptyElim w, fun w => ⟨_, le_rfl, Loc.isGK_span_prin, hM w⟩⟩, fun w => hA w⟩
end TateFactorOrders
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl DirichletSeriesPositivity SymmetricPowerDeduction.Loc TateFactorOrders
open ArchimedeanWhittakerTheory.TemperednessPoleOrders (od tn Sim embeddingParameter_eq_bind_complexParameter complexParameter_twist_eq_self)
open InverseLFactorOrders (evq_eq_parameterLFactorInv abs_re_complexParam_lt_half)
theorem zeroMirrorImageOrder_of_inputs (I : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) (tt : TwistsTempered) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : ZeroMirrorImageOrder := by
  intro k _ _ hB n T σ x hp uσ rk sph x0 x1
  refine ⟨(∑ w, ((σ.f.parC w).map fun y => y.1.natAbs).sum) + 1, ?_⟩
  rintro l χ τ f hl hχ tw ⟨P, Pd, ε, J, df, lf⟩ hf
  have uχ := Ar.unitary_hecke_of_finite_order hχ
  obtain ⟨z, tz⟩ := id tw
  have uτ : τ.Unitary := tz.1
  have Te := tt k n T l τ uτ (fun φ => by have := (hl φ).2; omega) tw
  have uρ : (σ.f.tw χ).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ uσ
  have hn := Nat.succ_pos (2 * n)
  have hm : 0 < σ.rk := σ.2
  have ne : 2 * n + 1 ≠ σ.rk := by omega
  have nd : ∀ t, ¬ RankinSelbergTheory.Du τ (σ.f.tw χ) t := fun t ⟨h, _⟩ => ne h
  obtain ⟨a, b, hab⟩ := I.fe k _ _ τ (σ.f.tw χ) hn hm uτ uρ
  have hG := hab τ (σ.f.tw χ) uτ uρ (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨fd, dd, -, ld, -⟩ := BaseChangeAndInduction.exists_entire_hasProd_dual_eulerProduct RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.part RankinSelbergTheory.Main.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds hn hm uτ uρ J nd
  obtain ⟨F, h1, hc⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin RankinSelbergTheory.Main.sha hn hm J
  have fe := BaseChangeAndInduction.FunctionalEquationAuxFactorRemoval.global_functional_equation_without_auxiliary_factor hG J df dd lf ld F h1 hc
  have nz : ∀ v, evq v (P v) (1 - x) ≠ 0 := fun v => by
    rw [evq_eq_parameterLFactorInv I S hn hm (J v)]
    refine parameterLFactorInv_ne_zero₂ _ fun c m => ?_
    obtain ⟨a', ha', b', hb', -, e⟩ := SymmetricPowerDeduction.Loc.mem_tensorParameter.1 m
    have t0 : a'.2 = 0 := Te.1 v a' ha'
    have sm := abs_lt.1 (((hs S).2 k (cf (σ.f.tw χ) σ.2) v uρ).1 b' hb')
    rw [e, t0, zero_add]
    simp
    linarith [sm.1]
  have hd : fd (1 - x) ≠ 0 := fd_ne I hn hm uτ uρ J df lf dd ld (by simp) nz hf
  have hE : (fun s => ∏ᶠ v, ε v s) = fun s => ∏ v ∈ F, ε v s := funext fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra h; exact hv (by show ε v s = 1; rw [h1 v h]; rfl)
  have dE : Differentiable ℂ fun s => ∏ᶠ v, ε v s := by
    rw [hE]; exact Differentiable.fun_finsetProd fun v _ => eps_d I hn hm J v
  have nE : (∏ᶠ v, ε v (x : ℂ)) ≠ 0 := by
    rw [congrFun hE]
    exact Finset.prod_ne_zero_iff.2 fun v _ => eps_n I hn hm J v _
  obtain ⟨l1, z1, i1, p1⟩ := exists_induced_complexParam τ
  obtain ⟨l2, z2, i2, p2⟩ := exists_induced_complexParam (σ.f.tw χ)
  obtain ⟨c, c0, hM⟩ := M k _ _ τ (σ.f.tw χ) _ _ _ _ _ _ _ _ a b hn hm uτ uρ i1 i2 hG
  have := AutomorphicTensorProduct.Sl.empty_case (k := k)
  have eG : MeromorphicEq (a / b) fun s => c * ∏ w, ∏ i, ∏ j, gC (l1 w i + l2 w j) (z1 w i + z2 w j) s :=
    hM.trans (MeromorphicEq.of_eq fun s => by rw [Finset.univ_eq_empty (α := RP k), Finset.prod_empty, mul_one])
  have hod : ∀ w, od x (tn (Finset.univ.val.map fun i => (l1 w i, z1 w i)) (Finset.univ.val.map fun j => (l2 w j, z2 w j))) =
      (σ.f.parC w).count (0, (-x : ℂ)) := fun w => by
    rw [← p1, ← p2, complexParameter_twist_eq_self _ hχ]
    have sT := similar_param_of_weight tz.2.2.1 (fun φ => (hl φ).1) w.1.embedding
    rw [embeddingParameter_eq_bind_complexParameter, Multiset.singleton_bind] at sT
    rw [(sT.tn Sim.rfl).od x]
    refine od_tn_eq_count x0 x1 ⟨n, by omega⟩ _ (by simp) (abs_re_complexParam_lt_half σ.f σ.2 uσ w) fun i hi y hy e => ?_
    have e' : y.1 = 2 * ((l.st w.1.embedding : ℤ) * ((n : ℤ) - i)) := by
      linarith
    have d0 : (n : ℤ) - i ≠ 0 := fun h => hi (Fin.ext (by simp; omega))
    have d1 := Int.one_le_abs d0
    have st := (hl w.1.embedding).2
    have b1 : y.1.natAbs ≤ ((σ.f.parC w).map fun y => y.1.natAbs).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun y : ℤ × ℂ => y.1.natAbs) hy)
    have b2 := Finset.single_le_sum (f := fun w => ((σ.f.parC w).map fun y => y.1.natAbs).sum) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ w)
    have b3 : (y.1.natAbs : ℤ) < l.st w.1.embedding := by
      have := b1.trans b2
      omega
    rw [Int.natCast_natAbs, e', abs_mul, abs_mul, abs_two, Nat.abs_cast] at b3
    have b5 := mul_le_mul_of_nonneg_left d1 (Int.natCast_nonneg (l.st w.1.embedding))
    have : (0 : ℤ) ≤ l.st w.1.embedding := Int.natCast_nonneg _
    linarith
  have oG : HasOrd (fun s => c * ∏ w, ∏ i, ∏ j, gC (l1 w i + l2 w j) (z1 w i + z2 w j) s) x
      ((∑ w, (σ.f.parC w).count (0, (-x : ℂ)) : ℕ) : ℤ) := by
    have o := (hasOrd_zero (f := fun _ => c) (x := (x : ℂ)) analyticAt_const c0).mul (ord_all l1 z1 l2 z2 (x : ℂ))
    rw [Finset.sum_congr rfl fun w _ => hod w, zero_add] at o
    push_cast
    exact o
  exact ord_main df dd hG.2.1 hG.2.2.2.1 dE nE fe hd eG oG
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
namespace PositiveOrderVanishing
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl DirichletSeriesPositivity SymmetricPowerDeduction.Loc
open ArchimedeanWhittakerTheory.TemperednessPoleOrders (od tn Sim embeddingParameter_eq_bind_complexParameter complexParameter_twist_eq_self)
open InverseLFactorOrders (evq_eq_parameterLFactorInv abs_re_complexParam_lt_half)
open TateFactorOrders (exists_induced_complexParam ord_all eps_d eps_n)
theorem od_nonneg₂ {t : ℂ} {X : Multiset (ℤ × ℂ)} (b : ∀ x ∈ X, t.re + x.2.re < 1) : 0 ≤ od t X := by
  have z : ∀ x ∈ X, complexGammaRatioOrder t x = pole (t + BaseChangeAndInduction.Ar.yv x) := fun x m => by
    rw [complexGammaRatioOrder, pole, pole, if_neg (t := (1 : ℤ)) (c := ∃ n : ℕ, 1 - t - x.2 + (x.1.natAbs : ℂ) / 2 = -n), sub_zero]
    rintro ⟨j, e⟩
    have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.natCast_re, Complex.neg_re] at this
    have := b x m
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    have : (0 : ℝ) ≤ x.1.natAbs := Nat.cast_nonneg _
    linarith
  rw [od, Multiset.map_congr _root_.rfl z]
  refine Multiset.sum_nonneg fun a ha => ?_
  obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 ha
  rw [pole]; split_ifs <;> omega
theorem zero_main {f fd a b Ee G : ℂ → ℂ} {t : ℂ} {D : ℤ} (df : Differentiable ℂ f) (dd : Differentiable ℂ fd)
    (db : Differentiable ℂ b) (b0 : b ≠ 0) (dE : Differentiable ℂ Ee)
    (feq : ∀ s, f s * b s = a s * Ee s * fd (1 - s)) (eG : MeromorphicEq (a / b) G) (oG : HasOrd G t D) (hD : 0 < D) :
    f t = 0 := by
  obtain ⟨z0, hz0⟩ : ∃ z, b z ≠ 0 := by
    by_contra h; push Not at h; exact b0 (funext h)
  have mb := BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire db hz0
  have e : MeromorphicEq f fun s => G s * (Ee s * fd (1 - s)) := (mb.ne.and eG).mono fun s h => by
    obtain ⟨h1, h2⟩ := h
    show f s = G s * (Ee s * fd (1 - s))
    rw [← h2, Pi.div_apply]
    field_simp
    linear_combination feq s
  have d1 : Differentiable ℂ fun s : ℂ => 1 - s := (differentiable_const 1).sub differentiable_id
  have aH : AnalyticAt ℂ (fun s => Ee s * fd (1 - s)) t := (dE.mul (dd.comp d1)).analyticAt t
  by_contra c
  have m := e.order t
  have o0 : meromorphicOrderAt f t = 0 := by
    rw [(df.analyticAt t).meromorphicOrderAt_eq, (df.analyticAt t).analyticOrderAt_eq_zero.2 c]; rfl
  have nn : 0 ≤ meromorphicOrderAt (fun s => Ee s * fd (1 - s)) t := aH.meromorphicOrderAt_nonneg
  rw [o0] at m
  have mm := meromorphicOrderAt_mul oG.1 aH.meromorphicAt (x := t)
  have e2 : (fun s => G s * (Ee s * fd (1 - s))) = G * fun s => Ee s * fd (1 - s) := rfl
  rw [e2, mm, oG.2] at m
  cases h : meromorphicOrderAt (fun s => Ee s * fd (1 - s)) t with
  | top => simp [h] at m
  | coe r =>
    rw [h] at m nn
    have r0 : 0 ≤ r := by exact_mod_cast nn
    have : (0 : ℤ) = D + r := by exact_mod_cast m
    omega
variable {k : Fld} [NumberField k] [IsCMField k]
theorem re_one {π : CF k} (u : π.f.Unitary) (r : π.rk = 1) (w : CP k) : ∀ y ∈ π.f.parC w, y.2.re = 0 := fun y m => by
  have L := (LocalHarmonicAnalysis.locAll.2.1 k _ π.f).2 w
  have b := RankinSelbergTheory.UnitaryExponents.msC u w ((L.1 _).2 rfl) _ m
  rw [r] at b
  simp only [Nat.cast_one, sub_self, zero_div] at b
  exact abs_nonpos_iff.1 b
theorem vanishes_at_add_of_order_pos (I : In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) {ρ π : CF k} (uρ : ρ.f.Unitary) (u : π.f.Unitary) (r : π.rk = 1) (lt : π.rk < ρ.rk)
    {w : CP k} {t ν : ℝ} (t1 : t < 1 / 2) (o : 0 < od t (ρ.f.parC w)) (mν : ((0 : ℤ), (-ν : ℂ)) ∈ π.f.parC w) :
    Van ρ π ((t : ℂ) + ν) := by
  have hn := ρ.2
  have hm := π.2
  have ν0 : ν = 0 := by simpa using re_one u r w _ mν
  subst ν0
  obtain ⟨P, Pd, ε, J⟩ := Ar.exists_jpss_factors I ρ.f π.f hn hm
  have nd : ∀ t, ¬ RankinSelbergTheory.Du ρ.f π.f t := fun t ⟨h, _⟩ => by omega
  obtain ⟨f, df, -, lf⟩ := (I.ent k _ _ ρ.f π.f P Pd ε hn hm uρ u J).1 nd
  refine ⟨P, Pd, ε, f, J, df, lf, ?_⟩
  obtain ⟨a, b, hab⟩ := I.fe k _ _ ρ.f π.f hn hm uρ u
  have hG := hab ρ.f π.f uρ u (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨fd, dd, -, ld, -⟩ := BaseChangeAndInduction.exists_entire_hasProd_dual_eulerProduct RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.part RankinSelbergTheory.Main.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds hn hm uρ u J nd
  obtain ⟨F, h1, hc⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin RankinSelbergTheory.Main.sha hn hm J
  have fe := BaseChangeAndInduction.FunctionalEquationAuxFactorRemoval.global_functional_equation_without_auxiliary_factor hG J df dd lf ld F h1 hc
  have hE : (fun s => ∏ᶠ v, ε v s) = fun s => ∏ v ∈ F, ε v s := funext fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra h; exact hv (by show ε v s = 1; rw [h1 v h]; rfl)
  have dE : Differentiable ℂ fun s => ∏ᶠ v, ε v s := by
    rw [hE]; exact Differentiable.fun_finsetProd fun v _ => eps_d I hn hm J v
  obtain ⟨l1, z1, i1, p1⟩ := exists_induced_complexParam ρ.f
  obtain ⟨l2, z2, i2, p2⟩ := exists_induced_complexParam π.f
  obtain ⟨c, c0, hM⟩ := M k _ _ ρ.f π.f _ _ _ _ _ _ _ _ a b hn hm uρ u i1 i2 hG
  have := AutomorphicTensorProduct.Sl.empty_case (k := k)
  have eG : MeromorphicEq (a / b) fun s => c * ∏ w, ∏ i, ∏ j, gC (l1 w i + l2 w j) (z1 w i + z2 w j) s :=
    hM.trans (MeromorphicEq.of_eq fun s => by rw [Finset.univ_eq_empty (α := RP k), Finset.prod_empty, mul_one])
  have oG := (hasOrd_zero (f := fun _ => c) (x := (t : ℂ)) analyticAt_const c0).mul (ord_all l1 z1 l2 z2 (t : ℂ))
  rw [zero_add] at oG
  have nn : ∀ v, 0 ≤ od t (tn (Finset.univ.val.map fun i => (l1 v i, z1 v i)) (Finset.univ.val.map fun j => (l2 v j, z2 v j))) := fun v => by
    rw [← p1, ← p2]
    refine od_nonneg₂ fun x hx => ?_
    obtain ⟨y, my, h⟩ := Multiset.mem_bind.1 hx
    obtain ⟨z, mz, rfl⟩ := Multiset.mem_map.1 h
    have h1 := abs_lt.1 (abs_re_complexParam_lt_half ρ.f hn uρ v y my)
    have h2 := re_one u r v z mz
    simp only [Prod.snd_add, Complex.add_re, Complex.ofReal_re, h2]
    linarith [h1.2]
  have pw : 0 < od t (tn (Finset.univ.val.map fun i => (l1 w i, z1 w i)) (Finset.univ.val.map fun j => (l2 w j, z2 w j))) := by
    rw [← p1, ← p2]
    have c1 : Multiset.card (π.f.parC w) = 1 := (BaseChangeAndInduction.Ar.card_complexParam LocalHarmonicAnalysis.locAll.2.1 π.f w).trans r
    obtain ⟨y, hy⟩ := Multiset.card_eq_one.1 c1
    rw [hy] at mν ⊢
    rw [← Multiset.mem_singleton.1 mν]
    have e : tn (ρ.f.parC w) {((0 : ℤ), (-((0 : ℝ) : ℂ)))} = ρ.f.parC w := by
      have e0 : ∀ x : ℤ × ℂ, x + ((0 : ℤ), (-((0 : ℝ) : ℂ))) = x := fun x => by
        refine Prod.ext ?_ ?_ <;> simp
      simp only [tn, Multiset.map_singleton, e0]
      exact (Multiset.bind_singleton _ id).trans (Multiset.map_id _)
    rwa [e]
  have pD := Finset.sum_pos' (s := Finset.univ) (fun v _ => nn v) ⟨w, Finset.mem_univ _, pw⟩
  have z := zero_main df dd hG.2.1 hG.2.2.2.1 dE fe eG oG pD
  simpa using z
end PositiveOrderVanishing
end CyclicBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc InverseLFactorOrders
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open ArchimedeanWhittakerTheory.TemperednessPoleOrders (od tn Ext Sim weakTensor_of_isTensorAtGoodPlaces sim_pE_tn_of_WTen sim_tau exists_od_pos_of_od_bind_pos embeddingParameter_eq_bind_complexParameter complexParameter_twist_eq_self)
theorem zeroX2 (C : AutomorphicTensorProduct.Core) (it : ArchimedeanWhittakerTheory.WeakTensorInfinitesimalCharacter) (pg : RankinSelbergTheory.PoleAnalysis.PoleG2) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) (tt : TwistsTempered) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (h3 : TotallyRealFunctoriality.T3F) (hs : TotallyRealFunctoriality.SmallExponentRigidity) : ZeroForcedByFormalParameter := by
  intro k _ _ hB n T π ρ B w ν t hp uπ uρ W rk sph h0 h1 mν mt l χ τ hl hχ tw
  have I := C.gl
  have O := own C
  have hk : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k := .inr inferInstance
  have uχ := Ar.unitary_hecke_of_finite_order hχ
  obtain ⟨z, tz⟩ := id tw
  have uτ : τ.Unitary := tz.1
  have Te := tt k n T l τ uτ (fun φ => (hl φ).2) tw
  have S' := hs S
  obtain ⟨A, hA⟩ := CMBaseChange.t1n I (finalT1 C) k hB {ρ} {cfT τ}
  have W' := weakTensor_of_isTensorAtGoodPlaces I hA
  have tp : CMBaseChange.IsTemperedAlmostEverywhere₃ ({cfT τ} : Isob k) := by
    filter_upwards [sph_ev I {cfT τ}] with v hv
    exact ((S'.2 k (cfT τ) v uτ).2.2.2 (hv _ (Multiset.mem_singleton_self _))).1 fun a h => Te.1 v a h
  have uA : AutomorphicTensorProduct.Unit A := CMBaseChange.uni I k _ _ A (InfiniteExponentShift.one_unit uτ) (InfiniteExponentShift.one_unit uρ) tp (IsWeakTensorProduct₂.symm W')
  obtain ⟨u, hu⟩ := T.ne
  obtain ⟨a0, e0, hc, hN⟩ := sc_par S (Nat.succ_pos (2 * n)) (tw.cu hu)
  have nA : ∀ a ∈ A, π.rk < a.rk := fun a m => by
    by_contra c
    push Not at c
    have h1 := rk_lower S h3 hk u uρ uτ W' hc hN m
    have h2 : ρ.rk * a.rk ≤ ρ.rk * π.rk := Nat.mul_le_mul_left _ c
    rw [Nat.mul_comm ρ.rk π.rk] at h2
    omega
  have bρ := abs_re_complexParam_lt_half ρ.f ρ.2 uρ w
  have bπ := abs_re_complexParam_lt_half π.f π.2 uπ w
  have tl : t < 1 / 2 := by have := bρ _ mt; simp only [Complex.neg_re, Complex.ofReal_re, abs_neg] at this; exact (le_abs_self t).trans_lt this
  have νl : ν < 1 / 2 := by have := bπ _ mν; simp only [Complex.neg_re, Complex.ofReal_re, abs_neg] at this; exact (le_abs_self ν).trans_lt this
  obtain ⟨Z, sZ, eZ⟩ := sim_tau tz.2.2.1 (fun φ => (hl φ).1) w.1.embedding
  have o : 0 < od t (tn (pE {ρ} w.1.embedding) Z) := od_tn_pos_of_mem
    (by rw [embeddingParameter_eq_bind_complexParameter, Multiset.singleton_bind]; exact fun x m => (le_abs_self _).trans_lt (bρ x m)) tl
    (by rw [embeddingParameter_eq_bind_complexParameter, Multiset.singleton_bind]; exact mt) eZ
  rw [← ((sim_pE_tn_of_WTen it (InfiniteExponentShift.one_unit uρ) (InfiniteExponentShift.one_unit uτ) uA W' _).trans (Sim.rfl.tn sZ)).od, embeddingParameter_eq_bind_complexParameter] at o
  obtain ⟨a, ma, o⟩ := exists_od_pos_of_od_bind_pos o
  have o2 : 0 < od ν (π.f.parC w) := ArchimedeanWhittakerTheory.TemperednessPoleOrders.tateProductOrder_pos (fun x m => by
    have := (le_abs_self _).trans_lt (bπ x m); simp only [Complex.ofReal_re]; linarith) mν
  have V : AutomorphicTensorProduct.Sl.Van (cf (a.f.tw χ) a.2) π ((t : ℂ) + ν) := by
    have uρ' : (cf (a.f.tw χ) a.2).f.Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (uA a ma)
    have o' : 0 < od t ((cf (a.f.tw χ) a.2).f.parC w) := by rwa [← complexParameter_twist_eq_self _ hχ] at o
    rcases Nat.lt_or_ge 1 π.rk with r | r
    · exact ArchimedeanWhittakerTheory.ArchimedeanTemperednessViaPoles.vanishing_of_rank_lt I pg uρ' uπ r (nA a ma) o' o2
    · exact PositiveOrderVanishing.vanishes_at_add_of_order_pos I M uρ' uπ (le_antisymm r π.2) (nA a ma) tl o' mν
  have uA' := Ar.unit_tw uχ uA
  have rA' : ∀ a ∈ twI χ A, a.rk ≠ π.rk := fun a m => by
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
    exact (nA b mb).ne'
  have lt : ∀ σ ∈ B, σ.rk < 2 * n + 1 := fun σ m => by
    have h1 : σ.rk ≤ rank B := Multiset.single_le_sum (by simp) _ (Multiset.mem_map_of_mem _ m)
    have h2 := O.rk k _ _ _ W
    simp only [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton] at h2
    simp only [AutomorphicTensorProduct.rank] at h1
    omega
  have uB : ∀ σ : CF k, ((uu σ).tw χ).Unitary := fun σ => BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ uχ (BaseChangeAndInduction.UnitarityOfLifts.unitaryNormalisation_unitary σ)
  choose! L hL using fun a (m : a ∈ twI χ A) => ex_L I S T.S a.2 π.2 (uA' a m) uπ (rA' a m)
  choose! M hM using fun σ (m : σ ∈ B) => ex_L I S T.S (Nat.succ_pos (2 * n)) σ.2 uτ (uB σ) (lt σ m).ne'
  have E := (IsEntireEulerProduct.bind (twI χ A) fun a m => (hL a m).1).uniq (IsEntireEulerProduct.bind B fun σ m => (hM σ m).1.shift (yy σ)) fun v s => by
    by_cases m : v ∈ T.S
    · simp [uL, m]
    · simp only [uL, if_neg m]
      exact loc_id S τ π ρ A B χ v (isobaricParam_eq_tensor S hs h3 hk uρ uτ uA W' (fun v a h => Te.1 v a h) v)
        (par_B S h3 hk uπ uρ W (sph v m).1 (sph v m).2) s
  obtain ⟨P, Pd, ε, f, J, d, lf, zf⟩ := V
  have ma' : cf (a.f.tw χ) a.2 ∈ twI χ A := Multiset.mem_map_of_mem _ ma
  have z1 := (hL _ ma').2 P Pd ε f J d lf ((t : ℂ) + ν)
  rw [zf, zero_mul] at z1
  have e : ((twI χ A).map fun a => L a ((t : ℂ) + ν)).prod = (B.map fun σ => M σ ((t : ℂ) + ν + yy σ)).prod := congrFun E _
  rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, ma', z1⟩)] at e
  obtain ⟨σ, hσ, z2⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 e.symm)
  obtain ⟨Q, Qd, ε', JF⟩ := Ar.exists_jpss_factors I τ ((uu σ).tw χ) (Nat.succ_pos (2 * n)) σ.2
  obtain ⟨g, dg, -, lg⟩ := (I.ent k _ _ τ _ Q Qd ε' (Nat.succ_pos (2 * n)) σ.2 uτ (uB σ) JF).1 fun t ⟨h, _⟩ => (lt σ hσ).ne' h
  rw [(hM σ hσ).2 Q Qd ε' g JF dg lg, mul_eq_zero, Finset.prod_eq_zero_iff] at z2
  rcases z2 with h | ⟨v, m, h⟩
  · exact ⟨σ, hσ, g, ⟨Q, Qd, ε', JF, dg, lg⟩, by rw [← h]; congr 1; ring⟩
  · exfalso
    refine AutomorphicTensorProduct.Sl.evq_ne_zero_of_cuspidal_of_rank_lt I σ.2 (lt σ hσ) ?_ (Ar.le_symm I (Nat.succ_pos (2 * n)) σ.2 v (JF v)) _ h
    rcases Types.mem_S.1 m with b | b
    · exact tw.cu b
    · have := ((I.twC k n T l τ z τ z tz tz).2 _ b).2.1
      rwa [conjPlace_conjPlace₂] at this
end CyclicBaseChange
end
end
