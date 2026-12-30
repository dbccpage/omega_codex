import Gln.Functoriality.SmallRank.LFunctions.SolubleConverseTheorem.Statement
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FrobeniusReciprocity
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.LambdaProduct
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.LocalFactorInductivity₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
variable {F K : Fld} [NumberField F] [NumberField K]

theorem idx_eq (h : F ≤ K) (w : AutomorphicTensorProduct.Pl K) : letI := (incl h).toAlgebra
    (LocalInertiaGroup K (ptV K w).P).relIndex (LocalInertiaGroup F (ptV K w).P) = (w.under (𝓞 F)).asIdeal.ramificationIdx' w.asIdeal := by
  let _ := (incl h).toAlgebra
  have := (ptV K w).max
  have ov : (ptV K w).P.under (𝓞 K) = w.asIdeal := (ptV K w).ov
  have : IsScalarTower F K Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have := w.isPrime
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 F)).ne_bot, ← ov,
    WeilDeligneTheory.ram_eq, galoisFixingSubgroupOfAlgebra_eq_gal, galoisFixingSubgroupOfAlgebra_eq_gal, ← Subgroup.inf_relIndex_right (Gal K), LocalInertiaGroup, LocalInertiaGroup, inf_left_comm,
    inf_eq_left.2 (Gal_anti h)]

theorem ram_ae (h : F ≤ K) : ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite,
    (LocalInertiaGroup K (ptV K w).P).relIndex (LocalInertiaGroup F (ptV K w).P) = 1 := by
  let _ := (incl h).toAlgebra
  let _ := FractionRing.liftAlgebra (𝓞 F) (FractionRing (𝓞 K))
  have hd : differentIdeal (𝓞 F) (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  refine (Ideal.finite_factors hd).subset fun w hw => ?_
  have : w.asIdeal.LiesOver (w.under (𝓞 F)).asIdeal := ⟨rfl⟩
  have := (w.under (𝓞 F)).isMaximal
  have := w.isPrime
  have h0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal
    (w.under (𝓞 F)).ne_bot
  have h1 : (w.under (𝓞 F)).asIdeal.ramificationIdx' w.asIdeal ≠ 1 := fun e =>
    hw ((idx_eq h w).trans e)
  simpa using pow_sub_one_dvd_differentIdeal (𝓞 F) w.asIdeal 2 (w.under (𝓞 F)).ne_bot
    (Ideal.dvd_iff_le.2 (Ideal.le_pow_of_le_ramificationIdx' (by omega)))

theorem parameterLFactorInv_sum {l : SymmetricPowerDeduction.Loc} {α : Type*} (S : Finset α) (f : α → l.Par) (s : ℂ) :
    ParameterLFactorInv (∑ a ∈ S, f a) s = ∏ a ∈ S, ParameterLFactorInv (f a) s := by
  induction S using Finset.induction_on <;> simp [*]
theorem eps_sum {l : SymmetricPowerDeduction.Loc} {α : Type*} (S : Finset α) (f : α → l.Par) (s : ℂ) :
    parameterEpsilon (∑ a ∈ S, f a) s = ∏ a ∈ S, parameterEpsilon (f a) s := by
  induction S using Finset.induction_on <;> simp [*]
theorem eps_eq (x : Pt) (φ : Par x) (s : ℂ) : epsPsi x (psi x) φ s = parameterEpsilon (l := locOf x) φ s := rfl
theorem indFin_eq (h : F ≤ K) (φ : ∀ w, Par (ptV K w)) (v : AutomorphicTensorProduct.Pl F) :
    indFin h φ v = ∑ w ∈ ov h v, WeilDeligneTheory.induceParameter₂ (ptV F v) (ptV K w) (mv (ptV F v) (ptV K w)) (φ w) := by
  have e : (finite_placeLiesOver h v).toFinset = ov h v := by ext w; simp [LocalLanglandsCorrespondence.CharacterInduction.ovF]
  rw [indFin, e]; rfl
def lam (h : F ≤ K) (v : AutomorphicTensorProduct.Pl F) : ℂ := ∏ w ∈ ov h v, localLambdaFactor (ptV F v) (ptV K w)
theorem lam_ne (h : F ≤ K) (v : AutomorphicTensorProduct.Pl F) : lam h v ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun w m => ClassFieldsTheory.G.lam_ne ClassFieldsTheory.deligne41 h ((WeilDeligneTheory.mem_plOver h v).2 (LocalLanglandsCorrespondence.CharacterInduction.ovF.2 m))
theorem lam_one (h : F ≤ K) {v : AutomorphicTensorProduct.Pl F} {w : AutomorphicTensorProduct.Pl K} (m : w ∈ ov h v) (a : nPsi (ptV K w) (psi (ptV K w)) = 0)
    (b : nPsi (ptV F v) (psi (ptV F v)) = 0) (c : (LocalInertiaGroup K (ptV K w).P).relIndex (LocalInertiaGroup F (ptV K w).P) = 1) :
    localLambdaFactor (ptV F v) (ptV K w) = 1 := by
  have o := LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator m
  obtain ⟨f, f0, -, h2, h3⟩ := o.exf weil
  let φ : Par (ptV K w) := {((locOf (ptV K w)).one, 0)}
  have d : parameterDim (l := locOf _) φ = 1 := by
    change ({⌊((trivialIrreducibleWeilCharacter _ _).1 1).re⌋₊ * (0 + 1)} : Multiset ℕ).sum = 1
    simp [trivialIrreducibleWeilCharacter_apply (one_mem _)]
  have u : Unr (l := locOf _) φ := fun a ha => by
    rw [Multiset.mem_singleton.1 ha]
    exact ⟨rfl, fun _ hg => trivialIrreducibleWeilCharacter_apply ((weil.le (ptV K w)).1 hg)⟩
  have e := E.epsilon_induceParameter ClassFieldsTheory.deligne41 psi' o φ 0
  have T := E.eps' ClassFieldsTheory.deligne41 (WeilDeligneTheory.rec' ClassFieldsTheory.classFieldTheory_of_reciprocity weil) psi' trGood
  have e1 : parameterEpsilon (l := locOf _) φ 0 = 1 := T.unr (ptV K w) _ φ 0 (psi'.std _).2 a u
  have e2 : parameterEpsilon (l := locOf _) (WeilDeligneTheory.induceParameter₂ (ptV F v) (ptV K w) (mv (ptV F v) (ptV K w)) φ) 0 = 1 :=
    T.unr (ptV F v) _ _ 0 (psi'.std _).2 b fun a' ha => by
      obtain ⟨b', hb, ha⟩ := Multiset.mem_bind.1 ha
      obtain ⟨c', hc, rfl⟩ := Multiset.mem_map.1 ha
      exact (induceIndecomposable_unramified weil o f0 h2 h3 c _ (u b' hb)).1 c' hc
  rw [d, pow_one, e1, e2, mul_one] at e
  exact e.symm
theorem lam_ae (h : F ≤ K) : ∀ᶠ v in cofinite, lam h v = 1 := by
  have f1 := eventually_cofinite.1 ((psi'.ae K).and (ram_ae h))
  refine eventually_cofinite.2 (((eventually_cofinite.1 (psi'.ae F)).union (f1.image (und h))).subset fun v hv => ?_)
  by_contra c
  have c1 : nPsi (ptV F v) (psi (ptV F v)) = 0 := by_contra fun e => c (Or.inl e)
  have c2 : ∀ w ∈ ov h v, nPsi (ptV K w) (psi (ptV K w)) = 0 ∧
      (LocalInertiaGroup K (ptV K w).P).relIndex (LocalInertiaGroup F (ptV K w).P) = 1 := fun w m =>
    by_contra fun e => c (Or.inr ⟨w, e, AutomorphicTensorProduct.mem_placesOver₅.1 m⟩)
  exact hv (Finset.prod_eq_one fun w m => lam_one h m (c2 w m).1 c1 (c2 w m).2)
end SolubleTowers.LocalFactorInductivity₂
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
theorem SolubleTowers.Cv.localFactorInductivity_holds : SolubleTowers.Cv.LocalFactorInductivity := fun F K _ _ h =>
  ⟨SolubleTowers.LocalFactorInductivity₂.lam h, SolubleTowers.LocalFactorInductivity₂.lam_ne h, SolubleTowers.LocalFactorInductivity₂.lam_ae h, fun φ m v hm => by
    refine ⟨?_, fun s => ⟨?_, ?_⟩⟩
    · rw [SolubleTowers.LocalFactorInductivity₂.indFin_eq, SolubleTowers.LocalFactorInductivity₂.indFin_eq, dualParameter_sum]
      exact Finset.sum_congr rfl fun w o => (induceParameter_dual weil (LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator o) _).symm
    · rw [SolubleTowers.LocalFactorInductivity₂.indFin_eq, SolubleTowers.LocalFactorInductivity₂.parameterLFactorInv_sum]
      exact Finset.prod_congr rfl fun w o => parameterLFactorInv_induceParameter weil (LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator o) _ s
    · rw [SolubleTowers.LocalFactorInductivity₂.eps_eq, SolubleTowers.LocalFactorInductivity₂.indFin_eq, SolubleTowers.LocalFactorInductivity₂.eps_sum, SolubleTowers.LocalFactorInductivity₂.lam, ← Finset.prod_pow,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w o => ?_
      rw [E.epsilon_induceParameter ClassFieldsTheory.deligne41 psi' (LocalLanglandsCorrespondence.CharacterInduction.pointOver_placeConjugator o), hm w]
      rfl⟩
end
end
