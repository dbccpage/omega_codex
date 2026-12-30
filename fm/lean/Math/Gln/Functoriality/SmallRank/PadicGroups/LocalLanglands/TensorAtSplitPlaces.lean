import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FamilyCharactersRank
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanMultisets
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace t3s
variable {k : Fld} [NumberField k]
theorem tens_assoc (a b c : Multiset ℂ) : tens (tens a b) c = tens a (tens b c) := by
  simp only [tens, Multiset.bind_assoc, Multiset.map_bind, Multiset.bind_map, Multiset.map_map, Function.comp_def,
    mul_assoc]
theorem sum_zpow_tensor (s t : Multiset ℂ) (m : ℤ) :
    ((tens s t).map (· ^ m)).sum = (s.map (· ^ m)).sum * (t.map (· ^ m)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [tens]
  | cons a s ih =>
    have : tens (a ::ₘ s) t = t.map (a * ·) + tens s t := by simp [tens]
    rw [this, Multiset.map_add, Multiset.sum_add, ih, Multiset.map_cons, Multiset.sum_cons, add_mul, Multiset.map_map,
      ← Multiset.sum_map_mul_left]
    simp [mul_zpow, Multiset.sum_map_mul_left]
theorem exists_weakTensor (I : In) [IsCMField k] (t1 : AutomorphicTensorProduct.T1) (b : Base k) {X Z : Isob k} (uX : Unit X) (uZ : Unit Z) :
    ∃ B, IsWeakTensorProduct₂ X Z B := by
  obtain ⟨B, hB⟩ := t1 k X Z b uX uZ
  exact ⟨B, CMBaseChange.weakTensor_of_isTensorAtGoodPlaces₂ I (CMBaseChange.tensorAtGoodPlaces_of_satakeTensor hB)⟩
theorem real_of_wTen {A A' D : Isob k} {F F' F'' : Multiset (UnitaryHeckeCharacterOver k)} (R : Real A (RR F)) (R' : Real A' (RR F')) (u : Unit D)
    (W : IsWeakTensorProduct₂ A A' D) (e : ∀ Q, Q.IsMaximal → RR F'' Q = RR F Q * RR F' Q) : Real D (RR F'') := by
  obtain ⟨-, B, hB⟩ := R
  obtain ⟨-, B', hB'⟩ := R'
  obtain ⟨B₀, hB₀⟩ := pg.off_of_ev W
  refine ⟨u, B ∪ B' ∪ B₀, fun P hP o g hg => ?_⟩
  have o1 : Off B P := fun p m => o p (by simp [m])
  have o2 : Off B' P := fun p m => o p (by simp [m])
  have o3 : Off B₀ P := fun p m => o p (by simp [m])
  rw [e P hP, Pi.mul_apply, hB P hP o1 g hg, hB' P hP o2 g hg, hB₀ P hP o3, sum_zpow_tensor]
section main
variable [IsCMField k] (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (h : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (t1 : AutomorphicTensorProduct.T1) (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal)
  (h4 : InducedCharClosure) (G : FinitePlaceGammaComparison) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) (b : Base k) {P : Ideal Zb} (hP : P.IsMaximal) (sp : PolarisedDeformation.Spl k P)
include A B h I t1 hPr hS hT h4 G RI RF' b sp
theorem gen {X : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real X (RR F)) : wI (PolarisedDeformation.pt k P hP) X = RR F P := by
  have m : ((sP X P hP, RR F P) : SupportCharacterPair (PolarisedDeformation.pt k P hP)) ∈ Fam k P hP := ⟨X, F, R, rfl⟩
  have r := RI h (PolarisedDeformation.pt k P hP) (psi _) (Fam k P hP) (hPr k P hP) (hS k P hP (PolarisedDeformation.ke.isUnramifiedCMField_of_base k b) sp) (hT k P hP b sp) _
    (Sp.base _ m)
  exact (isobaricChar_eq_sum_bind_support h (PolarisedDeformation.pt k P hP) X).trans r.2.symm
theorem isobaricChar_weakTensor_eq_mul_inducedCharSum {Z Ag C : Isob k} {F : Multiset (UnitaryHeckeCharacterOver k)} (R : Real Ag (RR F)) (W : IsWeakTensorProduct₂ Z Ag C) :
    wI (PolarisedDeformation.pt k P hP) C = wI (PolarisedDeformation.pt k P hP) Z * RR F P := by
  have Pr := hPr k P hP
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span A Pr (hS k P hP (PolarisedDeformation.ke.isUnramifiedCMField_of_base k b) sp) (ic C)
    ((gen A B h I t1 hPr hS hT h4 G RI RF' b hP sp R) ▸ iso.isWeilChar_mul_of_properties A (ic Z) (ic Ag)) fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨D, WD⟩ := exists_weakTensor I t1 b R.1 R'.1
  have uD := unitary_of_weakTensor_realises I R R' WD
  obtain ⟨F'', eF⟩ := pg.ex_mul h4 F F'
  have RD := real_of_wTen R R' uD WD eF
  have gD' := gen A B h I t1 hPr hS hT h4 G RI RF' b hP sp RD
  have gA := gen A B h I t1 hPr hS hT h4 G RI RF' b hP sp R'
  have e : ∀ᶠ v in cofinite, tens (satI C v) (satI A' v) = tens (satI Z v) (satI D v) := by
    filter_upwards [W, WD] with v a c
    rw [a, c, tens_assoc]
  have key := gam_m1 A B h RF' G e P hP μ kμ
  rw [gD', eF P hP, gA] at key
  convert key using 2 <;> ring
theorem isobaricChar_weakTensor_of_split {X Z Bf : Isob k} (uZ : Unit Z) (W : IsWeakTensorProduct₂ X Z Bf) :
    wI (PolarisedDeformation.pt k P hP) Bf = wI (PolarisedDeformation.pt k P hP) X * wI (PolarisedDeformation.pt k P hP) Z := by
  have ic : ∀ Y : Isob k, IC (PolarisedDeformation.pt k P hP) _ (wI (PolarisedDeformation.pt k P hP) Y) := fun Y => recs.isWeilChar_paramChar _
  refine eq_of_span A (hPr k P hP) (hS k P hP (PolarisedDeformation.ke.isUnramifiedCMField_of_base k b) sp) (ic Bf) (iso.isWeilChar_mul_of_properties A (ic X) (ic Z))
    fun p hp μ kμ => ?_
  obtain ⟨A', F', R', rfl⟩ := hp
  obtain ⟨C, WC⟩ := exists_weakTensor I t1 b uZ R'.1
  have gC := isobaricChar_weakTensor_eq_mul_inducedCharSum A B h I t1 hPr hS hT h4 G RI RF' b hP sp R' WC
  have gA := gen A B h I t1 hPr hS hT h4 G RI RF' b hP sp R'
  have e : ∀ᶠ v in cofinite, tens (satI Bf v) (satI A' v) = tens (satI X v) (satI C v) := by
    filter_upwards [W, WC] with v a c
    rw [a, c, tens_assoc]
  have key := gam_m1 A B h RF' G e P hP μ kμ
  rw [gC, gA] at key
  convert key using 2 <;> ring
end main
end t3s
theorem t3s (h : SupercuspidalCorrespondenceExists) (I : AutomorphicTensorProduct.In) (t1 : AutomorphicTensorProduct.T1) (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (hPr : GlobalFamilyGammaProperty) (hS : GlobalFamilySpans) (hT : GlobalFamilyTotal)
    (h4 : InducedCharClosure) (G : FinitePlaceGammaComparison) (RI : SpanMemReciprocityFamily) (RF' : ReciprocityFamilyProperties) : T3s := by
  intro x _ X Z Bf b sp uX uZ W
  obtain ⟨k, fd, ⟨a, ha, hne⟩, P, hP, ov⟩ := x
  change P.under _ = a at ov
  subst ov
  letI : NumberField k := { to_finiteDimensional := fd }
  exact t3s.isobaricChar_weakTensor_of_split A B h I t1 hPr hS hT h4 G RI RF' b hP sp uZ W
end LocalLanglandsCorrespondence
