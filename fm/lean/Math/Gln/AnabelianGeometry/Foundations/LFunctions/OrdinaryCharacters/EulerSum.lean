import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.LFunctions.OrdinaryCharacters.KummerWords
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonIdentity
import Gln.AnabelianGeometry.Foundations.Curves.DivisorFiniteness.PlacesOfGivenDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.EulerProducts.CompleteHomogeneousSums

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

private def EffectiveDivisorOffSet (S : Set (HPlace k F)) (D : {v : HPlace k F // v ∉ S} →₀ ℕ) : HDiv k F :=
  Finsupp.mapDomain Subtype.val (Finsupp.mapRange (fun n : ℕ => (n : ℤ)) (by simp) D)

private lemma EffectiveDivisorOffSet_in (S : Set (HPlace k F)) (D : {v : HPlace k F // v ∉ S} →₀ ℕ)
    (v : HPlace k F) (h : v ∉ S) : EffectiveDivisorOffSet S D v = (D ⟨v, h⟩ : ℤ) := by
  unfold EffectiveDivisorOffSet
  exact (Finsupp.mapDomain_apply_of_injective Subtype.val_injective _ (⟨v, h⟩ : {v : HPlace k F // v ∉ S})).trans
    Finsupp.mapRange_apply

private lemma EffectiveDivisorOffSet_out (S : Set (HPlace k F)) (D : {v : HPlace k F // v ∉ S} →₀ ℕ)
    (v : HPlace k F) (h : v ∈ S) : EffectiveDivisorOffSet S D v = 0 := by
  unfold EffectiveDivisorOffSet
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨w, rfl⟩
  exact w.2 h

private lemma EffectiveDivisorOffSet_deg (S : Set (HPlace k F)) (D : {v : HPlace k F // v ∉ S} →₀ ℕ) :
    (EffectiveDivisorOffSet S D).deg = ((D.sum fun x e => e * x.1.deg : ℕ) : ℤ) := by
  unfold EffectiveDivisorOffSet HDiv.deg
  rw [Finsupp.sum_mapDomain_index_inj Subtype.val_injective, Finsupp.sum_mapRange_index (by simp)]
  unfold Finsupp.sum
  push_cast
  rfl

private lemma EffectiveDivisorOffSet_prod {R : Type} [CommRing R] (X : HPlace k F → R) (S : Set (HPlace k F))
    (D : {v : HPlace k F // v ∉ S} →₀ ℕ) :
    (EffectiveDivisorOffSet S D).prod (fun v e => X v ^ e.toNat) = D.prod fun x e => X x.1 ^ e := by
  unfold EffectiveDivisorOffSet
  rw [Finsupp.prod_mapDomain_index_inj Subtype.val_injective, Finsupp.prod_mapRange_index (by simp)]
  simp

private lemma eulerCoeff_eq_effSum {R : Type} [CommRing R] (X : HPlace k F → R) (S : Set (HPlace k F)) (i : ℕ) :
    EffectiveDivisorCharSum X S i = EffectiveDivisorNewtonIdentity.effSum (fun x : {v : HPlace k F // v ∉ S} => x.1.deg) (fun x => X x.1) i := by
  classical
  unfold EffectiveDivisorCharSum EffectiveDivisorNewtonIdentity.effSum
  refine (finsum_mem_eq_of_bijOn (EffectiveDivisorOffSet S)
    (t := {E : HDiv k F | 0 ≤ E ∧ E.deg = i ∧ ∀ v ∈ S, E v = 0}) ?_ ?_).symm
  · refine ⟨?_, ?_, ?_⟩
    · intro D hD
      simp only [Set.mem_ofPred_eq] at hD ⊢
      refine ⟨?_, ?_, fun v hv => EffectiveDivisorOffSet_out S D v hv⟩
      · intro v
        by_cases h : v ∈ S
        · rw [EffectiveDivisorOffSet_out S D v h]; rfl
        · rw [EffectiveDivisorOffSet_in S D v h]; exact Int.natCast_nonneg _
      · rw [EffectiveDivisorOffSet_deg, hD]
    · intro D _ D' _ h
      ext x
      have := congrArg (fun E : HDiv k F => E x.1) h
      rw [EffectiveDivisorOffSet_in S D x.1 x.2, EffectiveDivisorOffSet_in S D' x.1 x.2] at this
      exact_mod_cast this
    · intro E hE
      simp only [Set.mem_ofPred_eq] at hE
      obtain ⟨h0, hd, hS⟩ := hE
      let D : {v : HPlace k F // v ∉ S} →₀ ℕ :=
        Finsupp.subtypeDomain (fun v => v ∉ S) (Finsupp.mapRange Int.toNat (by simp) E)
      have hDE : EffectiveDivisorOffSet S D = E := by
        ext v
        by_cases h : v ∈ S
        · rw [EffectiveDivisorOffSet_out S D v h, hS v h]
        · rw [EffectiveDivisorOffSet_in S D v h]
          simp only [D, Finsupp.subtypeDomain_apply, Finsupp.mapRange_apply]
          exact Int.toNat_of_nonneg (h0 v)
      refine ⟨D, ?_, hDE⟩
      simp only [Set.mem_ofPred_eq]
      have e := EffectiveDivisorOffSet_deg S D
      rw [hDE, hd] at e
      exact_mod_cast e.symm
  · intro D _
    exact (EffectiveDivisorOffSet_prod X S D).symm

private lemma eulerPowerSum_eq_powSum {R : Type} [CommRing R] (X : HPlace k F → R) (S : Set (HPlace k F)) (i : ℕ) :
    PlacePowerSum X S i = EffectiveDivisorNewtonIdentity.powSum (fun x : {v : HPlace k F // v ∉ S} => x.1.deg) (fun x => X x.1) i := by
  classical
  unfold PlacePowerSum EffectiveDivisorNewtonIdentity.powSum
  let g : HPlace k F → R := fun v => ∑ᶠ (_ : v.deg ∣ i), (v.deg : R) * X v ^ (i / v.deg)
  have e1 : (∑ᶠ x ∈ {x : {v : HPlace k F // v ∉ S} | x.1.deg ∣ i}, (x.1.deg : R) * X x.1 ^ (i / x.1.deg))
      = ∑ᶠ x : {v : HPlace k F // v ∉ S}, g x.1 := rfl
  rw [e1, finsum_subtype_eq_finsum_cond (f := g) (fun v => v ∉ S)]
  refine finsum_congr fun v => ?_
  simp only [g, finsum_eq_if]
  exact ite_and _ _ _ _

theorem eulerSum_newton_identity : EulerProductNewtonRecursion := by
  intro k F _ _ _ _ hF R _ X S _ N hN
  classical
  have hP := FunctionFieldLFunctionRoots.functionFieldDivisorFiniteness_holds k F hF
  have hdeg := FunctionFieldLFunctionRoots.one_le_place_deg₂ hP
  obtain ⟨C0, hC0⟩ := hP.2.2
  have hfin : ∀ n, {x : {v : HPlace k F // v ∉ S} | x.1.deg = n}.Finite := fun n =>
    (hC0 n).1.preimage Subtype.val_injective.injOn
  have hNew := (EffectiveDivisorNewtonIdentity.newton_holds R {v : HPlace k F // v ∉ S} (fun x => x.1.deg) (fun x => X x.1)
    (fun x => hdeg x.1) hfin).2 N hN
  simp only [eulerCoeff_eq_effSum, eulerPowerSum_eq_powSum]
  exact hNew

end

end G
end PadicSections
