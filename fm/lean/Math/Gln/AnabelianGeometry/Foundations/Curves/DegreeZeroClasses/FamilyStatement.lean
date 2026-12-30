import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.MovingDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.DifferentialForms.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsMovingPoints.Statement

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

def MovingFamilyClassOffLocus : Prop := ∀ (p l n : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → p ≠ 2 → l.Prime → l ≠ p → (∃ a : ℕ, n = l ^ a) → p < n →
  PadicSections.G.PicHyp k F → IsFunField k F →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
  ∀ (N : ℕ) (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F),
    (∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom) →
    {P : HPlace k K₁ | ¬ Function.Injective (fun j => zP j P)}.Finite →
    ∀ W₁ : HDiv k F, W₁.deg = N →
    ∃ c₀ : HDiv k F, c₀.deg = 0 ∧
      {P : HPlace k K₁ | HasNoGoodReducedPair p l n (c₀ + MovingPointsDivisor zP (fun _ => 1) P - W₁)}.Finite

def GoodDivisorSetOpen : Prop := ∀ (p l n : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → p ≠ 2 → l.Prime → l ≠ p → (∃ a : ℕ, n = l ^ a) → p < n →
  PadicSections.G.PicHyp k F → IsFunField k F →
  ∀ B : HDiv k F, IsReducedEffectiveDivisor B → (∃ g : ℤ, IsGenus k F g ∧ 2 * g + 1 ≤ B.deg) →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
  ∀ (N : ℕ) (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F),
    (∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom) →
  ∀ (t : F) (D₀ : HDiv k F) (P₀ : HPlace k K₁) (i : ℕ), 0 < i → i < n → ¬ l ∣ i →
    dd (k := k) t ≠ 0 → IsAdmissibleMovingPlace zP B t P₀ → (∀ j, D₀ (zP j P₀) = 0) →
    (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀).deg = 0 →
    HasInjectiveFrobeniusMember p n B i (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀) →
    {P : HPlace k K₁ | ¬ HasInjectiveFrobeniusMember p n B i (D₀ + MovingPointsDivisor zP (fun _ => 1) P)}.Finite

def AdmissibleBasePointExists : Prop := ∀ (p l n : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → p ≠ 2 → l.Prime → l ≠ p → (∃ a : ℕ, n = l ^ a) → p < n →
  PadicSections.G.PicHyp k F → IsFunField k F →
  ∀ B : HDiv k F, IsReducedEffectiveDivisor B → (∃ g : ℤ, IsGenus k F g ∧ 2 * g + 1 ≤ B.deg) →
  ∀ (K₁ : Type) [Field K₁] [Algebra k K₁], IsFunField k K₁ →
  ∀ (N : ℕ) (z : Fin N → F →ₐ[k] K₁) (zP : Fin N → HPlace k K₁ → HPlace k F),
    (∀ j P, (zP j P).1 = P.1.comap (z j).toRingHom) →
    {P : HPlace k K₁ | ¬ Function.Injective (fun j => zP j P)}.Finite →
  ∀ W₁ : HDiv k F, W₁.deg = N →
  ∀ D : HDiv k F, D.deg = 0 → (∀ i : ℕ, 0 < i → i < n → ¬ l ∣ i → HasInjectiveFrobeniusMember p n B i D) →
  ∃ (t : F) (D₀ : HDiv k F) (P₀ : HPlace k K₁), dd (k := k) t ≠ 0 ∧ IsAdmissibleMovingPlace zP B t P₀ ∧
    (∀ j, D₀ (zP j P₀) = 0) ∧ (∀ P, (D₀ + MovingPointsDivisor zP (fun _ => 1) P).deg = 0) ∧
    (D₀ + W₁).deg = 0 ∧ ∀ i : ℕ, 0 < i → i < n → ¬ l ∣ i → HasInjectiveFrobeniusMember p n B i (D₀ + MovingPointsDivisor zP (fun _ => 1) P₀)

theorem SaO2Out_of (hG : GoodDivisorSetsNonempty) (hMv : GoodDivisorSetsMeet) (hFn : CommonReducedMemberExists) (hOp : GoodDivisorSetOpen)
    (hPt : AdmissibleBasePointExists) (hM : GenericPerturbationExists) (hH : ThetaLocusProper₂) (hD : DegreeZeroDivisorsDivisibleModPrincipal) : MovingFamilyClassOffLocus := by
  intro p l n k F _ _ _ _ _ hp hp2 hl hlp hn hpn hFb hFF K₁ _ _ hK N z zP hzP hinj W₁ hW
  obtain ⟨B, hB, hg, hi⟩ := hG hM hH hD p l n k F hp hp2 hl hlp hn hpn hFb hFF
  obtain ⟨D, hD0, hDi⟩ := hMv p l n k F hp hp2 hl hlp hn hpn hFb hFF B hB hg hi
  obtain ⟨t, D₀, P₀, ht, hadm, hoff, hdeg, hc0, hGG⟩ :=
    hPt p l n k F hp hp2 hl hlp hn hpn hFb hFF B hB hg K₁ hK N z zP hzP hinj W₁ hW D hD0 hDi
  refine ⟨D₀ + W₁, hc0, ?_⟩
  have hS : {P : HPlace k K₁ | HasNoGoodReducedPair p l n (D₀ + W₁ + MovingPointsDivisor zP (fun _ => 1) P - W₁)} ⊆
      ⋃ i ∈ (((Finset.range n).filter (fun i => 0 < i ∧ ¬ l ∣ i) : Finset ℕ) : Set ℕ),
        {P | ¬ HasInjectiveFrobeniusMember p n B i (D₀ + MovingPointsDivisor zP (fun _ => 1) P)} := by
    intro P hP
    by_contra hno
    have hall : ∀ i : ℕ, 0 < i → i < n → ¬ l ∣ i →
        HasInjectiveFrobeniusMember p n B i (D₀ + MovingPointsDivisor zP (fun _ => 1) P) := by
      intro i h1 h2 h3
      by_contra hc
      exact hno (Set.mem_biUnion (x := i) (by simp [h1, h2, h3]) hc)
    obtain ⟨A, hRP, hpr, hgood⟩ :=
      hFn p l n k F hp hp2 hl hlp hn hpn hFb hFF B hB hg _ (hdeg P) hall
    have he : D₀ + W₁ + MovingPointsDivisor zP (fun _ => 1) P - W₁ = D₀ + MovingPointsDivisor zP (fun _ => 1) P := by abel
    rw [Set.mem_setOf_eq, he] at hP
    exact hP A B hRP hpr hgood
  refine Set.Finite.subset ?_ hS
  refine Set.Finite.biUnion (Finset.finite_toSet _) ?_
  intro i hi'
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi'
  exact hOp p l n k F hp hp2 hl hlp hn hpn hFb hFF B hB hg K₁ hK N z zP hzP t D₀ P₀ i hi'.2.1
    hi'.1 hi'.2.2 ht hadm hoff (hdeg P₀) (hGG i hi'.2.1 hi'.1 hi'.2.2)

end G
end PadicSections
end
