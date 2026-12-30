import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.OddCharacteristic.ExactFormsDefs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.Defs
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.TorsionPerfectnessResidues
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.RiemannRochResidueMaps

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.O PadicSections.V

def IsReducedEffectiveDivisor {k F : Type} [Field k] [Field F] [Algebra k F] (B : HDiv k F) : Prop := 0 ≤ B ∧ ∀ V, B V ≤ 1

section Q
variable {k F : Type} [Field k] [Field F] [Algebra k F]

def MOq (r : HPlace k F → KaehlerDifferential k F →ₗ[k] k) (B : HDiv k F) (u : F)
    (ω ω' : KaehlerDifferential k F) : k :=
  ∑ b ∈ B.support, r b (u • ω) * r b (u • ω')

def ExactPerturbationValues (B : HDiv k F) (u : F) (e : ℕ) : Set k :=
  {ε | ∃ η ∈ BoundedPoleForms k F B, η ≠ 0 ∧ ∃ g : F, ((1 + algebraMap k F ε * u) ^ e) • η = dd (k := k) g}

def HasInjectiveFrobeniusMember (p n : ℕ) (B : HDiv k F) (i : ℕ) (D : HDiv k F) : Prop :=
  ∃ A : HDiv k F, 0 ≤ A ∧ A - B + (n : ℤ) • D ∈ Prin k F ∧
    ¬ HasExactFormDivisorGe (((p * i : ℕ) : ℤ) • D + ((p * i / n : ℕ) : ℤ) • A - ((p * i / n + 1 : ℕ) : ℤ) • B)

end Q

def GenericNonexactOutput : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
  [Algebra k F], p.Prime → p ≠ 2 → IsAlgebraicOverFiniteField k → IsFunField k F →
  ∃ B₁ : HDiv k F, IsReducedEffectiveDivisor B₁ ∧ ∀ B : HDiv k F, IsReducedEffectiveDivisor B → B₁ ≤ B → ∀ e : ℕ, 1 ≤ e → e ≤ p - 2 →
    ∃ (f : F) (Df : HDiv k F), f ≠ 0 ∧ f ∈ LSp B ∧ IsDivOf k F f Df ∧
      ¬ HasExactFormDivisorGe ((e : ℤ) • (Df + B) - ((e + 1 : ℕ) : ℤ) • B)

def FormalKernelPerturbation : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
  [Algebra k F], p.Prime → p ≠ 2 → IsAlgebraicOverFiniteField k → IsFunField k F →
  ∀ (B : HDiv k F) (u : F) (e : ℕ), IsReducedEffectiveDivisor B → u ∈ LSp B → 1 ≤ e → e ≤ p - 2 →
    (ExactPerturbationValues B u e).Infinite →
    ∃ (g₀ g₁ g₂ : F) (η₂ : KaehlerDifferential k F), dd (k := k) g₀ ≠ 0 ∧
      FormIn 0 (dd (k := k) g₀) ∧ FormIn 0 (dd (k := k) g₁) ∧ η₂ ∈ BoundedPoleForms k F B ∧
      η₂ + ((e : F) * u) • dd (k := k) g₁ - (((e * (e + 1) / 2 : ℕ) : F) * u ^ 2) • dd (k := k) g₀ =
        dd (k := k) g₂

def ResidueFormVanishing : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
  [Algebra k F], p.Prime → p ≠ 2 → IsAlgebraicOverFiniteField k → IsFunField k F → ResidueTheoremSum →
  ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k, (∀ V, IsResidueMapAt V (r V)) →
  ∀ (B : HDiv k F) (u : F) (e : ℕ) (g₀ g₁ g₂ : F) (η₂ : KaehlerDifferential k F),
    IsReducedEffectiveDivisor B → u ∈ LSp B → 1 ≤ e → e ≤ p - 2 →
    FormIn 0 (dd (k := k) g₀) → FormIn 0 (dd (k := k) g₁) → η₂ ∈ BoundedPoleForms k F B →
    η₂ + ((e : F) * u) • dd (k := k) g₁ - (((e * (e + 1) / 2 : ℕ) : F) * u ^ 2) • dd (k := k) g₀ =
        dd (k := k) g₂ →
    ∀ h : F, FormIn 0 (dd (k := k) h) → MOq r B u (dd (k := k) g₀) (dd (k := k) h) = 0

def ResidueFormNondegenerate : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
  [Algebra k F], p.Prime → p ≠ 2 → IsAlgebraicOverFiniteField k → IsFunField k F →
  ∀ r : HPlace k F → KaehlerDifferential k F →ₗ[k] k, (∀ V, IsResidueMapAt V (r V)) →
  ∃ (B : HDiv k F) (u : F), IsReducedEffectiveDivisor B ∧ u ∈ LSp B ∧
    ∀ g : F, dd (k := k) g ≠ 0 → FormIn 0 (dd (k := k) g) →
      ∃ h : F, FormIn 0 (dd (k := k) h) ∧ MOq r B u (dd (k := k) g) (dd (k := k) h) ≠ 0

def FiniteExactPerturbations : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
  [Algebra k F], p.Prime → p ≠ 2 → IsAlgebraicOverFiniteField k → IsFunField k F →
  ∀ (B₁ : HDiv k F) (u : F) (e : ℕ), IsReducedEffectiveDivisor B₁ → u ∈ LSp B₁ → 1 ≤ e → e ≤ p - 2 →
    (ExactPerturbationValues B₁ u e).Finite → ∀ B : HDiv k F, IsReducedEffectiveDivisor B → B₁ ≤ B →
    ∃ (f : F) (Df : HDiv k F), f ≠ 0 ∧ f ∈ LSp B ∧ IsDivOf k F f Df ∧
      ¬ HasExactFormDivisorGe ((e : ℤ) • (Df + B) - ((e + 1 : ℕ) : ℤ) • B)



def DegreeZeroDivisorOffLocus : Prop := ∀ (p l n : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
  [Algebra k F], p.Prime → p ≠ 2 → l.Prime → l ≠ p → (∃ a : ℕ, n = l ^ a) → p < n →
  IsAlgebraicOverFiniteField k → IsFunField k F → ∃ D : HDiv k F, D.deg = 0 ∧ ¬ HasNoGoodReducedPair p l n D

def ThetaLocusProper : Prop := ∀ (p : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
  [Algebra k F], p.Prime → p ≠ 2 → IsAlgebraicOverFiniteField k → IsFunField k F →
  ∃ D : HDiv k F, D.deg = 0 ∧ ¬ WTh p D

def DegreeZeroDivisorsDivisible : Prop := ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
  IsAlgebraicOverFiniteField k → IsFunField k F → ∀ N : ℕ, 1 ≤ N → ∀ D : HDiv k F, D.deg = 0 →
    ∃ D' : HDiv k F, D'.deg = 0 ∧ (N : ℤ) • D' - D ∈ Prin k F

def InjectiveLociNonempty : Prop := GenericNonexactOutput → ThetaLocusProper → DegreeZeroDivisorsDivisible →
  ∀ (p l n : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p] [Field F]
  [Algebra k F], p.Prime → p ≠ 2 → l.Prime → l ≠ p → (∃ a : ℕ, n = l ^ a) → p < n →
  IsAlgebraicOverFiniteField k → IsFunField k F →
  ∃ B : HDiv k F, IsReducedEffectiveDivisor B ∧ (∃ g : ℤ, IsGenus k F g ∧ 2 * g + 1 ≤ B.deg) ∧
    ∀ i : ℕ, 0 < i → i < n → ¬ l ∣ i → ∃ D : HDiv k F, D.deg = 0 ∧ HasInjectiveFrobeniusMember p n B i D

def InjectiveLociCommonDivisor : Prop := ∀ (p l n : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → p ≠ 2 → l.Prime → l ≠ p → (∃ a : ℕ, n = l ^ a) → p < n →
  IsAlgebraicOverFiniteField k → IsFunField k F →
  ∀ B : HDiv k F, IsReducedEffectiveDivisor B → (∃ g : ℤ, IsGenus k F g ∧ 2 * g + 1 ≤ B.deg) →
    (∀ i : ℕ, 0 < i → i < n → ¬ l ∣ i → ∃ D : HDiv k F, D.deg = 0 ∧ HasInjectiveFrobeniusMember p n B i D) →
    ∃ D : HDiv k F, D.deg = 0 ∧ ∀ i : ℕ, 0 < i → i < n → ¬ l ∣ i → HasInjectiveFrobeniusMember p n B i D

def CommonReducedMember : Prop := ∀ (p l n : ℕ) (k F : Type) [Field k] [IsAlgClosed k] [CharP k p]
  [Field F] [Algebra k F], p.Prime → p ≠ 2 → l.Prime → l ≠ p → (∃ a : ℕ, n = l ^ a) → p < n →
  IsAlgebraicOverFiniteField k → IsFunField k F →
  ∀ B : HDiv k F, IsReducedEffectiveDivisor B → (∃ g : ℤ, IsGenus k F g ∧ 2 * g + 1 ≤ B.deg) →
    ∀ D : HDiv k F, D.deg = 0 → (∀ i : ℕ, 0 < i → i < n → ¬ l ∣ i → HasInjectiveFrobeniusMember p n B i D) →
    ∃ A : HDiv k F, IsReducedPair A B ∧ A - B + (n : ℤ) • D ∈ Prin k F ∧ NoExactFormTriple p l n A B D

theorem genericNonexactOutput_of_residues (hP : FormalKernelPerturbation) (hR : ResidueFormVanishing) (hK : ResidueFormNondegenerate) (hF : FiniteExactPerturbations)
    (hS : ResidueTheoremSum) (hX : ResidueMapExists₂) : GenericNonexactOutput := by
  intro p k F _ _ _ _ _ hp hp2 hFb hFF
  choose r hr using hX k F hFF
  obtain ⟨B₁, u, hB, hu, hnd⟩ := hK p k F hp hp2 hFb hFF r hr
  refine ⟨B₁, hB, ?_⟩
  intro B hBr hle e he1 he2
  have hfin : (ExactPerturbationValues B₁ u e).Finite := by
    by_contra hinf
    obtain ⟨g₀, g₁, g₂, η₂, h0, hg0, hg1, hη, heq⟩ :=
      hP p k F hp hp2 hFb hFF B₁ u e hB hu he1 he2 hinf
    obtain ⟨h, hh, hq⟩ := hnd g₀ h0 hg0
    exact hq (hR p k F hp hp2 hFb hFF hS r hr B₁ u e g₀ g₁ g₂ η₂ hB hu he1 he2 hg0 hg1 hη heq h hh)
  exact hF p k F hp hp2 hFb hFF B₁ u e hB hu he1 he2 hfin B hBr hle

theorem degreeZeroDivisorOffLocus_of_thetaLocusProper (hG : InjectiveLociNonempty) (hMv : InjectiveLociCommonDivisor) (hFn : CommonReducedMember) (hM : GenericNonexactOutput)
    (hH : ThetaLocusProper) (hD : DegreeZeroDivisorsDivisible) : DegreeZeroDivisorOffLocus := by
  intro p l n k F _ _ _ _ _ hp hp2 hl hlp hn hpn hFb hFF
  obtain ⟨B, hB, hg, hi⟩ := hG hM hH hD p l n k F hp hp2 hl hlp hn hpn hFb hFF
  obtain ⟨D, hD0, hDi⟩ := hMv p l n k F hp hp2 hl hlp hn hpn hFb hFF B hB hg hi
  obtain ⟨A, hRP, hpr, hgood⟩ := hFn p l n k F hp hp2 hl hlp hn hpn hFb hFF B hB hg D hD0 hDi
  exact ⟨D, hD0, fun hcc => hcc A B hRP hpr hgood⟩

end G
end PadicSections
end
