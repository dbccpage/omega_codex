import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.StepGenus
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension

noncomputable section

namespace PadicSections
namespace G

open B

def IsUnramifiedKummerStep {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    (l : ℕ) (E E' : IntermediateField L M) : Prop :=
  ∃ hle : E ≤ E',
    letI := (grdOneIota (k₁ := k₁) E).toAlgebra
    letI : Algebra E E' := (IntermediateField.inclusion hle).toAlgebra
    ∃ (y : E') (f : Eˣ), y ^ l = algebraMap E E' (f : E) ∧ IntermediateField.adjoin E {y} = ⊤ ∧
      f ∉ twPow E l ∧ ∃ D : HDiv k₁ E, IsDivOf k₁ E (f : E) D ∧ ∀ V, (l : ℤ) ∣ D V

def IsLayerFunctionField {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    (E : IntermediateField L M) : Prop :=
  letI := (grdOneIota (k₁ := k₁) E).toAlgebra
  IsFunField k₁ E

def UnramifiedLayerKummerChain : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → ∀ gN : ℤ, grdOneGen (k₁ := k₁) N gN →
    ∃ K : ℕ → IntermediateField L (twT k₁ L A l (Set.range S)), K 0 = N ∧
      K (2 * gN.toNat) = IntermediateField.fixedField (grdOneH0 (l := l) N) ∧
      ∀ i < 2 * gN.toNat, IsUnramifiedKummerStep (k₁ := k₁) l (K i) (K (i + 1))

theorem genus_of_unramified_kummer_step {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    (hk : IsAlgClosed k₁) {l : ℕ} (hl : l.Prime) (hlk : (l : k₁) ≠ 0) {E E' : IntermediateField L M}
    {g : ℤ} (hF : IsLayerFunctionField (k₁ := k₁) E) (hg : grdOneGen (k₁ := k₁) E g)
    (hs : IsUnramifiedKummerStep (k₁ := k₁) l E E') :
    IsLayerFunctionField (k₁ := k₁) E' ∧ grdOneGen (k₁ := k₁) E' ((l : ℤ) * (g - 1) + 1) := by
  obtain ⟨hle, y, f, hy, htop, hf, D, hD, hdvd⟩ := hs
  letI := (grdOneIota (k₁ := k₁) E).toAlgebra
  letI := (grdOneIota (k₁ := k₁) E').toAlgebra
  letI : Algebra E E' := (IntermediateField.inclusion hle).toAlgebra
  haveI : IsScalarTower k₁ E E' := IsScalarTower.of_algebraMap_eq' (by ext c; rfl)
  exact isGenus_unramified_kummer_step hk hl hlk hF hg y f hy htop hf D hD hdvd

theorem genus_of_kummer_chain {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    (hk : IsAlgClosed k₁) {l : ℕ} (hl : l.Prime) (hlk : (l : k₁) ≠ 0)
    (K : ℕ → IntermediateField L M) (m : ℕ) {g : ℤ} (hF : IsLayerFunctionField (k₁ := k₁) (K 0))
    (hg : grdOneGen (k₁ := k₁) (K 0) g)
    (hs : ∀ i < m, IsUnramifiedKummerStep (k₁ := k₁) l (K i) (K (i + 1))) :
    ∀ i ≤ m, IsLayerFunctionField (k₁ := k₁) (K i) ∧ grdOneGen (k₁ := k₁) (K i) ((l : ℤ) ^ i * (g - 1) + 1) := by
  intro i
  induction i with
  | zero => intro _; simpa using And.intro hF hg
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := genus_of_unramified_kummer_step hk hl hlk h1 h2 (hs i (by omega))
    refine ⟨h3, ?_⟩
    have : (l : ℤ) * ((l : ℤ) ^ i * (g - 1) + 1 - 1) + 1 = (l : ℤ) ^ (i + 1) * (g - 1) + 1 := by ring
    rw [← this]; exact h4

theorem unramifiedLayerHurwitz_of_kummer_chain (hK : UnramifiedLayerKummerChain) : UnramifiedLayerHurwitz := by
  intro hPic p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hs S hC hG O hO hIn N hN gN hgN
  obtain ⟨K, hK0, hKm, hstep⟩ := hK hPic p l n g hp hl hpl k₁ L A hs S hC hG O hO hIn N hN gN hgN
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k₁ p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hFN : IsLayerFunctionField (k₁ := k₁) N := by
    letI := (grdOneIota (k₁ := k₁) N).toAlgebra
    haveI : IsScalarTower k₁ L N := IsScalarTower.of_algebraMap_eq' rfl
    exact isFunField_of_finiteDimensional₅ (k := k₁) (F := L) hC.1
  subst hK0
  have := (genus_of_kummer_chain ‹IsAlgClosed k₁› hl hlk K (2 * gN.toNat) hFN hgN hstep
    (2 * gN.toNat) le_rfl).2
  rw [hKm] at this
  exact this

end G
end PadicSections
