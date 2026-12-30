import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerPullback.LinearFactorReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantMapUniqueness.Reduction

noncomputable section

namespace PadicSections
namespace G

def MaximalSolvablePrimeToPExtension {F : Type} [Field F] (p : ℕ) (T : Set (HE.Cl (RatFunc F))) :
    IntermediateField (RatFunc F) (HE.Cl (RatFunc F)) :=
  ⨆ E : {E : IntermediateField (HE.kz (F := F) p) (HE.Cl (RatFunc F)) //
      FiniteDimensional (HE.kz (F := F) p) E ∧ IsGalois (HE.kz (F := F) p) E ∧
      Group.IsSolvable (E ≃ₐ[HE.kz (F := F) p] E) ∧
      Nat.Coprime (Module.finrank (HE.kz (F := F) p) E) p ∧
      ∀ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ → (∀ t ∈ T, ¬ w.valuation t < 1) →
        ∀ g : HE.GK (RatFunc F), (∀ x ∈ HE.kz (F := F) p, g x = x) → HE.InertAt g w →
          ∀ x ∈ E.1, g x = x},
    E.1.restrictScalars (RatFunc F)

def HasOpenImageInTameExtension (p : ℕ) [Fact p.Prime] {K' : Type} [Field K'] (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) : Prop :=
  ∀ T : Finset (HE.Cl (RatFunc (ZMod p))),
    (∀ t ∈ T, t ≠ 0 ∧ t ∈ HE.kz (F := ZMod p) p) →
    (∃ L : IntermediateField (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))),
      L ≤ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _) ∧ FiniteDimensional (RatFunc (ZMod p)) L ∧
      ∀ s : HE.GK (RatFunc (ZMod p)), (∀ x ∈ HE.kSet (K := RatFunc (ZMod p)) p, s x = x) →
        (∀ x ∈ L, s x = x) → ∃ g ∈ HE.barPart (K := K') p ⊤,
          ∀ x ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _), th g x = s x) ∧
    (∃ S : Set (ValuationSubring K'), S.Finite ∧ ∀ w : ValuationSubring (HE.Cl K'), w ≠ ⊤ →
      HE.below w ∉ S → ∀ g, HE.InertAt g w →
        ∀ x ∈ MaximalSolvablePrimeToPExtension (F := ZMod p) p (T : Set _), th g x = x)

def OpenImageInTameExtension : Prop :=
  WeakChebotarevFunctionField → LocalFieldExtensionStatement → UnramifiedRankTwoRepExists → FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → HasOpenImageInTameExtension p th

def HasMobiusKummerPowerMatch (p : ℕ) [Fact p.Prime] {K' : Type} [Field K']
    (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (t : HE.Cl (RatFunc (ZMod p))) : Prop :=
  ∃ (j' : HE.Cl (RatFunc (ZMod p)) → HE.Cl K') (N : ℕ) (f : HE.Cl K'), HE.ConstIso p j' ∧ 1 ≤ N ∧
    f ≠ 0 ∧ f ∈ IntermediateField.adjoin K' (HE.kSet (K := K') p) ∧
    ∀ n : ℕ, 0 < n → ¬ p ∣ n → ∀ w : HE.Cl (RatFunc (ZMod p)), w ^ n = t →
      ∀ w' : HE.Cl K', w' ^ n = f → ∀ g ∈ HE.barPart (K := K') p ⊤,
        j' (th g w / w) ^ N = g w' / w'

def KummerPowerMatchMoebius : Prop :=
  FiniteFieldElementStatement →
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K'] [Algebra F K'],
    B.IsFunField F K' → ∀ (th : HE.GK K' →* HE.GK (RatFunc (ZMod p))) (a : ProfiniteInteger),
    IsGaloisHomToRatFuncDatum p l K' th a → (∀ n : ℕ+, a.1 n = 1) → HasOpenImageInTameExtension p th →
    ∀ F₁ : Subfield (HE.Cl (RatFunc (ZMod p))), Finite F₁ →
      (∀ x ∈ F₁, x ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
      (∃ c₁ ∈ F₁, ∀ i, 1 ≤ i → i < p → c₁ ^ (p ^ i) ≠ c₁) →
      ∀ a₀ ∈ F₁, ∀ b₀ ∈ F₁, ∀ c₀ ∈ F₁, ∀ d₀ ∈ F₁, a₀ * d₀ ≠ b₀ * c₀ →
        HasMobiusKummerPowerMatch p th ((a₀ * HE.ratFuncVariableInClosure (F := ZMod p) + b₀) / (c₀ * HE.ratFuncVariableInClosure (F := ZMod p) + d₀))

def ConstantsInFiniteField : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (s : Finset (HE.Cl (RatFunc (ZMod p)))),
    (∀ x ∈ s, x ∈ HE.kSet (K := RatFunc (ZMod p)) p) →
    ∃ F₁ : Subfield (HE.Cl (RatFunc (ZMod p))), Finite F₁ ∧
      (∀ x ∈ F₁, x ∈ HE.kSet (K := RatFunc (ZMod p)) p) ∧ (∀ x ∈ s, x ∈ F₁) ∧
      ∃ c₁ ∈ F₁, ∀ i, 1 ≤ i → i < p → c₁ ^ (p ^ i) ≠ c₁

theorem kummerPowerMatchLinear_of_moebius (hO : OpenImageInTameExtension) (hK : KummerPowerMatchMoebius) (hF : ConstantsInFiniteField) :
    KummerPowerMatchLinear := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hKf th a hin ha c hc
  obtain ⟨F₁, hfin, hsub, hmem, hc₁⟩ := hF p {c} (by simpa using hc)
  have hcF : c ∈ F₁ := hmem c (by simp)
  have h := hK h0 p l hl hpl F K' hKf th a hin ha (hO hC hN hH h0 p l hl hpl F K' hKf th a hin)
    F₁ hfin hsub hc₁ 1 F₁.one_mem (-c) (F₁.neg_mem hcF) 0 F₁.zero_mem 1 F₁.one_mem (by simp)
  have he : ((1 : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure + -c) / (0 * HE.ratFuncVariableInClosure + 1) = HE.ratFuncVariableInClosure - c := by ring
  rw [he] at h
  exact h

theorem kummerPowerMatchRatio_of_moebius (hO : OpenImageInTameExtension) (hK : KummerPowerMatchMoebius) (hF : ConstantsInFiniteField) :
    KummerPowerMatchRatio := by
  intro hC hN hH h0 p l _ hl hpl F K' _ _ _ _ _ hKf th a hin ha c hc c0 hc0 hne
  classical
  obtain ⟨F₁, hfin, hsub, hmem, hc₁⟩ := hF p {c, c0} (by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hc
    · rw [Finset.mem_singleton.mp hx]; exact hc0)
  have hcF : c ∈ F₁ := hmem c (by simp)
  have hc0F : c0 ∈ F₁ := hmem c0 (by simp)
  have hdet : (1 : HE.Cl (RatFunc (ZMod p))) * -c0 ≠ -c * 1 := by
    intro h; apply hne; simp only [one_mul, mul_one, neg_inj] at h; exact h.symm
  have h := hK h0 p l hl hpl F K' hKf th a hin ha (hO hC hN hH h0 p l hl hpl F K' hKf th a hin)
    F₁ hfin hsub hc₁ 1 F₁.one_mem (-c) (F₁.neg_mem hcF) 1 F₁.one_mem (-c0) (F₁.neg_mem hc0F) hdet
  have he : ((1 : HE.Cl (RatFunc (ZMod p))) * HE.ratFuncVariableInClosure + -c) / (1 * HE.ratFuncVariableInClosure + -c0) =
      (HE.ratFuncVariableInClosure - c) / (HE.ratFuncVariableInClosure - c0) := by ring
  rw [he] at h
  exact h

end G
end PadicSections
