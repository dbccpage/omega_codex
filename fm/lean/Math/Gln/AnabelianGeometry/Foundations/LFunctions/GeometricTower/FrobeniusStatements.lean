import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GeometricTower.Defs

noncomputable section

namespace PadicSections
namespace G
namespace FrobeniusTowerRestriction

open B GeometricTowerFields

def ConstantsGaloisStable₂ : Prop := ∀ (p : ℕ) (K : Type) [Field K] (σ : HE.GK K) (x : HE.Cl K),
  x ∈ kk p K → σ x ∈ kk p K

def TtSt : Prop := ∀ (p : ℕ) (K : Type) [Field K] (l : ℕ) (S : Set (ValuationSubring K))
  (σ : HE.GK K) (x : HE.Cl K), x ∈ TT p K l S → σ x ∈ TT p K l S

def ExF : Prop := ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
  [Algebra ka K], p.Prime → B.IsFunField ka K →
  ∃ σ : HE.GK K, ∀ c ∈ kk p K, σ c = c ^ Nat.card ka

def FrobeniusLiftFiniteOrbits : Prop := ∀ (p : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K]
  [Algebra ka K], p.Prime → ∀ σ : HE.GK K, (∀ c ∈ kk p K, σ c = c ^ Nat.card ka) →
  ∀ x ∈ LL p K, ∃ M : ℕ, 1 ≤ M ∧ (σ ^ M) x = x

def OvP : Prop := ∀ (p : ℕ) (K : Type) [Field K] (l : ℕ) (S : Set (ValuationSubring K))
  (σ : HE.GK K) (ph : RingAut (TT p K l S)), IsTowerRestriction σ ph →
  ∀ W : ValuationSubring (TT p K l S),
    (twOverSet (kk p K) (LL p K) (SL p K S) _ W ↔
      twOverSet (kk p K) (LL p K) (SL p K S) _ (W.comap ph.toRingHom))


def ConstantExtensionGaloisStable : Prop := ∀ (p : ℕ) (K : Type) [Field K] (σ : HE.GK K) (x : HE.Cl K),
  x ∈ LL p K → σ x ∈ LL p K

theorem glue_iter {K : Type} [Field K] {l : ℕ} {S : Set (ValuationSubring K)} (pp : ℕ)
    (σ : HE.GK K) (ph : RingAut (TT pp K l S)) (h : IsTowerRestriction σ ph) (m : ℕ) (z : TT pp K l S) :
    (((⇑ph)^[m] z : TT pp K l S) : HE.Cl K) = (σ ^ m) (z : HE.Cl K) := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', h, ih, pow_succ', AlgEquiv.mul_apply]

theorem glue_main (hT : TtSt) (hL : ConstantExtensionGaloisStable) (hE : ExF) (hF : FrobeniusLiftFiniteOrbits) (hO : OvP) : PhP := by
  intro l p _ hp hlp E _ _ _ _ _ ka K _ _ _ _ _ hFK n R _ _ _ S _ _ _ _
  obtain ⟨σ, hσ⟩ := hE p ka K hp hFK
  let ph : RingAut (TT p K l S) :=
    { toFun := fun x => ⟨σ x, hT p K l S σ x x.2⟩
      invFun := fun x => ⟨σ.symm x, hT p K l S σ.symm x x.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  have hph : IsTowerRestriction σ ph := fun x => rfl
  refine ⟨σ, ph, hph, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := Fintype.ofFinite ka
    obtain ⟨d, -, hd⟩ := FiniteField.card ka p
    have hinj : Function.Injective ((algebraMap K (HE.Cl K)).comp (algebraMap ka K)) :=
      (algebraMap K (HE.Cl K)).injective.comp (algebraMap ka K).injective
    have hKc : CharP (HE.Cl K) p := charP_of_injective_ringHom hinj p
    have hkc : CharP (kk p K) p := Subfield.charP _ _
    refine ⟨d, d.2, ?_⟩
    rw [ringChar.eq (kk p K) p, Nat.card_eq_fintype_card, hd]
  · intro x
    exact ⟨⟨σ x, hL p K σ x x.2⟩, rfl⟩
  · intro x
    exact ⟨⟨σ.symm x, hL p K σ.symm x x.2⟩, rfl⟩
  · intro c
    apply Subtype.ext
    exact hσ c c.2
  · intro x
    obtain ⟨M, hM, hMx⟩ := hF p ka K hp σ hσ x x.2
    have hper : Function.IsPeriodicPt (⇑ph) M (algebraMap (LL p K) (TT p K l S) x) := by
      apply Subtype.ext
      rw [glue_iter p σ ph hph]
      exact hMx
    apply ((Finset.range M).finite_toSet.image
      (fun m => (⇑ph)^[m] (algebraMap (LL p K) (TT p K l S) x))).subset
    rintro y ⟨m, rfl⟩
    refine ⟨m % M, ?_, ?_⟩
    · simpa using Nat.mod_lt m hM
    · exact hper.iterate_mod_apply m
  · exact hO p K l S σ ph hph

end FrobeniusTowerRestriction
end G
end PadicSections
