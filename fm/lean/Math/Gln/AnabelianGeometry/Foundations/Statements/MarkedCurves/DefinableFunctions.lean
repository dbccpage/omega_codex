import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.RationalFamily
import Gln.AnabelianGeometry.Foundations.Families.UltraproductLimits.GeneralIsomorphism

noncomputable section

namespace PadicSections
namespace G
namespace HR

open FrattiniFrame FamilyLimitIsomorphism ProjectiveLineFamily UltralimitFunctionField

def definableFunctionRing (F : Fam) (r : ℕ) : Subring (MarkedFamilyMember F → F.k) where
  carrier := {ta | ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → ∀ (s t : ℕ → MarkedFamilyMember F)
    (Th : LimIso F U s t), Th.n0 = r → Th.thK (mk U fun i => ta (s i)) = mk U fun i => ta (t i)}
  zero_mem' := by
    intro U _ s t Th _
    change Th.thK (Ideal.Quotient.mk _ 0) = Ideal.Quotient.mk _ 0
    simp
  one_mem' := by
    intro U _ s t Th _
    change Th.thK (Ideal.Quotient.mk _ 1) = Ideal.Quotient.mk _ 1
    simp
  add_mem' := by
    intro a b ha hb U hU s t Th hn
    change Th.thK (Ideal.Quotient.mk _ ((fun i => a (s i)) + fun i => b (s i))) =
      Ideal.Quotient.mk _ ((fun i => a (t i)) + fun i => b (t i))
    rw [map_add, map_add, map_add, ha U hU s t Th hn, hb U hU s t Th hn]
  mul_mem' := by
    intro a b ha hb U hU s t Th hn
    change Th.thK (Ideal.Quotient.mk _ ((fun i => a (s i)) * fun i => b (s i))) =
      Ideal.Quotient.mk _ ((fun i => a (t i)) * fun i => b (t i))
    rw [map_mul, map_mul, map_mul, ha U hU s t Th hn, hb U hU s t Th hn]
  neg_mem' := by
    intro a ha U hU s t Th hn
    change Th.thK (Ideal.Quotient.mk _ (-fun i => a (s i))) = Ideal.Quotient.mk _ (-fun i => a (t i))
    rw [map_neg, map_neg, map_neg, ha U hU s t Th hn]

def dfFn (F : Fam) (r : ℕ) : Set ((o : MarkedFamilyMember F) → F.L o.i) :=
  {f | (∃ N : ℕ, ∀ o : MarkedFamilyMember F, o.s = r → UltralimitFunctionField.functionDegree₂ F.k (F.L o.i) (f o) ≤ N) ∧
    ∀ (U : Ultrafilter ℕ), (U : Filter ℕ) ≤ Filter.cofinite → ∀ (s t : ℕ → MarkedFamilyMember F)
      (Th : LimIso F U s t), Th.n0 = r → ∃ (x : Th.D.Sf) (x' : Th.D'.Sf),
        Th.D.iota x = mk U (fun i => f (s i)) ∧ Th.D'.iota x' = mk U (fun i => f (t i)) ∧
        Th.th (algebraMap Th.D.Sf Th.D.As x) = algebraMap Th.D'.Sf Th.D'.As x'}


variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def memberObject (F : MarkedFamilyData p l n π) (lv b : ℕ) (u : {u // Mem F u}) : MarkedFamilyMember (GenusZeroFamily F lv b) :=
  ⟨u, 0, Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩

def resMem (F : MarkedFamilyData p l n π) (lv b : ℕ) : (MarkedFamilyMember (GenusZeroFamily F lv b) → (GenusZeroFamily F lv b).k) →+* ({u // Mem F u} → HE.Cl K) :=
  RingHom.pi fun u => (kF (K := K) p).subtype.comp (Pi.evalRingHom (fun _ => (GenusZeroFamily F lv b).k) (memberObject F lv b u))

def DFm (F : MarkedFamilyData p l n π) (m : ℕ) : Subring ({u // Mem F u} → HE.Cl K) :=
  (definableFunctionRing (GenusZeroFamily F (m + 2) 1) 0).map (resMem F (m + 2) 1)

end HR
end G
end PadicSections
