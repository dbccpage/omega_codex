import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.ReadingsDefs
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F8t_gen
open ArtinGalois.Fam ArtinGalois.Fam.F8_trace
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def TraceAtFieldPoint : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → ∀ (i : ℕ) (L : Type) [Field L]
  (y : bT D c →+* L) (M : Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) L), ChainAt C i y M →
  (∀ x ∈ C.Bc y i, M *ᵥ x ∈ C.Bc y i) →
  (∀ (h h' : ℕ) (a : Matrix (Fin h) (Fin h) L) (a' : Matrix (Fin h') (Fin h') L), h = C.hdim y i → h' = C.hdim y i →
    TrFam C i y M h a → TrFam C i y M h' a' → a.trace = a'.trace) ∧
  ∀ (w : L) (h : ℕ) (a : Matrix (Fin h) (Fin h) L), h = C.hdim y i → TrFam C i y M h a →
    (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y i, ∃ e : List (bT D c × L), (e.map fun p => p.2 * y p.1).sum ≠ 0 ∧
      heckeTensorActionAt C i y e *ᵥ (M *ᵥ x - w • x) ∈ C.Bc y i) →
    a.trace = (h : L) * w
def GenericTraceOfFieldExtension : Prop := UnobstructedFieldExtension → TraceAtFieldPoint → P_Lift → P_Desc → ArtinGalois.Fam.F8_trace.GenericTraceRational
end ArtinGalois.Fam.F8t_gen
