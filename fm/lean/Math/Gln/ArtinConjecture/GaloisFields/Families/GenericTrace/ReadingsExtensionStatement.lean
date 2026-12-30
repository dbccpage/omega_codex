import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.ReadingsTraceStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F8t_gen
open ArtinGalois.Fam ArtinGalois.Fam.F8_trace
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def UnobstructedFieldExtensionCharZero : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H) (k L : Type) [Field k] [Field L] [CharZero k] (ι : k →+* L) (y : bT D c →+* k) (i : ℕ),
  (C.IsUnobstructed₂ i (ι.comp y) ↔ C.IsUnobstructed₂ i y) ∧
  ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] (l : (∀ n, R n) →+* k) (U : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (R n)),
    (ChainAt C i (ι.comp y) (matrixFamilyImage (ι.comp l) _ _ U) ↔ ChainAt C i y (matrixFamilyImage l _ _ U)) ∧
    ((∀ x ∈ C.Bc (ι.comp y) i, matrixFamilyImage (ι.comp l) _ _ U *ᵥ x ∈ C.Bc (ι.comp y) i) ↔ ∀ x ∈ C.Bc y i, matrixFamilyImage l _ _ U *ᵥ x ∈ C.Bc y i)
def GenericTraceOfCharZeroExtension : Prop := UnobstructedFieldExtensionCharZero → TraceAtFieldPoint → P_Lift → P_Desc → ArtinGalois.Fam.F8_trace.GenericTraceRational
end ArtinGalois.Fam.F8t_gen
