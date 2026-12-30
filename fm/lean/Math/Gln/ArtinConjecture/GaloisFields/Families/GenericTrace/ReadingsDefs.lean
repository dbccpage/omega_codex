import Gln.ArtinConjecture.GaloisFields.Families.GenericTrace.TraceStatements
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Fam.F8t_gen
open ArtinGalois.Fam ArtinGalois.Fam.F8_trace
set_option maxHeartbeats 800000

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

def matrixFamilyImage {A : Type} [CommRing A] {R : ℕ → Type} [∀ n, CommRing (R n)] (l : (∀ n, R n) →+* A) {rk rk' : ℕ → ℕ}
    (a b : ℕ) (M : ∀ n, Matrix (Fin (rk' n)) (Fin (rk n)) (R n)) : Matrix (Fin b) (Fin a) A := fun i j =>
  l (fun n => if h : i.val < rk' n ∧ j.val < rk n then M n ⟨i, h.1⟩ ⟨j, h.2⟩ else 0)

def ChainAt (C : Cx D c H) (i : ℕ) {L : Type} [Field L] (y : bT D c →+* L)
    (M : Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) L) : Prop :=
  ∀ x ∈ C.CyclesAtPoint y i, M *ᵥ x ∈ C.CyclesAtPoint y i

def heckeTensorActionAt (C : Cx D c H) (i : ℕ) {L : Type} [Field L] (y : bT D c →+* L) (e : List (bT D c × L)) :
    Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) L :=
  (e.map fun p => p.2 • matrixFamilyAtPoint y (fun n => C.opT n (p.1.at n) i)).sum

def TrFam (C : Cx D c H) (i : ℕ) {L : Type} [Field L] (y : bT D c →+* L)
    (M : Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) L) (h : ℕ)
    (a : Matrix (Fin h) (Fin h) L) : Prop :=
  ∃ x : Fin h → Fin (rankAtPoint y fun n => C.rk n i) → L, (∀ k, x k ∈ C.GeneralizedEigenvectorsAtPoint y i) ∧
    (∀ w : Fin h → L, ∑ k, w k • x k ∈ C.Bc y i → w = 0) ∧
    ∀ j, ∃ e : List (bT D c × L), (e.map fun p => p.2 * y p.1).sum ≠ 0 ∧
      heckeTensorActionAt C i y e *ᵥ (M *ᵥ x j - ∑ k, a k j • x k) ∈ C.Bc y i

def UnobstructedFieldExtension : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H) (k L : Type) [Field k] [Field L]
  [CharZero k] (ι : k →+* L) (y : bT D c →+* k) (i : ℕ),
  (C.IsUnobstructed₂ i (ι.comp y) ↔ C.IsUnobstructed₂ i y) ∧
  ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] (l : (∀ n, R n) →+* k) (U : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (R n)),
    ChainAt C i (ι.comp y) (matrixFamilyImage (ι.comp l) _ _ U) ↔ ChainAt C i y (matrixFamilyImage l _ _ U)

def P_Tr : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H) (i : ℕ) (L : Type) [Field L]
  (y : bT D c →+* L) (M : Matrix (Fin (rankAtPoint y fun n => C.rk n i)) (Fin (rankAtPoint y fun n => C.rk n i)) L), ChainAt C i y M →
  (∀ (h h' : ℕ) (a : Matrix (Fin h) (Fin h) L) (a' : Matrix (Fin h') (Fin h') L), h = C.hdim y i → h' = C.hdim y i →
    TrFam C i y M h a → TrFam C i y M h' a' → a.trace = a'.trace) ∧
  ∀ (w : L) (h : ℕ) (a : Matrix (Fin h) (Fin h) L), h = C.hdim y i → TrFam C i y M h a →
    (∀ x ∈ C.GeneralizedEigenvectorsAtPoint y i, ∃ e : List (bT D c × L), (e.map fun p => p.2 * y p.1).sum ≠ 0 ∧
      heckeTensorActionAt C i y e *ᵥ (M *ᵥ x - w • x) ∈ C.Bc y i) →
    a.trace = (h : L) * w

def P_Lift : Prop := ∀ (B : Base) (D : Datum B) (c : Coef B) (H : Type) (C : Cx D c H), C.FamilyComplexHypotheses → SimplePointLifting → ∀ i : ℕ, D.β = i →
  ∀ (A : Type) [CommRing A] (σ : bS D c →+* A) (τ : bT D c →+* A), τ.comp (levelwiseAlgebraMap D c) = σ →
  ∀ (R : ℕ → Type) [∀ n, CommRing (R n)] (l : (∀ n, R n) →+* A) (U : ∀ n, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (R n))
    (𝔯 : Ideal A) [𝔯.IsPrime], C.IsUnobstructed₂ i ((algebraMap A 𝔯.ResidueField).comp τ) →
  ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* 𝔯.ResidueField) (g : A') (h : ℕ)
    (a : Matrix (Fin h) (Fin h) A'), ρ.comp (algebraMap A A') = algebraMap A 𝔯.ResidueField ∧ ρ g ≠ 0 ∧
    ∀ (L : Type) [Field L] (Y : A' →+* L), Y g ≠ 0 → C.OccursInDegree i ((Y.comp (algebraMap A A')).comp τ) →
      ChainAt C i ((Y.comp (algebraMap A A')).comp τ) (matrixFamilyImage ((Y.comp (algebraMap A A')).comp l) _ _ U) →
      C.hdim ((Y.comp (algebraMap A A')).comp τ) i = h ∧
      TrFam C i ((Y.comp (algebraMap A A')).comp τ) (matrixFamilyImage ((Y.comp (algebraMap A A')).comp l) _ _ U) h (a.map Y)

def P_Desc : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (A' : Type) [CommRing A'] [Algebra R A'] [Algebra.Etale R A']
  (P : Ideal R) [P.IsPrime] (ρ : A' →+* P.ResidueField), ρ.comp (algebraMap R A') = algebraMap R P.ResidueField →
  ∀ (g z : A') (ζ : (⊥ : Ideal R).ResidueField), ρ g ≠ 0 →
  (∀ (L : Type) [Field L] (Y : A' →+* L) (ι : (⊥ : Ideal R).ResidueField →+* L),
    ι.comp (algebraMap R _) = Y.comp (algebraMap R A') → Y g ≠ 0 → Y z = ι ζ) →
  (∃ (L : Type) (_ : Field L) (Y : A' →+* L) (ι : (⊥ : Ideal R).ResidueField →+* L),
    ι.comp (algebraMap R _) = Y.comp (algebraMap R A') ∧ Y g ≠ 0) ∧
  ∃ s t : R, s ∉ P ∧ algebraMap R (⊥ : Ideal R).ResidueField t = ζ * algebraMap R _ s ∧
    ρ z * algebraMap R P.ResidueField s = algebraMap R P.ResidueField t

def N_join : Prop := UnobstructedFieldExtension → P_Tr → P_Lift → P_Desc → ArtinGalois.Fam.F8_trace.GenericTraceRational
end ArtinGalois.Fam.F8t_gen
