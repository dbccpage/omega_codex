import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.CohomologyShortVectors

set_option autoImplicit false

noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped Classical
namespace ArtinGalois.MiddleSpaceCells
open ArtinGalois.HermitianSpaceCohomology
open ArtinGalois.MiddleSpace (CMConjugation Inert)

variable {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) (N : ℕ)

def ColAt (q : Inert B.X) (Λ : Lat K (N + 1)) (i : ℕ) : Prop :=
  (i = 0 ∧ ∀ x, LocMem q.v (Λ : Set (Fin (N + 1) → K)) x ↔ LocMem q.v (dual B.X (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) Λ) x) ∨
  (i = 1 ∧ ∀ x, LocMem q.v (Λ : Set (Fin (N + 1) → K)) (q.ϖ • x) ↔ LocMem q.v (dual B.X (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) Λ) x)

def Stable (w : PlaceOfField K) : Prop := ∀ x : K, w.valuation K (B.X.c x) = w.valuation K x

def DetOne (w : PlaceOfField K) (Λ : Lat K (N + 1)) : Prop :=
  ∃ g : Matrix (Fin (N + 1)) (Fin (N + 1)) K, w.valuation K g.det = 1 ∧
    ∀ x, LocMem w (Λ : Set (Fin (N + 1) → K)) x ↔ LocMem w (Set.range fun y : Fin (N + 1) → 𝓞 K => g *ᵥ fun i => (y i : K)) x

structure Cell where
  lo : Lat K (N + 1)
  hi : Lat K (N + 1)
  E : Finset (PlaceOfField K)
  b : LocalGeneralLinearProduct₂ B (N + 1)

variable {B N}

def Cell.Valid (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ) (c : Cell B N) : Prop :=
  IsVLat B.X 1 c.lo ∧ IsVLat B.X 1 c.hi ∧ c.lo ≤ c.hi ∧ c.E ⊆ Q₀ ∧
  (∀ w, w ∉ c.E → ∀ x, LocMem w (c.lo : Set (Fin (N + 1) → K)) x ↔ LocMem w (c.hi : Set (Fin (N + 1) → K)) x) ∧
  (∀ q : Inert B.X, q.v ∈ c.E → ColAt B N q c.lo 1 ∧ ColAt B N q c.hi 0) ∧
  (∀ q : Inert B.X, q.v ∉ Q₀ → ColAt B N q c.hi (good₂ q.v)) ∧
  (∀ w, ¬ Stable B w → DetOne N w c.hi) ∧
  (∀ (w : B.S), (c.b w).1.det = 1 ∧ ∀ x : Fin (N + 1) → K, LocMem w.1 (c.hi : Set (Fin (N + 1) → K)) x ↔
    ∀ i, Valued.v (((c.b w)⁻¹.1 *ᵥ fun j => algebraMap K (w.1.adicCompletion K) (x j)) i) ≤ 1)

def ParabolicBlockGroup (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (C : Subgroup Kˣ) : Set (∀ w : B.S, Matrix (Fin (N + 1)) (Fin (N + 1)) (w.1.adicCompletion K)) :=
  {q | ∃ γ ∈ 𝒰, ∃ ς ∈ C, ∃ n : ∀ w : B.S, Fin N → w.1.adicCompletion K,
    (∀ w i, Valued.v (n w i) ≤ 1) ∧ (∀ w : B.S, (p : 𝓞 K) ∉ w.1.asIdeal → n w = 0) ∧
    ∀ w, q w = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (γ w).1 (Matrix.replicateCol (Fin 1) (n w)) 0
        (diagonal fun _ : Fin 1 => algebraMap K _ (ς : K) / (γ w).1.det))}

def BU (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (C : Subgroup Kˣ) (k : B.S → ℕ) : Set (LocalGeneralLinearProduct₂ B (N + 1)) :=
  {g | (∀ w i j, Valued.v ((g w).1 i j) ≤ 1) ∧ (∃ ς ∈ C, ∀ w, (g w).1.det = algebraMap K _ (ς : K)) ∧
    ∃ q ∈ ParabolicBlockGroup 𝒰 C, ∀ w i j, Valued.v (((g w).1 - q w) i j) ≤ WithZero.exp (-(k w : ℤ))}

def IsDivisibleByPSqAndPrimesOfS (k : B.S → ℕ) : Prop :=
  ∀ w : B.S, 1 ≤ k w ∧ ((p : 𝓞 K) ∈ w.1.asIdeal →
    WithZero.exp (-(k w : ℤ)) ≤ Valued.v ((p : w.1.adicCompletion K) ^ 2))

def cellDataAction (γ : GL (Fin (N + 1)) K) (c : Cell B N) : Cell B N where
  lo := c.lo.map ((Matrix.toLin' γ.1).restrictScalars (𝓞 K))
  hi := c.hi.map ((Matrix.toLin' γ.1).restrictScalars (𝓞 K))
  E := c.E
  b := fun w => Matrix.GeneralLinearGroup.map (algebraMap K (w.1.adicCompletion K)) γ * c.b w *
    Matrix.GeneralLinearGroup.map (algebraMap K (w.1.adicCompletion K))
      (Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal (Function.update 1 (Fin.last N) (γ.1.det)⁻¹))
        (by simpa [det_diagonal, Fin.prod_univ_castSucc] using (Matrix.isUnits_det_units γ).ne_zero))

def GG (C : Subgroup Kˣ) : Set (GL (Fin (N + 1)) K) :=
  {γ | γ ∈ U B.X (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) ∧ ∃ ς ∈ C, γ.1.det = (ς : K)}

abbrev CellWithMajorants (d : ℕ) := Cell B N × (Fin (d + 1) → RealMajorant B (N + 1))

def CellWithMajorants.Valid (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ) {d : ℕ} (z : CellWithMajorants (B := B) (N := N) d) : Prop :=
  z.1.Valid Q₀ good₂ ∧ ∀ k, z.2 k ∈ cone

def ActZValid : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (N : ℕ) (C : Subgroup Kˣ), (C : Set Kˣ).Finite →
    ∀ (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ) (d : ℕ) (γ : GL (Fin (N + 1)) K), γ ∈ GG (B := B) (N := N) C →
      ∀ z : CellWithMajorants (B := B) (N := N) d, z.Valid Q₀ good₂ → CellWithMajorants.Valid (B := B) (N := N) Q₀ good₂ (cellDataAction γ z.1, fun k => majorantAction₂ γ (z.2 k))

end ArtinGalois.MiddleSpaceCells
