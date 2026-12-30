import Mathlib
import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.CellData
import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.Defs

set_option autoImplicit false

noncomputable section
open Matrix NumberField IsDedekindDomain
open scoped Classical
namespace ArtinGalois.MiddleSpaceTriangulation
open ArtinGalois.HermitianSpaceCohomology ArtinGalois.MiddleSpaceCells ArtinGalois.TSpace

variable {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) (N : ℕ)

def DetOneMajorants : Set (RealMajorant B (N + 1)) := {x | x ∈ cone ∧ ∀ σ, (hm (x σ)).det = 1}

abbrev Raw : Type := Σ c : Cell B N, (c.E → Set.Icc (0 : ℝ) 1) × DetOneMajorants B N

variable {B N}

def Agree (w : PlaceOfField K) (L L' : Lat K (N + 1)) : Prop :=
  ∀ x, LocMem w (L : Set (Fin (N + 1) → K)) x ↔ LocMem w (L' : Set (Fin (N + 1) → K)) x

def CellFace (c c₀ : Cell B N) (top : PlaceOfField K → Prop) : Prop :=
  c₀.E ⊆ c.E ∧ c₀.b = c.b ∧
  (∀ w, w ∉ c.E \ c₀.E → Agree w c₀.lo c.lo ∧ Agree w c₀.hi c.hi) ∧
  (∀ w ∈ c.E \ c₀.E, (top w → Agree w c₀.lo c.hi ∧ Agree w c₀.hi c.hi) ∧
    (¬ top w → Agree w c₀.lo c.lo ∧ Agree w c₀.hi c.lo))

def NormalForm (c : Cell B N) (t : c.E → Set.Icc (0 : ℝ) 1) (c₀ : Cell B N) (t₀ : c₀.E → Set.Icc (0 : ℝ) 1) : Prop :=
  (∀ q (h : q ∈ c.E), q ∈ c₀.E ↔ (0 < (t ⟨q, h⟩ : ℝ) ∧ (t ⟨q, h⟩ : ℝ) < 1)) ∧
  CellFace c c₀ (fun q => ∃ h : q ∈ c.E, (t ⟨q, h⟩ : ℝ) = 1) ∧
  ∀ q (h₀ : q ∈ c₀.E) (h : q ∈ c.E), t₀ ⟨q, h₀⟩ = t ⟨q, h⟩

def Glue (a a' : Raw B N) : Prop :=
  ∃ (c₀ : Cell B N) (t₀ : c₀.E → Set.Icc (0 : ℝ) 1), NormalForm a.1 a.2.1 c₀ t₀ ∧ NormalForm a'.1 a'.2.1 c₀ t₀ ∧
    (a.2.2 : RealMajorant B (N + 1)) = a'.2.2

def U1 (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (C : Subgroup Kˣ) (k : B.S → ℕ) : Set (LocalGeneralLinearProduct₂ B (N + 1)) :=
  {u | u ∈ BU 𝒰 C k ∧ ∀ w, (u w).1.det = 1}

def Moved (γ : GL (Fin (N + 1)) K) (u : LocalGeneralLinearProduct₂ B (N + 1)) (a a' : Raw B N) : Prop :=
  ∃ hE : a'.1.E = a.1.E, a'.1.lo = (cellDataAction γ a.1).lo ∧ a'.1.hi = (cellDataAction γ a.1).hi ∧
    (∀ w, a'.1.b w = (cellDataAction γ a.1).b w * u w) ∧ (∀ q (h : q ∈ a.1.E), a'.2.1 ⟨q, hE ▸ h⟩ = a.2.1 ⟨q, h⟩) ∧
    (a'.2.2 : RealMajorant B (N + 1)) = majorantAction₂ γ a.2.2

def MiddleSpaceRelation (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (C : Subgroup Kˣ) (k : B.S → ℕ) (a a' : Raw B N) : Prop :=
  Glue a a' ∨ ∃ γ : GL (Fin (N + 1)) K, γ ∈ U B.X (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) ∧ γ.1.det = 1 ∧
    ∃ u ∈ U1 𝒰 C k, Moved γ u a a'

def Z (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (C : Subgroup Kˣ) (k : B.S → ℕ) : Type := Quot (MiddleSpaceRelation 𝒰 C k)

instance (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (C : Subgroup Kˣ) (k : B.S → ℕ) : TopologicalSpace (Z 𝒰 C k) :=
  inferInstanceAs (TopologicalSpace (Quot (MiddleSpaceRelation 𝒰 C k)))

def ValidPart (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (C : Subgroup Kˣ) (k : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ) : Set (Z 𝒰 C k) :=
  {z | ∃ a : Raw B N, a.1.Valid Q₀ good₂ ∧ Quot.mk _ a = z}

def moveSet (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (C : Subgroup Kˣ) (k : B.S → ℕ) (γ : GL (Fin (N + 1)) K) (A : Set (Z 𝒰 C k)) :
    Set (Z 𝒰 C k) :=
  {z | ∃ a a' : Raw B N, Quot.mk _ a ∈ A ∧ Moved γ 1 a a' ∧ z = Quot.mk _ a'}

def openSimplex (n : ℕ) : Set (Fin (n + 1) → ℝ) := {x | (∀ i, 0 < x i) ∧ ∑ i, x i = 1}

def vertexPermSign {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : ℤ := (Equiv.Perm.sign π : ℤ)

def facet {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1) → ℝ) : Fin (n + 2) → ℝ := fun j =>
  if h : j = i then 0 else x (Fin.exists_succAbove_eq h).choose

structure IsZTri (C : Type) [Group C] {Cl : Type} [MulAction C Cl] (Xc : EquivariantCellComplex C Cl) (ofC : C → GL (Fin (N + 1)) K)
    (Cg : Subgroup Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (k : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
    (real : Cl → Set (Z 𝒰 Cg k)) (dat : Cl → Cell B N) (chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg k)
    (or : Cl → ℤ) : Prop where
  lift : ∀ g, ofC g ∈ GG (B := B) (N := N) Cg
  lift_hom : ∀ g h, ofC (g * h) = ofC g * ofC h
  cover : ValidPart 𝒰 Cg k Q₀ good₂ = ⋃ σ, real σ
  disj : Pairwise fun σ τ => Disjoint (real σ) (real τ)
  chart_cont : ∀ σ, ContinuousOn (chart σ) (stdSimplex ℝ (Fin (Xc.dim σ + 1)))
  chart_inj : ∀ σ, Set.InjOn (chart σ) (stdSimplex ℝ (Fin (Xc.dim σ + 1)))
  chart_open : ∀ σ, chart σ '' openSimplex (Xc.dim σ) = real σ
  chart_closed : ∀ σ, chart σ '' stdSimplex ℝ (Fin (Xc.dim σ + 1)) = closure (real σ)
  dat_spec : ∀ σ, real σ ⊆ {z | ∃ a : Raw B N, a.1 = dat σ ∧ (∀ q, 0 < (a.2.1 q : ℝ) ∧ (a.2.1 q : ℝ) < 1) ∧ Quot.mk _ a = z}
  face : ∀ σ τ, Xc.face τ σ ↔ real τ ⊆ closure (real σ)
  inc : ∀ σ τ (n : ℕ) (hσ : Xc.dim σ = n + 1) (hτ : Xc.dim τ = n), real τ ⊆ closure (real σ) →
    ∃ (i : Fin (n + 2)) (π : Equiv.Perm (Fin (n + 1))),
      (∀ x ∈ stdSimplex ℝ (Fin (n + 1)), chart σ (hσ ▸ facet i x) = chart τ (hτ ▸ (x ∘ π))) ∧
      Xc.inc σ τ = (-1) ^ (i : ℕ) * vertexPermSign π
  act : ∀ (g : C) σ, real (g • σ) = moveSet 𝒰 Cg k (ofC g) (real σ)
  or_unit : ∀ σ, or σ = 1 ∨ or σ = -1
  or_inv : ∀ (g : C) σ, or (g • σ) = or σ
  top : ∀ σ, Xc.dim σ ≤ Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1)
  or_inner : ∀ σ σ' τ, σ ≠ σ' → Xc.dim σ = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) → Xc.dim σ' = Xc.dim σ →
    Xc.dim σ = Xc.dim τ + 1 → Xc.face τ σ → Xc.face τ σ' → (dat τ).E = (dat σ).E →
    or σ * Xc.inc σ τ + or σ' * Xc.inc σ' τ = 0
  or_edge : ∀ τ (q : ArtinGalois.MiddleSpace.Inert B.X) (col : ℕ), ∃ ε : ℤ, ∀ σ, Xc.dim σ = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) →
    Xc.dim σ = Xc.dim τ + 1 → Xc.face τ σ → q.v ∈ (dat σ).E → q.v ∉ (dat τ).E → ColAt B N q (dat τ).hi col →
    or σ * Xc.inc σ τ = ε * (if col = good₂ q.v then 1 else -1)

def ZTriExists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (N : ℕ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ)
    (k : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ), p.Prime → p ≠ 2 → IsLevel B N 𝒰 → (Cg : Set Kˣ).Finite → (∀ g ∈ Cg, (g : K) * B.X.c (g : K) = 1) → Odd (Nat.card Cg) →
    IsDivisibleByPSqAndPrimesOfS (B := B) k → (∀ w ∈ Q₀, Stable B w) → (∀ w, good₂ w < 2) →
    ∃ (Cl : Type) (_ : MulAction Cg Cl) (Xc : EquivariantCellComplex Cg Cl) (real : Cl → Set (Z 𝒰 Cg k)) (dat : Cl → Cell B N)
      (chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg k) (or : Cl → ℤ),
      IsZTri (B := B) (N := N) Cg Xc (fun g => Matrix.GeneralLinearGroup.mkOfDetNeZero
        (diagonal (Function.update 1 (Fin.last N) ((g : Kˣ) : K))) (by simp [det_diagonal, Fin.prod_univ_castSucc]))
        Cg 𝒰 k Q₀ good₂ real dat chart or

end ArtinGalois.MiddleSpaceTriangulation
