import Mathlib
import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.TriangulationCover
import Gln.ArtinConjecture.GaloisFields.Topology.MiddleSpace.KernelFactorStatements
import Gln.ArtinConjecture.GaloisFields.Topology.EquivariantCells.Statements

set_option autoImplicit false

noncomputable section
open Matrix NumberField IsDedekindDomain TensorProduct
open scoped Classical
namespace ArtinGalois.LocalSystemInvariantCycle
open ArtinGalois.HermitianSpaceCohomology ArtinGalois.MiddleSpaceCells ArtinGalois.MiddleSpaceTriangulation ArtinGalois.TSpace ArtinGalois.KernelFactor
open ArtinGalois.MiddleSpace (Inert)

variable {K : Type} [Field K] [NumberField K] {p : ℕ} {B : Base K p} {N : ℕ}

def mv (γ : GL (Fin (N + 1)) K) (Λ : Lat K (N + 1)) : Lat K (N + 1) := Λ.map ((Matrix.toLin' γ.1).restrictScalars (𝓞 K))

def Edge (q : Inert B.X) (Λ₀ Λ₁ : Lat K (N + 1)) : Prop :=
  ColAt B N q Λ₀ 0 ∧ ColAt B N q Λ₁ 1 ∧ Λ₁ ≤ Λ₀ ∧ ∀ w, w ≠ q.v → Agree w Λ₀ Λ₁

variable (B N) in
structure InertLocalDatum (R : Type) [CommRing R] (q : Inert B.X) where
  Ω : Type
  [ag : AddCommGroup Ω]
  [md : Module R Ω]
  ω : GL (Fin (N + 1)) K → Module.End R Ω
  good : ℕ
  can : Lat K (N + 1) → Ω

attribute [instance] InertLocalDatum.ag InertLocalDatum.md

namespace InertLocalDatum
variable {R : Type} [CommRing R] {q : Inert B.X} (W : InertLocalDatum B N R q)

def Nbr (Λ' Λ : Lat K (N + 1)) : Prop := if W.good = 0 then Edge q Λ Λ' else Edge q Λ' Λ

def endOf (c : Cell B N) : Lat K (N + 1) := if W.good = 0 then c.hi else c.lo

structure Ok (Cg : Subgroup Kˣ) : Prop where
  good_lt : W.good < 2
  one : W.ω 1 = 1
  mul : ∀ γ ∈ GG (B := B) (N := N) Cg, ∀ δ ∈ GG (B := B) (N := N) Cg, W.ω (γ * δ) = W.ω γ * W.ω δ
  loc : ∀ Λ Λ', Agree q.v Λ Λ' → W.can Λ = W.can Λ'
  equiv : ∀ γ ∈ GG (B := B) (N := N) Cg, ∀ Λ, ColAt B N q Λ W.good → W.ω γ (W.can Λ) = W.can (mv γ Λ)
  fin : ∀ Λ', ColAt B N q Λ' (1 - W.good) → {Λ | W.Nbr Λ' Λ}.Finite
  sum : ∀ Λ', ColAt B N q Λ' (1 - W.good) → ∑ᶠ Λ ∈ {Λ | W.Nbr Λ' Λ}, W.can Λ = 0
end InertLocalDatum


section Tri2
variable {C : Type} [Group C] {Cl : Type} [MulAction C Cl] {Xc : EquivariantCellComplex C Cl} {𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)} {Cg : Subgroup Kˣ}
  {k : B.S → ℕ}

def CarriesZ (dat : Cl → Cell B N) (L : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → ((dat σ).E → Set.Icc (0 : ℝ) 1) × DetOneMajorants B N)
    (γ : GL (Fin (N + 1)) K) (u : LocalGeneralLinearProduct₂ B (N + 1)) (τ σ : Cl) : Prop :=
  ∀ x ∈ stdSimplex ℝ (Fin (Xc.dim τ + 1)), ∃ y ∈ stdSimplex ℝ (Fin (Xc.dim σ + 1)), ∃ a : Raw B N,
    Moved γ u ⟨dat τ, L τ x⟩ a ∧ Glue a ⟨dat σ, L σ y⟩

structure IsZTri2 (C : Type) [Group C] {Cl : Type} [MulAction C Cl] (Xc : EquivariantCellComplex C Cl) (ofC : C → GL (Fin (N + 1)) K)
    (Cg : Subgroup Kˣ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (k : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ)
    (real : Cl → Set (Z 𝒰 Cg k)) (dat : Cl → Cell B N) (chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg k)
    (or : Cl → ℤ) : Prop extends IsZTri (B := B) (N := N) C Xc ofC Cg 𝒰 k Q₀ good₂ real dat chart or where
  top_E : ∀ σ, Xc.dim σ = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) → (dat σ).E = Q₀
  facet_E : ∀ τ σ, Xc.face τ σ → Xc.dim σ = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) → Xc.dim τ + 1 = Xc.dim σ →
    ∀ w ∈ Q₀, ∀ w' ∈ Q₀, w ≠ w' → w ∉ (dat τ).E → w' ∈ (dat τ).E
  inner : ∀ τ, Xc.dim τ + 1 = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) → (dat τ).E = Q₀ →
    (∃ σ, Xc.face τ σ ∧ Xc.dim σ = Xc.dim τ + 1) →
    ∃ σ σ', σ ≠ σ' ∧ {s | Xc.face τ s ∧ Xc.dim s = Xc.dim τ + 1} = {σ, σ'}
  star : ∀ L : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → ((dat σ).E → Set.Icc (0 : ℝ) 1) × DetOneMajorants B N,
    (∀ σ, ArtinGalois.KernelFactor.IsLiftZ dat chart σ (L σ)) →
    ∀ τ (q : Inert B.X) (col : ℕ), q.v ∈ Q₀ → Xc.dim τ + 1 = Q₀.card + B.Cx.card * ((N + 1) ^ 2 - 1) →
    q.v ∉ (dat τ).E → (∀ w ∈ Q₀, w ≠ q.v → w ∈ (dat τ).E) → (∃ s, Xc.face τ s ∧ Xc.dim s = Xc.dim τ + 1) →
    ColAt B N q (dat τ).hi col →
    ∃ e : {s // Xc.face τ s ∧ Xc.dim s = Xc.dim τ + 1 ∧ q.v ∈ (dat s).E} ≃
        {Λ : Lat K (N + 1) // if col = 0 then Edge q (dat τ).hi Λ else Edge q Λ (dat τ).hi},
      ∀ s γ u, γ ∈ U B.X (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) K) → γ.1.det = 1 → u ∈ U1 𝒰 Cg k →
        CarriesZ (Xc := Xc) dat L γ u τ s.1 →
        Agree q.v (mv γ⁻¹ (if col = 0 then (dat s.1).lo else (dat s.1).hi)) (e s).1 ∧
        Agree q.v (mv γ⁻¹ (if col = 0 then (dat s.1).hi else (dat s.1).lo)) (dat τ).hi ∧
        ∀ w ∈ Q₀, w ≠ q.v → Agree w (mv γ⁻¹ (dat s.1).lo) (dat τ).lo ∧ Agree w (mv γ⁻¹ (dat s.1).hi) (dat τ).hi

def ZTri2Exists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) (B : Base K p) (N : ℕ) (𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)) (Cg : Subgroup Kˣ)
    (k : B.S → ℕ) (Q₀ : Finset (PlaceOfField K)) (good₂ : PlaceOfField K → ℕ), p.Prime → p ≠ 2 → IsLevel B N 𝒰 → (Cg : Set Kˣ).Finite →
    (∀ g ∈ Cg, (g : K) * B.X.c (g : K) = 1) → Odd (Nat.card Cg) → IsDivisibleByPSqAndPrimesOfS (B := B) k → (∀ w ∈ Q₀, Stable B w) →
    (∀ w, good₂ w < 2) →
    ∃ (Cl : Type) (_ : MulAction Cg Cl) (Xc : EquivariantCellComplex Cg Cl) (real : Cl → Set (Z 𝒰 Cg k)) (dat : Cl → Cell B N)
      (chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg k) (or : Cl → ℤ),
      IsZTri2 (B := B) (N := N) Cg Xc (fun g => Matrix.GeneralLinearGroup.mkOfDetNeZero
        (diagonal (Function.update 1 (Fin.last N) ((g : Kˣ) : K))) (by simp [det_diagonal, Fin.prod_univ_castSucc]))
        Cg 𝒰 k Q₀ good₂ real dat chart or ∧ (∀ σ, ∃ L, ArtinGalois.KernelFactor.IsLiftZ dat chart σ L) ∧ ArtinGalois.KernelFactor.Fine dat chart
end Tri2

variable (B N) in
structure LocalSystemCycleData (R : Type) [CommRing R] where
  C : Type
  [grp : Group C]
  Cl : Type
  [act : MulAction C Cl]
  Xc : EquivariantCellComplex C Cl
  ofC : C → GL (Fin (N + 1)) K
  Cg : Subgroup Kˣ
  𝒰 : Subgroup (LocalGeneralLinearProduct₂ B N)
  k : B.S → ℕ
  ι : Type
  pl : ι → Inert B.X
  Qo : Finset ι
  placeInjOn : ∀ q ∈ Qo, ∀ q' ∈ Qo, (pl q).v = (pl q').v → q = q'
  good₂ : PlaceOfField K → ℕ
  real : Cl → Set (Z 𝒰 Cg k)
  dat : Cl → Cell B N
  chart : ∀ σ, (Fin (Xc.dim σ + 1) → ℝ) → Z 𝒰 Cg k
  or : Cl → ℤ
  isZ : IsZTri2 C Xc ofC Cg 𝒰 k (Qo.image fun q => (pl q).v) good₂ real dat chart or
  Zc : Cov C Xc (fun g => Matrix.GeneralLinearGroup.det (ofC g)) 𝒰 Cg k (Qo.image fun q => (pl q).v) good₂
  covOf : CovOf dat chart Zc
  W₁ : ∀ q : Qo, InertLocalDatum B N R (pl q)
  W₂ : ∀ q : Qo, InertLocalDatum B N R (pl q)
  ok₁ : ∀ q, (W₁ q).Ok Cg
  ok₂ : ∀ q, (W₂ q).Ok Cg
  col₁ : ∀ q : Qo, (W₁ q).good = 1 - good₂ (pl q).v
  col₂ : ∀ q : Qo, (W₂ q).good = good₂ (pl q).v

attribute [instance] LocalSystemCycleData.grp LocalSystemCycleData.act

namespace LocalSystemCycleData
variable {R : Type} [CommRing R] (T : LocalSystemCycleData B N R)

abbrev Fib : Type := ⨂[R] q : T.Qo, ((T.W₁ q).Ω ⊗[R] (T.W₂ q).Ω)

def ωM (γ : GL (Fin (N + 1)) K) : Module.End R T.Fib :=
  PiTensorProduct.map fun q => TensorProduct.map ((T.W₁ q).ω γ) ((T.W₂ q).ω γ)

def lab (c : Cell B N) : T.Fib := ⨂ₜ[R] q, (T.W₁ q).can ((T.W₁ q).endOf c) ⊗ₜ[R] (T.W₂ q).can ((T.W₂ q).endOf c)

def P₀ : Finset (PlaceOfField K) := T.Qo.image fun q => (T.pl q).v

def MiddleSpaceDim : ℕ := T.P₀.card + B.Cx.card * ((N + 1) ^ 2 - 1)


def IsRealM (F : EquivariantLocalSystem T.Xc R T.Fib) : Prop := T.Zc.IsSysOf F.toSys fun g => T.ωM g.1.1

def Φ (F : EquivariantLocalSystem T.Xc R T.Fib) : Fn F.toSys := fun σ =>
  if T.Xc.dim σ = T.MiddleSpaceDim then T.or σ • T.lab (T.Zc.dat (T.Zc.rep σ)) else 0

end LocalSystemCycleData

def Hyp {R : Type} [CommRing R] (T : LocalSystemCycleData B N R) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ IsLevel B N T.𝒰 ∧ (T.Cg : Set Kˣ).Finite ∧ (∀ g ∈ T.Cg, (g : K) * B.X.c (g : K) = 1) ∧
    Odd (Nat.card T.Cg) ∧ IsDivisibleByPSqAndPrimesOfS (B := B) T.k ∧ (∀ w ∈ T.P₀, Stable B w) ∧ (∀ w, T.good₂ w < 2)

def RealMEx : Prop := ArtinGalois.KernelFactor.SysEx →
  ∀ {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) (N : ℕ) (R : Type) [CommRing R] (T : LocalSystemCycleData B N R),
    Hyp T → ∃ F : EquivariantLocalSystem T.Xc R T.Fib, T.IsRealM F

def PhiInv : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) (N : ℕ) (R : Type) [CommRing R] (T : LocalSystemCycleData B N R),
    Hyp T → ∀ F : EquivariantLocalSystem T.Xc R T.Fib, T.IsRealM F → ∀ g : T.C, g • T.Φ F = T.Φ F

def BdInner : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) (N : ℕ) (R : Type) [CommRing R] (T : LocalSystemCycleData B N R),
    Hyp T → ∀ F : EquivariantLocalSystem T.Xc R T.Fib, T.IsRealM F →
      ∀ τ, T.Xc.dim τ + 1 = T.MiddleSpaceDim → (T.dat τ).E = T.P₀ → bd F (T.Φ F) τ = 0

def BdEnd : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) (N : ℕ) (R : Type) [CommRing R] (T : LocalSystemCycleData B N R),
    Hyp T → ∀ F : EquivariantLocalSystem T.Xc R T.Fib, T.IsRealM F →
      ∀ τ (q : T.Qo), T.Xc.dim τ + 1 = T.MiddleSpaceDim → (T.pl q).v ∉ (T.dat τ).E → bd F (T.Φ F) τ = 0

def PhiCycle : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {p : ℕ} (B : Base K p) (N : ℕ) (R : Type) [CommRing R] (T : LocalSystemCycleData B N R),
    Hyp T → ∀ F : EquivariantLocalSystem T.Xc R T.Fib, T.IsRealM F → IsInvCycle F T.MiddleSpaceDim (T.Φ F)

def PhiCycleJ : Prop := PhiInv → BdInner → BdEnd → PhiCycle
