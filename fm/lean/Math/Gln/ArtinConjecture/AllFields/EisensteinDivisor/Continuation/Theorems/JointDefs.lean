import Gln.ArtinConjecture.AllFields.Complexes.Transitions
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Theorems.Statement
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {n : ℕ} {b : Frame F} {j : Fin (n + 1)}

structure Pencil {Λ : Type} [CommRing Λ] (𝓔 : Eis Λ S.U₀) (m : ℕ) : Type 1 where
  A : Type
  [ring : CommRing A]
  [cnl : IsCNL A]
  [complete : PComplete p A]
  [perfect : PerfectField (ResidueField A)]
  ρ : MatRep F.G (Fin m) A
  M : MatRep F.G (Fin m) (Iwasawa A S.LevelClassGroup)
  M₁ : MatRep F.G (Fin m) (Iwasawa A S.LevelClassGroup)
  f : Pt A S.LevelClassGroup Λ
  f1 : F.F1
  l1 : S.L1
  deep : S.IsDeep
  p_eq : 𝓔.p = p
  q_eq : 𝓔.q = F.q
  smooth : IsCoord ![(p : Λ)]
  rep : ρ.IsRep A S.set
  M_eq : ∀ g, M g = of A (S.toCl g) • (ρ g).map (algebraMap A _)
  M₁_eq : ∀ g, M₁ g = padicIntHom p A (F.ε g) • M g
  L_eq : Ideal.span {𝓔.L} = (M.selmerDetIdeal (Iwasawa A S.LevelClassGroup) S.set (S.set \ E.P)).map f
  L₁_eq : Ideal.span {𝓔.L₁} = (M₁.selmerDetIdeal (Iwasawa A S.LevelClassGroup) S.set (S.set \ E.P)).map f
  der_const : ∀ a x, (p : Λ) ∣ 𝓔.der a (f (algebraMap A _ x))
  der_chr : ∀ (a : S.U₀) g, (p : Λ) ∣ 𝓔.der a (f.chr (S.toCl g)) - (S.kummerClass a g).val * (f.chr (S.toCl g) : Λ)
attribute [instance] Pencil.ring Pencil.cnl Pencil.complete Pencil.perfect

namespace Pencil
variable {Λ D : Type} [CommRing Λ] [CommRing D] {𝓔 : Eis Λ S.U₀} {m : ℕ} (Pn : Pencil 𝓔 m)

def corank (y : Point Λ) : ℕ := selmerCorank (Iwasawa Pn.A S.LevelClassGroup) S (Pn.M.base (y.comap Pn.f).k)
def VersalAt (T : F.Lev) (y : Point Λ) (Z : Set F.G) : Prop :=
  IsVersal (Iwasawa Pn.A S.LevelClassGroup) T (Pn.M.base (y.comap Pn.f).k) (Z ∪ {g | ∃ v, Wild v ∧ g ∈ Dec v})

def IsTriple (ψ : Λ →+* D) (γ : S.U₀ → D) : Prop :=
  letI := (ψ.comp Pn.f).toAlgebra
  (∃ a, IsUnit (γ a)) ∧ ∃ b c s s' e, IsArrow (Iwasawa Pn.A S.LevelClassGroup) S (Pn.M.base D) b s false ∧
    IsArrow (Iwasawa Pn.A S.LevelClassGroup) S (Pn.M.base D).dual c s' true ∧ IsCorner (Iwasawa Pn.A S.LevelClassGroup) S b c e ∧
    ∀ a : S.U₀, γ a = triple S b c s s' e a

end Pencil

namespace Spot
variable (σ : Spot Th S j)

def χ (i : Fin (n + 2)) (g : F.G) : ResidueField σ.B := residue σ.B (σ.δ.chr (S.glob i (S.toCl g)))
def NoDeep (𝔶 : Ideal σ.Λ) : Prop := ∀ v : S.primes, Deep v.1 → ∀ i < j.succ, ¬ σ.coll v i ≤ 𝔶.comap σ.π

variable (b) in
structure Family : Type 1 extends Pencil σ.eis (j + 1) where
  ι : O →+* A
  P : GPt F j A
  std : b.ψ = 0
  base : F.IsBase (n + 2) b.A
  pt : IsLocPt b S P
  ρ_eq : ∀ g, ρ g = P.mat g
  torus : P.ToTorus b S ι (f.comp (algebraMap A _)) ((σ.δ.pull (head S (j + 1) _)).map σ.π)
  above : (P.map (f.comp (algebraMap A _))).Above ((σ.δ.pull (head S (j + 1) _)).map σ.π)
  twist : f.comp (mapCoeff S.LevelClassGroup ι) = (σ.δ.pull (S.glob j.succ)⁻¹).map σ.π
  joint : ∃ (x₀ : Pt O (S.Tor (j + 1)) A) (κ : S.Tor (j + 1) →ₜ* S.Tor (j + 1)), IsLocalHom x₀ ∧ x₀.comp (algebraMap O _) = ι ∧
    (∀ t, residue σ.Λ (σ.π (σ.δ.chr (head S _ _ (κ t)))) = residue σ.Λ (σ.π (σ.δ.chr (head S _ _ t)))) ∧
    (x₀.germ S.LevelClassGroup).map f = (σ.δ.pull (((head S (j + 1) _).comp κ).coprod (S.glob j.succ)⁻¹)).map σ.π
  const : ∀ (R : Type) [CommRing R] [IsCNL R] (i : R →+* σ.Λ) (x : Pt O (S.Tor (j + 1)) R), Function.Surjective ((residue _).comp i) →
    x.map i = (σ.δ.pull (head S (j + 1) _)).map σ.π → ∀ a, ∃ r, i r = f (algebraMap A _ a)
  spans : (P.map ((residue σ.Λ).comp (f.comp (algebraMap A _)))).Spans
  indep : ∀ a : Fin (n + 2) → ℤ, (∀ g, F.ε g = 1 → ∏ i, σ.χ i g ^ a i = 1) → a = 0

variable {σ}

structure Seed.IsRatio (e : σ.Seed) (a₀ : S.U₀) (γ : S.U₀ → e.X) : Prop where
  isUnit : IsUnit (e.ψ (σ.eis.dL a₀))
  lead : ∀ a : S.U₀, e.φ (σ.u j.succ a) - e.φ (σ.u j.succ a₀) * γ a ∈ σ.subsequentParameterIdeal.map e.φ

structure Seed.Up {σ' : Spot Th T j} (e : σ.Seed) (e' : σ'.Seed) where
  toB : σ.B →+* σ'.B
  onΛ : σ'.Λ →+* σ.Λ
  onX : e'.X →+* e.X
  onD : e'.D →+* e.D
  unit : S.U₀ → T.U₀
  le : S ≤ T
  sep : ∀ w ∈ T.primes \ S.primes, Function.Injective fun i => σ.χ i (frob w)
  isLocalHom : IsLocalHom onX
  δ_eq : σ.δ.map toB = σ'.δ.pull (S.toTor T _ le_rfl)
  onΛ_toB : ∀ x, onΛ (σ'.π (toB x)) = σ.π x
  onX_toB : ∀ x, onX (e'.φ (toB x)) = e.φ x
  onD_ρ : ∀ x, onD (e'.ρ x) = e.ρ (onX x)
  onD_ψ : ∀ x, onD (e'.ψ x) = e.ψ (onΛ x)
  unrΛ : T.Unr S ((σ'.δ.map σ'.π).map onΛ)
  unrX : T.Unr S ((σ'.δ.map e'.φ).map onX)
  unit_compatible : ∀ a, T.mapH S le_rfl (unit a) = a ∧ T.kummerClass (unit a) = S.kummerClass a
  unit_new : ∀ a (v : T.primes), v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} (unit a) = T.loc v.1.place τ

end Spot

variable {𝒜 : Base O (n + 1) b S}

variable (T j) in
structure View (𝒜 : Base O (n + 1) b S) (z : Ideal 𝒜.A) : Type 1 where
  W : Type
  C : Type
  [ringW : CommRing W]
  [isCompleteNoetherianLocal_W : IsCNL W]
  [ringC : CommRing C]
  [isCompleteNoetherianLocal_C : IsCNL C]
  f : 𝒜.A →+* W
  c : W →+* C
  σ : Spot Th T j
  fam : σ.Family b
  e : σ.Seed
  k : e.X →+* C
  ω : σ.Λ →+* W ⧸ Ideal.span (f ∘ 𝒜.P.t '' Set.Ici j)
  le : S ≤ T
  ready : Ready (n + 1) b S
  stalk : ∃ g : 𝒜.A ⧸ Ideal.span {𝒜.P.t (Fin.last n)} →+* W, g.comp (Ideal.Quotient.mk _) = f ∧ IsStalk p g (residue W)
  centre : (maximalIdeal W).comap f = z
  coord : IsCoord (Matrix.vecCons (p : W) (f ∘ Fin.init 𝒜.P.t))
  max : (𝒜.AugmentationIdealModP.map f).map c = maximalIdeal C
  comap_pow : ∀ i : ℕ, (maximalIdeal C ^ i).comap c = 𝒜.AugmentationIdealModP.map f ^ i
  dense : ∀ r, RegAt c (maximalIdeal C) (𝒜.AugmentationIdealModP.map f) r
  k_local : IsLocalHom k
  ω_local : IsLocalHom ω
  sends : 𝒜.Sends (c.comp f) ((σ.δ.map e.φ).map k)
  comm : ∀ x w, ω (σ.π x) = Ideal.Quotient.mk _ w → k (e.φ x) - c w ∈ (Ideal.span (f ∘ 𝒜.P.t '' Set.Ici j)).map c
attribute [instance] View.ringW View.isCompleteNoetherianLocal_W View.ringC View.isCompleteNoetherianLocal_C View.k_local View.ω_local

namespace View
variable {z : Ideal 𝒜.A} (𝒱 : View (Th := Th) T j 𝒜 z)
def 𝔱 : Ideal 𝒱.W := Ideal.span {(p : 𝒱.W)} ⊔ Ideal.span (𝒱.f ∘ 𝒜.P.t '' Set.Ici j)
def image (y : Ideal 𝒱.W) : Ideal 𝒱.σ.Λ := (y.map (Ideal.Quotient.mk _)).comap 𝒱.ω
def Reg (y : Ideal 𝒱.W) (x : 𝒱.e.X) : Prop := RegAt 𝒱.c (𝒱.𝔱.map 𝒱.c) y (𝒱.k x)
end View

structure Suits (z : Point (Y (n + 1) b S)) (a : S.H) : Prop where
  mem : a ∈ S.U₀
  one : ∀ v : S.primes, Deep v.1 → S.proj v a = 1 ∨ z.pt.Sep v
  ne : z.pt.tripleAt S (Fin.last n) a ≠ 0

namespace GenericLocalData
variable (Γ : GenericLocalData Th 𝒜)

abbrev Reg (z : Ideal 𝒜.A) (r : Γ.C) : Prop := RegAt Γ.c (maximalIdeal Γ.C) z r
def Flat (α : Root F (n + 1)) (r : Γ.C) : Prop := ∀ k : ℕ, ∃ s ∉ 𝒜.root α ⊔ 𝒜.AugmentationIdealModP, ∃ r₀, Γ.c s * r - Γ.c r₀ ∈ maximalIdeal Γ.C ^ k ∧
  ∀ d, 𝒜.IsFlagDer α d → s • d r₀ - r₀ • d s ∈ 𝒜.AugmentationIdealModP.map (Ideal.Quotient.mk (𝒜.root α)) ^ k

def With (a : S.H) (𝒬 : Set (Place p)) (Φ : Γ.C → Prop) : Prop :=
  ∃ Q : Finset F.Prime, F.prime ⁻¹' Q ⊆ 𝒬 ∧ ∀ m f₀, Γ.Order Q m (Γ.u a ^ m * f₀) → Φ (Γ.j f₀)

def Continues (𝒬 : Set (Place p)) (Φ : Γ.C → Prop) : Prop :=
  ∃ Q : Finset F.Prime, F.prime ⁻¹' Q ⊆ 𝒬 ∧ ∃ ν : Γ.C, (p : Γ.C) ∣ ν - 1 ∧ (Laws n b S Th Q → ν = 1) ∧
    ∀ m f, Γ.IsVal Q m f → Φ (ν ^ m * Γ.lead m f)

end GenericLocalData

variable (Th F n) in
structure Imports : Prop where
  one : Th.ComplexesTheorems
  two : Th.BaseChangeTheorems
  moves : Th.Moves
  ih : LowerRankHypothesis F n Th

end ArtinAllFields.EisensteinContinuation₃
