import Gln.ArtinConjecture.GaloisFields.Statements.HermitianSpaces.FiniteHeisenbergModules
import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalClass.CohomologyShortVectors
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.SmoothComplex.ThetaOnClasses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HermitianSpaces.LocalLattices
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.GroupCochains.TateDefs
set_option autoImplicit false
noncomputable section
open Matrix NumberField IsDedekindDomain TensorProduct Filter Topology ArtinSoluble.Z.K
open scoped Classical
namespace ArtinGalois.CyclicTateCohomology
open ArtinGalois.MiddleSpace (CMConjugation Inert)
open ArtinGalois.HermitianSpaceCohomology (IsConj OverReal)
open ArtinGalois.SmoothComplexQuotients (O)
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [NumberField k] {n : Type} [Fintype n] [DecidableEq n] {X : CMTypeData k p}
  {K : Type} [Field K] [NumberField K] [Algebra k K] {ι : Type} [Fintype ι] [DecidableEq ι]

def hG (Y : CMConjugation K) (G : Matrix ι ι K) (x y : ι → K) : K := ∑ i, ∑ j, x i * G i j * Y.c (y j)

structure Sp (W : ArtinGalois.T.Herm n X) (Y : CMConjugation K) (ι : Type) [Fintype ι] where
  G : Matrix ι ι K
  herm : ∀ i j, Y.c (G j i) = G i j
  e : (ι → K) ≃ₗ[k] (n → k)
  tr : ∀ x y, W.h (e x) (e y) = Algebra.trace k K (hG Y G x y)
  c_k : ∀ a, Y.c (algebraMap k K a) = algebraMap k K (W.c a)

def bar (Y : CMConjugation K) (T : Set (Pl K)) : Set (Pl K) := {w' | ∃ w ∈ T, IsConj Y w w'}
def Over (w : Pl K) (w₀ : Pl k) : Prop := ∀ x : 𝓞 k, x ∈ w₀.asIdeal ↔ w.valuation K (algebraMap k K x) < 1
variable (X) in
def mix (T : Set (Pl K)) : Set (Pl K) := {w | w ∈ T ∧ ∃ w₀ ∈ X.mixed, Over w w₀}
variable (X) in
structure IsModelSet (Y : CMConjugation K) (T : Set (Pl K)) : Prop where
  fin : T.Finite
  split : Disjoint T (bar Y T)
  above : ∀ w : Pl K, (p : 𝓞 K) ∈ w.asIdeal → w ∈ T ∪ bar Y T
  etale : ∀ w ∈ T, ∀ w₀ ∈ X.conn, Over w w₀ → w₀ ∈ X.mixed
variable (X ι) in
def IntegralSchwartzFunctions (T : Set (Pl K)) : Set ((ι → K) → ℂ) := {f | (∀ l, ‖X.ι (f l)‖ ≤ 1) ∧ ∃ r : ℤ,
  (∀ l y, (∀ w ∈ T, ∀ i, w.valuation K (y i) ≤ WithZero.exp (-r)) → f (l + y) = f l) ∧
  ∀ l, f l ≠ 0 → ∀ w ∈ T, ∀ i, w.valuation K (l i) ≤ WithZero.exp r}
def IsMixLat (T : Set (Pl K)) (Sm : Submodule (O X) ((ι → K) → ℂ)) : Prop :=
  (X.mixed = ∅ ∧ Sm = Submodule.span _ {1}) ∨ ∃ w₀ ∈ X.mixed, (∀ w, w ∈ mix X T ↔ Over w w₀) ∧
    ∃ (d : ℕ) (ε : (ι → K) ≃ₗ[k] (Fin d → k)) (c : ℂ), c ≠ 0 ∧
      ∀ f, f ∈ Sm ↔ ∃ φ ∈ ArtinGalois.T.Loc.SpanOfStages X w₀ (Fin d), ∀ l, f l = c * φ (ArtinGalois.T.Loc.loc w₀ (Fin d) (ε l))
def SchwartzSpanAtPlaces (T : Set (Pl K)) (Sm : Submodule (O X) ((ι → K) → ℂ)) : Submodule (O X) ((ι → K) → ℂ) :=
  Submodule.span _ {F | ∃ f ∈ IntegralSchwartzFunctions X ι (T \ mix X T), ∃ g ∈ Sm, F = f * g}
def subst (S : Submodule (O X) ((ι → K) → ℂ)) (g : (ι → K) → ι → K) : Module.End (O X) S :=
  if h : ∀ f ∈ S, LinearMap.funLeft (O X) ℂ g f ∈ S then (LinearMap.funLeft (O X) ℂ g).restrict h else 0
def locAt (w : Pl K) (Λ : Submodule (𝓞 K) (ι → K)) : Set (ι → K) := {x | ∃ s : 𝓞 K, s ∉ w.asIdeal ∧ s • x ∈ Λ}
def IsLatK (Λ : Submodule (𝓞 K) (ι → K)) : Prop := Λ.FG ∧ Submodule.span K (Λ : Set (ι → K)) = ⊤
def toA (x : ι → K) : ι → Af K := fun i => algebraMap K _ (x i)

namespace Sp
variable {W : ArtinGalois.T.Herm n X} {Y : CMConjugation K} (V : Sp W Y ι)
def Positive : Prop := ∀ τ, OverReal Y τ → ∀ x, x ≠ 0 → 0 < (τ (hG Y V.G x x)).re
def ρA (x : ι → Af K) : Module.End (O X) W.ω :=
  Classical.epsilon fun a => ∀ φ, ∀ᶠ y in (𝓝 x).comap toA, W.rhoOnOmega (V.e y) φ = a φ
def ρAt (P : Set (Pl K)) (x : ι → K) : Module.End (O X) W.ω := V.ρA fun i => idem P * toA x i
def Rep (g : (ι → K) → ι → K) (g' : W.U) : Prop := ∀ x, g'.1.1 *ᵥ V.e x = V.e (g x)
def geo (g : (ι → K) → ι → K) : Module.End (O X) W.ω := if h : ∃ g', V.Rep g g' then W.geometricActionOnOmega h.choose else 0
def ee (P : Set (Pl K)) (x y : ι → K) : ℂ := psi K (idem P * algebraMap K _ (algebraMap k K W.β * hG Y V.G x y))
def dualAt (w : Pl K) (L : Set (ι → K)) : Set (ι → K) := {x | ∀ y ∈ L, V.ee {w} y x = 1}

structure Red (ζ : K) (q : Inert Y) (L : Set (ι → K)) where
  (F E Ω : Type)
  [field : Field F] [star : StarRing F] [fin : Fintype F] [quad : ArtinSoluble.T.Weil.Quad F]
  [e1 : AddCommGroup E] [e2 : Module F E] [e3 : ArtinSoluble.T.Weil.Herm F E] [e4 : Fintype E]
  [o1 : AddCommGroup Ω] [o2 : Module (O X) Ω]
  ψ : HeisenbergCentralCharacter F (O X)
  H : FiniteHeisenbergModule E Ω ψ
  std : H.Std
  res : ArtinGalois.MiddleSpace.O q →+* F
  res_surj : Function.Surjective res
  res_c : ∀ a b : ArtinGalois.MiddleSpace.O q, (b : K) = Y.c a → res b = Star.star (res a)
  π : (ι → K) → E
  π_add : ∀ x ∈ V.dualAt q.v L, ∀ y ∈ V.dualAt q.v L, π (x + y) = π x + π y
  π_smul : ∀ a : ArtinGalois.MiddleSpace.O q, ∀ x ∈ V.dualAt q.v L, π ((a : K) • x) = res a • π x
  π_surj : ∀ v, ∃ x ∈ V.dualAt q.v L, π x = v
  π_ker : ∀ x ∈ V.dualAt q.v L, π x = 0 ↔ x ∈ L
  chi : ∀ x ∈ V.dualAt q.v L, ∀ y ∈ V.dualAt q.v L,
    (ψ.χ (ArtinSoluble.T.Weil.Herm.form (π x) (π y)) : ℂ) = V.ee {q.v} x ((2 : K)⁻¹ • y)
  z : unitary F
  z_eq : ∀ a : ArtinGalois.MiddleSpace.O q, (a : K) = ζ → res a = z
attribute [instance] Red.field Red.star Red.fin Red.quad Red.e1 Red.e2 Red.e3 Red.e4 Red.o1 Red.o2
def Red.S {V : Sp W Y ι} {ζ : K} {q : Inert Y} {L : Set (ι → K)} (D : V.Red ζ q L) : Representation (O X) (unitary D.F) D.Ω :=
  Classical.epsilon fun S => ∀ t, S t = D.H.lift (ArtinSoluble.T.Weil.scal D.E t)

variable {κ : Type} [LinearOrder κ] (T : Set (Pl K)) (q : κ → Inert Y) (J : Finset κ) (L : Pl K → Set (ι → K))
structure IsExt : Prop where
  inj : ∀ a b, (q a).v = (q b).v → a = b
  lat : ∀ w, w ∉ T ∪ bar Y T → ∃ Λ, IsLatK Λ ∧ L w = locAt w Λ
  glob : ∃ Λ, IsLatK Λ ∧ {w | L w ≠ locAt w Λ}.Finite
  self : ∀ w w', IsConj Y w w' → w ∉ T ∪ bar Y T → (∀ a ∈ J, (q a).v ≠ w) → L w' = V.dualAt w (L w)
  odd : ∀ a ∈ J, L (q a).v ⊆ V.dualAt (q a).v (L (q a).v) ∧ ∀ x ∈ V.dualAt (q a).v (L (q a).v), (q a).ϖ • x ∈ L (q a).v

variable {T q L} {ζ : K} (Sm : Submodule (O X) ((ι → K) → ℂ)) (D : ∀ a, V.Red ζ (q a) (L (q a).v))
variable (T) in
abbrev Mod : Type := SchwartzSpanAtPlaces T Sm ⊗[O X] (⨂[O X] a : J, (D a).Ω) →ₗ[O X] W.ω
variable {V J Sm D} (Θ : V.Mod T J Sm D)
structure IsModel : Prop where
  inj : Function.Injective Θ
  range : ∀ φ, φ ∈ LinearMap.range Θ ↔ ∀ w, w ∉ T ∪ bar Y T → ∀ x ∈ L w, V.ρAt {w} x φ = φ
  trans : ∀ y (f f' : SchwartzSpanAtPlaces T Sm) v, (∀ l, f'.1 l = f.1 (l + y)) → V.ρAt T y (Θ (f ⊗ₜ v)) = Θ (f' ⊗ₜ v)
  modul : ∀ y (f f' : SchwartzSpanAtPlaces T Sm) v, (∀ l, f'.1 l = V.ee T l y * f.1 l) → V.ρAt (bar Y T) y (Θ (f ⊗ₜ v)) = Θ (f' ⊗ₜ v)
  inert : ∀ (a : J), ∀ x ∈ V.dualAt (q a).v (L (q a).v), ∀ f (v : ∀ a : J, (D a).Ω),
    V.ρAt {(q a).v} x (Θ (f ⊗ₜ PiTensorProduct.tprod _ v)) =
      Θ (f ⊗ₜ PiTensorProduct.tprod _ (Function.update v a ((D a).H.ρ ((D a).π x) (v a))))

variable (J D) in
def odd : Finset κ := J.filter fun a => Odd (Module.finrank (D a).F (D a).E)
variable (J Sm D) in
structure Marks (N : ℕ) where
  a : ∀ i, unitary (D i).F → (D i).Ω
  b : ∀ i, (D i).Ω
  ha : ∀ i ∈ odd J D, ArtinSoluble.T.Weil.Cocycle (D i).S (a i) ∧ OddMark N ((D i).S (D i).z) (a i (D i).z)
  hb : ∀ i ∈ J, i ∉ odd J D → EvenMark N ((D i).S (D i).z) (b i)
  c : O X
  hc : c ^ N = 1
  one : Sm
  hone : EvenMark N (c • subst Sm (ζ⁻¹ • ·)) one

variable (V) in
def Inter (g : (ι → Af K) → ι → Af K) (a : Module.End (O X) W.ω) : Prop := ∀ x, a * V.ρA x = V.ρA (g x) * a
end Sp

section Theta
variable {C A : Type} [Group C] [AddCommGroup A] [Module (O X) A] (W : ArtinGalois.T.Herm n X)
variable (A) in
def setupC (u : C →* W.U) : ArtinGalois.SmoothComplexQuotients.Setup W (ArtinGalois.SmoothComplexQuotients.VertexList C) C A := ⟨ArtinGalois.SmoothComplexQuotients.listBase fun _ => True, u, 1, 1, fun _ => ⊥, ∅⟩
def uHom (c : C) (N i : ℕ) (r : A) (s : List C) : A :=
  (∏ t ∈ Finset.range i, ArtinGalois.TTate.carry c N ((s.getD (2 * t) 1)⁻¹ * s.getD (2 * t + 1) 1)
    ((s.getD (2 * t + 1) 1)⁻¹ * s.getD (2 * t + 2) 1)) • r
def ThetaIs (u : C →* W.U) (c : C) (N : ℕ) (φ : W.ω ⊗[O X] A) (r : A) : Prop :=
  ∃ β η : ArtinGalois.SmoothComplexQuotients.VertexList C → A, (setupC A W u).IsRelTheta 0 ((setupC A W u).ofω fun _ => φ) β ∧ (∀ (g : C) s, η (g • s) = η s) ∧
    ∀ s : List C, s.length = W.index + 1 → β s - uHom c N (W.index / 2) r s = (setupC A W u).𝔹.δ η s
def IsLam (u : C →* W.U) (c : C) (N : ℕ) (lam : W.ω →ₗ[O X] O X) : Prop := lam ∘ₗ W.geometricActionOnOmega (u c) = lam ∧
  ∀ (A : Type) [AddCommGroup A] [Module (O X) A] (φ : W.ω ⊗[O X] A), (W.geometricActionOnOmega (u c)).rTensor A φ = φ →
    ThetaIs W u c N φ (TensorProduct.lid _ A (lam.rTensor A φ))
end Theta

namespace Sp
variable {W : ArtinGalois.T.Herm n X} {Y : CMConjugation K} (V : Sp W Y ι)
def Lam (ζ : K) (N : ℕ) (lam : W.ω →ₗ[O X] O X) : Prop :=
  ∃ u : Multiplicative (ZMod N) →* W.U, V.Rep (ζ • ·) (u (.ofAdd 1)) ∧ IsLam W u (.ofAdd 1) N lam
def OnTate (ζ : K) (N : ℕ) (a : Module.End (O X) W.ω) (r : O X) : Prop :=
  ∀ φ ∈ Z0 (V.geo (ζ • ·)), a φ - r • φ ∈ B0 N (V.geo (ζ • ·))
variable {κ : Type} [LinearOrder κ] {T : Set (Pl K)} {q : κ → Inert Y} {J : Finset κ} {L : Pl K → Set (ι → K)} {ζ : K}
  {Sm : Submodule (O X) ((ι → K) → ℂ)} {D : ∀ a, V.Red ζ (q a) (L (q a).v)} {N : ℕ}
variable {V} in
def Value (Θ : V.Mod T J Sm D) (mk : Marks J Sm D N) (r : O X) : Prop :=
  ∀ lam, V.Lam ζ N lam → ∀ f₀ ∈ IntegralSchwartzFunctions X ι (T \ mix X T), f₀ 0 = 1 → (∀ l, f₀ (ζ • l) = f₀ l) → ∀ F : SchwartzSpanAtPlaces T Sm, F.1 = f₀ * mk.one.1 →
    ∀ Λ : MultilinearMap (O X) (fun a : odd J D => (D a).Ω) (O X),
      (∀ y : ∀ a, (D a).Ω, Λ (fun a => y a) =
        lam (Θ (F ⊗ₜ PiTensorProduct.tprod _ fun a : J => if a.1 ∈ odd J D then y a else mk.b a))) →
      (N : O X) ∣ ArtinSoluble.T.Cup.tate N (fun a => (D a).S) (fun a => (D a).z) Λ (fun a => mk.a a (D a).z) - r
variable {V} in
def Normalised (Θ : V.Mod T J Sm D) (mk : Marks J Sm D N) : Prop := IsModel Θ ∧ Value Θ mk 1
end Sp

structure IsZeta (Y : CMConjugation K) (p m : ℕ) (ζ : K) : Prop where
  pos : 0 < m
  prim : IsPrimitiveRoot ζ (p ^ m)
  unit : Y.c ζ * ζ = 1
end ArtinGalois.CyclicTateCohomology
