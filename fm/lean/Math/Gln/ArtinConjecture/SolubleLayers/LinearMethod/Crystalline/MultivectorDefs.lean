import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.WideLevelSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Kurihara.LeadingTerm
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.KuriharaFormsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.ThetaDefs
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Crys.Root
open Lines
open Fix (Lev)
variable {p : ℕ} [Fact p.Prime] {C A n : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [NormedAlgebra ℂ_[p] C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [IsLocalRing A] [NormedAlgebra ℂ_[p] A] [IsScalarTower ℂ_[p] C A] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [Fintype n] [DecidableEq n]
  {R : Root p C A} {D D' : Setting p}

variable (R D) in
structure Zeta where
  Λ : Type
  [ring : CommRing Λ]
  [cnl : CA.IsCNL Λ]
  [pComplete : PComplete p Λ]
  f : Λ →+* R.Λ
  [isLocal : IsLocalHom f]
  V : Fam.Values D.B D.basic
  𝔏 : Multivectors.Locals p
  X : Fam.Forms D.B D.basic D.K Λ
  H : Place p → Polynomial Λ
  carries : Fix.Carries V X H D.pR
  θ : Bool → Rep.Sys D Λ
  Θ_eq : ∀ t (S : Lev D.K), (θ t).Θ S = Edge.map (Fix.isHom_ofCl D.B S) (.id Λ) (V.Θ X 1 S.S t)
  H_eq : ∀ t, (θ t).H = H
  b_eq : ∀ t, (θ t).b = false
  prim : ∀ S : Lev D.K, ∃ T : Lev D.K, S.S ⊆ T.S ∧ ∀ t, (V.Θ X 1 T.S t).Primitive
  ρ : Det D.GK (ZMod p) Λ
  isDet : Rep.IsDet ρ H
  frob : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → ρ.poly φ = H w
  ρ_eq : ∀ le : D.K.toSubgroup ≤ R.D.K.toSubgroup, ρ.map f = .of (R.ρ.res le)
  root : ∀ a ∈ R.D.K, (ρ.poly (inK _ (a * R.γ * a⁻¹))).eval 1 = 0
  tie : (θ true).KuriharaIdentity ρ
  η : Multivectors.Blocks D.basic.N A fun v : D.B.PrimesAboveP D.K => v.K
  mv : Multivectors.OnJet C V 𝔏 X f R.ι η
  σ : D.B.PrimesAboveP D.K → Fin D.basic.N ≃ ZMod p
  η_eq : ∀ (v : D.B.PrimesAboveP D.K) i u, Multivectors.base D.basic 1 η v i u = R.ψ (D.B.place v.emb) (σ v i) (D.B.dec v.emb (art _ u)) *
    (∏ e : Emb p v.K, Blk.emb A e ^ (D.basic.top - R.seed.w (D.B.place v.emb) (σ v i) (side e)).toNat) u
attribute [instance] Zeta.ring Zeta.cnl Zeta.pComplete Zeta.isLocal

variable (Z : R.Zeta D) (L : R.Level D) (Q : n → Marked p) (T : Lev D.K)

namespace Level
def proj : Torus D.K.toSubgroup T.S →ₜ* L.G := Classical.epsilon fun φ => ∀ g, φ (toTorus _ _ g) = L.tor g

structure Covers : Prop where
  sub : L.T ⊆ T.S
  good : D.IsGoodModulus T.S
  mem : ∀ i, (Q i).w ∈ T.S
end Level

variable {T} in
def IsTame (l : Torus D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p]) : Prop := ∀ (v : D.B.PrimesAboveP D.K) s, l (toTorus _ _ (D.B.loc D.K v.emb s)) = 1

variable {T} in
def dirMono (l : Torus D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p]) : Finset n → ℤ_[p] :=
  Expansion.mono (fun i => (l (toTorus _ _ (inK _ (Q i).τ))).toAdd) fun i => -(l (toTorus _ _ (inK _ (Q i).φ))).toAdd

namespace Zeta
protected abbrev Z := Z.mv.Z

def jetΘ (t : Bool) : Fix.𝔸 D.B R.Λ T := Edge.map (Fix.isHom_ofCl D.B T) (.id R.Λ) (Edge.spec _ Z.f (Z.V.Θ Z.X 1 T.S t))

def frames : L.site.Frames := ⟨fun v => Z.𝔏.Fr v.K, fun v => Z.𝔏.Bd v.K⟩

abbrev δ (χ : Chars L.G C) : Multivectors.Blocks D.basic.N A fun v : D.B.PrimesAboveP D.K => v.K :=
  Multivectors.blk (fun v i => L.site.δ (v, Z.σ v i)) (fun v => onUnits (L.site.π v)) χ

def Lies (χ : Chars L.G C) (x : Multivectors.Position (Z.δ L χ)) (w : L.site.Pos A) : Prop := (∀ k, w k ∈ L.site.Z k.1 χ) ∧
  ∀ v i j, ((Z.frames L).F v).shift (L.site.shift (v, Z.σ v i) χ) (x ⟨v, i, j⟩) = L.site.cls (v, Z.σ v i) χ (w ⟨(v, Z.σ v i), j⟩)

def eul : Iwasawa R.Λ L.G := algebraMap R.Λ _ (∏ i, Z.f (-(Z.H (Q i).w).derivative.eval 1)) *
  ∏ᶠ (v : MulAction.orbitRel.Quotient D.K.toSubgroup (Place p)) (_ : v.out ∈ T.S \ (L.T ∪ primes D.K Q)),
    Polynomial.aeval (Iwasawa.of R.Λ (L.tor (inK _ (Classical.epsilon (v.out.IsFrob D.K))))) ((Z.H v.out).map Z.f)

variable {T} in
def along (l : Torus D.K.toSubgroup T.S →ₜ* Multiplicative ℤ_[p]) (χ : Chars L.G C) (ξ : Disc p C) : Multivectors.Multi (Z.δ L χ) :=
  Z.Z.z T.S ((χ.comp (L.proj T) * ξ.comp l).comp (Torus.ofCl _ _)) _

def IsLead (χ : Chars L.G C) (x : Multivectors.Position (Z.δ L χ)) (d : Finset n → A) : Prop :=
  ∀ T, L.Covers Q T → ∀ l, IsTame (T := T) l →
    Lead (Z.along L l χ · x) (Fintype.card n) (ev R.ι (Z.eul L Q T) χ * ∑ J, algebraMap ℚ_[p] C (dirMono Q l J) • d J)

def Seed : Prop := ∀ (L : R.Level D) (n : Type) [Fintype n] [DecidableEq n] (Q : n → Marked p), L.geo.AreLines Q → ∀ χ ∈ L.clean,
  (∀ v i, Blk.Off (Z.δ L χ v i)) → ∀ x w d, Z.Lies L χ x w → Z.IsLead L Q χ x d →
    (χ ∈ L.site.gen → L.geo.Tied L.geo.ι₀ χ Q (L.site.vec₀ w) (red C d)) ∧
    ∀ J, LinearIndependent C (L.site.vec₀ w) → L.geo.Acyclic χ Q (L.site.vec₀ w) J → IsUnit (d J)

def IsKurihara₂ (K : L.geo.Kur (Z.frames L).blocks) : Prop := ∀ (n : Type) [Fintype n] [DecidableEq n] (Q : n → Marked p), L.geo.AreLines Q →
  ∀ χ ∈ L.site.gen, ∀ x w, Z.Lies L χ x w → Z.IsLead L Q χ x (K.D Q χ w)

end Zeta
end ArtinSoluble.L.Crys.Root
