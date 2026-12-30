import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.BoundaryRing.Defs
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Setting
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.TripleSequences
noncomputable section
namespace ArtinSoluble.D
open Lines Matrix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {D : Fields p}

namespace Fields.TotallyRealLayer
variable (L : D.TotallyRealLayer) (S : Set (Place p))

structure IsCoord (l : L.G → ℤ_[p]) : Prop where
  hom : l ∈ Homs L.K S
  anti : ∀ g g' : L.G, (g' : 𝔾 p) = D.g₀ * g * D.g₀⁻¹ → l g' = -l g
  inv : ∀ γ ∈ L.F ⊓ D.E.E, ∀ w ∈ pPlaces p, ∀ g g' : L.G, ↑g ∈ w.D → (g' : 𝔾 p) = γ * g * γ⁻¹ → l g' = l g

structure IsModulus : Prop where
  level : IsLevel L.K S
  R_subset : D.R ⊆ S
  good : ∀ w ∈ S \ pPlaces p, D.Good w ∧ w.IsDeep L.K
  conj : ∀ w ∈ S, D.g₀ • w ∈ S
  split : ∀ w ∈ S, w.Split D.F D.K

def half {R : Type} [CommRing R] (f : ℤ_[p] →+* R) : L.G →* Rˣ :=
  (Units.map f.toMonoidHom).comp (D.sqrtEps.comp (Subgroup.inclusion L.le))

def HasWt (τ : ZMod D.f) (k : ℤ) (χ : L.G →* (Qp p)ˣ) : Prop :=
  ∀ g ∈ D.𝔨, ∀ s, P.Over D.f s τ → P.wt (χ ∘ L.loc g) s = -k

def ram (η : L.G →* (Qp p)ˣ) : Set (Place p) := {w | ∃ g : L.G, ↑g ∈ w.I ∧ η g ≠ 1}

end Fields.TotallyRealLayer

structure Data (D : Fields p) extends Fam D where
  vert : P.Seed p D.f p
  vert_H : vert.H = D.low.H 1
  vert_eq : ∃ (P : Matrix (ZMod p) (Fin p) (Qp p)) (P' : Matrix (Fin p) (ZMod p) (Qp p)), P * P' = 1 ∧ P' * P = 1 ∧
    ∀ s ∈ vert.H, P' * toFam.rep D.low toFam.x₀.toRingHom (D.low.loc 1 s) * P = vert.mat s
  vert_tors : ∀ i ∈ vert.up, P.TorsFree vert.H (vert.ψ i)
  vert_all : ∀ g ∈ D.𝔨, ∃ (B : Module.Basis (ZMod p) (Qp p) (ZMod p → Qp p)) (ψ : ZMod p → PadicHodge.Γ p → (Qp p)ˣ), (∀ i, P.IsChar (D.low.H g) (ψ i)) ∧
    (∀ s ∈ D.low.H g, ∀ i, (toFam.rep D.low toFam.x₀.toRingHom (D.low.loc g s)).mulVec (B i) = (ψ i s : Qp p) • B i) ∧
    ∀ i s τ, P.Over D.f s τ → ∃ j : ℕ, P.wt (ψ i) s = vert.k τ - j
  vert_up : vert.upᶜ.card ≤ 1
  det_const : ∀ g : D.GK, ↑g ∈ D.w.I → ∃ a : O, (ρ g).det = algebraMap 𝕋 _ (algebraMap O 𝕋 a)
  τ₁ : ZMod D.f
  χ₀ : D.GK →* (Qp p)ˣ
  χ₀_wt : D.low.HasWt τ₁ (vert.k τ₁) (χ₀.comp (Subgroup.inclusion D.low.le))
  χ₀_eq : ∃ (k : ℕ) (l : Fin k → D.low.G → ℤ_[p]) (ξ : P.Chars p (Fin k)), (∀ i, D.low.IsCoord (pPlaces p) (l i)) ∧
    ∀ g, D.low.half zq g * ξ (.ofAdd (l · g)) = χ₀ (Subgroup.inclusion D.low.le g)

structure Torus (Y : Data D) (L : D.TotallyRealLayer) where
  S : Set (Place p)
  modulus : L.IsModulus S
  k : ℕ
  l : Fin k → L.G → ℤ_[p]
  coord : ∀ i, L.IsCoord S (l i)
  ell : Fin k
  ell_eq : ∀ w ∈ D.E.P, ∀ g : L.G, ↑g ∈ w.D → (l ell g : ℚ_[p]) = P.padicLogarithm ((eps p g : ℤ_[p]) : ℚ_[p])
  σ : L.G
  σ_mem : ↑σ ∈ Y.N
  star : ∃ i, l i ∈ Tame L.K S ∧ l i σ ≠ 0
  ξ₀ : P.Chars p (Fin k)
  ξ₀_eq : ∀ g, L.half zq g * ξ₀ (.ofAdd (l · g)) = Y.χ₀ (Subgroup.inclusion L.le g)
  deep : ∀ w ∈ S \ pPlaces p, ∃ i, l i ∈ Tame L.K S ∧ ∃ g : L.G, ↑g ∈ w.D ∧ l i g ≠ 0

namespace Torus
variable {Y : Data D} {L : D.TotallyRealLayer} (𝒯 : Torus Y L)

def π : L.G →ₜ* Multiplicative (Fin 𝒯.k → ℤ_[p]) :=
  ⟨.mk' (fun g => .ofAdd (𝒯.l · g)) fun a b => congrArg Multiplicative.ofAdd (funext fun i => (𝒯.coord i).hom.1 a b),
    continuous_ofAdd.comp (continuous_pi fun i => (𝒯.coord i).hom.2.1)⟩

def twist (ξ : P.Chars p (Fin 𝒯.k)) : L.G →* (Qp p)ˣ := L.half zq * (ξ.comp 𝒯.π).toMonoidHom

def X (τ : ZMod D.f) : Set (P.Chars p (Fin 𝒯.k)) := {ξ | L.HasWt τ (Y.vert.k τ) (𝒯.twist ξ)}

def Spans : Prop := ∀ w ∈ D.E.P, ∀ f : ↥(w.D ⊓ L.K) →ₜ* Multiplicative ℚ_[p], ∃ c : Fin 𝒯.k → ℚ_[p], ∀ g : L.G,
  (∀ h : ↑g ∈ w.D, ∑ i, c i * 𝒯.l i g = (f ⟨g, h, g.2⟩).toAdd) ∧
    ∀ v ∈ D.E.P \ w.prime L.F, ↑g ∈ v.D → ∑ i, c i * 𝒯.l i g = 0

structure _root_.ArtinSoluble.D.Data.Probes (Y : Data D) (L : D.TotallyRealLayer) (J : Finset (Marked p)) : Prop where
  probe : ∀ q ∈ J, Y.IsTestPrime q
  distinct : Distinct L.K J

def Full : Prop := ∀ J, Y.Probes L J → ∃ x, IsDual L.K 𝒯.S J x

def Lines : Set (Marked p) := {q | IsStd L.K q ∧ q.w ∉ 𝒯.S ∧ (∀ i, 𝒯.l i (inK _ q.φ) = 0) ∧
  ∃ γ ∈ D.K, ∃ h ∈ Y.N, q.φ = γ * (h * (D.g₀ * D.g₀)) * γ⁻¹}

structure IsTorusEnlargement (𝒯' : Torus Y L) : Prop where
  S : 𝒯.S ⊆ 𝒯'.S
  k : 𝒯.k ≤ 𝒯'.k
  l : ∀ i, 𝒯'.l (Fin.castLE k i) = 𝒯.l i
  tame : ∀ i : Fin 𝒯'.k, 𝒯.k ≤ i → 𝒯'.l i ∈ Tame L.K 𝒯'.S
  ell : 𝒯'.ell = Fin.castLE k 𝒯.ell
  σ : 𝒯'.σ = 𝒯.σ

def TorusEnlargement : Torus Y L → Torus Y L → Prop := Relation.ReflTransGen fun 𝒯 𝒯' => 𝒯.IsTorusEnlargement 𝒯' ∧ (𝒯.S = 𝒯'.S ∨ 𝒯.k = 𝒯'.k)

abbrev Λ : Type := Iwasawa Y.𝕋 (Multiplicative (Fin 𝒯.k → ℤ_[p]))

def 𝔔 : Ideal 𝒯.Λ := RingHom.ker (Iwasawa.mapCoeff _ (Ideal.Quotient.mk Y.𝔓))

variable {R : Type} [CommRing R] (f : 𝒯.Λ →+* R)

def U : MatRep L.G (ZMod p) R := (Y.rep L (f.comp (algebraMap _ _))).twist
  (L.half (f.comp (algebraMap _ _)) * (Units.map f.toMonoidHom).comp ((Iwasawa.univChar Y.𝕋 _).comp 𝒯.π.toMonoidHom))

structure IsPoint (x : Y.𝕋 →+* R) (ξ : Multiplicative (Fin 𝒯.k → ℤ_[p]) → R) : Prop where
  x : f.comp (algebraMap _ _) = x
  ξ : ∀ g, f (Iwasawa.of _ g) = ξ g

def ν (q : Marked p) (a : L.G → ZMod p → R) : R :=
  a (inK _ q.φ) ⬝ᵥ Y.nu (𝒯.U f) (Y.polAt (f.comp (algebraMap _ _))) q *ᵥ a (inK _ q.φ)

def Rel (B W : Finset (Marked p)) (b : Marked p → R) : Prop :=
  ∀ (R' : Type) [CommRing R'] [Algebra 𝒯.Λ R'] (j : R →+* R'), j.comp f = algebraMap _ _ →
    ∀ a ∈ (𝒯.U (algebraMap _ R')).cocycles 𝒯.Λ (lev L.K 𝒯.S B), ∑ q ∈ W, j (b q) * 𝒯.ν (algebraMap _ R') q a ^ 2 = 0

def θ (z : P.Roots p) (n : ℕ) : P.Chars p (Fin 𝒯.k) := z.θ (Pi.single 𝒯.ell 1) n

def ξ (z : P.Roots p) (i : ℕ) : P.Chars p (Fin 𝒯.k) := z.θ (fun s => 1 / (p : ℚ_[p]) ^ (i * (s.1 + 1))) 0

end Torus

structure Seq (Y : Data D) where
  x : ℕ → Y.Pt
  norm_le : ∀ j a, ‖x j a‖ ≤ 1
  unit : ∀ a ∉ Y.𝔓, Tendsto (fun j => ‖x j a‖) NatHyperfilter (nhds 1)

namespace Seq
variable {Y : Data D} (s : Seq Y)

def Monomial : Prop := (∀ j, ∃ f : Iwasawa Y.O D.W →ₐ[Y.O] Qp p,
  (∃ n : ℕ, ∀ g, f (Iwasawa.of _ g) ^ p ^ n = 1) ∧ ∀ a, s.x j a = f (Y.axis a)) ∧
  ∀ d, Y.origin d ≠ 0 → ∀ᶠ j in NatHyperfilter, s.x j d ≠ 0

structure Generic : Prop where
  finite : ∀ j i, ∃ n : ℕ, (1 + s.x j (Y.wt (.X i))) ^ p ^ n = 1
  ne_zero : ∀ a ≠ 0, ∃ r > 0, ∀ᶠ j in NatHyperfilter, r ≤ ‖s.x j a‖
  steep : ∃ κ : ℕ → P.Chars p (Fin Y.n), BoundaryPointRing.IsSteep κ ∧ ∀ j i, s.x j (Y.wt (.X i)) = P.coord (κ j) i

def val (C : Type) [NormedField C] [NormedAlgebra (Qp p) C] : Y.𝕋 →+* Val p C :=
  ((Lim.of C).comp (RingHom.pi fun t : Idx => (s.x t.1).toRingHom)).codRestrict _ fun a => of_mem_val fun t => s.norm_le t.1 a

end Seq
end ArtinSoluble.D
