import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.TowerDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Covers.Defs
noncomputable section
open Matrix NumberField Filter Topology
open ArtinSoluble.C.Rec (Disc)
namespace ArtinSoluble.Z.K.ResidueDiscCover
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n n' : Type} [Fintype n] [Fintype n']

def piDisc {J κ : Type} {ι G : J → Type} (D : ∀ j, Disc p (ι j) (G j)) (e : κ ≃ Σ j, ι j) : Disc p κ (∀ j, G j) where
  T x := (fun s : Σ j, ι j => (D s.1).T (x s.1) s.2) ∘ e
  inj _ _ h := funext fun j => (D j).inj (funext fun i => congrFun (e.surjective.injective_comp_right h) ⟨j, i⟩)
  lt _ _ := (D _).lt _ _
  surj t h := by
    choose x hx using fun j => (D j).surj (fun i => t (e.symm ⟨j, i⟩)) fun _ => h _
    exact ⟨x, funext fun i => by simp [hx]⟩

variable (k n) in
def ix : Fin (dim k n) ≃ Σ _ : n, Fin (Module.finrank ℚ k / 2) := (Fintype.equivFinOfCardEq (by simp [dim])).symm

variable (k p) in
structure Grp where
  G : Type
  [group : AddCommGroup G]
  [module : Module (Af k) G]
  D : Disc p (Fin (Module.finrank ℚ k / 2)) G
  rad_zero : D.rad 0 = 0
  add_mor : (D.prod D).IsMor D (Witt p) fun x => x.1 + x.2
  smul_mor : ∀ a : Af k, D.IsMor D (Witt p) (a • ·)
  contract : ∃ N : ℕ, ∀ x, D.rad (p ^ N • x) ≤ D.rad x ^ 2
  small : ∀ ρ < 1, ∀ ε > 0, ∀ᶠ a : Af k in 𝓝 0, ∀ x, D.rad x ≤ ρ → D.rad (a • x) ≤ ε

attribute [instance] Grp.group Grp.module

namespace Grp
variable (𝔾 : Grp k p) (n)
def ProductDisc : Disc p (Fin (dim k n)) (n → 𝔾.G) := piDisc (fun _ => 𝔾.D) (ix k n)

def nhd : Filter (n → 𝔾.G) := (𝓝 0).comap (𝔾.ProductDisc n).rad
end Grp

structure CoverType (𝔾 : Grp k p) (ι : ℂ →+* ℂ_[p]) (Φ : Finset (k →+* ℂ)) (P : Set (Pl k)) where
  supp : ∀ x : 𝔾.G, idem P • x = x
  v : 𝔾.G
  q : (k →+* ℂ) → 𝔾.G →+ ℂ_[p]
  q_mem : ∀ σ, ⇑(q σ) ∈ 𝔾.D.hol
  q_smul : ∀ σ (a : Af k) x, q σ (a • x) = padicEmb ι σ a * q σ x
  q_v : ∀ σ, q σ v = if σ ∈ Φ then 0 else padicEmb ι σ (idem P)
  E : AddChar 𝔾.G ℂ_[p]
  E_mem : ⇑E ∈ 𝔾.D.int
  E_v : ∀ a : Af k, E (a • v) = ι (psi k (idem P * a))
  E_log : ∀ x, ArtinSoluble.P.padicLogarithm (E x) = ∑ σ ∈ Φ, q σ x
  zeros : ∀ (n : Type) [Fintype n] (o : Fin (dim k n) ≃ n × Φ),
    (𝔾.ProductDisc n).IsZeros (fun i x => q (o i).2 (x (o i).1)) fun (a : zeroAt (n := n) Pᶜ) i => a.1 i • v
  rank : ∀ σ (f : 𝔾.G →+ ℂ_[p]), ⇑f ∈ 𝔾.D.hol → (∀ a x, f (algebraMap k (Af k) a • x) = ι (σ a) * f x) → ∃ c, ∀ x, f x = c * q σ x
  dense : ∀ o : Fin (dim k Unit) ≃ Unit × Φ, Dense {α | ∃ Ψ, IsLocallyConstant Ψ ∧ HasCompactSupport Ψ ∧
    α = (𝔾.ProductDisc Unit).frac (fun i x => q (o i).2 (x (o i).1)) (fun (a : zeroAt (n := Unit) Pᶜ) i => a.1 i • v) Ψ 1 1}

variable {𝔾 : Grp k p} (X) (Y : CoverType 𝔾 X.ι X.Φ X.conn)

def logs (i : Fin (dim k n)) (x : n → 𝔾.G) : ℂ_[p] := Y.q (X.ord n i).2 (x (X.ord n i).1)

def pts (a : zeroAt (n := n) X.connᶜ) (i : n) : 𝔾.G := a.1 i • Y.v

def zco (x : n → 𝔾.G) (a : n × X.Φ) : ℂ_[p] := -(padicEmb X.ι a.2 X.b.val / X.Ω a.2) * Y.q a.2 (x a.1)

open ComplexEmbedding in
def frac (φ : (n → Af k) → ℂ) (e : n → (k →+* ℂ) → ℕ) (y : n → Af k) : C.Rec.M p (Fin (dim k n)) :=
  (∏ a : n × X.Φ, ((e a.1 a.2).factorial : ℂ_[p])) •
    (𝔾.ProductDisc n).frac (fun i => logs X Y i ^ (e (X.ord n i).1 (X.ord n i).2 + 1)) (pts X Y) (fun a => X.ι (φ (y + a.1)))
      (fun x => ∏ a : n × X.Φ, (padicEmb X.ι (conjugate a.2.1) (y a.1) + Y.q (conjugate a.2.1) (x a.1)) ^ e a.1 (conjugate a.2.1)) 1

def Germ (F : (n → Af k) → ℂ_[p]) : Prop := ∃ U, X.IsTube U ∧ 0 ∈ U ∧ X.IsLimit (U ∩ zeroAt X.conn) F

variable (𝔾) in
abbrev AuxiliaryCoverData : Type 1 := ∀ (n : Type) [Fintype n], ((n → Af k) → ℂ_[p]) → (n → 𝔾.G) → ℂ_[p]

variable (ev : AuxiliaryCoverData 𝔾)

structure IsEv : Prop where
  mem : ∀ {n : Type} [Fintype n] {F}, Germ X F → ev n F ∈ (𝔾.ProductDisc n).hol
  const : ∀ {n : Type} [Fintype n] c, ev n (fun _ => c) = fun _ => c
  add : ∀ {n : Type} [Fintype n] {F F'}, Germ X F → Germ X F' → ev n (F + F') = ev n F + ev n F'
  mul : ∀ {n : Type} [Fintype n] {F F'}, Germ X F → Germ X F' → ev n (F * F') = ev n F * ev n F'
  bound : ∀ {n : Type} [Fintype n] {F U} {r : ℝ}, Germ X F → X.IsTube U → 0 ∈ U → (∀ y ∈ U ∩ zeroAt X.conn, ‖F y‖ ≤ r) →
    ∀ x, ‖ev n F x‖ ≤ r
  comap : ∀ {n n' : Type} [Fintype n] [Fintype n'] {F}, Germ X F → ∀ (A : Matrix n n' k) x,
    ev n' (fun y => F (A.map (algebraMap k _) *ᵥ y)) x = ev n F fun i => ∑ j, algebraMap k (Af k) (A i j) • x j

structure IsUnif : Prop extends IsEv X ev where
  shift : ∀ {n : Type} [Fintype n] {F U}, X.IsTube U → 0 ∈ U → X.IsLimit U F →
    ∀ (a : zeroAt X.connᶜ) x, ev n (fun y => F (a.1 + y)) x = ev n F (pts X Y a + x)
  taylor : ∀ {n : Type} [Fintype n] {L G}, tors L = X.M n → ∀ c : Chart X.ι L, 0 ∈ c.tube → IsReg L c.gen G →
    ∀ (r : ℕ) (P : MvPolynomial (n × X.Φ) ℂ), (fun z => G z - P.eval z) =O[𝓝 0] (‖·‖ ^ r) →
      (fun x => ev n (X.padicAvatar₂ G) x - P.eval₂ X.ι (zco X Y x)) =O[𝔾.nhd n] fun x => ‖(logs X Y · x)‖ ^ r

def IsWitt : Prop := ∀ {n : Type} [Fintype n], ∀ F ∈ X.stalk (Witt p) {0}, ev n F ∈ (𝔾.ProductDisc n).holIn (Witt p)

def sym (F : (n → Af k) → ℂ_[p]) (a : Fin (dim k n) → (n → Af k) → ℂ_[p]) (y : n → Af k) : C.Rec.M p (Fin (dim k n)) :=
  (𝔾.ProductDisc n).mul (ev n fun x => F (y + x)) ((𝔾.ProductDisc n).inv fun i => ev n fun x => a i (y + x))

structure IsForm (S : Set (n → Af k)) (Λ : ((n → Af k) → C.Rec.M p (Fin (dim k n))) →ₗ[ℂ_[p]] ℂ_[p]) : Prop where
  compact : IsCompact S
  bound : ∀ f, ContinuousOn f S → ∀ r : ℝ, 0 ≤ r → (∀ y ∈ S, ‖f y‖ ≤ r) → ‖Λ f‖ ≤ r
  witt : ∀ f : _ → C.Rec.M p _, ContinuousOn f S → (∀ y ∈ S, ∀ a, f y a ∈ Witt p) → Λ f ∈ Witt p

end ArtinSoluble.Z.K.ResidueDiscCover
