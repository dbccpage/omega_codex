import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.StandardResolution
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
open Topology Filter Function _root_.ArtinAllFields.Ch
open Sh (IsSmoothRep)
open _root_.ArtinAllFields.Cx.StandardResolution₂ (LC)
open ArtinSoluble.Z.K (cob_map cob_cons cob_congr cob_add cob_sub)
variable {p k : ℕ} {R Q N V V' B : Type} [CommRing R] [Group Q] [TopologicalSpace Q] [AddCommGroup N] [TopologicalSpace V] [MulAction Q V]
  [TopologicalSpace V'] [MulAction Q V'] [AddCommGroup B] [Module R B] {ν : AddChar N Q} {X X' Y Y' : Rep.{0} R Q}

variable (p ν) in
structure IsRad : Prop where
  group : NonarchimedeanGroup Q
  compact : ∃ U : Subgroup Q, IsOpen (U : Set Q) ∧ IsCompact (U : Set Q)
  free : IsAddTorsionFree N
  inj : Injective ν
  normal : ∀ q t, ∃ t', ν t' = q * ν t * q⁻¹
  deep : ∀ U ∈ 𝓝 (1 : Q), ∃ U' ∈ 𝓝 (1 : Q), ∀ t, ν t ∈ U' → ∃ t', ν t' ∈ U ∧ p • t' = t

variable (ν Y) in
structure IsLevi : Prop where
  sm : IsSmoothRep Y
  triv : ∀ t y, Y.ρ (ν t) y = y

variable (k X Y) in
structure IsCoch (φ : X → List V → Y) : Prop where
  add : ∀ x y s, φ (x + y) s = φ x s + φ y s
  smul : ∀ (r : R) x s, φ (r • x) s = r • φ x s
  nil : ∀ x, φ x [] = 0
  len : ∀ x s, s.length ≠ k → φ x s = 0
  lc : ∀ x, LC (φ x)
  eqv : ∀ q x s, φ (X.ρ q x) (s.map (q • ·)) = Y.ρ q (φ x s)

variable (k X Y) in
def IsBd (φ : X → List V → Y) : Prop := ∃ ψ, IsCoch k X Y ψ ∧ ∀ x s, φ x s = cob (ψ x) s

variable (ν X) in
@[simps] def sys : Sys R (Multiplicative N) N X := ⟨fun t v => t.toAdd + v, fun t => X.ρ (ν t.toAdd), fun _ => ⊤, fun _ => ⊥⟩

theorem valid : (sys ν X).Valid :=
  ⟨zero_add, fun _ _ => add_assoc _ _, by simp, fun _ => LinearMap.isLinear _, by simp, by simp [ν.map_add_eq_mul], by simp, by simp, by simp, by simp⟩

variable (ν) in
def res (φ : X → List Q → Y) : (sys ν X).Ch →ₗ[R] Y := Sys.desc _ fun s x => φ x (s.map ν)

namespace IsRad
variable (h : IsRad p ν)

def conj (q : Q) (t : N) : N := (h.normal q t).choose

theorem ν_conj (q t) : ν (h.conj q t) = q * ν t * q⁻¹ := (h.normal q t).choose_spec

theorem isMap (q) : (sys ν X).IsMap (sys ν X) (fun t => .ofAdd (h.conj q t.toAdd)) (h.conj q) (X.ρ q) :=
  ⟨fun _ _ => h.inj (by simp [ν_conj, ν.map_add_eq_mul]), fun _ _ => ⟨by simp, by simp⟩, by simp [ν_conj], by simp, by simp⟩

variable (X) in
def act : Representation R Q (sys ν X).Ch where
  toFun q := Sys.map _ _ (h.conj q) (X.ρ q)
  map_one' := Sys.hom_ext fun s _ x m => by
    rw [(h.isMap 1).map_of m, show h.conj 1 = id from funext fun _ => h.inj (by simp [ν_conj])]; simp
  map_mul' a b := Sys.hom_ext fun s _ x m => by
    rw [Module.End.mul_apply, (h.isMap _).map_of m, (h.isMap _).map_of m, (h.isMap _).map_of trivial,
      show h.conj (a * b) = h.conj a ∘ h.conj b from funext fun _ => h.inj (by simp [ν_conj, mul_assoc])]
    simp

theorem act_of (q s x) : h.act X q (Sys.of _ s x) = Sys.of _ (s.map (h.conj q)) (X.ρ q x) := (h.isMap q).map_of trivial

end IsRad

variable (R ν) in
def centre : Subalgebra R (MonoidAlgebra R Q) := Algebra.adjoin R (MonoidAlgebra.of R Q '' {a | ∀ q, ∃ t, a * q = q * a * ν t})

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.SmoothCohomology
