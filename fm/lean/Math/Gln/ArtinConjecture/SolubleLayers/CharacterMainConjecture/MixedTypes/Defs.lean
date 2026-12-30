import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Germ
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.RegularPairs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExponentialDefs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.LimitDistribution
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped

noncomputable section
namespace ArtinSoluble.C.Mix
open Iwasawa System Expansion PowerSeries Lines
open PadicHodge (Qp Γ)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}

variable (p) in
abbrev 𝕌 : Type := Ultra ℂ_[p]

def emb : Qp p →+* 𝕌 p := (algebraMap ℂ_[p] _).comp (algebraMap _ ℂ_[p])

variable (p) in
class Coef (W : Type) [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] : Prop where
  dvr : IsDiscreteValuationRing W
  [faithful : FaithfulSMul W (𝕌 p)]
  le : ∀ a : W, ‖algebraMap W (𝕌 p) a‖ ≤ 1
  lt : ∀ a : W, ¬ IsUnit a → ‖algebraMap W (𝕌 p) a‖ < 1
  zp : ∀ a, algebraMap W (𝕌 p) (algebraMap ℤ_[p] W a) = Z.ofZp p a

attribute [instance] Coef.faithful

variable (K T) in
def DirectionsTrivialOn (X : Set (Place p)) : Subgroup (Dir p (Cl K.toSubgroup T)) where
  carrier := {l | ∀ w ∈ X, ∀ g : K.toSubgroup, ↑g ∈ w.D → l (toCl _ T g) = 1}
  one_mem' _ _ _ _ := rfl
  mul_mem' a b w hw g hg := (congrArg₂ (· * ·) (a w hw g hg) (b w hw g hg)).trans (one_mul 1)
  inv_mem' a w hw g hg := inv_eq_one.2 (a w hw g hg)

variable (t K T) in
abbrev V := DirectionsTrivialOn K T (above p t.mixed)

variable (t T) in
abbrev etale : Set (Place p) := T \ above p t.conn

variable (t T) in
def nT {M : Type} [Monoid M] (χ : K.toSubgroup →* M) : ℕ := nPrimes K.toSubgroup {w ∈ etale t T | TrivOn χ w.D}

variable (p) in
abbrev Germs : Type := ∀ (K : LimitField p) T, (K.toSubgroup →* (𝕌 p)ˣ) → Dir p (Cl K.toSubgroup T) → (𝕌 p)⟦X⟧

variable (t) in
def Sim (f g : Dir p (Cl K.toSubgroup T) → (𝕌 p)⟦X⟧) : Prop :=
  ∃ u, ‖u‖ = 1 ∧ ∀ l ∈ V t K T, ∃ q, constantCoeff q = u ∧ f l = q * g l

variable (t T) in
structure At (χ : K.toSubgroup →* (𝕌 p)ˣ) : Prop extends IsCh T χ where
  le : t.Over K
  et : (etale t T).Nonempty

variable (t) in
structure IsGerms (F : Germs p) : Prop where
  poly : ∀ {K T χ}, At (K := K) t T χ → ∀ n, (fun l : V t K T => coeff n (F K T χ l)) ∈ PolyFn.sub (𝕌 p) (V t K T)
  double : ∀ {K T χ}, At (K := K) t T χ → ∀ l ∈ V t K T, ∀ n c, Lead n (F K T χ l) c → Lead n (F K T χ (l * l)) (2 ^ n * c)
  norm : ∀ {K T χ}, At (K := K) t T χ → ∀ w ∉ T, ∀ φ : K.toSubgroup, w.IsFrob K φ →
    Sim (K := K) (T := T) t (fun l => F K (T ∪ w.prime K) χ (l.comp (Cl.map le_rfl Set.subset_union_left)))
      fun l => (1 - PowerSeries.C (χ φ : 𝕌 p) * map (Z.ofZp p) (binomialSeries ℤ_[p] (l (toCl _ T φ)).toAdd)) * F K T χ l
  artin : ∀ {K T χ}, At (K := K) t T χ → ∀ (L : LimitField p) (hL : L.toSubgroup ≤ K.toSubgroup) (ψ : K.toSubgroup →* (𝕌 p)ˣ), IsCh T ψ →
    (∀ g : K.toSubgroup, ↑g ∈ L ↔ ψ g = 1) →
    Sim (K := K) (T := T) t (fun l => F L T (χ.comp (Subgroup.inclusion hL)) (l.comp (Cl.map hL subset_rfl)))
      fun l => ∏ i ∈ Finset.range (orderOf ψ), F K T (χ * ψ ^ i) l

variable (t) in
def thetaZeroGerms : Germs p := fun K T χ => t.thetaZeroSeries K T fun g => χ g

variable (t T) in
structure Lev (χ : K.toSubgroup →* (𝕌 p)ˣ) : Prop extends At t T χ where
  deep : ∀ w ∈ etale t T, TrivOn χ w.D → w.IsDeep K
  dir : ∃ l ∈ V t K T, l ≠ 1

variable (t K) in
inductive Steps : Set (Place p) → Set (Place p) → Prop
  | refl (S : _) : Steps S S
  | step {S T : Set (Place p)} {w : Place p} {φ : K.toSubgroup} {l : _} : w ∉ S → w.IsFrob K φ → l ∈ V t K S → l (toCl _ S φ) ≠ 1 →
    Steps (S ∪ w.prime K) T → Steps S T

variable (t) in
def gm (f : Dir p (Cl K.toSubgroup T) → (𝕌 p)⟦X⟧) : (PolyFn (𝕌 p) (V t K T))⟦X⟧ :=
  Classical.epsilon fun d => ∀ l : V t K T, map (PolyFn.ev l).toRingHom d = f l

variable (t) in
def special : Set (Subgroup (𝔾 p)) := insert (epsKer p) (Place.D '' etale t (pPlaces p))

variable (t K) in
structure Frame where
  n : ℕ
  base : Fin n → 𝔾 p
  s : Fin n → Γ p
  same : ∀ i j, (base j)⁻¹ • B.place 1 ∈ ((base i)⁻¹ • B.place 1).prime K → base j = base i
  bij : ∃ e : Fin n ≃ t.Off K, ∀ i, (e i).1 = ↑(B.dec 1 (s i) * base i)

variable {W R : Type} [CommRing W] [CommRing R]

namespace Frame
variable (fr : Frame t K)

def place (i : Fin fr.n) : Place p := (fr.base i)⁻¹ • B.place 1

variable (W T) in
abbrev Form : Type := (Fin fr.n → 𝔾 p) → Iwasawa W (Cl K.toSubgroup T)

variable (R) in
abbrev Vec : Type := Fin fr.n → 𝔾 p →₀ R

structure IsForm (F : fr.Form T W) : Prop where
  cocycleInEachVariable : ∀ x : Fin fr.n → 𝔾 p, (∀ i, x i ∈ (fr.place i).D ⊓ K.toSubgroup) → ∀ i,
    (fun g _ => F (Function.update x i g.1)) ∈ (MatRep.ofChar (universalChar W K.toSubgroup T)).localOneCocycles (Iwasawa W (Cl K.toSubgroup T)) (fr.place i)
  alt : ∀ x : Fin fr.n → 𝔾 p, (∀ i, x i ∈ (fr.place i).D ⊓ K.toSubgroup) → ∀ i j, i ≠ j → fr.base i = fr.base j →
    F (x ∘ Equiv.swap i j) = -F x

def IsXi (Δ : fr.Form T W) : Prop :=
  ∃ z ∈ etale t T, Gal.IsGal (Iwasawa W (Cl K.toSubgroup T)) (MatRep.ofChar (universalChar W K.toSubgroup T)) T (etale t T) z Δ

structure IsSen {M : Type} [Group M] (χ : K.toSubgroup →* M) (c : fr.Vec (𝕌 p)) : Prop where
  mem : ∀ i, ∀ g ∈ (c i).support, g ∈ (fr.place i).D ⊓ χ.ker.map K.toSubgroup.subtype
  wt : ∀ i (h : 𝔾 p → Qp p),
    P.IsHom (.closure (decAt B (fr.base i) ⁻¹' χ.ker.map K.toSubgroup.subtype)) (h ∘ decAt B (fr.base i)) →
    Gal.val (c i) (emb ∘ h) = emb (P.wtHom (h ∘ decAt B (fr.base i)) (fr.s i))

variable (I : Set QPlace) (χ : Z.Twist K) (i : Fin fr.n)

def H : Subgroup (Γ p) := .closure (decAt B (fr.base i) ⁻¹' K)
def loc : Γ p → (Qp p)ˣ := fun s => χ (inK _ (decAt B (fr.base i) s))
def typ : Set (Γ p) := {s | toAbsoluteGalois p (B.dec 1 s * fr.base i) ∈ t.Φ}

def Hyp : Prop := ∀ i s, (fr.place i ∈ above p I → s ∉ fr.typ i → ∃ j : ℕ, P.wt (fr.loc χ i) s = -j) ∧
  (fr.place i ∉ above p I → s ∈ fr.typ i → ∃ j : ℕ, P.wt (fr.loc χ i) s = j + 1)

def OnZero : Prop := ∀ i, ∀ s ∉ fr.typ i, P.wt (fr.loc χ i) s = 0

open Classical in
def sub : Set (Γ p → Qp p) :=
  if fr.place i ∈ above p I then {h ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)) | ∀ z, ∀ s ∉ fr.typ i, expStar z (fr.loc χ i) s h = 0}
  else (Submodule.span (Qp p) {h | ∃ z Ω, ∃ s ∈ fr.typ i, IsExpAt z (fr.H i) (fr.loc χ i) s h Ω} : Submodule _ _)

structure BK (c : fr.Vec (𝕌 p)) : Prop where
  hyp : fr.Hyp I χ
  ne_eps : ∀ i, ¬ Set.EqOn (fr.loc χ i) PadicHodge.epsL (fr.H i)
  gen : ∀ i, (fr.place i ∈ above p I → ¬ Exceptional (fr.H i) (PadicHodge.epsL / fr.loc χ i) (Subtype.val : ↥(fr.typ i)ᶜ → _)) ∧
    (fr.place i ∉ above p I → ¬ Exceptional (fr.H i) (fr.loc χ i) (Subtype.val : fr.typ i → _))
  mem : ∀ i, ∀ g ∈ (c i).support, g ∈ (fr.place i).D ⊓ K.toSubgroup
  kill : ∀ i (h : 𝔾 p → Qp p), h ∘ decAt B (fr.base i) ∈ fr.sub I χ i → Gal.val (c i) (emb ∘ h) = 0

structure Spans (c : fr.Vec (𝕌 p)) : Prop extends fr.BK I χ c where
  indep : ∀ i (a : Fin fr.n → 𝕌 p), (∀ j, fr.base j ≠ fr.base i → a j = 0) →
    (∀ h : 𝔾 p → Qp p, h ∘ decAt B (fr.base i) ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)) → ∑ j, a j * Gal.val (c j) (emb ∘ h) = 0) → a = 0

end Frame

variable (T) in
structure IsPt (χ : Z.Twist K) : Prop where
  unr : Z.UnrOut T χ
  pro : ∀ g, ‖(χ g : Qp p) - 1‖ < 1

variable (T) in
structure OnBranch (χ₀ χ : Z.Twist K) : Prop extends IsPt T χ where
  eq : ∀ g, IsOfFinOrder (toCl _ T g) → χ g = χ₀ g

def up (χ : Z.Twist K) : K.toSubgroup →* (𝕌 p)ˣ := (Units.map emb.toMonoidHom).comp χ.toMonoidHom

variable (t K T) in
structure Wide : Prop where
  level : IsLevel K T
  et : (etale t T).Nonempty
  onto : ∃ Q ⊆ T, Aux.Onto K ℚ_[p] (pPlaces p) Q

variable (K S T) in
structure Test {n : ℕ} (Q : Fin n → Marked p) : Prop where
  level : IsLevel K T
  subset : S ∪ primes K Q ⊆ T
  new : IsNew K S Q
  test : ∀ i, toCl K.toSubgroup S (inK _ (Q i).φ) = 1
  aux : ∀ w ∈ T \ (S ∪ primes K Q), w.IsDeep K ∧ ∃ (φ : K.toSubgroup) (l : Dir p (Cl K.toSubgroup S)), w.IsFrob K φ ∧ l (toCl _ S φ) ≠ 1
  dir : ∃ l ∈ DirectionsTrivialOn K (T \ primes K Q) (pPlaces p), ∀ i, l (toCl _ _ (inK _ (Q i).φ)) ≠ 1

variable [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] {fr : Frame t K}

open Classical in
variable (W T) in
def ev (χ : Z.Twist K) : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] 𝕌 p :=
  if h : ∃ f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] 𝕌 p, ∀ g, f (of W (toCl _ T g)) = up χ g then h.choose else pt W T 1

def val (F : fr.Form T W) (χ : Z.Twist K) (c : fr.Vec (𝕌 p)) : 𝕌 p := Gal.app (ev T W χ ∘ F) c

def along (F : fr.Form T W) (f : Iwasawa W (Cl K.toSubgroup T) →ₐ[W] 𝕌 p) (c : fr.Vec (𝕌 p)) (l : Dir p (Cl K.toSubgroup T)) : (𝕌 p)⟦X⟧ :=
  PowerSeries.mk fun n => Gal.app (fun g => coeff n (ser f l (F g))) c

def taylor (k : S ⊆ T) (l : Dir p (Cl K.toSubgroup T)) (n : ℕ) (F : fr.Form T W) : fr.Form S W :=
  fun g => coeff n (ser (lower K.toSubgroup W k) l (F g))

variable (t W) in
def xiGerms : Germs p := fun K T χ => Classical.epsilon fun f =>
  ∃ (fr : Frame t K) (Δ : fr.Form T W) (c : _), fr.IsXi Δ ∧ fr.IsSen χ c ∧ f = along Δ (pt W T χ) c

def IsRoot (χ₀ : Z.Twist K) (F Δ : fr.Form T W) (μ : Polynomial (Iwasawa W (Cl K.toSubgroup T))) : Prop :=
  ∀ I χ c, OnBranch T χ₀ χ → fr.BK I χ c →
    ∑ j ∈ Finset.range (μ.natDegree + 1), ev T W χ (μ.coeff j) * val F χ c ^ j * val Δ χ c ^ (μ.natDegree - j) = 0

def UnitEq (χ₀ : Z.Twist K) (F Δ : fr.Form T W) : Prop := ∃ μ : Polynomial _, μ.Monic ∧ IsUnit (μ.coeff 0) ∧ IsRoot χ₀ F Δ μ

structure IsGeneric (χ₀ : Z.Twist K) (tw : Iwasawa W (Cl K.toSubgroup T) →+* R) (cc : fr.Vec R) : Prop where
  cycle : ∀ i, Gal.IsCycle ((MatRep.ofChar (universalChar W K.toSubgroup T)).map tw) (fr.place i).D (cc i)
  iff : ∀ I χ, OnBranch T χ₀ χ → fr.Hyp I χ → ∀ (n : ℕ) (F : Fin n → fr.Form T W) (Φ : MvPolynomial (Fin n) (Iwasawa W (Cl K.toSubgroup T))),
    (∀ j, fr.IsForm (F j)) → (Φ.eval₂ tw (fun j => Gal.app (tw ∘ F j) cc) = 0 ↔
      ∀ ψ c, OnBranch T χ₀ ψ → IsOfFinOrder (ψ / χ) → fr.BK I ψ c → Φ.eval₂ (ev T W ψ).toRingHom (fun j => val (F j) ψ c) = 0)

variable (W fr) in
structure Spreads : Prop where
  generic : ∀ T χ₀, Wide t K T → IsPt T χ₀ →
    ∃ (𝔽 : Type) (_ : Field 𝔽) (tw : Iwasawa W (Cl K.toSubgroup T) →+* 𝔽) (cc : fr.Vec 𝔽), IsGeneric χ₀ tw cc
  power : ∀ T (a : ℤ_[p]ˣ) (F G F' G' : fr.Form T W), Wide t K T → fr.IsForm F → fr.IsForm G → fr.IsForm F' → fr.IsForm G' →
    let r := fun χ => ∀ ψ c d, IsPt T ψ → (∀ x, ev T W ψ x = ev T W χ (push W (pw _ (a : ℤ_[p])) x)) →
      fr.BK .univ χ c → fr.BK .univ ψ d → val F χ c * val G ψ d = val F' χ c * val G' ψ d
    (∀ χ, IsPt T χ → IsOfFinOrder χ → r χ) → ∀ χ, IsPt T χ → fr.OnZero χ → r χ

end ArtinSoluble.C.Mix
