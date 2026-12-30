import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
namespace AmalgamFibre
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] (X : Side p K) (S : Set (Pl K))
  (χ : (Af K)ˣ →* Rˣ) (a : GA K n × GA K 1) (T : Set (Fin (n + 1))) (σ : Fin (r + 1)) (τ : Fin (r + 1) → Chr q K)

def units : Subgroup (GeneralLinearOver K 1) := (lat p 1 S).comap X.emb

def toH : GeneralLinearOver K 1 →* (Af K)ˣ := (part S).comp (princ.comp GeneralLinearGroup.det)

@[simps] def unitSys : Sys R (units X S) (GeneralLinearOver K 1) R := ⟨(·.1 * ·), fun u c => χ (toH S u) * c, ⊤, ⊥⟩

def wordCo : List (CyclicPatchedModules.Cap r) → List (GeneralLinearOver K 1) → ℤ
  | [], [_] => 1
  | some a :: η, u :: v :: s => (τ a (toH S (v / u))).toAdd.val * wordCo η (v :: s)
  | none :: η, u :: v :: w :: s => -(((τ σ (toH S (v / u))).toAdd.val + (τ σ (toH S (w / v))).toAdd.val) / q : ℕ) * wordCo η (w :: s)
  | _, _ => 0

def top (z : (unitSys X S (univ R (τ σ))).Ch) : R :=
  letI := Module.compHom R (Cyc.aug R q).toRingHom
  Sys.desc _ (fun s c => wordCo S σ τ (.ofFn (some ∘ σ.succAbove)) s * Cyc.aug R q c) z

variable (R) in
def red (τ : Chr q K) : (cover X S (univ R τ) a T).Ch →ₛₗ[(Cyc.aug R q).toRingHom] (cover (R := R) X S 1 a T).Ch :=
  change (Cyc.aug R q).toRingHom.toSemilinearMap _ _

variable {X}

def IsUp (κ : X.KroneckerData R) (κ' : X.KroneckerData (Cyc R q)) : Prop := ∀ (J : Type) [Fintype J] [DecidableEq J] s U, κ'.c J s U = algebraMap R _ (κ.c J s U)

def toUnits (κ : X.KroneckerData R) : (cover X S χ a T).Ch →ₗ[R] (unitSys X S χ).Ch := Sys.cap _ _ AmalgamVertex.u (deg K * n) (val S a κ)

def num (κ : X.KroneckerData R) (η : List (CyclicPatchedModules.Cap r)) (a₁ : GA K n) : (cover (R := R) X S 1 a .univ).Ch →ₗ[R] R :=
  Sys.desc _ (cup (deg K * n) (fun s (c : R) => wordCo S σ τ η (s.map AmalgamVertex.u) * c) (val S (a₁, a.2) κ))

structure IsSec (κ : X.KroneckerData R) (e : List (SubspaceFlagVertex K n × GeneralLinearOver K 1) → (cover X S χ a T).Ch) : Prop where
  nil : e [] = 0
  degree : ∀ s, e s ∈ DifferentialGrading.X (s.length - 1 + (deg K * n : ℕ))
  mem : ∀ s, e s ∈ Sys.chainsOnVertices _ {x : AmalgamVertex n K | x.v.fl ∈ s.map (·.1.fl)}
  eqv : ∀ (g : grp X S a) s, (χ (toH S g.1.m.2) : R) • e (s.map (Prod.map (g.1.m.1 • ·) (g.1.m.2 * ·))) = Sys.deck _ _ g (e s)
  closed : ∀ s, d (e s) = cob e s
  trans : ∀ j, ∃ z : ((uni X S χ a T).res (Aff.levi.comp (grp X S a).subtype).ker.subtype).Ch, d z = 0 ∧ inc _ _ z = e [j]
  sec : ∀ (M : Type) [AddCommGroup M] [Module R M] (F : List (SubspaceFlagVertex K n × GeneralLinearOver K 1) → M), F [] = 0 →
    (∀ u ∈ units X S, ∀ s, (χ (toH S u) : R) • F (s.map (Prod.map id (u * ·))) = F s) →
    ∀ s, Sys.desc _ (cup (deg K * n) (fun t (c : R) => c • F (t.map fun x => (x.v, x.u))) (val S a κ)) (e s) = F s

end ArtinAllFields.Zeta.AmalgamFibre
