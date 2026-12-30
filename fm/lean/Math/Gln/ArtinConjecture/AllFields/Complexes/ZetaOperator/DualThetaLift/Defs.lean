import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.LatticeCoefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GeneralTransferDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.DualThetaLift
open Matrix Ch ArtinAllFields.Cx Lc
variable {p n : ℕ} [Fact p.Prime] {K R W G G' E E' T : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [Group G] [Group G'] [TopologicalSpace T] (X : Side p K) (S : Set (Pl K))

variable (p n) in
abbrev AdelicLatticeSpace : Type := GA K n ⧸ lat p n S

instance discrete_lt : DiscreteTopology (AdelicLatticeSpace p n S) := QuotientGroup.discreteTopology Lat.isOpen

variable (R) in
def schwartzOn (O : Set T) : Submodule R (T → R) := ⟨⟨⟨{h | IsSch O h}, IsSch.add⟩, IsSch.zero⟩, fun r _ h => h.const_smul r⟩

variable (R) in
def bddOn (O : Set T) : Submodule R (T → R) where
  carrier := {h | ∃ C ⊆ O, IsCompact C ∧ ∀ z ∉ C, h z = 0}
  zero_mem' := ⟨∅, by simp⟩
  add_mem' := fun ⟨C, a, b, c⟩ ⟨C', a', b', c'⟩ => ⟨C ∪ C', Set.union_subset a a', b.union b', by simp +contextual [c, c']⟩
  smul_mem' := fun _ _ ⟨C, a, b, c⟩ => ⟨C, a, b, by simp +contextual [c]⟩

variable (n K E) in
abbrev FlagBorelPoint : Type := (FibreVertex₂ K n × SubspaceFlagVertex K n) × E

variable (n K R G E T) in
structure Dat where
  q : G →* GeneralLinearOver K n × GeneralLinearOver K n
  wt : G →* Rˣ
  act : G → E → E
  mv : G → T → T
  pr : T → Mat K n n
  allowed : List E → Prop
  cell : List E → Set T

namespace Dat
variable (D : Dat n K R G E T)

structure Ok : Prop where
  act_one : ∀ e, D.act 1 e = e
  act_mul : ∀ g h e, D.act (g * h) e = D.act g (D.act h e)
  free : ∀ g e, D.q g = 1 → D.act g e = e → g = 1
  mv_one : ∀ y, D.mv 1 y = y
  mv_mul : ∀ g h y, D.mv (g * h) y = D.mv g (D.mv h y)
  cont : ∀ g, Continuous (D.mv g)
  continuous_auxiliary : Continuous D.pr
  map_action_compat : ∀ g y, D.pr (D.mv g y) = X.mvMat (D.q g) (D.pr y)
  anti : ∀ ⦃t s⦄, t ⊆ s → D.allowed s → D.allowed t
  allowed_act : ∀ g s, D.allowed s → D.allowed (s.map (D.act g))
  mono : ∀ ⦃t s⦄, t ≠ [] → t ⊆ s → D.cell t ⊆ D.cell s
  cell_act : ∀ g s, ∀ y ∈ D.cell s, D.mv g y ∈ D.cell (s.map (D.act g))

@[simps] def move (g : G) (x : FlagBorelPoint n K E) : FlagBorelPoint n K E := (((D.q g).1 • x.1.1, (D.q g).2 • x.1.2), D.act g x.2)

@[simps] def mvPt (g : G) (z : AdelicLatticeSpace p n S × T) : AdelicLatticeSpace p n S × T := (X.emb (D.q g).1 • z.1, D.mv g z.2)

variable (p) in
def dom : Set (AdelicLatticeSpace p n S × T) := {z | D.pr z.2 ∈ invOn n S}

def sys : Sys R G (FlagBorelPoint n K E) (AdelicLatticeSpace p n S × T → R) where
  act := D.move
  ρ g h z := D.wt g * h (D.mvPt X S g⁻¹ z)
  sub r := if (fib K n n).ok (r.map (·.1.1)) ∧ ((fib K n n).bd (r.map (·.1.1)) ∨ D.allowed (r.map Prod.snd)) then schwartzOn R (D.dom p S) else ⊥
  null r := vanish R R {z | ¬ (fib K n n).bd (r.map (·.1.1)) ∧ z.2 ∈ D.cell (r.map Prod.snd)}

def ker : Subgroup G := ((MonoidHom.snd _ _).comp D.q).ker

abbrev cov := (D.sys X S).res D.ker.subtype

abbrev above (V : Set (SubspaceFlagVertex K n)) := (D.cov X S).chainsOnVertices {x | x.1.2 ∈ V}

def site : Kron.Site (FlagBorelPoint n K E) T R where
  allowed r := D.allowed (r.map Prod.snd)
  dom := .univ
  supp r := D.cell (r.map Prod.snd) ∩ D.pr ⁻¹' (X.site n n R).supp (r.map (pairUp ·.1))
  sym := Set.range fun g => (D.move g, D.mv g, X.orientationGenerator R (X.emb (D.q g).1) (X.emb (D.q g).2) * D.wt g)

def push (c : List (FlagBorelPoint n K E) → Set T → R) (f : GA K n → W) (r : List (FlagBorelPoint n K E)) (h : AdelicLatticeSpace p n S × T → R) (a₁ : GA K n) : W :=
  if D.allowed (r.map Prod.snd) then
    integ (c r) fun y => h (a₁, y) • X.zetaKernel (R := R) S (cong p K n) stdTest 1 f (a₁, D.pr y) else 0

variable {X S} in
def pair (H : Hyp n R X S) (g : ℕ) (c : List (FlagBorelPoint n K E) → Set T → R) (f : GA K n → H.W) : (D.cov X S).Ch →ₗ[R] H.low.Ch :=
  (D.cov X S).cap H.low (forget ·.1) g (D.push X S c f)

end Dat

variable (n R) in
@[simps] def flat : Dat n K R (GeneralLinearOver K n × GeneralLinearOver K n) Unit (Mat K n n) := ⟨.id _, 1, fun _ e => e, X.mvMat, id, fun _ => True, fun _ => .univ⟩

variable (n K) in
abbrev MatrixRowPair : Type := Mat K n n × (Fin n → Af K)

variable (n K) in
@[ext] structure Grp where
  γ : GeneralLinearOver K n
  m : GeneralLinearOver K n × GeneralLinearOver K 1
  t : Kron.Rat K (Fin n)
  τ : Kron.Rat K (Fin n)

@[simps] instance : Mul (Grp n K) := ⟨fun g h => ⟨g.γ * h.γ, g.m * h.m, g.t + AmalgamFibre.onRat g.m h.t, g.τ + AmalgamFibre.onRat (g.γ, g.m.2) h.τ⟩⟩
@[simps] instance : One (Grp n K) := ⟨⟨1, 1, 0, 0⟩⟩
@[simps] instance : Inv (Grp n K) := ⟨fun g => ⟨g.γ⁻¹, g.m⁻¹, -AmalgamFibre.onRat g.m⁻¹ g.t, -AmalgamFibre.onRat (g.γ⁻¹, g.m.2⁻¹) g.τ⟩⟩
instance : Group (Grp n K) := .ofLeftAxioms (fun _ _ _ => by ext1 <;> simp [add_assoc, mul_assoc, ← Prod.mk_mul_mk])
  (fun _ => by ext1 <;> simp [Prod.mk_one_one]) fun _ => by ext1 <;> simp

@[simps] def Grp.lin : Grp n K →* GeneralLinearOver K n := ⟨⟨fun g => AmalgamFibre.onW (g.γ, g.m.2), map_one AmalgamFibre.onW⟩, fun g h => map_mul AmalgamFibre.onW (g.γ, g.m.2) (h.γ, h.m.2)⟩

@[simps] def Grp.ofSmall : AmalgamFibre.Aff n K × GeneralLinearOver K n →* Grp n K := ⟨⟨fun g => ⟨g.1.m.1, (g.2, g.1.m.2), 0, g.1.t⟩, rfl⟩, fun _ _ => by ext1 <;> simp⟩

@[simps] def Grp.ofMirror : GeneralLinearOver K n × AmalgamFibre.Aff n K →* Grp n K := ⟨⟨fun g => ⟨g.1, g.2.m, g.2.t, 0⟩, rfl⟩, fun _ _ => by ext1 <;> simp⟩

variable (n K) in
@[ext] structure FramedSubspacePoint where
  u : GeneralLinearOver K 1
  E : CoordSubspace K n
  τ : Kron.Rat K (Fin n)

variable (n K) in
abbrev ShearedFramedSubspace : Type := FramedSubspacePoint n K × Kron.Rat K (Fin n)

@[simps] def FramedSubspacePoint.move (g : Grp n K) (x : FramedSubspacePoint n K) : FramedSubspacePoint n K := ⟨g.m.2 * x.u, CoordSubspace.move g.lin x.E, g.τ + AmalgamFibre.onRat (g.γ, g.m.2) x.τ⟩

def AtEnd (b : Bool) (r : List (ShearedFramedSubspace n K)) : Prop := ∀ x ∈ r, x.1.E = if b then ⊥ else ⊤

def Allowed (r : List (ShearedFramedSubspace n K)) : Prop :=
  ∀ x ∈ r, ∀ y ∈ r, (x.2.1 = y.2.1 ∧ x.1.τ.1 = y.1.τ.1 ∨ AtEnd true r) ∧ (x.2.2 = y.2.2 ∧ x.1.τ.2 = y.1.τ.2 ∨ AtEnd false r)

def shift (t τ : Kron.Rat K (Fin n)) (y : Mat K n n) : Fin n → Af K := Kron.pt X.P t ᵥ* y + Kron.pt X.P τ

variable (n R) in
@[simps] def big : Dat n K R (Grp n K) (ShearedFramedSubspace n K) (MatrixRowPair n K) where
  q := ⟨⟨fun g => (g.γ, g.m.1), rfl⟩, fun _ _ => rfl⟩
  wt := (eps p X.P R).comp (princ.comp (GeneralLinearGroup.det.comp Grp.lin))
  act g x := (x.1.move g, g.t + AmalgamFibre.onRat g.m x.2)
  mv g y := (X.mvMat (g.γ, g.m.1) y.1, shift X g.t g.τ (X.mvMat (g.γ, g.m.1) y.1) + Kron.act X.P g.lin y.2)
  pr := Prod.fst
  allowed := Allowed
  cell r := {y | ∀ b, AtEnd b r → ∃ x ∈ r, idem (if b then X.Pᶜ else X.P) • (y.2 - shift X x.2 x.1.τ y.1) = 0}

variable (n R) in
@[simps] def small : Dat n K R (AmalgamFibre.Aff n K × GeneralLinearOver K n) (FramedSubspacePoint n K) (MatrixRowPair n K) :=
  ⟨(big n R X).q.comp Grp.ofSmall, (big n R X).wt.comp Grp.ofSmall, fun g => .move (Grp.ofSmall g), fun g => (big n R X).mv (Grp.ofSmall g), Prod.fst,
    fun r => Allowed (r.map (·, 0)), fun r => (big n R X).cell (r.map (·, 0))⟩

@[simps] def up (x : FlagBorelPoint n K (FramedSubspacePoint n K)) : FlagBorelPoint n K (ShearedFramedSubspace n K) := (x.1, x.2, 0)

variable (n R) in
def incl : ((small n R X).cov X S).Ch →ₗ[R] ((big n R X).cov X S).Ch := Sys.map _ _ up id

def rowVertex (x : FlagBorelPoint n K (FramedSubspacePoint n K)) : Kron.Vx K (Fin n) := ((AmalgamFibre.onW (x.1.1.g, x.2.u), x.2.E), x.2.τ)

variable (n) in
@[simps] def rows : Fin n × Fin n ⊕ Fin n ≃ Fin (n + 1) × Fin n where
  toFun := Sum.elim (fun i => (i.1.castSucc, i.2)) (.last n, ·)
  invFun i := Fin.lastCases (.inr i.2) (fun k => .inl (k, i.2)) i.1
  left_inv i := by cases i <;> simp
  right_inv := fun (i, _) => by cases i using Fin.lastCases <;> simp

def stack (y : MatrixRowPair n K) : Mat K n (n + 1) := of (Fin.lastCases y.2 y.1)

def recenteredHomVertex (t τ : Kron.Rat K (Fin n)) (x : FlagBorelPoint n K (ShearedFramedSubspace n K)) : Kron.Vx K (Fin (n + 1) × Fin n) :=
  let z := Kron.sumVertex (rows n) ((homVertex (pairUp x.1), 0), (rowVertex (x.1, x.2.1)).1, x.2.1.τ - τ)
  ((homSpaceRep (1, AmalgamFibre.mat (x.2.2 - t)) * z.1.1, z.1.2), z.2)

section
variable {X} (κ : X.KroneckerData R)

def kerAt (t τ : Kron.Rat K (Fin n)) (r : List (FlagBorelPoint n K (ShearedFramedSubspace n K))) (U : Set (MatrixRowPair n K)) : R :=
  κ.c _ (r.map (recenteredHomVertex t τ)) ((fun y : MatrixRowPair n K => Function.uncurry (stack (y.1, y.2 - shift X t τ y.1))) '' U)

def bigKer : List (FlagBorelPoint n K (ShearedFramedSubspace n K)) → Set (MatrixRowPair n K) → R
  | [] => 0
  | x :: r => kerAt κ x.2.2 x.2.1.τ (x :: r)

def rowCap (r : List (FlagBorelPoint n K (FramedSubspacePoint n K))) (h : AdelicLatticeSpace p n S × MatrixRowPair n K → R) (z : AdelicLatticeSpace p n S × Mat K n n) : R :=
  if (small n R X).allowed (r.map Prod.snd) then integ (κ.c _ (r.map rowVertex)) fun y => h (z.1, z.2, y) else 0

variable (n) in
def rowCapMap : ((small n R X).cov X S).Ch →ₗ[R] ((flat n R X).cov X S).Ch := Sys.cap _ _ (·.1, ()) (deg K * n) (rowCap S κ)
end

def onS (y : Mat K n n) : GA K n := if h : IsUnit (idem S • y + idem Sᶜ • 1) then h.unit else 1

def zetaCorrespondence₃ (a : GA K n) (la : (Af K)ˣ → R) (z : AdelicLatticeSpace p n S × Mat K n n) : R :=
  if z.2 ∈ invOn n S then la (X.cls (part Sᶜ (z.1.out / a)) / X.cls (onS S z.2)) * stdTest (idem Sᶜ • (a⁻¹.val * z.2 * z.1.out.val)) else 0

def zl (j : SubspaceFlagVertex K n) (z : AdelicLatticeSpace p n S × Mat K n n) : Set (GA K n) := X.zetaLattice S (cong p K n) j (z.1.out, z.2)

variable (n) in
def latticeMatrixPermAction : GeneralLinearOver K n →* Equiv.Perm (AdelicLatticeSpace p n S × Mat K n n) := .mk' (fun γ => (MulAction.toPerm (X.emb γ)).prodCongr (X.emb γ)⁻¹.mulRight)
  fun _ _ => Equiv.ext fun z => Prod.ext (by simp [mul_smul]) (by simp [mul_assoc, -coe_units_inv])

theorem latticeMatrixPermAction_apply (γ z) : latticeMatrixPermAction n X S γ z = (X.emb γ • z.1, z.2 * (X.emb γ)⁻¹.val) := rfl

variable (n R) in
def zetaRepresentation : Representation R (GeneralLinearOver K n) (AdelicLatticeSpace p n S × Mat K n n → R) :=
  ⟨⟨fun γ => LinearMap.funLeft R R (latticeMatrixPermAction n X S γ⁻¹), by ext; simp⟩, fun _ _ => by ext; simp⟩

theorem zetaRepresentation_apply (γ h z) : zetaRepresentation n R X S γ h z = h (latticeMatrixPermAction n X S γ⁻¹ z) := rfl

variable (n R) in
abbrev schwartzZetaFibre := (fib K n n).sys (fun γ => zetaRepresentation n R X S γ) (schwartzOn R ((flat n R X).dom p S))

variable (n R) in
abbrev boundedZetaFibre := (fib K n n).sys (fun γ => zetaRepresentation n R X S γ) (bddOn R ((flat n R X).dom p S))

variable (n) in
def ratPts : Set (AdelicLatticeSpace p n S × Mat K n n) := {z | ∃ γ, z.2 = (X.emb γ).val}

def relabel (k : ℕ) : FibreVertex₂ K n → FibreVertex₂ K n := Vx.map id (OrderHom.id.prodMap ⟨fun i => if i ≤ k then i else i - 1, fun _ _ _ => by dsimp only; split_ifs <;> omega⟩)

def rowSub (x : FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K) : CoordSubspace K n where
  carrier := {l | ∀ F ∈ (pairUp (x.1, x.2.v)).fl, Module.finrank K F.2 ≤ x.2.k → ∀ z ∈ F.1, l ⬝ᵥ z = 0}
  zero_mem' := by simp
  add_mem' a b F m l z h := by simp [a F m l z h, b F m l z h]
  smul_mem' c _ a F m l z h := by simp [a F m l z h]

@[simps] def toBig (x : FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K) : FlagBorelPoint n K (ShearedFramedSubspace n K) := ((relabel x.2.k x.1, x.2.v), ⟨x.2.u, rowSub x, 0⟩, x.2.t)

def slope (y : MatrixRowPair n K) : Fin n → Af K := y.2 ᵥ* (onS S y.1)⁻¹.val

variable (a : GA K n × GA K 1)

def quotientKernelSection (φ : (Fin n → Af K) → R) (z : AdelicLatticeSpace p n S × MatrixRowPair n K) : R := zetaCorrespondence₃ X S a.1 1 (z.1, z.2.1) * eps p X.P R (X.cls (onS S z.2.1)) *
  stdTest (idem Sᶜ • (a.2⁻¹.val * replicateRow (Fin 1) z.2.2 * z.1.out.val)) * φ (slope S z.2)

def mirrorLattices : Bool → AmalgamFibre.AmalgamVertex n K → AdelicLatticeSpace p n S × MatrixRowPair n K → Set (GA K n)
  | true, x, z => thetaLat X S (.plain (levi (x.v.g, x.u))) (z.1.out, stack (z.2.1, z.2.2 - shift X x.t 0 z.2.1))
  | false, x, z => zl X S x.v (z.1, z.2.1)

variable (R)

def mirrorCorrespondence (Γ : Subgroup (AmalgamFibre.grp X S a)) : Sys R (GeneralLinearOver K n × Γ) (FibreVertex₂ K n × AmalgamFibre.AmalgamVertex n K) (AdelicLatticeSpace p n S × MatrixRowPair n K → R) where
  act g := Prod.map (g.1 • ·) (.move g.2.1.1)
  ρ g := ((big n R X).sys X S).ρ (Grp.ofMirror (g.1, g.2.1.1))
  sub r := if (fib K n (n + 1)).ok (r.map Prod.fst) ∧ AmalgamFibre.Ok X S a .univ (r.map Prod.snd) then schwartzOn R ((big n R X).dom p S) else ⊥
  null r := vanish R R {z | ¬ (fib K n (n + 1)).bd (r.map Prod.fst) ∧ z.2.1 ∈ invOn n S ∧ slope S z.2 ∈ AmalgamFibre.supp X S (r.map Prod.snd)}

def pullCo (b : Bool) (s : List (AmalgamFibre.AmalgamVertex n K)) (φ : (Fin n → Af K) → R) : ((big n R X).cov X S).Ch :=
  (fib K n (n + 1)).pull (dimX K n) (X.fund n (n + 1)) (mirrorLattices X S b) (fun r => Sys.of _ (r.map toBig)) s (quotientKernelSection X S a φ)

def amalgamPullback (b : Bool) : (AmalgamFibre.cover (R := R) X S 1 a .univ).Ch →ₗ[R] ((big n R X).cov X S).Ch := Sys.desc _ (pullCo R X S a b)

end ArtinAllFields.Zeta.DualThetaLift
