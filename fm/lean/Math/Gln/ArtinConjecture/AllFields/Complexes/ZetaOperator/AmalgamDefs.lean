import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (χ : (Af K)ˣ →* Rˣ) (a : GA K n × GA K 1)

namespace AmalgamFibre

def onW : GeneralLinearOver K n × GeneralLinearOver K 1 →* GeneralLinearOver K n := MonoidHom.toHomUnits
  ⟨⟨fun m => m.2.det.val • m.1⁻¹.valᵀ, by simp⟩, fun _ _ => by
    simp only [Prod.snd_mul, Prod.fst_mul, map_mul, _root_.mul_inv_rev, Units.val_mul, transpose_mul, smul_mul_smul_comm]⟩

def onRat : GeneralLinearOver K n × GeneralLinearOver K 1 →* AddMonoid.End (Kron.Rat K (Fin n)) where
  toFun m := AddMonoidHom.mk' (Kron.actRat (onW m)) fun _ _ => by simp [Kron.actRat, add_vecMul, mulVec_add]
  map_one' := AddMonoidHom.ext fun t => show Kron.actRat _ t = t by simp [Kron.actRat]
  map_mul' _ _ := AddMonoidHom.ext fun t => show Kron.actRat _ t = Kron.actRat _ (Kron.actRat _ t) by simp [Kron.actRat, -coe_units_inv]

variable (n K) in
@[ext] structure Aff where
  t : Kron.Rat K (Fin n)
  m : GeneralLinearOver K n × GeneralLinearOver K 1

@[simps] instance : Mul (Aff n K) := ⟨fun g h => ⟨g.t + onRat g.m h.t, g.m * h.m⟩⟩
@[simps] instance : One (Aff n K) := ⟨⟨0, 1⟩⟩
@[simps] instance : Inv (Aff n K) := ⟨fun g => ⟨-onRat g.m⁻¹ g.t, g.m⁻¹⟩⟩
instance : Group (Aff n K) := .ofLeftAxioms (fun _ _ _ => by ext1 <;> simp [add_assoc, mul_assoc]) (fun _ => by ext1 <;> simp) fun _ => by ext1 <;> simp

@[simps] def Aff.levi : Aff n K →* GeneralLinearOver K n × GeneralLinearOver K 1 := ⟨⟨Aff.m, rfl⟩, fun _ _ => rfl⟩

def mat (t : Kron.Rat K (Fin n)) : GeneralLinearOver K (n + 1) := rad true (-t.1) * rad false t.2

def Fixes {N : ℕ} (x : GA K N) (γ : GeneralLinearOver K N) : Prop := x⁻¹ * X.emb γ * x ∈ lat p N S

def IsInt (t : Kron.Rat K (Fin n)) : Prop := Fixes X S (levi a) (rad true t.1) ∧ Fixes X S (levi a) (rad false t.2)

def grp : Subgroup (Aff n K) := .closure {g | IsInt X S a g.t ∧ Fixes X S a.1 g.m.1 ∧ Fixes X S a.2 g.m.2}

def fibGrp : Subgroup (grp X S a) := ((MonoidHom.fst _ _).comp (Aff.levi.comp (grp X S a).subtype)).ker

variable (n K) in
@[ext] structure AmalgamVertex where
  v : SubspaceFlagVertex K n
  u : GeneralLinearOver K 1
  k : Fin (n + 1)
  t : Kron.Rat K (Fin n)

@[simps] def AmalgamVertex.move (g : Aff n K) (x : AmalgamVertex n K) : AmalgamVertex n K := ⟨g.m.1 • x.v, g.m.2 * x.u, x.k, g.t + onRat g.m x.t⟩

def AmalgamVertex.kron (x : AmalgamVertex n K) : Kron.Vx K (Fin n) := ((onW (x.v.g, x.u), if x.k = 0 then ⊤ else ⊥), x.t)

def AmalgamVertex.levi (x : AmalgamVertex n K) : SubspaceFlagVertex K n × SubspaceFlagVertex K 1 := (x.v, .plain x.u)

def Aff.mv (g : Aff n K) (w : Fin n → Af K) : Fin n → Af K := Kron.pt X.P g.t + Kron.act X.P (onW g.m) w

variable (n) in
def endPos (b : Bool) : Fin (n + 1) := if b then .last n else 0

def AtEnd (b : Bool) (s : List (AmalgamVertex n K)) : Prop := ∀ x ∈ s, x.k = endPos n b

def Ok (T : Set (Fin (n + 1))) (s : List (AmalgamVertex n K)) : Prop := ∀ x ∈ s, x.k ∈ T ∧ IsInt X S a x.t ∧
  ∀ y ∈ s, x.k.1 ≤ y.k.1 + 1 ∧ (x.t.1 = y.t.1 ∨ AtEnd true s) ∧ (x.t.2 = y.t.2 ∨ AtEnd false s)

def supp (s : List (AmalgamVertex n K)) : Set (Fin n → Af K) := {w | ∀ b, AtEnd b s → ∃ x ∈ s, idem (if b then S \ X.P else X.P) • (w - Kron.pt X.P x.t) = 0}

variable (n R) in
def schwartzOnComponents : Submodule R ((Fin n → Af K) → R) := .span R {φ | ∃ U, Kron.IsTest .univ U ∧ φ = fun w => if idem S • w ∈ U then 1 else 0}

def wt (m : GeneralLinearOver K n × GeneralLinearOver K 1) : R := χ (part S (princ m.2.det)) * eps p X.P R (princ (onW m).det)

@[simps] def uni (T : Set (Fin (n + 1))) : Sys R (grp X S a) (AmalgamVertex n K) ((Fin n → Af K) → R) where
  act g := .move g
  ρ g φ w := wt X S χ g.1.m * φ (g.1⁻¹.mv X w)
  sub s := if Ok X S a T s then schwartzOnComponents n R S else ⊥
  null s := vanish R R (supp X S s)

abbrev cover (T : Set (Fin (n + 1))) := (uni X S χ a T).res (fibGrp X S a).subtype

variable {X} in
def val (κ : X.KroneckerData R) (s : List (AmalgamVertex n K)) (φ : (Fin n → Af K) → W) : W :=
  integ (κ.c (Fin n) (s.map AmalgamVertex.kron)) fun w => (stdTest (idem Sᶜ • (a.2⁻¹.val * replicateRow (Fin 1) w * a.1.val)) : R) • φ w

structure IsCycles (Γ : Subgroup (grp X S a)) (e : ℤ) (ζ : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) → (cover X S χ a .univ).Ch) : Prop where
  levi : ∀ g ∈ Γ, g.1.t = 0
  nil : ζ [] = 0
  deg : ∀ s, ζ s ∈ DifferentialGrading.X (s.length - 1 + e)
  mem : ∀ s, ζ s ∈ Sys.chainsOnVertices _ {x : AmalgamVertex n K | x.v.fl ∈ s.map (·.1.fl)}
  eqv : ∀ g ∈ Γ, ∀ s, ζ (s.map (Prod.map (g.1.m.1 • ·) (g.1.m.2 • ·))) = Sys.deck _ _ g (ζ s)
  closed : ∀ s, d (ζ s) = cob ζ s

def lift (b : Bool) (F : CoordSubspace K n) : CoordSubspace K (n + 1) := F.comap (LinearMap.funLeft K K Fin.castSucc) ⊓ if b then endSub n K true else ⊤

def AmalgamVertex.high (t₀ : Kron.Rat K (Fin n)) (x : AmalgamVertex n K) : SubspaceFlagVertex K (n + 1) where
  g := mat (x.t - t₀) * Cx.levi (x.v.g, x.u)
  fl := {F | ∃ b, ∃ F' ∈ insert ⊥ (insert ⊤ x.v.fl), lift b F' = F ∧ if b then Module.finrank K F' ≤ x.k else x.k ≤ Module.finrank K F'}
  chain := by
    rintro _ ⟨b, F, hF, rfl, h⟩ _ ⟨c, G, hG, rfl, k⟩ -
    wlog l : F ≤ G generalizing b c F G
    · exact (this c G hG k b F hF h ((((x.v.chain.insert (a := ⊤) (by simp)).insert (a := ⊥) (by simp)).total hF hG).resolve_left l)).symm
    cases b <;> cases c
    case false.true =>
      obtain rfl := Submodule.eq_of_le_of_finrank_le l (le_trans k h)
      exact .inr (inf_le_inf_left _ le_top)
    all_goals exact .inl (inf_le_inf (Submodule.comap_mono l) (by simp))

def chart (F : GA K n × (Fin n → Af K) → W) (x : GA K (n + 1)) : W :=
  if h : ∃ z : (Fin n → Af K) × GA K n × GA K 1, (levi a)⁻¹ * x ∈ lat p (n + 1) S ∧ ∃ w, part S x = part S (rad false z.1 * levi z.2 * rad true w) then
    let z := h.choose
    (((χ * eps p X.P R ^ n)⁻¹ (part S (X.cls z.2.2)) * eps p X.P R (X.cls z.2.1) : Rˣ) : R) • F (mix S (z.2.1, a.1), z.1)
  else 0

def highCo {M : Type} [Zero M] (η : List (SubspaceFlagVertex K (n + 1)) → (GA K (n + 1) → W) → M) : List (AmalgamVertex n K) → (GA K n × (Fin n → Af K) → W) → M
  | [], _ => 0
  | x :: s, F => η ((x :: s).map (AmalgamVertex.high x.t)) (chart X S χ a fun z => F (z.1, Kron.pt X.P x.t + z.2))

def point (h : GA K 1) : R := if a.2⁻¹ * h ∈ lat p 1 S then χ⁻¹ (part S (X.cls h)) else 0

end AmalgamFibre

namespace Hyp
open AmalgamFibre
variable {X S} (H : Hyp n R X S) (T : Set (Fin (n + 1)))

def atLat : Submodule R (GA K n → H.W) := coef S (cong p K n) H.π ⊓ vanish R H.W {x | a.1⁻¹ * x ∉ lat p n S}

@[simps] def mir : Sys R (grp X S a) (AmalgamVertex n K) (GA K n × (Fin n → Af K) → H.W) where
  act g := .move g
  ρ g F z := wt X S χ g.1.m • F ((X.emb g.1.m.1)⁻¹ * z.1, g.1⁻¹.mv X z.2)
  sub s := if AmalgamFibre.Ok X S a T s then .span R {F | ∃ f ∈ H.atLat a, ∃ φ ∈ schwartzOnComponents n R S, F = fun z => φ z.2 • f z.1} else ⊥
  null s := vanish R H.W (X.alive (X.allow S H.𝓘) (s.map AmalgamVertex.v) ×ˢ supp X S s)

def mirrorChainMap (Ψ : OrdinaryCoefficientSystem (n + 1) K R H.W) : (H.mir χ a T).Ch →ₗ[R] Ψ.Ch := Sys.desc _ (highCo X S χ a Ψ.of)

def valCap (κ : X.KroneckerData R) (s : List (AmalgamVertex n K)) (F : GA K n × (Fin n → Af K) → H.W) (m : GA K n × GA K 1) : H.W :=
  point X S χ a m.2 • val S a κ s fun w => F (m.1, w)

@[simps] def base (Γ : Subgroup (grp X S a)) : Sys R Γ (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) (GA K n → H.W) :=
  ⟨fun g => Prod.map (g.1.1.m.1 • ·) (g.1.1.m.2 • ·), fun g => H.low.ρ g.1.1.m.1, fun _ => H.atLat a, fun s => H.low.null (s.map Prod.fst)⟩

def sweep (Γ : Subgroup (grp X S a)) (ζ : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) → (cover X S χ a T).Ch) : (H.base a Γ).Ch →ₗ[R] (H.mir χ a T).Ch :=
  Sys.desc _ fun s f => (cover X S χ a T).map (H.mir χ a T) id (fun φ z => φ z.2 • f z.1) (ζ s)

end ArtinAllFields.Zeta.Hyp
