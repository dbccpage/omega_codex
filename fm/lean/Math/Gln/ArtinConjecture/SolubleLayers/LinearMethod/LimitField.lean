import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ArtinMap
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Form
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
noncomputable section
namespace ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

variable (p) in
structure Base extends toZ : Z.Base p where
  seven_le : 7 ≤ p
  j : Qb →+* PadicAlgCl p
  coe_j : ∀ x, (j x : ℂ_[p]) = ι (Qb.toC x)
  range_ι : Set.range ι = Set.range (algebraMap (PadicAlgCl p) ℂ_[p])
  d₀ : ℕ
  squarefree : Squarefree d₀
  mod_eight : d₀ % 8 = 7
  root : Qb
  root_sq : root ^ 2 = -(d₀ : Qb)
  im_root : 0 < (Qb.toC root).im
  inert : ¬ IsSquare (-(d₀ : ZMod p))

section
variable (L : Subgroup (𝔾 p)) (S : Set (Place p))

def Torus : Type := Cl L S ⧸ (CommGroup.torsion (Cl L S)).topologicalClosure

instance : CommGroup (Torus L S) := inferInstanceAs (CommGroup (_ ⧸ _))
instance : TopologicalSpace (Torus L S) := inferInstanceAs (TopologicalSpace (_ ⧸ _))
instance : IsTopologicalGroup (Torus L S) := inferInstanceAs (IsTopologicalGroup (_ ⧸ _))
instance : T2Space (Torus L S) :=
  have := (CommGroup.torsion (Cl L S)).isClosed_topologicalClosure
  inferInstanceAs (T2Space (_ ⧸ _))
instance (L : LimitField p) : CompactSpace (Torus L.toSubgroup S) := inferInstanceAs (CompactSpace (_ ⧸ _))

def Torus.ofCl : Cl L S →ₜ* Torus L S := ⟨QuotientGroup.mk' _, continuous_quot_mk⟩

def toTorus : L →ₜ* Torus L S := (Torus.ofCl L S).comp (toCl L S)

variable {L S} {L' : Subgroup (𝔾 p)} {S' : Set (Place p)}

def Torus.map (f : Cl L S →ₜ* Cl L' S') : Torus L S →ₜ* Torus L' S' where
  toMonoidHom := QuotientGroup.map _ _ f.toMonoidHom (Subgroup.topologicalClosure_minimal _
    (fun _ h => Subgroup.le_topologicalClosure _ (f.toMonoidHom.isOfFinOrder h)) (isClosed_closure.preimage f.continuous))
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp f.continuous)

def Torus.lift {G : Type} [CommGroup G] [TopologicalSpace G] [T1Space G] [IsMulTorsionFree G] (f : Cl L S →ₜ* G) :
    Torus L S →ₜ* G where
  toMonoidHom := QuotientGroup.lift _ f.toMonoidHom (Subgroup.topologicalClosure_minimal _
    (fun _ h => (f.toMonoidHom.isOfFinOrder h).eq_one') ((isClosed_singleton (x := 1)).preimage f.continuous))
  continuous_toFun := continuous_quot_lift _ f.continuous

@[simp] theorem Torus.ofCl_toCl (g : L) : Torus.ofCl L S (toCl L S g) = toTorus L S g := rfl
@[simp] theorem Torus.map_toTorus (f : Cl L S →ₜ* Cl L' S') (g : L) :
    Torus.map f (toTorus L S g) = Torus.ofCl L' S' (f (toCl L S g)) := rfl
@[simp] theorem Torus.lift_toTorus {G : Type} [CommGroup G] [TopologicalSpace G] [T1Space G] [IsMulTorsionFree G]
    (f : Cl L S →ₜ* G) (g : L) : Torus.lift f (toTorus L S g) = f (toCl L S g) := rfl
theorem Torus.ofCl_surjective : Function.Surjective (Torus.ofCl L S) := Quot.mk_surjective
theorem toTorus_surjective : Function.Surjective (toTorus L S) := Torus.ofCl_surjective.comp Quot.mk_surjective

variable {G : Type} [CommGroup G] [TopologicalSpace G]

def unitsIn (π : L →ₜ* G) (Z : Set (Place p)) : Subgroup G := ⨆ w ∈ Z, (w.I.subgroupOf L).map π.toMonoidHom

def localIn (π : L →ₜ* G) (Z : Set (Place p)) : Subgroup G := ⨆ w ∈ Z, (w.D.subgroupOf L).map π.toMonoidHom
end

namespace Base
variable (B : Base p)

def F₀ : IntermediateField ℚ Qb := IntermediateField.adjoin ℚ {B.root}

instance : FiniteDimensional ℚ B.F₀ := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)

def E₀ : LimitField p := .ofField p B.F₀

def LimitFieldOfE : LimitField p := B.E.comap (toAbsoluteGalois p).toMonoidHom (toAbsoluteGalois p).continuous

class Over (L : Subgroup (𝔾 p)) : Prop where
  le_E : L ≤ B.LimitFieldOfE.toSubgroup
  le_E₀ : L ≤ B.E₀.toSubgroup

theorem Over.mono {B : Base p} {L L' : Subgroup (𝔾 p)} (h : B.Over L) (k : L' ≤ L) : B.Over L' := ⟨k.trans h.1, k.trans h.2⟩

open Classical in
def side (g : 𝔾 p) : Bool := g ∈ B.E₀

open Classical in
def sign (g : 𝔾 p) : ℤˣ := if g ∈ B.LimitFieldOfE then 1 else -1

def v₀ : QPlace :=
  @Classical.epsilon _ ((Ideal.exists_maximal AlgebraicIntegers₃).elim fun I h => ⟨⟨I, h⟩⟩) fun v => ∀ x : AlgebraicIntegers₃, x ∈ v.ideal ↔ ‖B.j x‖ < 1

def place (g : 𝔾 p) : Place p := g⁻¹ • Place.ofQ p B.v₀

def dec₀ : PadicAbsoluteGaloisGroup₂ p →ₜ* 𝔾 p := Classical.epsilon fun d => ∀ s, ∃ g : GQ, d s = ofAbsGaloisRat p g ∧ ∀ x, B.j (g x) = s (B.j x)

def dec (g : 𝔾 p) : PadicAbsoluteGaloisGroup₂ p →ₜ* 𝔾 p where
  toFun s := g⁻¹ * B.dec₀ s * g
  map_one' := by simp
  map_mul' a b := by simp [mul_assoc]
  continuous_toFun := by fun_prop

theorem dec_apply (g : 𝔾 p) (s : PadicAbsoluteGaloisGroup₂ p) : B.dec g s = g⁻¹ * B.dec₀ s * g := rfl

variable (L : LimitField p) (g : 𝔾 p)

def fld : PField p := IntermediateField.fixedField (L.toSubgroup.comap (B.dec g).toMonoidHom)

theorem fixingSubgroup_fld : (B.fld L g).fixingSubgroup = L.toSubgroup.comap (B.dec g).toMonoidHom :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨L.toSubgroup.comap (B.dec g).toMonoidHom, L.isClosed.preimage (B.dec g).continuous⟩

instance : FiniteDimensional ℚ_[p] (B.fld L g) :=
  (InfiniteGalois.isOpen_iff_finite _).1 (by rw [fixingSubgroup_fld]; exact L.isOpen.preimage (B.dec g).continuous)

theorem fld_mono {L L' : LimitField p} (h : L' ≤ L) (g : 𝔾 p) : B.fld L g ≤ B.fld L' g :=
  IntermediateField.fixedField_le (Subgroup.comap_mono h)

def loc : (B.fld L g).fixingSubgroup →ₜ* L.toSubgroup where
  toFun s := ⟨B.dec g s, (B.fixingSubgroup_fld L g).le s.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (B.dec g) a.1 b.1)
  continuous_toFun := ((B.dec g).continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem coe_loc (s) : (B.loc L g s : 𝔾 p) = B.dec g s := rfl

def PrimesAboveP : Type := DoubleCoset.Quotient (B.dec₀.toMonoidHom.range : Set (𝔾 p)) L.toSubgroup

def pr : B.PrimesAboveP L := DoubleCoset.mk B.dec₀.toMonoidHom.range L.toSubgroup g

instance : Finite (B.PrimesAboveP L) := .of_surjective (fun x : 𝔾 p ⧸ L.toSubgroup => B.pr L x.out) <| by
  rintro ⟨g⟩
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul L.toSubgroup g
  exact ⟨g, ((CompatibilityTheory.DoubleCoset.eq B.dec₀.toMonoidHom.range L.toSubgroup g _).2 ⟨1, one_mem _, h, h.2, by rw [e, one_mul]⟩).symm⟩
instance : Fintype (B.PrimesAboveP L) := .ofFinite _
instance : DecidableEq (B.PrimesAboveP L) := Classical.decEq _
instance : Nonempty (B.PrimesAboveP L) := ⟨B.pr L 1⟩

variable {B L} in
def PrimesAboveP.emb (v : B.PrimesAboveP L) : 𝔾 p := Classical.epsilon fun g => g ∈ B.E₀ ∧ B.pr L g = v

variable {B L} in
abbrev PrimesAboveP.K (v : B.PrimesAboveP L) : PField p := B.fld L v.emb

variable {L} {G A : Type} [CommGroup G] [TopologicalSpace G] [T1Space G]

def comp (π : L.toSubgroup →ₜ* G) : (B.fld L g)ˣ →ₜ* G := onUnits (π.comp (B.loc L g))

theorem comp_apply (π : L.toSubgroup →ₜ* G) (u) : B.comp g π u = π (B.loc L g (art _ u)) := rfl

variable [CommRing A] [TopologicalSpace A] [T2Space A] [Algebra (PadicAlgCl p) A]

def wt (χ : L.toSubgroup →ₜ* Aˣ) (g : 𝔾 p) : A := ArtinSoluble.L.wt (B.comp g χ) (B.fld L g).val

def PosOn (W : Basic) (t : Bool) (χ : L.toSubgroup →ₜ* Aˣ) (w : 𝔾 p → ℤ) : Prop :=
  ∀ g, B.side g = t → B.wt χ g = w g ∧ W.top < w g

structure IsHecke (χ : L.toSubgroup →ₜ* Aˣ) (k : Bool → ℤ) : Prop where
  wt_eq : ∀ g, B.wt χ g = k (B.side g)
  pow : ∃ n : ℕ, 0 < n ∧ ∃ ψ : B.E₀.toSubgroup →ₜ* Aˣ, (∀ x : B.E₀.toSubgroup, toAbsoluteGalois p x = 1 → ψ x = 1) ∧
    ∀ (x : L.toSubgroup) (h : x.1 ∈ B.E₀), χ x ^ n = ψ ⟨x, h⟩

structure Critical (W : Basic) (t : Bool) (χ : L.toSubgroup →ₜ* Aˣ) (k : Bool → ℤ) : Prop extends B.IsHecke χ k where
  pos : W.top < k t
  nonpos : k (!t) ≤ -W.top

def poly (W : Basic) (χ : L.toSubgroup →ₜ* Aˣ) : A := ∏ v : B.PrimesAboveP L, W.P p (B.comp v.emb χ)

open Filter Topology in
structure IsEll (l : B.LimitFieldOfE.toSubgroup →ₜ* Multiplicative ℚ_[p]) : Prop where
  unr : ∀ w ∉ pPlaces p, ∀ x : B.LimitFieldOfE.toSubgroup, x.1 ∈ w.I → l x = 1
  log : ∀ g (x : B.LimitFieldOfE.toSubgroup), x.1 ∈ (B.place g).I →
    Tendsto (fun n : ℕ => (((eps p x : ℤ_[p]) : ℚ_[p]) ^ n.factorial - 1) / n.factorial) atTop (𝓝 (B.sign g • (l x).toAdd))

open Classical in
def ell (x : 𝔾 p) : ℚ_[p] := if h : x ∈ B.LimitFieldOfE then (Classical.epsilon B.IsEll ⟨x, h⟩).toAdd else 0

def ellOn (π : L.toSubgroup →ₜ* G) : G →ₜ* Multiplicative ℚ_[p] := Classical.epsilon fun l => ∀ x, l (π x) = .ofAdd (B.ell x)

end Base
end ArtinSoluble.L
