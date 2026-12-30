import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Carriers
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.Lemmas
noncomputable section
open scoped Classical
open Function Matrix
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open PerfectRings PerfectRings.Meas
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞] [One 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [One 𝔟] [Fintype J] [DecidableEq J]

scoped instance : Module (ZMod p) (Meas (J → 𝔟) k) := (ZMod.algebra _ p).toModule
scoped instance : Module (ZMod p) (PseudoMeasure (J → 𝔟) k) := (ZMod.algebra _ p).toModule

theorem isSch {Y : Type} [TopologicalSpace Y] {O : Set Y} (f : SchwartzSubmodule₂ k k O) : IsSch f.1 := ⟨f.2.1.continuous, f.2.2.1⟩

def toSc {Y : Type} [TopologicalSpace Y] (φ : Y → k) : SchwartzSubmodule₂ k k (.univ : Set Y) :=
  if h : IsSch φ then ⟨φ, (IsLocallyConstant.iff_continuous φ).2 h.1, h.2, by simp⟩ else 0

theorem toSc_val {Y : Type} [TopologicalSpace Y] {φ : Y → k} (h : IsSch φ) : (toSc φ).1 = φ := by simp [toSc, h]
theorem toSc_eq {Y : Type} [TopologicalSpace Y] {φ : Y → k} (f : SchwartzSubmodule₂ k k .univ) (h : ∀ y, φ y = f.1 y) : toSc φ = f :=
  funext h ▸ Subtype.ext (toSc_val (isSch f))

def massPs : PseudoMeasure (J → 𝔟) k →ₗ[k] k := mass.toLinearMap ∘ₗ ps.toLinearMap.leftInverse

@[simp] theorem massPs_ps (m : Meas (J → 𝔟) k) : massPs (ps m) = mass m :=
  congrArg mass (LinearMap.leftInverse_apply_of_inj (f := (ps (U := J → 𝔟) (k := k)).toLinearMap) (LinearMap.ker_eq_bot.2 ps_injective) m)

@[simp] theorem massPs_alg (c : k) : massPs (algebraMap k (PseudoMeasure (J → 𝔟) k) c) = c := by rw [← ps.commutes, massPs_ps, AlgHom.commutes]; rfl

@[simp] theorem line_nil (y : 𝔟) : line 𝔟 (0 : J → E) y = 0 := funext fun _ => zero_smul E y
theorem line_plus (v w : J → E) (y : 𝔟) : line 𝔟 (v + w) y = line 𝔟 v y + line 𝔟 w y := funext fun _ => add_smul ..
theorem line_minus (v : J → E) (y : 𝔟) : line 𝔟 (-v) y = -line 𝔟 v y := funext fun _ => neg_smul ..

theorem affAct_apply {r : GL J E →* GL J E} (a : TwistedAffineMap r) (y) : affAct 𝔟 a y = line 𝔟 a.v 1 + mat 𝔟 (r a.γ).val y := rfl

theorem affAct_symm {r : GL J E →* GL J E} (a : TwistedAffineMap r) (y) : (affAct 𝔟 a).symm y = mat 𝔟 (r a.γ⁻¹).val (y - line 𝔟 a.v 1) := by
  rw [act_symm, affAct_apply, map_sub, mat_line, TwistedAffineMap.inv_v, line_minus, neg_add_eq_sub]; rfl

variable (E 𝔟 k J) in
@[ext] structure Sym where
  a : TwistedAffineMap (dual (E := E) (J := J))
  ξ : AddChar (J → 𝔟) k
  cont : Continuous ξ

attribute [fun_prop] Sym.cont

namespace Sym
instance instMul : Mul (Sym E 𝔟 k J) :=
  ⟨fun g h => ⟨g.a * h.a, g.ξ.compAddMonoidHom (mat 𝔟 h.a.γ.val) * h.ξ, (g.cont.comp (mat 𝔟 h.a.γ.val).continuous).mul h.cont⟩⟩
instance instOne : One (Sym E 𝔟 k J) := ⟨1, 1, continuous_const⟩
instance instInv : Inv (Sym E 𝔟 k J) :=
  ⟨fun g => ⟨g.a⁻¹, g.ξ⁻¹.compAddMonoidHom (mat 𝔟 g.a.γ⁻¹.val), g.cont.comp (mat 𝔟 g.a.γ⁻¹.val).continuous.neg⟩⟩
@[simp] theorem mul_a (g h : Sym E 𝔟 k J) : (g * h).a = g.a * h.a := rfl
@[simp] theorem mul_ξ (g h : Sym E 𝔟 k J) (l) : (g * h).ξ l = g.ξ (mat 𝔟 h.a.γ.val l) * h.ξ l := rfl
@[simp] theorem one_a : (1 : Sym E 𝔟 k J).a = 1 := rfl
@[simp] theorem one_ξ (l) : (1 : Sym E 𝔟 k J).ξ l = 1 := rfl
@[simp] theorem inv_a (g : Sym E 𝔟 k J) : g⁻¹.a = g.a⁻¹ := rfl
@[simp] theorem inv_ξ (g : Sym E 𝔟 k J) (l) : g⁻¹.ξ l = g.ξ (-mat 𝔟 g.a.γ⁻¹.val l) := rfl
instance instGroup : Group (Sym E 𝔟 k J) := .ofLeftAxioms (fun _ _ _ => Sym.ext (mul_assoc ..) (by ext; simp [mat_mat, mul_assoc]))
  (fun _ => Sym.ext (one_mul _) (by ext; simp)) fun _ => Sym.ext (inv_mul_cancel _) (by ext; simp [mat_mat, ← AddChar.map_add_eq_mul])

@[simps] def aff : Sym E 𝔟 k J →* TwistedAffineMap (dual (E := E) (J := J)) := ⟨⟨a, rfl⟩, fun _ _ => rfl⟩
@[simps] def lin : Sym E 𝔟 k J →* GL J E := ⟨⟨(·.a.γ), rfl⟩, fun _ _ => rfl⟩
@[simps] def ofAff : TwistedAffineMap (dual (E := E) (J := J)) →* Sym E 𝔟 k J := ⟨⟨(⟨·, 1, continuous_const⟩), rfl⟩, fun _ _ => Sym.ext rfl (by ext; simp)⟩
@[simps!] def ofGeneralLinear : GL J E →* Sym E 𝔟 k J := ofAff.comp ⟨⟨(⟨0, ·⟩), rfl⟩, fun _ _ => by ext1 <;> simp⟩

def measureAlgHom (g : Sym E 𝔟 k J) : Meas (J → 𝔟) k →ₐ[k] Meas (J → 𝔟) k := (Meas.map (mat 𝔟 g.a.γ.val)).comp (twist g.ξ g.cont)

def aut : Sym E 𝔟 k J →* PseudoMeasure (J → 𝔟) k →ₐ[k] PseudoMeasure (J → 𝔟) k where
  toFun g := (glPs g.a.γ).comp (PseudoMeasure.twist g.ξ g.cont)
  map_one' := PseudoMeasure.hom_ext fun m => by simp only [AlgHom.comp_apply, glPs, PseudoMeasure.twist_ps, PseudoMeasure.map_ps]; exact congrArg ps (by ext; meas [])
  map_mul' g h := PseudoMeasure.hom_ext fun m => by
    simp only [AlgHom.comp_apply, AlgHom.mul_apply, glPs, PseudoMeasure.twist_ps, PseudoMeasure.map_ps]; exact congrArg ps (by ext; meas [mat_mat, mul_assoc])

theorem aut_ps (g : Sym E 𝔟 k J) (m) : aut g (ps m) = ps (measureAlgHom g m) := by simp [aut, glPs, measureAlgHom]

theorem aut_gl {g : Sym E 𝔟 k J} (h : g.ξ = 1) : aut g = glPs g.a.γ := PseudoMeasure.hom_ext fun m => by
  rw [aut_ps, glPs, PseudoMeasure.map_ps]; exact congrArg ps (by ext; meas [measureAlgHom, h])

theorem aut_twist {g : Sym E 𝔟 k J} (h : g.a.γ = 1) : aut g = PseudoMeasure.twist g.ξ g.cont := PseudoMeasure.hom_ext fun m => by
  rw [aut_ps, PseudoMeasure.twist_ps]; exact congrArg ps (by ext; meas [measureAlgHom, h])

@[simp] theorem ne (g : Sym E 𝔟 k J) (l) : g.ξ l ≠ 0 := (g.ξ.val_isUnit l).ne_zero
end Sym

variable (E 𝔟 k J) in
@[ext] structure Heis where
  g : Sym E 𝔟 k J
  u : J → E
  w : J → E
  c : kˣ

namespace Heis
instance instMul : Mul (Heis E 𝔟 k J) :=
  ⟨fun a b => ⟨a.g * b.g, a.u + a.g.a.γ.val *ᵥ b.u, a.w + a.g.a.γ.val *ᵥ b.w, a.c * b.c * .mk0 _ (a.g.ne (line 𝔟 b.u 1))⟩⟩
instance instOne : One (Heis E 𝔟 k J) := ⟨1, 0, 0, 1⟩
instance instInv : Inv (Heis E 𝔟 k J) :=
  ⟨fun a => ⟨a.g⁻¹, -(a.g.a.γ⁻¹.val *ᵥ a.u), -(a.g.a.γ⁻¹.val *ᵥ a.w), (a.c * .mk0 _ (a.g⁻¹.ne (line 𝔟 a.u 1)))⁻¹⟩⟩
@[simp] theorem mul_g (a b : Heis E 𝔟 k J) : (a * b).g = a.g * b.g := rfl
@[simp] theorem mul_u (a b : Heis E 𝔟 k J) : (a * b).u = a.u + a.g.a.γ.val *ᵥ b.u := rfl
@[simp] theorem mul_w (a b : Heis E 𝔟 k J) : (a * b).w = a.w + a.g.a.γ.val *ᵥ b.w := rfl
@[simp] theorem mul_c (a b : Heis E 𝔟 k J) : (a * b).c = a.c * b.c * .mk0 _ (a.g.ne (line 𝔟 b.u 1)) := rfl
@[simp] theorem one_g : (1 : Heis E 𝔟 k J).g = 1 := rfl
@[simp] theorem one_u : (1 : Heis E 𝔟 k J).u = 0 := rfl
@[simp] theorem one_w : (1 : Heis E 𝔟 k J).w = 0 := rfl
@[simp] theorem one_c : (1 : Heis E 𝔟 k J).c = 1 := rfl
instance instGroup : Group (Heis E 𝔟 k J) := .ofLeftAxioms (fun _ _ _ => Heis.ext (mul_assoc ..) (by simp [mulVec_add, add_assoc]) (by simp [mulVec_add, add_assoc])
  (by ext; simp [mat_line, line_plus, AddChar.map_add_eq_mul]; ring)) (fun _ => by ext1 <;> simp)
  fun _ => Heis.ext (inv_mul_cancel _) (neg_add_cancel _) (neg_add_cancel _) ((mul_assoc ..).trans (inv_mul_cancel _))

@[simps] def sym : Heis E 𝔟 k J →* Sym E 𝔟 k J := ⟨⟨g, rfl⟩, fun _ _ => rfl⟩
@[simps] def lin : Heis E 𝔟 k J →* GL J E := ⟨⟨(·.g.a.γ), rfl⟩, fun _ _ => rfl⟩
def heisenbergToAffineFst : Heis E 𝔟 k J →* TwistedAffineMap (.id (GL J E)) := ⟨⟨fun a => ⟨a.u, a.g.a.γ⟩, rfl⟩, fun _ _ => rfl⟩
def heisenbergToAffineSnd : Heis E 𝔟 k J →* TwistedAffineMap (.id (GL J E)) := ⟨⟨fun a => ⟨a.w, a.g.a.γ⟩, rfl⟩, fun _ _ => rfl⟩
def diag : Heis E 𝔟 k J →* Heis E 𝔟 k J := ⟨⟨fun a => ⟨a.g, a.u, a.u, a.c⟩, rfl⟩, fun _ _ => rfl⟩
def ofSym : Sym E 𝔟 k J →* Heis E 𝔟 k J := ⟨⟨(⟨·, 0, 0, 1⟩), rfl⟩, fun _ _ => by ext1 <;> simp⟩

@[simp] theorem heisenbergToAffineFst_eq (a : Heis E 𝔟 k J) : (heisenbergToAffineFst a).v = a.u ∧ (heisenbergToAffineFst a).γ = a.g.a.γ := ⟨rfl, rfl⟩
@[simp] theorem heisenbergToAffineSnd_eq (a : Heis E 𝔟 k J) : (heisenbergToAffineSnd a).v = a.w ∧ (heisenbergToAffineSnd a).γ = a.g.a.γ := ⟨rfl, rfl⟩
@[simp] theorem diag_eq (a : Heis E 𝔟 k J) : diag a = ⟨a.g, a.u, a.u, a.c⟩ := rfl
@[simp] theorem ofSym_eq (g : Sym E 𝔟 k J) : ofSym g = ⟨g, 0, 0, 1⟩ := rfl

theorem comm {a b : Heis E 𝔟 k J} (ha : a.g = 1) (hb : b.g = 1) : a * b = b * a := by ext1 <;> simp [ha, hb, add_comm, mul_comm]
end Heis

def psRep : Representation k (Heis E 𝔟 k J) (PseudoMeasure (J → 𝔟) k) where
  toFun a := .mulLeft k (ps (a.c.1 • δ k (line 𝔟 a.u 1))) ∘ₗ (Sym.aut a.g).toLinearMap
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [Sym.aut_ps, Sym.measureAlgHom, mat_line, line_plus, δ_add, smul_smul, mul_assoc]; congr 1; ring

theorem psRep_apply (a : Heis E 𝔟 k J) (y) : psRep a y = ps (a.c.1 • δ k (line 𝔟 a.u 1)) * Sym.aut a.g y := rfl

def measRep : Representation k (Heis E 𝔟 k J) (Meas (J → 𝔟) k) :=
  let f (a : Heis E 𝔟 k J) := .mulLeft k (a.c.1 • δ k (line 𝔟 a.u 1)) ∘ₗ a.g.measureAlgHom.toLinearMap
  have this (a m) : ps (f a m) = psRep a (ps m) := by rw [psRep_apply, Sym.aut_ps, ← map_mul]; rfl
  ⟨⟨f, LinearMap.ext fun _ => ps_injective (by simp [this])⟩, fun _ _ => LinearMap.ext fun _ => ps_injective (by simp [this])⟩

theorem measRep_eq (a : Heis E 𝔟 k J) (m) : measRep a m = (a.c.1 • δ k (line 𝔟 a.u 1)) * a.g.measureAlgHom m := rfl

theorem measRep_apply (a : Heis E 𝔟 k J) (m) {ψ} (h : Continuous ψ) : measRep a m ψ = a.c * m fun l => ψ (affAct 𝔟 (Heis.heisenbergToAffineFst a) l) * a.g.ξ l := by
  meas [measRep_eq, Sym.measureAlgHom, affAct_apply, add_comm]

def heisRep : Representation k (Heis E 𝔟 k J) (SchwartzSubmodule₂ k k (.univ : Set (J → 𝔟))) :=
  mulRep ((affAct 𝔟).comp Heis.heisenbergToAffineFst) (fun (a : Heis E 𝔟 k J) l => a.c.1 * a.g.ξ l) (fun _ => (IsLocallyConstant.iff_continuous _).2 (by fun_prop)) (by simp)
    (fun _ _ _ => by simp [affAct_apply, AddChar.map_add_eq_mul]; ring) _ fun _ _ => id

theorem heisRep_apply (a : Heis E 𝔟 k J) (f l) :
    (heisRep a f).1 l = a.c * a.g.ξ ((affAct 𝔟 (Heis.heisenbergToAffineFst a)).symm l) * f.1 ((affAct 𝔟 (Heis.heisenbergToAffineFst a)).symm l) := rfl

def vecAct : GL J E →* Equiv.Perm (Vec E J) :=
  let f (γ : GL J E) (v : Vec E J) : Vec E J := ⟨γ.val *ᵥ v.1, fun h => v.2 (mulVec_injective_of_isUnit γ.isUnit (h.trans (mulVec_zero _).symm))⟩
  .mk' (fun γ => ⟨f γ, f γ⁻¹, fun _ => by simp [f], fun _ => by simp [f]⟩) fun _ _ => Equiv.ext fun _ => Subtype.ext (mulVec_mulVec ..).symm

theorem image_vec {γ : GL J E} {S T} (h : Set.MapsTo (vecAct γ) S T) : γ.val.mulVec '' (Subtype.val '' S) ⊆ Subtype.val '' T := by
  rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩; exact ⟨_, h m, rfl⟩

def ofCube {A : Type} [CommRing A] [Algebra k A] (X : Set (J → E) → Subalgebra k A) (S : Set (Vec E J)) : Submodule k A := (X (Subtype.val '' S)).toSubmodule

theorem cech_eq {A G : Type} [CommRing A] [Algebra k A] (X : Set (J → E) → Subalgebra k A) :
    cech X (fun x : G × Vec E J => x.2.1) = fun s => (ofCube X (lab s) : Set A) :=
  funext fun s => congrArg (fun S => (X S : Set A)) (Set.image_comp Subtype.val Prod.snd {x | x ∈ s})

theorem span_vec (G : Type) [One G] : Submodule.span E (.range fun x : G × Vec E J => x.2.1) = ⊤ :=
  Submodule.eq_top_iff'.2 fun v => if h : v = 0 then by simp [h] else Submodule.subset_span ⟨(1, ⟨v, h⟩), rfl⟩

theorem ps_lam (m : Meas (J → 𝔟) k) (S : Set (J → E)) : ps m ∈ Lam 𝔟 k S := Algebra.mem_sup_left (ps_mem m)

variable (𝔟) in
abbrev cube (ω : GL J E →* k) : CarrierData k (Heis E 𝔟 k J) (Option (Vec E J)) (SchwartzSubmodule₂ k k (.univ : Set (J → 𝔟))) (PseudoMeasure (J → 𝔟) k) :=
  ⟨optAct (vecAct.comp Heis.lin), heisRep, tws (ω.comp Heis.lin) psRep, opt ⊥ (ofCube (Lam 𝔟 k)), Sends.opt .bot .bot fun a _ _ l _ m =>
    (Lam 𝔟 k _).smul_mem ((Lam 𝔟 k _).mul_mem (ps_lam _ _) (lam_mono (image_vec l) (lam_gl a.g.a.γ (lam_twist _ a.g.cont m)))) _⟩

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
