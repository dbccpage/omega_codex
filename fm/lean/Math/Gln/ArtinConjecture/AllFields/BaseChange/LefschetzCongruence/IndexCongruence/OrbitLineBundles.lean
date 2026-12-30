import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.IndexCongruence.HopfBundle
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.GysinSequence
noncomputable section
namespace ArtinAllFields.ComplexKTheory.IndexCongruence
open Matrix

structure Act (H Y : Type) [Group H] [TopologicalSpace H] [TopologicalSpace Y] where
  act : H → Y → Y
  one : ∀ y, act 1 y = y
  mul : ∀ g h y, act g (act h y) = act (g * h) y
  cont : Continuous fun x : H × Y => act x.1 x.2

attribute [simp] Act.one Act.mul

namespace Act
variable {H H' Y Y' Z ι : Type} [Group H] [TopologicalSpace H] [TopologicalSpace Y] [Group H'] [TopologicalSpace H']
  [TopologicalSpace Y'] [TopologicalSpace Z] [Fintype ι] (a' : Act H' Y') (a : Act H Y)

def setoid : Setoid Y := ⟨fun y y' => ∃ h, a.act h y = y', fun y => ⟨1, a.one y⟩, fun ⟨h, e⟩ => ⟨h⁻¹, by simp [← e]⟩,
  fun ⟨h, e⟩ ⟨g, e'⟩ => ⟨g * h, by simp [← e', ← e]⟩⟩

def Orb := Quotient a.setoid
instance : TopologicalSpace a.Orb := inferInstanceAs (TopologicalSpace (Quotient _))

def π : C(Y, a.Orb) := ⟨Quotient.mk _, continuous_quot_mk⟩
theorem surj : Function.Surjective a.π := Quotient.mk_surjective
theorem π_eq {y y' : Y} : a.π y = a.π y' ↔ ∃ h, a.act h y = y' := Quotient.eq (r := a.setoid)
@[simp] theorem π_act (h : H) (y : Y) : a.π (a.act h y) = a.π y := (a.π_eq.2 ⟨h, rfl⟩).symm
theorem ext {f g : C(a.Orb, Z)} (h : ∀ y, f (a.π y) = g (a.π y)) : f = g := ContinuousMap.ext (a.surj.forall.2 h)

def lift (F : Y → Z) (hF : Continuous F) (h : ∀ h y, F (a.act h y) = F y) : C(a.Orb, Z) :=
  ⟨Quotient.lift (s := a.setoid) F fun y _ ⟨g, e⟩ => e ▸ (h g y).symm, hF.quotient_lift _⟩

instance [CompactSpace Y] : CompactSpace a.Orb := a.surj.compactSpace a.π.continuous

instance [CompactSpace H] [CompactSpace Y] [T2Space Y] : T2Space a.Orb := by
  refine (t2Space_iff_of_isOpenQuotientMap ⟨a.surj, a.π.continuous, fun U hU => ?_⟩).2 ?_
  · show IsOpen (a.π ⁻¹' (a.π '' U))
    convert isOpen_iUnion fun h => hU.preimage (a.cont.comp (.prodMk_right h)) using 1
    ext y; simp [eq_comm (b := a.π y), a.π_eq (y := y)]
  · convert (isCompact_range (continuous_snd.prodMk a.cont)).isClosed using 1
    ext ⟨y, y'⟩; simp [a.π_eq]

structure Hom where
  F : Y' → Y
  φ : H' → H
  comm : ∀ h y, F (a'.act h y) = a.act (φ h) (F y)
  cont : Continuous F

def IsFrame (χ : H → Circle) (v : C(Y, Sph ι)) : Prop := ∀ h y, (v (a.act h y)).1 = (χ h : ℂ) • (v y).1

def Has (χ : H → Circle) : Prop := ∃ (ι : Type) (_ : Fintype ι) (v : C(Y, Sph ι)), a.IsFrame χ v

variable {a a'} {χ ψ : H → Circle} {v : C(Y, Sph ι)}

def Hom.map (f : Hom a' a) : C(a'.Orb, a.Orb) := a'.lift (fun y => a.π (f.F y)) (a.π.2.comp f.cont) (by simp [f.comm])

def IsFrame.map (h : a.IsFrame χ v) : C(a.Orb, ComplexProjectiveSpace ι) :=
  a.lift (fun y => proj (v y)) (by fun_prop) fun g y => (proj_eq_iff.2 ⟨_, h g y⟩).symm

variable (a χ) in
theorem exists_line : ∃ q : K a.Orb, ∀ (ι : Type) [Fintype ι] (v : C(Y, Sph ι)) (h : a.IsFrame χ v), q = ln h.map := by
  by_cases h : a.Has χ
  swap; · exact ⟨0, fun ι _ v hv => (h ⟨ι, _, v, hv⟩).elim⟩
  obtain ⟨κ, _, w, hw⟩ := h
  exact ⟨ln hw.map, fun ι _ v hv => ln_eq_ln_of_vecMulVec (a.lift (fun y => vecMulVec (w y).1 (star (v y).1)) (by fun_prop) fun h y => by
    simp [hv h y, hw h y, conj_circle]) (a.surj.forall.2 fun y => ⟨w y, v y, 1, one_ne_zero, rfl, rfl, (one_smul _ _).symm⟩)⟩

variable (a χ) in
def line : K a.Orb := (a.exists_line χ).choose

theorem IsFrame.line (h : a.IsFrame χ v) : a.line χ = ln h.map := (a.exists_line χ).choose_spec ι v h

theorem IsFrame.comap (h : a.IsFrame χ v) (f : Hom a' a) : a'.IsFrame (fun g => χ (f.φ g)) (v.comp ⟨f.F, f.cont⟩) :=
  fun g y => by simp [f.comm, h _ _]

theorem Has.comap (h : a.Has χ) (f : Hom a' a) : a'.Has fun g => χ (f.φ g) := let ⟨_, _, _, h⟩ := h; ⟨_, _, _, h.comap f⟩

theorem Has.pull_line (h : a.Has χ) (f : Hom a' a) : pull f.map (a.line χ) = a'.line fun g => χ (f.φ g) := by
  obtain ⟨_, _, _, h⟩ := h
  rw [h.line, (h.comap f).line, pull_lineBundleClass]
  exact congrArg ln (a'.ext fun _ => rfl)

theorem Has.pull_eq_one (h : a.Has χ) (σ : Y → ℂ) (hc : Continuous σ) (hσ : ∀ g y, σ (a.act g y) = χ g * σ y) (f : C(Z, a.Orb))
    (hf : ∀ z y, f z = a.π y → σ y ≠ 0) : pull f (a.line χ) = 1 := by
  obtain ⟨_, _, v, h⟩ := h
  rw [h.line, pull_lineBundleClass]
  refine ln_eq_one_of_section ((a.lift (fun y => star (σ y) • (v y).1) (by fun_prop) fun g y => by
    simp [hσ, h g y, conj_circle, smul_smul, mul_right_comm _ _ (χ g : ℂ)]).comp f) fun z => ?_
  obtain ⟨y, hy⟩ := a.surj (f z)
  simp only [ContinuousMap.comp_apply, ← hy]
  exact ⟨v y, _, star_ne_zero.2 (hf z y hy.symm), rfl, rfl⟩

theorem has_one : a.Has 1 := ⟨_, _, .const _ IndexCongruence.one, fun _ _ => by simp⟩

theorem line_one : a.line 1 = 1 := by
  simpa using (has_one (a := a)).pull_eq_one 1 continuous_const (by simp) (.id _) (by simp)

theorem Has.inv (h : a.Has χ) : a.Has χ⁻¹ := by
  obtain ⟨ι, _, v, h⟩ := h
  exact ⟨ι, ‹_›, ⟨fun y => ⟨star (v y).1, by rw [star_star, dotProduct_comm, (v y).2]⟩, by fun_prop⟩,
    fun g y => by simp [h g y, conj_circle]⟩

theorem cont_coord (v : C(Y, Sph ι)) (i : ι) : Continuous fun y => (v y).1 i := (continuous_apply i).comp v.2.subtype_val

theorem Has.mul (h : a.Has χ) (h' : a.Has ψ) : a.Has (χ * ψ) ∧ a.line (χ * ψ) = a.line χ * a.line ψ := by
  obtain ⟨ι, _, v, h⟩ := h
  obtain ⟨κ, _, w, h'⟩ := h'
  have : a.IsFrame (χ * ψ) ⟨fun y => tens (v y) fun _ => w y,
      (continuous_pi fun i : ι × κ => (cont_coord v i.1).mul (cont_coord w i.2)).subtype_mk _⟩ := fun g y => by
    ext i; simp [tens, h g y, h' g y]; ring
  refine ⟨⟨_, _, _, this⟩, ?_⟩
  rw [this.line, h.line, h'.line, ← ln_segre_eq_mul]
  exact congrArg ln (a.ext fun y => (segre_proj _ _).symm)

theorem Has.pow (h : a.Has χ) (n : ℕ) : a.Has (χ ^ n) ∧ a.line (χ ^ n) = a.line χ ^ n := by
  induction n with
  | zero => simp [has_one, line_one]
  | succ n ih => simpa only [pow_succ, ih.2] using ih.1.mul h

variable [CompactSpace H] [CompactSpace Y] [T2Space Y]

theorem Has.gysin (h : a.Has χ) : ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (ρ : C(Circle × Y, S)) (g : C(S, a.Orb)),
    Function.Surjective ρ ∧ (∀ s, g (ρ s) = a.π s.2) ∧ (∀ s s', ρ s = ρ s' ↔ ∃ h, (χ h * s.1, a.act h s.2) = s') ∧
      ∀ ξ, pull g ξ = 0 → a.line χ - 1 ∣ ξ := by
  obtain ⟨ι, _, v, h⟩ := h
  rw [h.line]
  refine ⟨{s : a.Orb × (ι → ℂ) // (h.map s.1).1 = vecMulVec s.2 (star s.2)}, inferInstance, inferInstance,
    ⟨fun s => ⟨(a.π s.2, ((s.1⁻¹ : Circle) : ℂ) • (v s.2).1), (proj_val (v s.2)).trans (by simp [conj_circle])⟩, by fun_prop⟩,
    ⟨fun s => s.1.1, by fun_prop⟩, ?_, fun _ => rfl, ?_, ComplexKTheory.gysin h.map⟩
  · rintro ⟨⟨x, w⟩, hw⟩
    obtain ⟨y, rfl⟩ := a.surj x
    have : star w ⬝ᵥ w = 1 := by rw [dotProduct_comm, ← trace_vecMulVec, ← hw]; exact (h.map _).2.2.2
    obtain ⟨t, ht⟩ := (proj_eq_iff (v := v y) (w := ⟨w, this⟩)).1 (Subtype.ext hw)
    exact ⟨(t⁻¹, y), by simp [← ht]⟩
  · rintro ⟨u, y⟩ ⟨u', y'⟩
    refine Subtype.ext_iff.trans (Prod.mk_inj.trans ?_)
    simp only [Prod.mk.injEq, a.π_eq, ← exists_and_right]
    refine exists_congr fun g => and_comm.trans (and_congr_left ?_)
    rintro rfl
    rw [h, smul_smul, (smul_left_injective ℂ (v y).ne_zero).eq_iff, ← Circle.coe_mul, Circle.coe_inj, eq_inv_mul_iff_mul_eq,
      mul_inv_eq_iff_eq_mul, eq_comm]

theorem Has.dvd_sub (h : a.Has χ) (f₀ f₁ : C(a.Orb, Z)) (F : unitInterval × Circle × Y → Z) (hc : Continuous F)
    (hF : ∀ t u y g, F (t, u, y) = F (t, χ g * u, a.act g y)) (h₀ : ∀ s, F (0, s) = f₀ (a.π s.2))
    (h₁ : ∀ s, F (1, s) = f₁ (a.π s.2)) (ξ : K Z) : a.line χ - 1 ∣ pull f₀ ξ - pull f₁ ξ := by
  obtain ⟨S, _, _, ρ, g, hs, hg, hρ, hd⟩ := h.gysin
  have := hs.compactSpace ρ.2
  obtain ⟨f, hf⟩ := descend (continuous_id.prodMap ρ.continuous) (Function.surjective_id.prodMap hs) F hc (by
    rintro ⟨t, s⟩ ⟨t', s'⟩ e
    obtain ⟨rfl : t = t', e'⟩ := Prod.mk.inj e
    obtain ⟨g, rfl⟩ := (hρ s s').1 e'
    exact hF _ _ _ _)
  apply hd
  rw [map_sub, pull_pull, pull_pull, pull_homotopic (g := f₁.comp g), sub_self]
  exact ⟨⟨f, hs.forall.2 fun s => (hf (0, s)).trans (by simp [h₀, hg]), hs.forall.2 fun s => (hf (1, s)).trans (by simp [h₁, hg])⟩⟩

end Act
end ArtinAllFields.ComplexKTheory.IndexCongruence
