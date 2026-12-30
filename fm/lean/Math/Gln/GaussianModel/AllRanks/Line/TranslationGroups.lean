import Gln.GaussianModel.MaassForms.Curve.Level

noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Filter Topology Function

class Translates (G : HaarGroup) (A : Type) [AddCommGroup A] [MulAction G A] : Prop where
  smul_eq (g : G) (x : A) : g • x = g • (0 : A) + x
  injective : Injective fun g : G => g • (0 : A)

class Divisible (G : HaarGroup) : Prop where
  out {m : ℤ} : m ≠ 0 → ∃ e : G ≃ₜ* G, MeasurePreserving e ∧ ∀ g, e g = g ^ m

namespace Translates
variable {G : HaarGroup} {A : Type} [AddCommGroup A] [MulAction G A] [Translates G A]

theorem smul_add (g : G) (x y : A) : g • (x + y) = g • x + y := by rw [smul_eq, smul_eq g x, add_assoc]

theorem mul_smul_zero (g h : G) : (g * h) • (0 : A) = g • 0 + h • 0 := by rw [mul_smul, smul_eq]

variable (G A) in
def hom : G →* Multiplicative A := .mk' (fun g => .ofAdd (g • (0 : A))) (mul_smul_zero (A := A))

theorem inv_zero (g : G) : g⁻¹ • (0 : A) = -(g • 0) := map_inv (hom G A) g
theorem zpow_zero (g : G) (m : ℤ) : g ^ m • (0 : A) = m • g • (0 : A) := map_zpow (hom G A) g m

theorem smul_injective (x : A) : Injective fun g : G => g • x := fun g h e =>
  injective (A := A) (add_right_cancel ((smul_eq g x).symm.trans (e.trans (smul_eq h x))))

variable (A) in
include A in
theorem comm (g h : G) : g * h = h * g := injective (A := A) (by simp only [mul_smul_zero, add_comm])

instance : LocallyFree G A := ⟨.of_forall fun g x h => smul_injective x (by simpa using h)⟩

@[simp] theorem about_smul (ψ : Profile G) (g : G) (x : A) : ψ.about x (g • x) = ψ g :=
  Divisor.about_eq_single fun _ _ e => smul_injective x e

end Translates

variable {G : HaarGroup} {P : Type} [MulAction G P]

theorem points_of_injective [NoncompactSpace G] [Nonempty P] (h : ∀ x : P, Injective fun g : G => g • x) : Points G P where
  free := .of_forall fun g x e => h x (by simpa using e)
  nonempty := ‹_›
  unbounded x := frequently_orbit_iff.2 fun _ c => ((Set.ne_univ_iff_exists_notMem _).1 c.ne_univ).imp fun _ n _ m e => n (h x e ▸ m)

variable (G P) in
theorem noncompact_of_points [Points G P] : NoncompactSpace G := ⟨fun c => (Points.nonempty G (P := P)).elim fun x =>
  let ⟨g, h⟩ := frequently_orbit_iff.1 (Points.unbounded (G := G) x) _ c; h g trivial rfl⟩

instance instPointsCarrierOfNoncompactSpace [NoncompactSpace G] : Points G G := points_of_injective mul_left_injective

instance (priority := 50) {A : Type} [AddCommGroup A] [MulAction G A] [Translates G A] [NoncompactSpace G] : Points G A :=
  points_of_injective Translates.smul_injective

section
variable (V : Type) [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SecondCountableTopology V] [T2Space V]
  [MeasureSpace V] [BorelSpace V] [(volume : Measure V).IsAddHaarMeasure]

local instance shiftMeasure : MeasureSpace (Multiplicative V) := (inferInstance : MeasureSpace V)

def Shift : HaarGroup :=
  { carrier := Multiplicative V
    locallyCompact := inferInstanceAs (LocallyCompactSpace V)
    secondCountable := inferInstanceAs (SecondCountableTopology V)
    t2 := inferInstanceAs (T2Space V)
    borel := inferInstanceAs (BorelSpace V)
    haar :=
      { lt_top_of_isCompact := (inferInstance : IsFiniteMeasureOnCompacts (volume : Measure V)).1
        map_mul_left_eq_self := map_add_left_eq_self (volume : Measure V)
        open_pos := (inferInstance : (volume : Measure V).IsOpenPosMeasure).1 }
    right := ⟨map_add_right_eq_self (volume : Measure V)⟩ }

instance : MulAction (Shift V) V := Monoid.toMulAction (Shift V)
instance [NoncompactSpace V] : NoncompactSpace (Shift V) := ‹NoncompactSpace V›

variable {V}

def shift : V ≃ₜ Shift V := .refl _

@[simp] theorem shift_smul (u x : V) : shift u • x = u + x := rfl
@[simp] theorem shift_zero : shift (0 : V) = 1 := rfl
@[simp] theorem shift_mul (u x : V) : shift u * shift x = shift (u + x) := rfl
@[simp] theorem shift_inv (u : V) : (shift u)⁻¹ = shift (-u) := rfl
@[simp] theorem shift_zpow (u : V) (m : ℤ) : shift u ^ m = shift (m • u) := rfl

theorem integral_shift (f : Shift V → ℝ) : ∫ u, f (shift u) = ∫ g, f g := rfl

instance : Translates (Shift V) V := ⟨fun g x => congrArg (· + x) (add_zero (shift.symm g)).symm, add_left_injective (0 : V)⟩
instance : PointTopology (Shift V) V := inferInstanceAs (PointTopology (Shift V) (Shift V))

@[simp] theorem about_shift (ψ : Profile (Shift V)) (x y : V) : ψ.about x y = ψ (shift (y - x)) := by
  simpa using Translates.about_smul ψ (shift (y - x)) x

theorem mass_shift (E : Divisor (Shift V) V) : E.mass = ∫ x, E x := Divisor.mass_eq_integral (G := Shift V) E

theorem divisible_shift [Module ℚ V] [ContinuousConstSMul ℚ V] (h : ∀ m : ℤ, m ≠ 0 → MeasurePreserving fun x : V => m • x) : Divisible (Shift V) :=
  ⟨fun {m} n => by
    let e : V ≃ₜ V := .smulOfNeZero (m : ℚ) (by simpa)
    have k : ⇑e = fun x => m • x := funext (Int.cast_smul_eq_zsmul ℚ m)
    exact ⟨⟨⟨e.toEquiv, smul_add (m : ℚ) (A := V)⟩, e.continuous, e.symm.continuous⟩, show MeasurePreserving e from k ▸ h m n, congrFun k⟩⟩

end

section
variable (S : Type) [AddCommGroup S] [Countable S]

def Steps : HaarGroup :=
  letI : TopologicalSpace S := ⊥
  haveI : DiscreteTopology S := ⟨rfl⟩
  letI : MeasurableSpace S := ⊤
  letI : MeasureSpace S := ⟨.count⟩
  haveI : (volume : Measure S).IsAddHaarMeasure :=
    { lt_top_of_isCompact := fun _ c => Measure.count_apply_lt_top.2 c.finite_of_discrete
      map_add_left_eq_self := map_add_left_eq_self (.count : Measure S)
      open_pos := fun _ _ n => Measure.count_ne_zero n }
  Shift S

instance : MulAction (Steps S) S := Monoid.toMulAction (Steps S)
instance : DiscreteTopology (Steps S) := ⟨rfl⟩
instance [Infinite S] : NoncompactSpace (Steps S) := ⟨fun c => Set.infinite_univ (α := S) c.finite_of_discrete⟩
instance : Translates (Steps S) S := ⟨fun (g : S) x => congrArg (· + x) (add_zero g).symm, add_left_injective (0 : S)⟩

variable {S}

def step : S ≃ Steps S := .refl S

@[simp] theorem step_smul (u x : S) : step u • x = u + x := rfl
@[simp] theorem step_zero : step (0 : S) = 1 := rfl

@[simp] theorem about_step (ψ : Profile (Steps S)) (x y : S) : ψ.about x y = ψ (step (y - x)) := by
  simpa using Translates.about_smul ψ (step (y - x)) x

theorem finite_support_step (E : Divisor (Steps S) S) : (support E).Finite :=
  (Divisor.hasCompactSupport (G := Steps S) E).finite_of_discrete.subset (subset_tsupport (X := Steps S) E)

theorem mass_step (E : Divisor (Steps S) S) {s : Finset S} (h : ∀ x ∉ s, E x = 0) : E.mass = ∑ x ∈ s, E x :=
  (Divisor.mass_eq_integral (G := Steps S) E).trans <| by
    let : MeasurableSpace S := ⊤
    have i : Integrable (fun x : S => E x) .count := Divisor.integrable (G := Steps S) E
    change ∫ x : S, E x ∂.count = _
    rw [integral_countable i, tsum_eq_sum (s := s) fun x n => by simp [h x n]]; simp

end

def Offsets (B : Type) := B

section
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [MulAction G A]

instance : AddCommGroup (Offsets B) := ‹AddCommGroup B›
instance [Module ℚ B] : Module ℚ (Offsets B) := ‹Module ℚ B›
instance : MulAction G (Offsets B) := { smul _ b := b, one_smul _ := rfl, mul_smul _ _ _ := rfl }

def toOffsets : B ≃+ Offsets B := .refl B

@[simp] theorem Offsets.smul_eq {B : Type} (g : G) (b : Offsets B) : g • b = b := rfl

instance [Translates G A] : Translates G (A × Offsets B) :=
  ⟨fun g x => Prod.ext (Translates.smul_eq g x.1) (zero_add x.2).symm, fun _ _ e => Translates.injective (congrArg Prod.fst e)⟩

end

def _root_.Maass.Divisor.image (ψ : Profile G) (e : G ≃ₜ* G) : Profile G := (HaarGroup.Level.ofEquiv e.symm 1 one_pos).profile ψ

@[simp] theorem _root_.Maass.Divisor.image_apply (ψ : Profile G) (e : G ≃ₜ* G) (g) : ψ.image e g = ψ (e.symm g) := by simp [Divisor.image]

theorem scale_symm {e : G ≃ₜ* G} (h : MeasurePreserving e) : (HaarGroup.Level.ofEquiv e.symm 1 one_pos).scale = 1 :=
  HaarGroup.Level.scale_ofEquiv _ _ _ (h.symm e.toHomeomorph.toMeasurableEquiv)

theorem _root_.Maass.Divisor.mass_image (ψ : Profile G) {e : G ≃ₜ* G} (h : MeasurePreserving e) : (ψ.image e).mass = ψ.mass := by
  simp [Divisor.image, scale_symm h]

section
variable {A : Type} [AddCommGroup A] [MulAction G A] [Translates G A] {k : Lin} [Tensor k] {E E' : Divisor G A} {a b x : A}

variable (G) in
def addHom (b : A) : A →[G] A := ⟨(· + b), fun g x => (Translates.smul_add g x b).symm⟩

def _root_.Maass.Divisor.plus (E : Divisor G A) (b : A) : Divisor G A := E.push (addHom G b) (add_left_injective b)

@[simp] theorem _root_.Maass.Divisor.plus_apply : E.plus b x = E (x - b) :=
  (congrArg _ (sub_add_cancel x b).symm).trans (Divisor.push_apply (addHom G b) _ E (x - b))

@[simp] theorem _root_.Maass.Divisor.mass_plus : (E.plus b).mass = E.mass := Divisor.mass_push ..
@[simp] theorem _root_.Maass.Divisor.about_plus (ψ : Profile G) : (ψ.about x).plus b = ψ.about (x + b) := Divisor.push_about ..
@[simp] theorem _root_.Maass.Divisor.zero_plus : (0 : Divisor G A).plus b = 0 := Divisor.push_zero ..
@[simp] theorem _root_.Maass.Divisor.add_plus : (E + E').plus b = E.plus b + E'.plus b := Divisor.push_add ..
@[simp] theorem _root_.Maass.Divisor.sup_plus : (E ⊔ E').plus b = E.plus b ⊔ E'.plus b := Divisor.push_sup ..
@[simp] theorem _root_.Maass.Divisor.plus_zero : E.plus 0 = E := by ext; simp
@[simp] theorem _root_.Maass.Divisor.plus_plus : (E.plus a).plus b = E.plus (a + b) := by ext; simp [sub_sub, add_comm]

@[simps] def _root_.Maass.Frame.plus (T : Frame k G A) (b : A) : Frame k G A :=
  ⟨fun E => T.K (E.plus b), T.width, T.unit, T.sites, T.unit_pos, T.countable, fun _ => T.on_K _, by simp [T.rk_K], by simp [T.K_sup]⟩

end

end Grand
