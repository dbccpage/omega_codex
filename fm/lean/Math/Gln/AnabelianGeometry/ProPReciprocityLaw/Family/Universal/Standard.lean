import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Base
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.ComplexNulls

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Universal
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.D
open MvPolynomial (aeval eval₂)

variable {K₀ : IntermediateField ℚ ℂ} {b g : ℕ} (C : Chart g (IntegersAwayFrom₂ K₀ b)) (Z : Lin (siegelDim g) g)

abbrev functions : Subring ((family C Z).T → ℂ) := RegK (family C Z) K₀

variable {C Z}

def evalAt (τ : (family C Z).T) : functions C Z →+* ℂ :=
  (Pi.evalRingHom _ τ).comp (functions C Z).subtype

theorem functions_ext {x y : functions C Z} (h : ∀ τ, evalAt τ x = evalAt τ y) : x = y :=
  Subtype.ext (funext h)

variable [NeZero b]

theorem restrict_mem {f : Fn (siegelDim g)} (h : f ∈ RegularFunctionSubring (family C Z)) :
    (fun τ : (family C Z).T => f τ) ∈ functions C Z :=
  h.elim fun c hc => (brgRow _ _ _ (family C Z) (NeZero.ne b) _).2 ⟨c, c.2, fun τ => hc τ τ.2⟩

theorem exists_regular (x : functions C Z) :
    ∃ f : (family C Z).Reg, ∀ y hy, f.1 y = evalAt ⟨y, hy⟩ x :=
  ((brgRow _ _ _ (family C Z) (NeZero.ne b) _).1 x.2).elim fun f hf =>
    ⟨⟨f, hf.1⟩, fun y hy => (hf.2 ⟨y, hy⟩).symm⟩

variable (C Z) in
def constants : IntegersAwayFrom₂ K₀ b →+* functions C Z :=
  ((Pi.constRingHom _ ℂ).comp (IntegersAwayFrom₂ K₀ b).subtype).codRestrict _ fun c =>
    restrict_mem (regular_const (Φ := family C Z) c.2)

variable (C Z) in
def universal (a : Level g 16) : functions C Z := ⟨_, restrict_mem (point_regular a)⟩

@[simp] theorem evalAt_constants (τ c) : evalAt τ (constants C Z c) = c := rfl

@[simp] theorem evalAt_universal (τ a) : evalAt τ (universal C Z a) = point C Z τ a := rfl

theorem isNull_universal : IsNull (universal C Z) := fun P hP => functions_ext fun τ =>
  (MvPolynomial.comp_aeval_apply _ (evalAt τ).toIntAlgHom P).trans (isNull_point τ.2.1 P hP)

section
variable {k : Type} [Field k] (f : functions C Z →+* k)

theorem scale_universal : (f.comp (constants C Z) ∘ C.e) ⬝ᵥ (f ∘ universal C Z) = 1 := by
  have e : (constants C Z ∘ C.e) ⬝ᵥ universal C Z = 1 :=
    functions_ext fun τ => ((evalAt τ).map_dotProduct _ _).trans (scale_point τ.2)
  rw [← f.map_one, ← e]
  exact (f.map_dotProduct _ _).symm

theorem discriminant_universal : eval₂ (f.comp (constants C Z))
    (fun j => eval₂ (f.comp (constants C Z)) (f ∘ universal C Z) (C.t j)) C.d ≠ 0 := by
  let d := eval₂ (constants C Z) (fun j => eval₂ (constants C Z) (universal C Z) (C.t j)) C.d
  have image {k : Type} [Field k] (f : functions C Z →+* k) : f d = eval₂ (f.comp (constants C Z))
      (fun j => eval₂ (f.comp (constants C Z)) (f ∘ universal C Z) (C.t j)) C.d := by
    simp only [d, MvPolynomial.eval₂_comp_left, Function.comp_def]
  have unit : d * ⟨_, restrict_mem (d_mem (Φ := family C Z))⟩ = 1 := functions_ext fun τ => by
    rw [map_mul, image]
    exact mul_inv_cancel₀ τ.2.2.2
  rw [← image]
  exact ((IsUnit.of_mul_eq_one _ unit).map f).ne_zero

theorem isUnramifiedAt_universal : C.IsUnramifiedAt (f.comp (constants C Z)) (f ∘ universal C Z) :=
  (C.spec k _ _ (isNull_universal.map f) (scale_universal f) (discriminant_universal f)).1

end

theorem functions_le {S : Subring ((family C Z).T → ℂ)} (hc : ∀ c, (constants C Z c).1 ∈ S)
    (hu : ∀ a, (universal C Z a).1 ∈ S) (hi : ∀ f ∈ S, ∀ h ∈ functions C Z, f * h = 1 → h ∈ S) :
    functions C Z ≤ S := by
  have poly (P : MvPolynomial (Level g 16) (IntegersAwayFrom₂ K₀ b)) :
      (fun τ : (family C Z).T => aeval (point C Z τ) P) ∈ S := by
    induction P using MvPolynomial.induction_on with
    | C c => simp only [MvPolynomial.aeval_C]; exact hc c
    | add p q hp hq => simp only [map_add]; exact add_mem hp hq
    | mul_X p a hp => simp only [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (hu a)
  exact LevelRing.K.regK_le (Φ := family C Z) (NeZero.ne b) S (fun c h => hc ⟨c, h⟩) (fun _ => poly _)
    (poly _) fun h => hi _ h _ LevelRing.K.inv_mem_regularFunctions (funext fun τ => mul_inv_cancel₀
      (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne b))) τ.2.2.2))

omit [NeZero b] in
theorem mem_domain {τ} {θ : Level g 16 → ℂ} {c : ℂ} (h : IsPeriodMatrix (Z τ))
    (e : θ = c • thetaSeries 16 (Z τ) 0) (one : C.scale θ = 1)
    (hd : aeval (fun j => aeval θ (C.t j)) C.d ≠ 0) : Z τ ∈ C.domain ∧ θ = point C Z τ := by
  rw [e, scale_smul] at one
  rw [eq_inv_of_mul_eq_one_left one] at e
  subst e
  exact ⟨⟨h, right_ne_zero_of_mul_eq_one one, hd⟩, rfl⟩

theorem exists_eq_evalAt (hZ : IsCoordinates Z) (φ : functions C Z →+* ℂ)
    (hφ : φ.comp (constants C Z) = (IntegersAwayFrom₂ K₀ b).subtype) : ∃ τ, ∀ f, φ f = evalAt τ f := by
  obtain ⟨Ω, c, hΩ, -, e⟩ :=
    (complexNulls g _).1 ⟨isNull_universal.map φ, (isUnramifiedAt_universal φ).nondegenerate⟩
  obtain ⟨τ, rfl⟩ := hZ.surjective Ω hΩ.1
  have one := scale_universal φ
  have hd := discriminant_universal φ
  rw [hφ] at one hd
  obtain ⟨hτ, e⟩ := mem_domain (C := C) hΩ e one hd
  have all : functions C Z ≤ (φ.eqLocus (evalAt ⟨τ, hτ⟩)).map (functions C Z).subtype := by
    refine functions_le (fun c => ⟨_, RingHom.congr_fun hφ c, rfl⟩)
      (fun a => ⟨_, congrFun e a, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩ h hh unit
    have inv (ψ : functions C Z →+* ℂ) : ψ ⟨h, hh⟩ = (ψ x)⁻¹ :=
      eq_inv_of_mul_eq_one_right (map_mul_eq_one ψ (Subtype.ext unit))
    exact ⟨⟨h, hh⟩, (inv _).trans ((congrArg _ hx).trans (inv _).symm), rfl⟩
  refine ⟨⟨τ, hτ⟩, fun f => ?_⟩
  obtain ⟨x, hx, e⟩ := all f.2
  exact Subtype.ext e ▸ hx

variable (hζ : zeta32 ∈ IntegersAwayFrom₂ K₀ b) (h2 : (2⁻¹ : ℂ) ∈ IntegersAwayFrom₂ K₀ b)

variable (g) in
def inverseTransform : Matrix (Level g 16) (Quarter g) (IntegersAwayFrom₂ K₀ b) :=
  of fun a β => ⟨_, levelMatrix_mem hζ h2 a β⟩

omit [NeZero b] in
theorem sum_inverseTransform (w : Level g 16 → IntegersAwayFrom₂ K₀ b) (θ : Level g 16 → ℂ) :
    ∑ i, ((w ᵥ* inverseTransform g hζ h2) i : ℂ) * (quarterMatrix g *ᵥ θ) i =
      ((IntegersAwayFrom₂ K₀ b).subtype ∘ w) ⬝ᵥ θ := by
  conv_rhs => rw [← levelMatrix_quarterMatrix θ, dotProduct_mulVec]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) ((IntegersAwayFrom₂ K₀ b).subtype.map_vecMul _ w i)

include hζ h2

theorem functions_le_quotients (τ₀ : (family C Z).T) :
    functions C Z ≤ LevelRing.K.Quo K₀ (fun τ : (family C Z).T => nul (Z τ)) τ₀ := by
  have form (w : Level g 16 → IntegersAwayFrom₂ K₀ b) : ∃ F : MvPolynomial (Quarter g) K₀, F.IsHomogeneous 1 ∧
      ∀ τ : (family C Z).T,
        aeval (nul (Z τ)) F = ((IntegersAwayFrom₂ K₀ b).subtype ∘ w) ⬝ᵥ thetaSeries 16 (Z τ) 0 := by
    refine ⟨_, LevelRing.I.linearForm_isHomogeneous fun i => LevelRing.K.ringHomToField K₀ b ((w ᵥ* inverseTransform g hζ h2) i), fun τ => ?_⟩
    rw [thetaNull_eq_null, null_eq_quarterMatrix τ.2.1, ← sum_inverseTransform hζ h2]
    exact LevelRing.I.eval2_linearForm_eq_sum ..
  choose F hom value using form
  refine functions_le (fun c => ?_) (fun a => ?_) ?_
  · refine ⟨0, .C (LevelRing.K.ringHomToField K₀ b c), 1, MvPolynomial.isHomogeneous_C _ _,
      MvPolynomial.isHomogeneous_one _ _, by simp, fun τ => ?_⟩
    rw [map_one, mul_one, MvPolynomial.aeval_C]
    rfl
  · refine ⟨1, F (Pi.single a 1), F C.e, hom _, hom _, (value _ τ₀).trans_ne τ₀.2.2.1, fun τ => ?_⟩
    rw [value, value, mul_comm]
    refine (mul_inv_cancel_left₀ τ.2.2.1 _).trans ?_
    rw [dotProduct, Fintype.sum_eq_single a fun i h => by simp [h]]
    simp
  · rintro f ⟨e, P, Q, hP, hQ, ne, eq⟩ h - unit
    have at' (τ) : f τ * h τ = 1 := congrFun unit τ
    refine ⟨e, Q, P, hQ, hP, eq τ₀ ▸ mul_ne_zero (left_ne_zero_of_mul_eq_one (at' τ₀)) ne, fun τ => ?_⟩
    rw [← eq, ← mul_assoc, mul_comm (h τ), at', one_mul]

theorem std (hZ : IsCoordinates Z) (fin : FiniteDimensional ℚ K₀) :
    Std (family C Z) Z 0 where
  fin := fin
  E_eq := rfl
  rng := ⟨hZ.injective, fun M => ⟨fun ⟨τ, e⟩ => ⟨e ▸ hZ.symm τ, fun _ _ h => (h rfl).elim⟩,
    fun h => hZ.surjective M h.1⟩⟩
  sieg _ h := ⟨h.1, (AH.frame_O₀ h.1).2⟩
  th := ⟨.refl _, fun τ h => ⟨_, inv_ne_zero h.2.1, fun i x => by
    rw [X0, ← AH.frameTranslate_holomorphicTheta_zero h.1]
    exact mul_left_comm ..⟩⟩
  full φ hφ := exists_eq_evalAt hZ φ (RingHom.ext fun c => hφ _ c (LevelRing.K.localisedIntegers_le_toSubring c.2) rfl)
  sat τ h τ' a h' e := by
    have ha : a ≠ 0 := by
      rintro rfl
      simpa [e] using LevelRing.Z.exists_thetaNull_ne_zero stk h'
    rw [thetaNull_eq_null, thetaNull_eq_null, null_eq_quarterMatrix h', null_eq_quarterMatrix h.1,
      ← mulVec_smul] at e
    refine (mem_domain (c := (scale C Z τ)⁻¹ * a⁻¹) h' ?_ (scale_point h) h.2.2).1
    rw [quarterMatrix_injective e, mul_smul, inv_smul_smul₀ ha]
    rfl
  gen f τ₀ := functions_le_quotients hζ h2 τ₀ f.2

end MainClauses.AnabelianReciprocity.ProP.Family.Universal
