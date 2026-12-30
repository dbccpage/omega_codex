import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Specialise.Nulls
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Basic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index.Continuation
open Matrix Family

variable {g : ℕ} {Ω Ω' Ω'' : Matrix (Fin g) (Fin g) ℂ} {U U' : GL (Fin (g + g)) ℤ} {v : Quarter g → ℂ}

def periodBlock (U : GL (Fin (g + g)) ℤ) (e : Fin g → Fin (g + g)) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin g) (Fin g) ℂ := (periods Ω * U⁻¹.val.map (Int.cast : ℤ → ℂ)).submatrix id e

def moebius (U : GL (Fin (g + g)) ℤ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  (periodBlock U (Fin.natAdd g) Ω)⁻¹ * periodBlock U (Fin.castAdd g) Ω

theorem mul_periodBlock {A : Matrix (Fin g) (Fin g) ℂ}
    (h : periods Ω' * U.val.map (Int.cast : ℤ → ℂ) = A * periods Ω) :
    A * periodBlock U (Fin.natAdd g) Ω = 1 ∧ A * periodBlock U (Fin.castAdd g) Ω = Ω' := by
  have key (e) : A * periodBlock U e Ω = (periods Ω').submatrix id e := by
    change (A * (periods Ω * U⁻¹.val.map (Int.cast : ℤ → ℂ))).submatrix id e = _
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, ← Motives.Subvarieties.intCast_mul, U.mul_inv]
    simp
  rw [key, key]
  constructor <;> ext <;> simp [periods, one_eq_pi_single, -Fin.natAdd_eq_addNat]

theorem moebius_eq (h : IsHom Ω Ω' U.val) : moebius U Ω = Ω' := by
  obtain ⟨A, h⟩ := h
  rw [moebius, inv_eq_left_inv (mul_periodBlock h).1, (mul_periodBlock h).2]

theorem moebius_one : moebius 1 Ω = Ω := moebius_eq (Varieties.isHom_one Ω)

theorem continuousAt_moebius (h : IsHom Ω Ω' U.val) : ContinuousAt (moebius U) Ω := by
  obtain ⟨A, h⟩ := h
  have : Continuous (periods (g := g)) := continuous_pi fun i =>
    (Fin.continuous_append g g).comp₂ (e := fun Ω : Matrix (Fin g) (Fin g) ℂ => Ω i) (f := fun _ => Pi.single i 1)
      (continuous_apply i) continuous_const
  have c (e) : Continuous (periodBlock U e) := (this.matrix_mul continuous_const).matrix_submatrix _ _
  exact ((continuousAt_matrix_inv _ (NormedRing.inverse_continuousAt
    (isUnit_det_of_left_inverse (mul_periodBlock h).1).unit)).comp (c _).continuousAt).mul (c _).continuousAt

variable (g) in
def symplectic : Subgroup (GL (Fin (g + g)) ℤ) where
  carrier := {U | U.valᵀ * riemannForm ℤ g * U.val = riemannForm ℤ g}
  one_mem' := by simp
  mul_mem' {U V} h k := by
    have := congrArg (V.valᵀ * · * V.val) h.out |>.trans k
    simpa [Matrix.mul_assoc] using this
  inv_mem' {U} h := by
    refine (congrArg (U⁻¹.valᵀ * · * U⁻¹.val) h.out).symm.trans ?_
    simp only [← mul_assoc, ← transpose_mul, Units.mul_inv_cancel_right, U.mul_inv, transpose_one, one_mul]

theorem moebius_spec (hU : U ∈ symplectic g) (h : IsPeriodMatrix Ω) :
    IsPeriodMatrix (moebius U Ω) ∧ IsHom Ω (moebius U Ω) U.val := by
  obtain ⟨Ω', A, h', -, -, e⟩ := MumfordTateTateForms.AH.exists_act (β := U.val) hU h
  rw [moebius_eq (Ω' := Ω') ⟨A, e⟩]
  exact ⟨h', A, e⟩

theorem moebius_mul (hU : U ∈ symplectic g) (hU' : U' ∈ symplectic g) (h : IsPeriodMatrix Ω) :
    moebius (U * U') Ω = moebius U (moebius U' Ω) :=
  moebius_eq (Varieties.isHom_mul (moebius_spec hU (moebius_spec hU' h).1).2 (moebius_spec hU' h).2)

def Transforms (U : GL (Fin (g + g)) ℤ) (Ω Ω' : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ∃ c : ℂ, ∀ x, coord Ω x = c • coord Ω' (U.val.map (Int.cast : ℤ → ℝ) *ᵥ x)

theorem Transforms.mul (h : Transforms U Ω' Ω'') (h' : Transforms U' Ω Ω') : Transforms (U * U') Ω Ω'' := by
  obtain ⟨⟨c, h⟩, c', h'⟩ := And.intro h h'
  exact ⟨c' * c, fun x => by rw [h', h, mul_smul, mulVec_mulVec, U.val_mul, Motives.Subvarieties.intCast_mul]⟩

theorem Transforms.inv (h : Transforms U Ω Ω') (hΩ : IsPeriodMatrix Ω) : Transforms U⁻¹ Ω' Ω := by
  obtain ⟨c, h⟩ := h
  refine ⟨c⁻¹, fun x => ?_⟩
  rw [h, inv_smul_smul₀ (left_ne_zero_of_smul (h 0 ▸ Varieties.coord_ne_zero hΩ 0)), mulVec_mulVec,
    ← Motives.Subvarieties.intCast_mul, U.mul_inv]
  simp

open MumfordTateTateForms MumfordTateTateForms.LG.LevelRing.B in
theorem Transforms.everywhere {τ} (h : Transforms U Ω (moebius U Ω)) (hU : U ∈ symplectic g)
    (hΩ : IsPeriodMatrix Ω) (hτ : IsPeriodMatrix τ) : Transforms U τ (moebius U τ) := by
  have facts := (LG.LevelRing.stk.facts g).toFacts
  have sp := AH.isSymplectic_intCast (β := U.val) hU
  obtain ⟨δ, hδ⟩ := AH.theta_symplectic_eq_smul_half_translate (β := U.val) facts hU
  rw [show qr (zq U.val) = U.val.map Int.cast by ext; simp [qr, zq]] at sp hδ
  have law {τ} (hτ : IsPeriodMatrix τ) := (moebius_spec hU hτ).2.elim fun A e =>
    hδ _ _ A ⟨(moebius_spec hU hτ).1, hτ, .of_mul_eq_one _ (mul_periodBlock e).1, e⟩
  obtain ⟨⟨a, h⟩, ⟨b, hb, lawΩ⟩, c, hc, lawτ⟩ := And.intro h (And.intro (law hΩ) (law hτ))
  have ha := left_ne_zero_of_smul (h 0 ▸ Varieties.coord_ne_zero hΩ 0)
  unfold Transforms
  generalize U.val.map (Int.cast : ℤ → ℝ) = T at *
  replace h (β) : X0 Ω β = a • fun x => X0 (moebius U Ω) β (T *ᵥ x) := by
    ext x
    simp [x0_eq_coord, h]
  have h0 := h 0
  simp only [thetaChar_zero_eq_theta] at h0
  have weyl (β) : tr (T *ᵥ ch β) (thetaConstantWithChar (moebius U τ)) = X0 (moebius U τ) β := by
    refine free2 facts (moebius_spec hU hΩ).1 ((mulVec_surjective_iff_isUnit.2 sp.isUnit).injective_comp_right
      (smul_right_injective _ ha (Eq.trans ?_ (h β)))) (moebius_spec hU hτ).1
    rw [X0, h0, translate_smul₂, AH.translate_comp_symplectic_mulVec sp]
    rfl
  rw [lawΩ, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero ha hb)] at h0
  rw [free1 facts hΩ h0.symm hτ, smul_smul, ← inv_smul_eq_iff₀ (by simp [ha, hb, hc])] at lawτ
  refine ⟨(c * (a * b)⁻¹)⁻¹, fun x => funext fun β => ?_⟩
  rw [← x0_eq_coord, X0, ← lawτ, translate_smul₂, AH.translate_comp_symplectic_mulVec sp, weyl]
  simp only [Pi.smul_apply, x0_eq_coord]

variable (g) in
def levelGroup : Subgroup (GL (Fin (g + g)) ℤ) where
  carrier := {U | U ∈ symplectic g ∧ ∀ Ω, IsPeriodMatrix Ω → Transforms U Ω (moebius U Ω)}
  one_mem' := ⟨one_mem _, fun Ω _ => ⟨1, by simp [moebius_one]⟩⟩
  mul_mem' h k := ⟨mul_mem h.1 k.1, fun Ω hΩ =>
    moebius_mul h.1 k.1 hΩ ▸ (h.2 _ (moebius_spec k.1 hΩ).1).mul (k.2 Ω hΩ)⟩
  inv_mem' h := ⟨inv_mem h.1, fun Ω hΩ => by
    have k := (moebius_spec (inv_mem h.1) hΩ).1
    simpa only [← moebius_mul h.1 (inv_mem h.1) hΩ, mul_inv_cancel, moebius_one] using (h.2 _ k).inv k⟩

def periodSet (v : Quarter g → ℂ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {Ω | IsPeriodMatrix Ω ∧ ∃ a : ℂ, v = a • null Ω}

theorem moebius_mem_periodSet (hU : U ∈ levelGroup g) (h : Ω ∈ periodSet v) : moebius U Ω ∈ periodSet v := by
  obtain ⟨⟨c, hc⟩, hΩ, a, rfl⟩ := And.intro (hU.2 Ω h.1) h
  exact ⟨(moebius_spec hU.1 hΩ).1, a * c, by rw [null, hc, mulVec_zero, mul_smul, null]⟩

theorem exists_moebius_eq {β} (hv : v β = 1) (h : Ω ∈ periodSet v) (h' : Ω' ∈ periodSet v) :
    ∃ U ∈ levelGroup g, moebius U Ω = Ω' := by
  obtain ⟨h, a, rfl⟩ := h
  obtain ⟨h', b, e⟩ := h'
  rw [← eq_inv_smul_iff₀ (left_ne_zero_of_mul_eq_one hv), smul_smul] at e
  obtain ⟨U, sp, hom, k⟩ := Varieties.exists_of_null_eq h' h e
  obtain ⟨U, rfl⟩ : IsUnit U := .of_mul_eq_one_right (-riemannForm ℤ g * (Uᵀ * riemannForm ℤ g)) (by
    rw [mul_assoc, sp, neg_mul, Motives.Subvarieties.riemannForm_mul_self, neg_neg])
  obtain rfl := moebius_eq hom
  exact ⟨U, ⟨sp, fun _ => Transforms.everywhere ⟨_, k⟩ sp h⟩, rfl⟩

theorem null_ne_zero_of_mem {β} (hv : v β = 1) (h : Ω ∈ periodSet v) : null Ω β ≠ 0 := by
  obtain ⟨-, a, rfl⟩ := h
  exact right_ne_zero_of_mul_eq_one hv

theorem null_div_null {β₀} (hv : v β₀ = 1) (h : Ω ∈ periodSet v) (β β') : null Ω β / null Ω β' = v β / v β' := by
  obtain ⟨-, a, rfl⟩ := h
  exact (mul_div_mul_left _ _ (left_ne_zero_of_mul_eq_one hv)).symm

end MainClauses.AnabelianReciprocity.ProP.Index.Continuation
