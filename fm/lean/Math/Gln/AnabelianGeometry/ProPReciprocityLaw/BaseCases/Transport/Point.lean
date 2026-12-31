import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Forms.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Transport.Germ
import Gln.AnabelianGeometry.ProPReciprocityLaw.BaseCases.Transport.Blocks
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.AlgebraicPoints
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.PowerOfFamily.Values

set_option autoImplicit false

open scoped MatrixGroups ModularForm Manifold Topology UpperHalfPlane Real
open Filter Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Seeds.Transport

section Multiple

variable {ι F F' : Type} [Field F] [Field F'] {x y z : ι → F}

def IsMultiple (x y : ι → F) : Prop := ∃ c, ∀ i, x i = c * y i

theorem IsMultiple.trans : IsMultiple x y → IsMultiple y z → IsMultiple x z :=
  fun ⟨c, h⟩ ⟨d, k⟩ => ⟨c * d, fun i => by rw [h, k, mul_assoc]⟩

theorem IsMultiple.ne_zero (h : IsMultiple x y) {i : ι} (hi : x i ≠ 0) : y i ≠ 0 :=
  h.elim fun _ h => right_ne_zero_of_mul (h i ▸ hi)

theorem IsMultiple.symm (h : IsMultiple x y) {i : ι} (hi : x i ≠ 0) : IsMultiple y x :=
  h.elim fun c h => ⟨c⁻¹, fun k => by rw [h, inv_mul_cancel_left₀ (left_ne_zero_of_mul (h i ▸ hi))]⟩

theorem IsMultiple.map (h : IsMultiple x y) (f : F →+* F') :
    IsMultiple (fun i => f (x i)) fun i => f (y i) :=
  h.elim fun c h => ⟨f c, fun i => by simp only [h, map_mul]⟩

theorem IsMultiple.exists_smul {e : F ≃+* F'}
    (h : IsMultiple (fun i => e.toRingHom (x i)) fun i => e.toRingHom (y i)) : ∃ c : F, x = c • y :=
  h.elim fun c h => ⟨e.symm c, funext fun i => e.injective (by simpa using h i)⟩

end Multiple

variable {K₀ : IntermediateField ℚ ℂ} {n g q l N : ℕ} [Fact q.Prime] {Φ : Raw K₀ n g} {Z : Lin n g}
  {A : Mat ℚ g} {v s z : Fin n → ℂ} {io : ℂ ≃+* ℂ_[q]} {β : Φ.ι ≃ CharacteristicVector₂ (g + g)} {b₀ : CharacteristicVector₂ (g + g)}
  {χ : SL(2, ℚ)}

def curvePoint (v : Fin n → ℂ) (χ : SL(2, ℚ)) (τ : ℍ) : Fin n → ℂ := ((toReal χ • τ : ℍ) : ℂ) • v

def thetaForm (A : Mat ℚ g) (b₀ b : CharacteristicVector₂ (g + g)) (x : Vr g) (τ : ℍ) : ℂ :=
  X0 (curvePeriod A τ) b x * nul (curvePeriod A τ) b₀

theorem realCharacteristic_at_zero (M : ℕ) : rr M (0 : Fin (g + g) → ℤ) = 0 := by ext; simp [rr]

theorem moebius_mul_denom (χ : SL(2, ℚ)) (τ : ℍ) :
    ((toReal χ • τ : ℍ) : ℂ) * (χ 1 0 * τ + χ 1 1) = χ 0 0 * τ + χ 0 1 := by
  rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  exact div_mul_cancel₀ _ (UpperHalfPlane.denom_ne_zero (toReal χ) τ)

theorem regular_eq_of_thetaNull_eq_smul {c : Fin g → ℕ} (hS : LevelRing.Std Φ Z c) (hz : z ∈ Φ.T) (hs : s ∈ Φ.T) {a : ℂ}
    (h : nul (Z z) = a • nul (Z s)) (G : Fn n) (hG : (fun τ : Φ.T => G τ) ∈ RegK Φ K₀) : G z = G s := by
  obtain ⟨e, F, H, hF, hH, h0, hq⟩ := hS.gen ⟨_, hG⟩ ⟨z, hz⟩
  refine mul_right_cancel₀ h0 ((hq ⟨z, hz⟩).trans ?_)
  simp only [h, LevelRing.Z.aeval_smul hF, LevelRing.Z.aeval_smul hH, ← hq ⟨s, hs⟩]
  ring

theorem val_per_mul (hΦ : Φ.Fam l) {j : ℂ →+* ℂ_[q]} (hz : z ∈ Φ.T) (hg : Φ.Good j z)
    {x : Fin n → ℂ_[q]} (hx : Φ.Near j z x) (X : Mx g ℂ) (a b : Fin (g + g)) :
    (fun y => (Φ.per y * X) a b) ∈ Φ.SlowGrowthSubring j z ∧
      Φ.val j z x (fun y => (Φ.per y * X) a b) = (Jm Φ j z x * (Φ.per z).map j * X.map j) a b := by
  let G : Φ.SlowGrowthSubring j z := ∑ k, ⟨_, W.fullPeriodMatrix_entry_mem_admissible hΦ hz hg a k⟩ * ⟨_, Raw.const_mem_admissible (X k b)⟩
  have hG : (fun y => (Φ.per y * X) a b) = G := by ext; simp [G, mul_apply]
  rw [hG, ← W.val_per hΦ hz hg hx]
  exact ⟨G.2, (map_sum (Raw.valHom hx) _ _).trans
    (Finset.sum_congr rfl fun k _ => (map_mul _ _ _).trans (congrArg _ (Raw.val_const _)))⟩

variable (l N Φ Z A v io β) in
structure Setting : Prop where
  std : ∃ c, LevelRing.Std Φ Z c
  fam : Φ.Fam l
  pos : 0 < n
  det : A.det ≠ 0
  curve : ∀ τ : ℂ, Z (τ • v) = curvePeriod A τ
  level : IsLevel A N
  not_dvd_level : ¬q ∣ N
  not_dvd : ¬q ∣ l
  place : IsSupersingularPlace io.toRingHom
  forms : FormsStep
  theta : ∀ z ∈ Φ.T, ∃ ν, ∀ M m i, Φ.Y M m i z = ν * X0 (Z z) (β i) (rr M (8 • m))

variable (l Φ Z A z io β b₀ χ) in
structure HasParameter (s : Fin n → ℂ) (w : ℂ_[q]) : Prop where
  close : C.MemDiscOf Φ K₀ io.toRingHom s z
  ne_zero : taylorSum io.toRingHom (thetaForm A b₀ b₀ 0 ∣[(g : ℤ)] toReal χ) w ≠ 0
  null : IsMultiple (fun b => taylorSum io.toRingHom (thetaForm A b₀ b 0 ∣[(g : ℤ)] toReal χ) w)
    fun b => io.toRingHom (nul (Z s) b)
  torsion : ∀ a m, IsMultiple (fun i => Φ.val io.toRingHom z (io.toRingHom ∘ Φ.y s) (Φ.Y (l ^ a) m i))
    fun i => taylorSum io.toRingHom (thetaForm A b₀ (β i) (rr (l ^ a) (8 • m)) ∣[(g : ℤ)] toReal χ) w
  slope : HasSlope (Jm Φ io.toRingHom z (io.toRingHom ∘ Φ.y s) * (Φ.per z).map io.toRingHom *
    frame A (Matrix.SpecialLinearGroup.map (Rat.castHom ℂ_[q]) χ))
    (io.toRingHom Complex.I + io.toRingHom (2 * π * Complex.I)⁻¹ * w)

namespace Setting

variable (h : Setting l N Φ Z A v io β)
include h

theorem standing : LG.Std Φ K₀ l := ⟨h.fam, le_rfl, h.std.elim fun _ hS => hS.fin⟩

theorem ne_zero : l ≠ 0 := fun hl => h.not_dvd (hl ▸ dvd_zero q)

theorem coefficients : IsCoefficientRing (integersAt io.toRingHom) :=
  isCoefficientRing_integersAt _ (le_trans (by norm_num) h.place.seven_le)

theorem isForm (b₀ b : CharacteristicVector₂ (g + g)) (a : ℕ) (m : Fin (g + g) → ℤ) :
    IsFormOver (integersAt io.toRingHom) g (thetaForm A b₀ b (rr (l ^ a) m)) := by
  have := h.level.form _ (l ^ a) h.coefficients (pow_ne_zero _ h.ne_zero)
    (inv_natCast_mem_integersAt _ h.not_dvd_level)
    (inv_natCast_mem_integersAt _ fun hd => h.not_dvd (Nat.Prime.dvd_of_dvd_pow Fact.out hd)) b b₀ m 0
  simp only [realCharacteristic_at_zero, LevelRing.Z.X0_zero] at this
  exact this

theorem isForm_null (b₀ b : CharacteristicVector₂ (g + g)) : IsFormOver (integersAt io.toRingHom) g (thetaForm A b₀ b 0) :=
  realCharacteristic_at_zero (g := g) _ ▸ h.isForm b₀ b 0 0

theorem hasBoundedJets {k : ℤ} {f : ℍ → ℂ} (hf : IsFormOver (integersAt io.toRingHom) k f)
    (hχ : IsIntegralAway l χ) : HasBoundedJets io.toRingHom (f ∣[k] toReal χ) := by
  have hR := h.forms _ h.coefficients
  have hf := hR.hecke l χ k f h.ne_zero (inv_natCast_mem_integersAt _ h.not_dvd) hχ hf
  have h6 := SlashInvariantForm.slash_action_eqn'' (Γ := 𝒮ℒ) (k := 6) ModularForm.E₆
    (γ := Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) ⟨_, rfl⟩ UpperHalfPlane.I
  have hS : Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I :=
    (UpperHalfPlane.modular_S_smul _).trans (by ext; simp)
  have hd : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S) UpperHalfPlane.I =
    Complex.I := ModularGroup.denom_S _
  rw [hS, hd] at h6
  have h6 : ModularForm.E₆ UpperHalfPlane.I = 0 := by
    simpa [zpow_ofNat, pow_succ, CharZero.eq_neg_self_iff] using h6
  exact ⟨hf.mdifferentiable, 1, hR.derivative _ _ _ hf h.place.two h.place.four.le (h6 ▸ zero_mem _)⟩

theorem thetaForm_slash (b₀ : CharacteristicVector₂ (g + g)) (χ : SL(2, ℚ)) (τ : ℍ) : ∃ κ : ℂ,
    (nul (Z (curvePoint v χ τ)) b₀ ≠ 0 → κ ≠ 0) ∧
      ∀ b x, (thetaForm A b₀ b x ∣[(g : ℤ)] toReal χ) τ = κ * X0 (Z (curvePoint v χ τ)) b x := by
  refine ⟨_ * UpperHalfPlane.denom (toReal χ) τ ^ (-g : ℤ),
    fun h0 => mul_ne_zero h0 (zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _)), fun b x => ?_⟩
  rw [ModularForm.slash_apply, curvePoint, h.curve, mul_comm _ (X0 _ _ _)]
  simp [UpperHalfPlane.σ, thetaForm, mul_assoc]

theorem exists_quotient (hz : curvePoint v χ UpperHalfPlane.I ∈ Φ.T)
    (h0 : nul (Z (curvePoint v χ UpperHalfPlane.I)) b₀ ≠ 0) (i : Fin n) :
    ∃ F H : MvPolynomial (CharacteristicVector₂ (g + g)) ℂ,
      H.eval (fun b => (thetaForm A b₀ b 0 ∣[(g : ℤ)] toReal χ) UpperHalfPlane.I) ≠ 0 ∧
      ∀ τ, curvePoint v χ τ ∈ Φ.T →
        Φ.y (curvePoint v χ τ) i * H.eval (fun b => (thetaForm A b₀ b 0 ∣[(g : ℤ)] toReal χ) τ) =
          F.eval fun b => (thetaForm A b₀ b 0 ∣[(g : ℤ)] toReal χ) τ := by
  obtain ⟨c, hS⟩ := h.std
  obtain ⟨e, F, H, hF, hH, hH0, hq⟩ := hS.gen ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩ ⟨_, hz⟩
  choose κ hκ0 hκ using h.thetaForm_slash b₀ χ
  have key (τ) : (fun b => (thetaForm A b₀ b 0 ∣[(g : ℤ)] toReal χ) τ) =
    κ τ • nul (Z (curvePoint v χ τ)) := funext fun b => by rw [hκ, LevelRing.Z.X0_zero]; rfl
  refine ⟨F.map (algebraMap K₀ ℂ), H.map (algebraMap K₀ ℂ), ?_⟩
  simp only [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, key, LevelRing.Z.aeval_smul hF,
    LevelRing.Z.aeval_smul hH]
  exact ⟨mul_ne_zero (pow_ne_zero _ (hκ0 _ h0)) hH0,
    fun τ hτ => (mul_left_comm _ _ _).trans (congrArg _ (hq ⟨_, hτ⟩))⟩

theorem hasSlope_per {τ : ℍ} (hτ : curvePoint v χ τ ∈ Φ.T) :
    HasSlope (Φ.per (curvePoint v χ τ) * (frame A χ).map ((↑) : ℚ → ℂ)) τ := by
  obtain ⟨c, hS⟩ := h.std
  obtain ⟨a, ha⟩ := (hS.sieg _ hτ).2
  rw [map_frame, frame, ← mul_assoc]
  refine (hasSlope_of_curvePeriod (a := (2 * π * Complex.I)⁻¹ • a) h.det fun i k => ?_).mul_dualAction _
    (moebius_mul_denom χ τ)
  rw [Matrix.smul_mul, ← h.curve, ← curvePoint, ← ha, Matrix.smul_apply, period_eq_two_pi_I_mul_periodMatrix, smul_eq_mul,
    inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero]

theorem null_multiple (hz : z ∈ Φ.T) (M : ℕ) :
    IsMultiple (fun i => Φ.Y M 0 i z) fun i => nul (Z z) (β i) :=
  (h.theta z hz).imp fun _ hν i => by simp only [hν, smul_zero, realCharacteristic_at_zero, LevelRing.Z.X0_zero]

theorem eventually_hasParameter [Fact l.Prime] (hχ : IsIntegralAway l χ)
    (e : curvePoint v χ UpperHalfPlane.I = z) (hz : z ∈ Φ.T) (hg : Φ.Good io.toRingHom z)
    (h0 : nul (Z z) b₀ ≠ 0) : ∀ᶠ w in 𝓝 0, ∃ s, HasParameter l Φ Z A z io β b₀ χ s w := by
  obtain ⟨c, hS⟩ := h.std
  have hθ (b) := h.hasBoundedJets (h.isForm_null b₀ b) hχ
  have hne : taylorSum io.toRingHom (thetaForm A b₀ b₀ 0 ∣[(g : ℤ)] toReal χ) 0 ≠ 0 := by
    obtain ⟨κ, hκ0, hκ⟩ := h.thetaForm_slash b₀ χ UpperHalfPlane.I
    rw [taylorSum_at_zero, map_ne_zero, hκ, LevelRing.Z.X0_zero, e]
    exact mul_ne_zero (hκ0 (e ▸ h0)) h0
  have hrel := eventually_relations h.fam h.pos (c := curvePoint v χ)
    (fun i => (UpperHalfPlane.mdifferentiable_coe.comp
      (UpperHalfPlane.mdifferentiable_smul (g := toReal χ) (by simp))).mul mdifferentiable_const)
    (e ▸ hz) hθ (h.exists_quotient (e ▸ hz) (e ▸ h0))
  rw [e] at hrel
  filter_upwards [hrel, (hθ b₀).continuousAt.eventually_ne hne] with w ⟨x, hx, hrel⟩ hw
  have hz0 := C.g0 hz hg
  obtain ⟨s, hs, rfl⟩ := W.point h.standing hS io hz0 hx
  have torsion (a m) :
      IsMultiple (fun i => Φ.val io.toRingHom z (io.toRingHom ∘ Φ.y s) (Φ.Y (l ^ a) m i)) fun i =>
        taylorSum io.toRingHom (thetaForm A b₀ (β i) (rr (l ^ a) (8 • m)) ∣[(g : ℤ)] toReal χ) w := by
    have key (i) := hrel _ (O.torsionCoordinate_mem_admissible h.standing hz hg a m i) _ (O.torsionCoordinate_mem_admissible h.standing hz hg 0 0 (β.symm b₀))
      _ _ (hθ b₀) (h.hasBoundedJets (h.isForm b₀ (β i) a (8 • m)) hχ) fun τ hτ => by
        obtain ⟨κ, -, hκ⟩ := h.thetaForm_slash b₀ χ τ
        obtain ⟨ν, hν⟩ := h.theta _ hτ
        simp only [hκ, hν, smul_zero, realCharacteristic_at_zero, Equiv.apply_symm_apply]
        ring
    exact ⟨_, fun i => (eq_div_of_mul_eq hw (key i)).trans (mul_div_right_comm _ _ _)⟩
  refine ⟨s, hs, hw, ?_, torsion, fun a b => ?_⟩
  · obtain ⟨γ, hγ⟩ := C.tr_of_cl h.standing (hs.g0 hz0) (hs.symm hz)
    obtain ⟨i, hi⟩ := ((C.pt_val h.standing hz0 hx).sep h.standing 0 0).1
    obtain ⟨κ, hκ⟩ := (((torsion 0 0).symm hi).trans
      (hγ.2.2.2 0 0 0 (Subsingleton.elim (α := _ → ZMod 1) _ _))).trans ((h.null_multiple hs.1 _).map io.toRingHom)
    exact ⟨κ, fun b => by simpa only [smul_zero, realCharacteristic_at_zero, Equiv.apply_symm_apply] using hκ (β.symm b)⟩
  · have hval := val_per_mul h.fam hz hg hx ((frame A χ).map ((↑) : ℚ → ℂ)) (zi a)
    have key := hrel _ (hval (zi b)).1 _ (hval (wi b)).1 _ _ hasBoundedJets_one hasBoundedJets_coe
      fun τ hτ => by rw [mul_one, h.hasSlope_per hτ, mul_comm]
    have hmap : ((frame A χ).map ((↑) : ℚ → ℂ)).map io.toRingHom = (frame A χ).map ((↑) : ℚ → ℂ_[q]) :=
      Matrix.ext fun _ _ => map_ratCast io.toRingHom _
    rw [(hval _).2, (hval _).2, taylorSum_const_one, taylorSum_coe, mul_one, hmap, map_frame] at key
    exact key.trans (mul_comm _ _)

end Setting

end MainClauses.AnabelianReciprocity.ProP.Seeds.Transport
