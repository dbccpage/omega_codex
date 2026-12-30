import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.Reduction.StoneVonNeumann
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Chart.Residue

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Sections
open Matrix Family Reduction.Rosati Reduction.Fock Tropical
open Family.Charts (integers)
open Forms.Siegel (e)
open Forms.Siegel.Theta (e_ne_zero e_eq_one_iff)

abbrev RealCharacteristicFunction (g : ℕ) := (Fin (g + g) → ℝ) → ℂ

variable {ι : ℂ ≃+* ℂ_[2]} {d g m : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {f F G : RealCharacteristicFunction g}

theorem smul_mem_of_norm_le {R : Submodule (integers ι) (RealCharacteristicFunction g)} {c : ℂ} (hc : ‖ι c‖ ≤ 1) (h : f ∈ R) :
    c • f ∈ R := R.smul_mem ⟨c, hc⟩ h

theorem smul_mem_iff_of_norm_eq {R : Submodule (integers ι) (RealCharacteristicFunction g)} {c : ℂ} (hc : ‖ι c‖ = 1) :
    c • f ∈ R ↔ f ∈ R :=
  ⟨fun h => inv_smul_smul₀ (show c ≠ 0 by rintro rfl; simp at hc) f ▸
    smul_mem_of_norm_le (by simp [hc]) h, smul_mem_of_norm_le hc.le⟩

theorem norm_natCast_of_odd (h : Odd m) : ‖(m : ℂ_[2])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[2] ℂ_[2]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
  exact h.coprime_two_left

variable (ι g) in
def integralFunctions : Subalgebra (integers ι) (RealCharacteristicFunction g) where
  carrier := {f | ∀ x, f (toReal x) ∈ integers ι}
  mul_mem' h k x := mul_mem (h x) (k x)
  add_mem' h k x := add_mem (h x) (k x)
  algebraMap_mem' c _ := c.2

theorem mem_integralFunctions : f ∈ integralFunctions ι g ↔ ∀ x, ‖ι (f (toReal x))‖ ≤ 1 := .rfl

variable (ι) in
theorem norm_weyl (B) (a x : Fin (g + g) → ℚ) (f : RealCharacteristicFunction g) :
    ‖ι (weyl B (toReal a) f (toReal x))‖ = ‖ι (f (toReal (x + a)))‖ :=
  norm_weyl_toReal (ι : ℂ →+* ℂ_[2]) B a x f

theorem weyl_mem_integralFunctions (h : f ∈ integralFunctions ι g) (B a) :
    weyl B (toReal a) f ∈ integralFunctions ι g :=
  mem_integralFunctions.2 fun x => (norm_weyl ι B a x f).trans_le (h _)

theorem weyl_weyl_mem_iff {R : Submodule (integers ι) (RealCharacteristicFunction g)} {B a b} :
    weyl B (toReal a) (weyl B (toReal b) f) ∈ R ↔ weyl B (toReal (a + b)) f ∈ R := by
  rw [weyl_weyl, phase_toReal, smul_mem_iff_of_norm_eq (norm_e (ι : ℂ →+* ℂ_[2]) _), map_add]

def dilate (q : ℚ) : RealCharacteristicFunction g →ₐ[ℂ] RealCharacteristicFunction g := AlgHom.pi fun x => Pi.evalAlgHom ℂ _ ((q : ℝ) • x)

theorem dilate_apply (q : ℚ) (x) : dilate q f x = f ((q : ℝ) • x) := rfl

theorem dilate_eq_pullback (q : ℚ) : dilate q f = pullback (q • 1) f :=
  funext fun x => congrArg f (by ext i; simp [smul_one_eq_diagonal])

theorem dilate_toReal (q : ℚ) (x) : dilate q f (toReal x) = f (toReal (q • x)) := by
  rw [dilate_eq_pullback, pullback_toReal, smul_mulVec, one_mulVec]

theorem dilate_dilate_inv {q : ℚ} (h : q ≠ 0) : dilate q (dilate q⁻¹ f) = f := by
  ext
  simp [dilate_apply, h]

theorem weyl_dilate (q : ℚ) (B a) :
    weyl (q ^ 2 • B) (toReal a) (dilate q f) = dilate q (weyl B (toReal (q • a)) f) := by
  have := weyl_pullback B f (q • 1) (toReal a)
  rw [← toReal_mulVec, smul_mulVec, one_mulVec] at this
  simpa [dilate_eq_pullback, sq, mul_smul] using this

theorem dilate_mem_sections {B} (h : f ∈ sections Ω B) (q : ℚ) : dilate q f ∈ sections Ω (q ^ 2 • B) := by
  simpa [dilate_eq_pullback, sq, mul_smul] using pullback_mem_sections h (IsRationalHom.one.smul q)

def characteristic (l : Fin d → ZMod m) : Fin d → ℚ := fun i => (l i).val / m

variable [NeZero m]

theorem inv_sq_smul (B : Matrix (Fin d) (Fin d) ℚ) : (m⁻¹ : ℚ) ^ 2 • m ^ 2 • B = B := by
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  simp [NeZero.ne]

theorem weyl_dilate_inv (B a) : weyl B (toReal a) (dilate m⁻¹ F) =
    dilate m⁻¹ (weyl (m ^ 2 • B) (toReal ((m⁻¹ : ℚ) • a)) F) := by
  rw [← weyl_dilate, inv_sq_smul]

theorem exists_eq_sum (hΩ : IsPeriodMatrix Ω) (hF : IsTheta Ω (m ^ 2) 0 F) :
    ∃ c : (Fin (g + g) → ZMod m) → ℂ, ∑ l, c l • weylTheta Ω (characteristic l) = dilate m⁻¹ F := by
  have hi (n) : weyl (riemannForm ℚ g) (toReal (Int.cast ∘ (m • n))) (dilate m⁻¹ F) =
      semicharacter (m • n) • dilate m⁻¹ F := by
    rw [weyl_dilate_inv, show (m⁻¹ : ℚ) • (Int.cast ∘ (m • n) : _ → ℚ) = Int.cast ∘ n by
      ext; simp [NeZero.ne], hF.weyl_eq, semicharacter_nsmul]
    simp
  have hf := dilate_mem_sections hF.mem m⁻¹
  rw [inv_sq_smul] at hf
  generalize dilate m⁻¹ F = f at hi hf
  obtain ⟨κ, a, s, c, ha, hc⟩ := exists_sum_eq (N := m * 2) hΩ hf fun n => by
    rw [← intCast_comp_nsmul, mul_smul, hi, smul_comm m, semicharacter_two_nsmul, one_smul]
  have fixed (n) : shift (m • n) f = f := by
    rw [shift, LinearMap.smul_apply, mulVec_smul, hi]
    exact inv_smul_smul₀ (e_ne_zero _) _
  rw [← Submodule.mem_span_range_iff_exists_fun, ← hc]
  refine sum_mem fun k hk => ?_
  obtain h₀ | h₀ := eq_or_ne (c k • weyl (riemannForm ℚ g) (toReal (a k)) (theta Ω)) 0
  · simp [h₀]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h₀
  let u (j) := c j * weyl (riemannForm ℚ g) (toReal (a j)) (theta Ω) x
  have expand (n l) : ∑ j ∈ s, u j * character (a j) (m • l) * character (a j) n = shift n f x := by
    rw [← fixed l, ← hc, map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [LinearMap.map_smul, shift_weyl_theta, Pi.smul_apply, smul_eq_mul, u]
    ring
  have integral (i) : ∃ l : ℤ, a k i * m = l := by
    have := mul_left_cancel₀ hx <| linearIndependent_iff'ₛ.1 ((linearIndependent_monoidHom _ ℂ).comp _
      (AddChar.toMonoidHomEquiv.injective.comp ha)) s (fun j => u j * character (a j) (m • Pi.single i 1))
      (fun j => u j * character (a j) (m • 0)) (funext fun n => by
        rw [Finset.sum_apply, Finset.sum_apply]
        exact (expand n.toAdd _).trans (expand n.toAdd _).symm) k hk
    rw [smul_zero, AddChar.map_zero_eq_one, ← Pi.single_smul, character_single, e_eq_one_iff,
      nsmul_one] at this
    exact mod_cast this
  choose l hl using integral
  refine Submodule.smul_mem _ _ (Submodule.span_mono (Set.singleton_subset_iff.2 ?_) (weyl_theta_mem_span (a k)))
  refine ⟨Int.cast ∘ l, congrArg (weylTheta Ω) (funext fun i => ?_)⟩
  rw [Function.comp_apply, eq_div_of_mul_eq (NeZero.ne _) (hl i), Int.fract_div_intCast_eq_div_intCast_mod,
    ← ZMod.val_intCast]
  rfl

theorem character_characteristic (l r : Fin d → ZMod m) :
    character (characteristic l) (fun i => (r i).val) = ZMod.stdAddChar (l ⬝ᵥ r) := by
  rw [show l ⬝ᵥ r = ((∑ i, (l i).val * (r i).val : ℤ) : ZMod m) by simp [dotProduct], ZMod.stdAddChar_coe,
    mul_div_assoc]
  exact congrArg e (by simp [dotProduct, characteristic, Finset.sum_div, div_mul_eq_mul_div, -ZMod.natCast_val])

theorem sum_stdAddChar_dotProduct (l : Fin d → ZMod m) :
    ∑ r, ZMod.stdAddChar (l ⬝ᵥ r) = if l = 0 then (m : ℂ) ^ d else 0 := by
  split_ifs with h
  · simp [h]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  refine eq_zero_of_mul_eq_self_left (b := ZMod.stdAddChar (l i))
    (by simpa using ZMod.injective_stdAddChar.ne hi) ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_equiv (.addLeft (Pi.single i 1)) _ _ fun r => by simp [AddChar.map_add_eq_mul]

theorem sum_character_smul_shift {c : (Fin (g + g) → ZMod m) → ℂ}
    (hc : ∑ l, c l • weylTheta Ω (characteristic l) = f) (k) : ∑ r : Fin (g + g) → ZMod m,
      character (characteristic (-k)) (fun i => (r i).val) • shift (fun i => (r i).val) f =
        (m : ℂ) ^ (g + g) • c k • weylTheta Ω (characteristic k) := by
  simp only [← hc, map_sum, LinearMap.map_smul, weylTheta, shift_weyl_theta, character_characteristic,
    Finset.smul_sum, smul_comm (c _) (ZMod.stdAddChar (N := m) _),
    smul_smul (ZMod.stdAddChar (N := m) _) (ZMod.stdAddChar (N := m) _), ← AddChar.map_add_eq_mul,
    ← add_dotProduct]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_stdAddChar_dotProduct]
  simp [neg_add_eq_zero]

theorem component_mem (hm : Odd m) {c : (Fin (g + g) → ZMod m) → ℂ}
    (hc : ∑ l, c l • weylTheta Ω (characteristic l) = f) (R : Submodule (integers ι) (RealCharacteristicFunction g))
    (hR : ∀ n, weyl (riemannForm ℚ g) (toReal (Int.cast ∘ n)) f ∈ R) (k) :
    c k • weylTheta Ω (characteristic k) ∈ R := by
  rw [← smul_mem_iff_of_norm_eq (c := (m : ℂ) ^ (g + g)) (by simp [norm_natCast_of_odd hm]),
    ← sum_character_smul_shift hc]
  refine sum_mem fun r _ => smul_mem_of_norm_le (norm_e (ι : ℂ →+* ℂ_[2]) _).le
    (smul_mem_of_norm_le ?_ (hR _))
  rw [map_inv₀, norm_inv]
  exact inv_le_one_of_one_le₀ (norm_semicharacter (ι : ℂ →+* ℂ_[2]) _).ge

theorem mem_of_translates_mem (hΩ : IsPeriodMatrix Ω) (hm : Odd m) (hF : IsTheta Ω (m ^ 2) 0 F) {v}
    (hv : ‖ι (F (toReal v))‖ = 1) (hG : IsTheta Ω (m ^ 2) 0 G) (iG : G ∈ integralFunctions ι g)
    (R : Submodule (integers ι) (RealCharacteristicFunction g))
    (hR : ∀ n, weyl (m ^ 2 • riemannForm ℚ g) (toReal (((m : ℚ) ^ 2)⁻¹ • (Int.cast ∘ n))) F ∈ R) :
    G ∈ R := by
  have m₀ := NeZero.ne (m : ℚ)
  obtain ⟨b, hb⟩ := exists_eq_sum hΩ hF
  obtain ⟨c, hc⟩ := exists_eq_sum hΩ hG
  obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty
    fun l => ι ((b l • weylTheta Ω (characteristic l)) (toReal ((m : ℚ) • v)))
  rw [← map_sum, ← Finset.sum_apply, hb, dilate_toReal, inv_smul_smul₀ m₀, hv] at hj
  let S := R.comap ((dilate m).toLinearMap.restrictScalars (integers ι))
  rw [← dilate_dilate_inv (f := G) m₀, ← hc]
  refine S.sum_mem fun k _ => ?_
  have small := mem_integralFunctions.1 (component_mem hm hc (integralFunctions ι g).toSubmodule
    (fun n => weyl_mem_integralFunctions (fun x => dilate_toReal _ x ▸ iG _) _ _) k)
    ((m : ℚ) • v + characteristic j - characteristic k)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, norm_mul, weylTheta, norm_weyl, sub_add_cancel] at hj small
  have b₀ : b j ≠ 0 := fun h => by norm_num [h] at hj
  have le : ‖ι (c k)‖ ≤ ‖ι (b j)‖ := le_of_mul_le_mul_right (small.trans hj)
    (pos_of_mul_pos_right (one_pos.trans_le hj) (norm_nonneg _))
  rw [← div_mul_cancel₀ (c k) b₀, mul_smul]
  refine smul_mem_of_norm_le (by simpa using div_le_one_of_le₀ le (norm_nonneg _)) ?_
  have := component_mem hm hb (S.comap ((weyl (riemannForm ℚ g)
    (toReal (characteristic k - characteristic j))).restrictScalars (integers ι))) (fun n =>
      (weyl_weyl_mem_iff (R := S)).2 (by
        rw [Submodule.mem_comap, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, weyl_dilate_inv,
          dilate_dilate_inv m₀]
        convert hR fun i => (k i).val - (j i).val + m * n i using 3
        ext i
        simp [toReal_apply, characteristic, -ZMod.natCast_val]
        field_simp)) j
  rwa [Submodule.mem_comap, LinearMap.restrictScalars_apply, weylTheta, ← LinearMap.map_smul,
    weyl_weyl_mem_iff, sub_add_cancel, LinearMap.map_smul] at this

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Sections
