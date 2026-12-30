import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaEmbedding.LevelIrreducibility

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.H
open B
variable {g e : ℕ} {Ω : Mat ℂ g}

def translateOfOrder (e : ℕ) (b : Vr g) : (Vr g → ℂ) →ₗ[ℂ] Vr g → ℂ := LinearMap.pi fun x => ee (e * RealAlternatingForm b x / 2) • LinearMap.proj (x + b)
theorem translateOfOrder_apply (b x : Vr g) (F) : translateOfOrder e b F x = ee (e * RealAlternatingForm b x / 2) * F (x + b) := rfl
def ThetaFunctionsOfOrder (Ω : Mat ℂ g) (e : ℕ) : Submodule ℂ (Vr g → ℂ) where
  carrier := {F | (∃ f : (Fin g → ℂ) → ℂ, Differentiable ℂ f ∧ ∀ x, F x = fac Ω x ^ e * f (NormalizedPeriodMatrix Ω *ᵥ rc x)) ∧ ∀ l, translateOfOrder e (zr (4 • l)) F = F}
  zero_mem' := ⟨⟨0, differentiable_const 0, by simp⟩, by simp⟩
  add_mem' := fun ⟨⟨f, a, b⟩, c⟩ ⟨⟨f', a', b'⟩, c'⟩ => ⟨⟨f + f', a.add a', by simp [b, b', mul_add]⟩, fun l => by rw [map_add, c, c']⟩
  smul_mem' := fun t _ ⟨⟨f, a, b⟩, c⟩ => ⟨⟨t • f, a.const_smul t, by simp [b, mul_left_comm]⟩, fun l => by rw [map_smul, c]⟩

def OrderDilation (e : ℕ) (y : Vr g) : Vr g := ap ((4 : ℝ) • fs y) ((4 * e : ℝ)⁻¹ • sn y)
theorem orderDilation_add (x y : Vr g) : OrderDilation e (x + y) = OrderDilation e x + OrderDilation e y :=
  funext fun j => Fin.addCases (fun i => by simp [OrderDilation, ap, fs, mul_add]) (fun i => by simp [OrderDilation, ap, sn, mul_add, -Fin.natAdd_eq_addNat]) j
section
variable [NeZero e]
theorem e0 : (e : ℝ) ≠ 0 := NeZero.ne _
theorem e1 : (e : ℂ) ≠ 0 := NeZero.ne _
def De (e : ℕ) [NeZero e] : Vr g ≃ Vr g where
  toFun := OrderDilation e
  invFun x := ap ((4 : ℝ)⁻¹ • fs x) ((4 * e : ℝ) • sn x)
  left_inv x := vector_ext_of_halves (by simp [OrderDilation]) fun i => by have := e0 (e := e); simp [OrderDilation]; field_simp
  right_inv x := vector_ext_of_halves (by simp [OrderDilation]) fun i => by have := e0 (e := e); simp [OrderDilation]; field_simp
theorem translateOfOrder_comp_dilation (b : Vr g) (F) : translateOfOrder e (OrderDilation e b) F ∘ OrderDilation e = tr b (F ∘ OrderDilation e) := funext fun x => by
  have := e0 (e := e)
  simp only [Function.comp, translateOfOrder_apply, tr, orderDilation_add]
  congr 3
  simp only [symplecticForm_eq_dotProduct_sub, OrderDilation, fs_ap, secondHalf_append₃, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  field_simp
theorem periodMatrix_mulVec_dilation (y) : NormalizedPeriodMatrix Ω *ᵥ rc (OrderDilation e y) = (4 * e : ℂ)⁻¹ • (NormalizedPeriodMatrix ((16 * e) • Ω) *ᵥ rc y) := by
  have := e1 (e := e)
  have f : ∀ x : Vr g, fs (rc x) = rc (fs x) := fun _ => rfl
  have f' : ∀ x : Vr g, sn (rc x) = rc (sn x) := fun _ => rfl
  simp only [AH.periodMatrix_mulVec_eq, f, f', OrderDilation, fs_ap, secondHalf_append₃, rc_smul, mulVec_smul, smul_add, ← Nat.cast_smul_eq_nsmul ℂ, smul_mulVec, smul_smul]
  push_cast
  congr 2; field_simp; norm_num
theorem factor_dilation_pow (y) : fac Ω (OrderDilation e y) ^ e = fac ((16 * e) • Ω) y := by
  have := e1 (e := e)
  rw [fac, fac, ← exp_nat_mul, periodMatrix_mulVec_dilation]
  simp only [OrderDilation, fs_ap, rc_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 1; push_cast; field_simp
theorem sieg_mul (s : Sieg Ω) : Sieg (e • Ω) := by
  refine ⟨s.1.smul _, ?_⟩
  have := s.2.smul (a := (e : ℝ)) (Nat.cast_pos.2 (NeZero.pos e))
  convert this using 1
  ext; simp only [map_apply, Matrix.smul_apply]; simp
theorem mem_thetaOrderSpace_iff {F} : F ∈ ThetaFunctionsOfOrder Ω e ↔ LevelThetaCondition ((16 * e) • Ω) (16 * e) (F ∘ OrderDilation e) := by
  have := e0 (e := e)
  have := e1 (e := e)
  have z : ∀ a b : Fin g → ℤ, OrderDilation e (zr (ap a ((16 * e) • b))) = zr (4 • ap a b) := fun a b => by
    refine funext fun j => Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [OrderDilation, ap, fs, sn, zr, -Fin.natAdd_eq_addNat]
    field_simp; norm_num
  refine and_congr ⟨fun ⟨f, a, b⟩ => ⟨fun v => f ((4 * e : ℂ)⁻¹ • v), by fun_prop, fun y => ?_⟩,
    fun ⟨f, a, b⟩ => ⟨fun v => f ((4 * e : ℂ) • v), by fun_prop, fun x => ?_⟩⟩ ⟨fun h a b => by rw [← translateOfOrder_comp_dilation, z, h], fun h l => ?_⟩
  · rw [Function.comp, b, factor_dilation_pow, periodMatrix_mulVec_dilation]; rfl
  · obtain ⟨y, rfl⟩ := (De e).surjective x
    change F (OrderDilation e y) = fac Ω (OrderDilation e y) ^ e * f (_ • NormalizedPeriodMatrix Ω *ᵥ rc (OrderDilation e y))
    rw [factor_dilation_pow, periodMatrix_mulVec_dilation, smul_inv_smul₀ (mul_ne_zero (by norm_num) this)]
    exact b y
  · refine (De e).surjective.injective_comp_right ?_
    have := h (fs l) (sn l)
    rwa [← translateOfOrder_comp_dilation, z, show ap (fs l) (sn l) = l from vector_ext_of_halves (by simp) (by simp)] at this
theorem map_thetaOrderSpace (hF : AH.Facts2 g) (s : Sieg Ω) : (ThetaFunctionsOfOrder Ω e).map (LinearEquiv.funCongrLeft ℂ ℂ (De e)).toLinearMap = LevelThetaSubmodule ((16 * e) • Ω) (16 * e) := by
  ext G
  obtain ⟨F, rfl⟩ := (LinearEquiv.funCongrLeft ℂ ℂ (De e)).surjective G
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_thetaOrderSpace_iff, mem_thetaLevelSpace_iff hF (sieg_mul s) ⟨8 * e, by ring⟩]
  rfl
theorem finrank_thetaOrderSpace (hF : AH.Facts2 g) (s : Sieg Ω) : Module.finrank ℂ (ThetaFunctionsOfOrder Ω e) = (16 * e) ^ g := by
  rw [← finrank_thetaLevelSpace hF.toFacts (sieg_mul (e := 16 * e) s), ← map_thetaOrderSpace hF s, LinearEquiv.finrank_map_eq]
theorem thetaOrderSpace_irreducible (hF : AH.Facts2 g) (s : Sieg Ω) (W : Submodule ℂ (Vr g → ℂ)) {F} (h : F ∈ ThetaFunctionsOfOrder Ω e) (hW : F ∈ W) (n : F ≠ 0)
    (h1 : ∀ m, ∀ F ∈ W, translateOfOrder e (rr (4 * e) m) F ∈ W) : ThetaFunctionsOfOrder Ω e ≤ W := by
  have := e0 (e := e)
  rw [← Submodule.map_le_map_iff_of_injective (LinearEquiv.funCongrLeft ℂ ℂ (De e)).injective, map_thetaOrderSpace hF s]
  refine thetaLevelSpace_irreducible hF (sieg_mul s) ⟨8 * e, by ring⟩ _ (map_thetaOrderSpace (e := e) hF s ▸ Submodule.mem_map_of_mem h) (Submodule.mem_map_of_mem hW)
    ((LinearEquiv.map_ne_zero_iff _).2 n) ?_ ?_
  · rintro l _ ⟨G, hG, rfl⟩
    refine ⟨_, h1 (ap ((16 * e) • fs l) (sn l)) G hG, Eq.trans (congrArg (translateOfOrder e · G ∘ OrderDilation e) ?_) (translateOfOrder_comp_dilation _ G)⟩
    refine vector_ext_of_halves (fun i => ?_) fun i => ?_ <;> simp only [firstHalf_divVec, secondHalf_divVec, OrderDilation, fs_ap, secondHalf_append₃, firstHalf_intToRealVec, secondHalf_intToRealVec] <;>
      simp only [rr, zr, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul] <;> push_cast
    · rw [div_eq_iff (by positivity)]; ring
    · rw [div_eq_inv_mul]
  · rintro k _ ⟨G, hG, rfl⟩
    refine ⟨_, h1 (ap k 0) G hG, Eq.trans (congrArg (translateOfOrder e · G ∘ OrderDilation e) ?_) (translateOfOrder_comp_dilation _ G)⟩
    refine vector_ext_of_halves (fun i => ?_) fun i => ?_ <;> simp only [firstHalf_divVec, secondHalf_divVec, OrderDilation, fs_ap, secondHalf_append₃] <;>
      simp only [rr, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] <;> push_cast <;> ring
end

def Sp (Ω : Mat ℂ g) : Submodule ℂ (Vr g → ℂ) := Submodule.span ℂ (Set.range (X0 Ω))
theorem translateOfOrder_one (b : Vr g) (F) : translateOfOrder 1 b F = tr b F := funext fun x => by simp [translateOfOrder_apply, tr]
theorem pow_le (hF : Facts g) (s : Sieg Ω) (e) : Sp Ω ^ e ≤ ThetaFunctionsOfOrder Ω e := by
  have a : Sp Ω ≤ ThetaFunctionsOfOrder Ω 1 := Submodule.span_le.2 <| by
    rintro _ ⟨β, rfl⟩
    refine ⟨⟨_, AH.holomorphicTheta_differentiable s (ch β), fun x => by rw [pow_one, thetaChar_eq_factor_mul s]; rfl⟩, fun l => funext fun x => ?_⟩
    rw [translateOfOrder_one, tr, per4 hF s, ← mul_assoc, ← expTwoPiI_add₂, symplecticForm_antisymm₃ x]
    simp [neg_div, expTwoPiI_zero]
  induction e with
  | zero => exact Submodule.one_le.2 ⟨⟨1, differentiable_const 1, by simp⟩, fun l => funext fun x => by simp [translateOfOrder_apply, expTwoPiI_zero]⟩
  | succ e ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 fun F h G k => ?_
    obtain ⟨⟨f, a, b⟩, c⟩ := ih h
    obtain ⟨⟨f', a', b'⟩, c'⟩ := ‹Sp Ω ≤ _› k
    refine ⟨⟨f * f', a.mul a', fun x => by simp only [Pi.mul_apply, b, b']; ring⟩, fun l => funext fun x => ?_⟩
    rw [Pi.mul_apply, ← congrFun (c l), ← congrFun (c' l)]
    simp only [translateOfOrder_apply, Nat.cast_add, add_mul, add_div, expTwoPiI_add₂, Pi.mul_apply]
    ring

def sh (w : Vr g) : (Vr g → ℂ) →ₐ[ℂ] Vr g → ℂ := Pi.algHom _ _ fun x => Pi.evalAlgHom ℂ (fun _ => ℂ) (x + w)
theorem pair (hF : Facts g) (hR : RieRow) (hP : SupRow) (s : Sieg Ω) (w) {F G} (h : F ∈ Sp Ω ^ e) (k : G ∈ Sp Ω ^ e) :
    sh w F * sh (-w) G ∈ Sp Ω ^ (e * 2) := by
  have : (Sp Ω).map (sh w).toLinearMap * (Sp Ω).map (sh (-w)).toLinearMap ≤ Sp Ω ^ 2 := by
    rw [Sp, Submodule.map_span, Submodule.map_span, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, _, ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨κ, μ, R⟩ := nu_add hF hR hP s i j
    have : sh w (X0 Ω i) * sh (-w) (X0 Ω j) = ∑ h, (κ h * X0 Ω (μ h 2) w * X0 Ω (μ h 3) w) • (X0 Ω (μ h 0) * X0 Ω (μ h 1)) := funext fun x => by
      change X0 Ω i (x + w) * X0 Ω j (x + -w) = _
      rw [← sub_eq_add_neg, thetaChar_eq_factor_mul s, thetaChar_eq_factor_mul s, mul_mul_mul_comm, fac_par, rc_add, rc_sub, mulVec_add, mulVec_sub, R, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun h _ => by simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, thetaChar_eq_factor_mul s]; ring
    change sh w (X0 Ω i) * sh (-w) (X0 Ω j) ∈ Sp Ω ^ 2
    rw [this]
    refine sum_mem fun h _ => Submodule.smul_mem _ _ ?_
    rw [pow_two]
    exact Submodule.mul_mem_mul (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  rw [mul_comm e, pow_mul]
  refine pow_le_pow_left' this e ?_
  rw [mul_pow, ← Submodule.map_pow, ← Submodule.map_pow]
  exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem h) (Submodule.mem_map_of_mem k)

theorem Vo_pow (hF : AH.Facts2 g) (hR : RieRow) (hP : SupRow) (s : Sieg Ω) (r) : ThetaFunctionsOfOrder Ω (2 ^ r) = Sp Ω ^ 2 ^ r := by
  have m : X0 Ω 0 ^ 2 ^ r ∈ Sp Ω ^ 2 ^ r := Submodule.pow_mem_pow _ (Submodule.subset_span (Set.mem_range_self 0)) _
  refine (thetaOrderSpace_irreducible hF s _ (pow_le hF.toFacts s _ m) m (pow_ne_zero _ (tr_ne hF.toFacts s _)) fun m => ?_).antisymm (pow_le hF.toFacts s _)
  change Sp Ω ^ 2 ^ r ≤ (Sp Ω ^ 2 ^ r).comap (translateOfOrder (2 ^ r) (rr (4 * 2 ^ r) m))
  clear * - hF hR hP s
  induction r with
  | zero =>
    rw [pow_zero, pow_one]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨β, rfl⟩
    obtain ⟨γ, ζ, h⟩ := quarter hF.toFacts (rr (4 * 1) m + ch β) fun i => ⟨m i + iz β i, by simp [rr, ch, iz, add_div]⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, translateOfOrder_one, X0, tr_tr, h Ω s]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, rfl⟩))
  | succ r ih =>
    rw [pow_succ]
    nth_rewrite 1 [mul_two, pow_add]
    refine Submodule.mul_le.2 fun F h G k => ?_
    have z : rr (4 * 2 ^ r) m = rr (4 * (2 ^ r * 2)) m + rr (4 * (2 ^ r * 2)) m := by funext i; simp [rr]; field_simp; norm_num
    have := pair hF.toFacts hR hP s (rr (4 * (2 ^ r * 2)) m) h (ih k)
    rw [z] at this
    generalize rr (4 * (2 ^ r * 2)) m = t at this ⊢
    refine (congrArg (· ∈ Sp Ω ^ (2 ^ r * 2)) (funext fun x => ?_)).mpr this
    change ee _ * (F (x + t) * G (x + t)) = F (x + t) * (ee _ * G (x + -t + (t + t)))
    rw [mul_left_comm, show x + -t + (t + t) = x + t by abel]
    congr 3
    have := symplecticForm_self₄ t
    simp only [RealAlternatingForm, mulVec_add, mulVec_neg, add_dotProduct, dotProduct_add, dotProduct_neg] at this ⊢
    rw [this]; push_cast; ring

end MumfordTateTateForms.LG.LevelRing.H
