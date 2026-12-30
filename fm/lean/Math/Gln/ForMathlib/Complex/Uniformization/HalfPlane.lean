import Gln.ForMathlib.Complex.Holomorphic.QParameter
import Gln.ForMathlib.Complex.Uniformization.Surface
import Gln.ForMathlib.Group.CuspedFuchsianFamily

open Complex Filter Function Matrix.SpecialLinearGroup Metric Set Topology UpperHalfPlane
open scoped Manifold MatrixGroups Real

theorem Matrix.SpecialLinearGroup.coe_translation_smul (t : ℝ) (z : ℍ) :
    ((translation t • z : ℍ) : ℂ) = z + t := by
  rw [coe_specialLinearGroup_apply]
  simp

theorem Matrix.SpecialLinearGroup.translation_smul (t : ℝ) (z : ℍ) : translation t • z = t +ᵥ z :=
  UpperHalfPlane.ext (by simp [coe_translation_smul, add_comm])

namespace UpperHalfPlane

def deckGroup {α : Type*} (p : ℍ → α) : Subgroup SL(2, ℝ) where
  carrier := {γ | ∀ z, p (γ • z) = p z}
  one_mem' := by simp
  mul_mem' {γ δ} hγ hδ z := by rw [mul_smul, hγ, hδ]
  inv_mem' {γ} hγ z := by rw [← hγ, smul_inv_smul]

open scoped Pointwise in
theorem deckGroup_comp_inv_smul {α : Type*} (p : ℍ → α) (g : SL(2, ℝ)) :
    deckGroup (p <| g⁻¹ • ·) = MulAut.conj g • deckGroup p :=
  Subgroup.ext fun γ ↦ (MulAction.surjective g).forall.trans
    (by simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, deckGroup, mul_smul])

theorem dist_translation_le (t : ℝ) (z : ℍ) : dist (translation t • z) z ≤ |t| / z.im := by
  simpa [← coe_im, coe_translation_smul, Real.sqrt_mul_self z.coe_im_pos.le]
    using dist_le_dist_coe_div_sqrt (translation t • z) z

theorem coe_toSL2R_smul (w z : ℍ) : ((w.toSL2R • z : ℍ) : ℂ) = w.im * z + w.re := by
  have sq : (√w.im : ℂ) ^ 2 = w.im := mod_cast Real.sq_sqrt w.im_pos.le
  have ne : (√w.im : ℂ) ≠ 0 := mod_cast (Real.sqrt_pos.2 w.im_pos).ne'
  simp [coe_specialLinearGroup_apply, ← sq, field]

theorem im_smul_eq (γ : SL(2, ℝ)) (z : ℍ) : (γ • z).im = z.im / normSq (γ 1 0 * z + γ 1 1) := by
  simpa [denom] using! im_smul_eq_div_normSq (γ : GL (Fin 2) ℝ) z

theorem im_smul_mul_im_le {γ : SL(2, ℝ)} (le : 1 ≤ |γ 1 0|) (z : ℍ) : (γ • z).im * z.im ≤ 1 := by
  rw [im_smul_eq, div_mul_eq_mul_div]
  refine div_le_one_of_le₀ (le_trans ?_ (im_sq_le_normSq _)) (normSq_nonneg _)
  simpa [← sq, mul_pow, z.im_pos]

theorem eq_one_or_eq_neg_one_of_forall_smul_eq {γ : SL(2, ℝ)} (fixes : ∀ z : ℍ, γ • z = z) :
    γ = 1 ∨ γ = -1 := by
  obtain ⟨r, (scalar : _ = γ.1)⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.1
    ((forall_smul_eq_self_iff_mem_center (g := γ)).1 fixes)
  have sq : r = 1 ∨ r = -1 := by simpa [← scalar, Matrix.det_diagonal, -det_coe] using γ.det_coe
  refine sq.imp (fun eq ↦ Subtype.ext ?_) (fun eq ↦ Subtype.ext ?_) <;>
    simp [← scalar, eq, -Matrix.scalar_apply]

theorem exists_conj_apply_eq_zero {δ : SL(2, ℝ)} (free : ∀ z : ℍ, δ • z = z → δ = 1 ∨ δ = -1) :
    ∃ γ : SL(2, ℝ), (γ⁻¹ * δ * γ) 1 0 = 0 := by
  by_cases hc : δ 1 0 = 0
  · exact ⟨1, by simpa⟩
  have discr : 0 ≤ δ.1.discr := not_lt.1 fun elliptic ↦ by
    obtain rfl | rfl := free _ ((gl_smul_eq_self_iff_eq_fixedPt (g := δ) (by simp) elliptic).2 rfl)
    all_goals simp at hc
  obtain ⟨r, root⟩ := exists_quadratic_eq_zero (b := δ 1 1 - δ 0 0) (c := -δ 0 1) hc ⟨√δ.1.discr, by
    grind [Real.mul_self_sqrt, discrim, Matrix.discr_fin_two, Matrix.trace_fin_two,
      Matrix.det_fin_two]⟩
  let γ : SL(2, ℝ) := ⟨!![r, -1; 1, 0], by simp⟩
  have entries : γ.1 = !![r, -1; 1, 0] := rfl
  refine ⟨γ, .trans ?_ root⟩
  simp [entries, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct]
  ring

theorem exists_conj_eq_translation {δ : SL(2, ℝ)} (free : ∀ z : ℍ, δ • z = z → δ = 1 ∨ δ = -1)
    (slow : ∀ ε > 0, ∃ z : ℍ, dist (δ • z) z ≤ ε) :
    ∃ (γ : SL(2, ℝ)) (t : ℝ), (t ≤ 0 ∨ t = 1) ∧ ∀ z : ℍ, δ • γ • z = γ • translation t • z := by
  obtain ⟨γ, zero⟩ := exists_conj_apply_eq_zero free
  obtain ⟨a, t, affine⟩ := exists_SL2_smul_eq_of_apply_zero_one_eq_zero _ zero
  have conjugate (z : ℍ) : δ • γ • z = γ • (t +ᵥ a • z) := by
    simpa [mul_smul, inv_smul_eq_iff] using congrFun affine z
  obtain rfl : a = 1 := Subtype.ext <| Real.eq_one_of_pos_of_log_eq_zero a.2 <|
    eq_of_forall_dist_le fun ε pos ↦ by
      obtain ⟨z, le⟩ := (MulAction.surjective γ).exists.1 (slow ε pos)
      rw [conjugate, dist_smul] at le
      simpa [Real.log_mul a.2.ne' z.im_ne_zero] using (dist_log_im_le _ _).trans le
  obtain nonpos | pos := le_or_gt t 0
  · exact ⟨γ, t, .inl nonpos, by simpa [translation_smul] using conjugate⟩
  refine ⟨γ * toSL2R ⟨⟨0, t⟩, pos⟩, 1, .inr rfl, fun z ↦ ?_⟩
  rw [mul_smul, conjugate, mul_smul, smul_left_cancel_iff, UpperHalfPlane.ext_iff]
  simp [coe_translation_smul, coe_toSL2R_smul, mul_add, add_comm]

theorem mdifferentiable_specialLinearGroup_smul (γ : SL(2, ℝ)) : MDiff fun z : ℍ ↦ γ • z :=
  mdifferentiable_smul (g := γ) (by simp)

open ComplexConjugate

variable (w z : ℍ)

theorem sub_conj_ne_zero : z - conj (w : ℂ) ≠ 0 :=
  ne_of_apply_ne Complex.im (by simpa using (add_pos z.im_pos w.im_pos).ne')

noncomputable def cayley : ℂ := (z - w) / (z - conj (w : ℂ))

@[simp] theorem cayley_self : w.cayley w = 0 := by simp [cayley]

theorem norm_cayley : ‖w.cayley z‖ = Real.tanh (dist z w / 2) := by
    simp [cayley, tanh_half_dist, dist_eq_norm]

theorem norm_cayley_lt_iff {w z w' z' : ℍ} : ‖w.cayley z‖ < ‖w'.cayley z'‖ ↔
    dist z w < dist z' w' := by
  rw [norm_cayley, norm_cayley, ← Real.artanh_lt_artanh_iff (Real.tanh_bijOn.mapsTo trivial)
    (Real.tanh_bijOn.mapsTo trivial)]
  simp [Real.artanh_tanh, div_lt_div_iff_of_pos_right]

theorem norm_cayley_lt_one : ‖w.cayley z‖ < 1 := (w.norm_cayley z).trans_lt (Real.tanh_lt_one _)

theorem cayley_mem_ball : w.cayley z ∈ ball 0 1 := mem_ball_zero_iff.2 (w.norm_cayley_lt_one z)

theorem cayley_injective : Injective w.cayley := fun z z' eq ↦ UpperHalfPlane.ext <| by
  grind [cayley, w.sub_conj_ne_zero z, w.sub_conj_ne_zero z', w.sub_conj_ne_zero w]

variable {w z} in
@[simp] theorem cayley_eq_zero_iff : w.cayley z = 0 ↔ z = w :=
  w.cayley_injective.eq_iff' w.cayley_self

theorem mdifferentiable_cayley : MDiff w.cayley :=
  (mdifferentiable_coe.sub mdifferentiable_const).div
    (mdifferentiable_coe.sub mdifferentiable_const)
    w.sub_conj_ne_zero

theorem isOpenEmbedding_cayley : IsOpenEmbedding w.cayley :=
  w.mdifferentiable_cayley.isOpenEmbedding w.cayley_injective

theorem im_inverse_cayley_pos {u : ℂ} (hu : u ∈ ball 0 1) :
    0 < ((w - conj (w : ℂ) * u) / (1 - u)).im := by
  have lt : normSq u < 1 := by simpa [← Complex.sq_norm] using hu
  rw [div_im, ← sub_div]
  refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 (by aesop)))
  simp
  nlinarith [w.im_pos, normSq_apply u]

theorem range_cayley : range w.cayley = ball 0 1 := by
  refine (range_subset_iff.2 (by simp [norm_cayley_lt_one])).antisymm fun u hu ↦ ?_
  have ne : 1 - u ≠ 0 := sub_ne_zero.2 (by aesop)
  exact ⟨⟨_, w.im_inverse_cayley_pos hu⟩, by grind [cayley, w.sub_conj_ne_zero w]⟩

theorem exists_cayley_smul_eq_mul {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ γ : SL(2, ℝ), ∀ z : ℍ, w.cayley (γ • z) = c * I.cayley z := by
  obtain ⟨j, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c two_pos
  have unit : normSq j = 1 := by simpa [← Complex.sq_norm] using hc
  let γ : SL(2, ℝ) := ⟨!![j.re, j.im; -j.im, j.re], by simpa [normSq_apply] using unit⟩
  have affine (v : ℍ) : w.cayley (w.toSL2R • v) = (v - Complex.I) / (v + Complex.I) := by
    rw [← mul_div_mul_left _ _ (ofReal_ne_zero.2 w.im_ne_zero), cayley, coe_toSL2R_smul]
    congr 1 <;> simp [Complex.ext_iff, mul_add, mul_sub]
  refine ⟨w.toSL2R * γ, fun z ↦ ?_⟩
  let p : ℂ := γ 0 0 * z + γ 0 1
  let q : ℂ := γ 1 0 * z + γ 1 1
  have ne : q ≠ 0 := denom_ne_zero γ z
  have numerator : p - q * .I = j * (z - .I) := by apply Complex.ext <;> simp [p, q, γ] <;> ring
  have denominator : p + .I * q = j⁻¹ * (z + .I) := by
    apply Complex.ext <;> simp [p, q, γ, unit] <;> ring
  calc w.cayley ((w.toSL2R * γ) • z) = (p / q - .I) / (p / q + .I) := by
        simp [mul_smul, affine, coe_specialLinearGroup_apply, p, q]
    _ = (p - q * .I) / (p + .I * q) := by
        rw [div_sub' ne, div_add' _ _ _ ne, div_div_div_cancel_right₀ ne]
    _ = j ^ 2 * I.cayley z := by simp [numerator, denominator, mul_div_mul_comm, cayley, sq]

end UpperHalfPlane

variable {f : ℍ → ℂ} {φ ψ : ℍ → ℍ} {w : ℍ}

open ComplexConjugate in
theorem MDifferentiable.exists_comp_cayley (hf : MDiff f) (w : ℍ) :
    ∃ h, DifferentiableOn ℂ h (ball 0 1) ∧ h ∘ w.cayley = f := by
  let g (u : ℂ) : ℂ := (w - conj (w : ℂ) * u) / (1 - u)
  have hg : DifferentiableOn ℂ g (ball 0 1) :=
    .fun_div (by fun_prop) (by fun_prop) fun u hu ↦ sub_ne_zero.2 fun eq ↦ by simp [← eq] at hu
  have inverse (z : ℍ) : g (w.cayley z) = z := by
    grind [cayley, w.sub_conj_ne_zero z, w.sub_conj_ne_zero w]
  refine ⟨(f ∘ ofComplex) ∘ g, ?_, funext (by simp [inverse])⟩
  exact (UpperHalfPlane.mdifferentiable_iff.1 hf).comp hg fun _ ↦ w.im_inverse_cayley_pos

section Extremal

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p q : S} {F L : S → ℍ}

variable (p F) in
structure IsExtremalAt : Prop where
  mdifferentiable : MDiff F
  eq_of_apply_eq {x : S} : F x = F p → x = p
  exists_eq_mul {L : S → ℍ} : MDiff L →
    ∃ k : S → ℂ, MDiff k ∧ ∀ x, ‖k x‖ ≤ 1 ∧ (L p).cayley (L x) = k x * (F p).cayley (F x)

variable (w) in
theorem isExtremalAt_id : IsExtremalAt w id := by
  refine ⟨mdifferentiable_id, id, fun {φ} hφ ↦ ?_⟩
  obtain ⟨h, hh, eq⟩ := ((φ w).mdifferentiable_cayley.comp hφ).exists_comp_cayley w
  replace eq (z) : h (w.cayley z) = (φ w).cayley (φ z) := congrFun eq z
  have centre : h 0 = 0 := by simpa using eq w
  have maps : MapsTo h (ball 0 1) (closedBall (h 0) 1) := by
    simp [← w.range_cayley, MapsTo, centre, eq, (norm_cayley_lt_one ..).le]
  have slope := (differentiableOn_dslope (ball_mem_nhds 0 one_pos)).2 hh
  refine ⟨dslope h 0 ∘ w.cayley, fun z ↦ ?_, fun z ↦ ⟨?_, ?_⟩⟩
  · exact (slope.differentiableAt (isOpen_ball.mem_nhds
      (w.cayley_mem_ball z))).comp_mdifferentiableAt (w.mdifferentiable_cayley z)
  · simpa using norm_dslope_le_div_of_mapsTo_ball hh maps (w.cayley_mem_ball z)
  · simpa [centre, eq, mul_comm] using (sub_smul_dslope h 0 (w.cayley z)).symm

namespace IsExtremalAt

variable (hF : IsExtremalAt p F) (hL : MDiff L)
include hF hL

theorem dist_le (x : S) : dist (L x) (L p) ≤ dist (F x) (F p) := by
  obtain ⟨k, -, hk⟩ := hF.exists_eq_mul hL
  grw [← not_lt, ← norm_cayley_lt_iff, not_lt, (hk x).2, norm_mul, (hk x).1, one_mul]

theorem exists_eq_const_mul [IsManifold 𝓘(ℂ) 1 S] [PreconnectedSpace S] (ne : q ≠ p)
    (le : dist (F q) (F p) ≤ dist (L q) (L p)) :
    ∃ c, ‖c‖ = 1 ∧ ∀ x, (L p).cayley (L x) = c * (F p).cayley (F x) := by
  choose k hk le_one factor using hF.exists_eq_mul hL
  have one_le : 1 ≤ ‖k q‖ := by
    simpa [factor, mt hF.eq_of_apply_eq ne] using le_imp_le_of_lt_imp_lt norm_cayley_lt_iff.1 le
  have constant : ∀ x, k x = k q := hk.eq_of_forall_norm_le (le_one · |>.trans one_le)
  exact ⟨k q, (le_one q).antisymm one_le, by simpa only [constant] using factor⟩

end IsExtremalAt

end Extremal

namespace MDifferentiable

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {f : S → ℂ} (hf : MDiff f)
include hf

theorem exists_coe_eq (upper : ∀ x, 0 < (f x).im) : ∃ F : S → ℍ, MDiff F ∧ ∀ x, F x = f x :=
  mdifferentiable_coe.exists_comp_eq coe_injective hf (range_coe.ge <| upper ·)

theorem exists_cayley_eq (lt : ∀ x, ‖f x‖ < 1) (w : ℍ) :
    ∃ F : S → ℍ, MDiff F ∧ ∀ x, w.cayley (F x) = f x :=
  w.mdifferentiable_cayley.exists_comp_eq w.cayley_injective hf (by simpa [range_cayley])

end Surface

variable (hφ : MDiff φ)
include hφ

theorem schwarz_pick (z w : ℍ) : dist (φ z) (φ w) ≤ dist z w := (isExtremalAt_id w).dist_le hφ z

theorem exists_eq_smul (hψ : MDiff ψ) (inverse : ∀ z, ψ (φ z) = z) : ∃ γ : SL(2, ℝ),
    ∀ z, φ z = γ • z := by
  obtain ⟨z, ne⟩ := exists_ne UpperHalfPlane.I
  obtain ⟨c, unit, eq⟩ := (isExtremalAt_id .I).exists_eq_const_mul hφ ne
    (by simpa [inverse] using hψ.schwarz_pick (φ z) (φ .I))
  obtain ⟨γ, hγ⟩ := (φ .I).exists_cayley_smul_eq_mul unit
  exact ⟨γ, fun v ↦ (φ .I).cayley_injective ((eq v).trans (hγ v).symm)⟩

end MDifferentiable

namespace Complex

noncomputable abbrev puncturedDisc : Set ℂ := ball 0 1 \ {0}

@[inherit_doc] scoped[UpperHalfPlane] notation "𝔻*" => Complex.puncturedDisc

theorem isOpen_puncturedDisc : IsOpen 𝔻* := isOpen_ball.sdiff isClosed_singleton

theorem puncturedDisc_mem_nhdsNE : 𝔻* ∈ 𝓝[≠] 0 :=
  sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 one_pos) _

theorem qParam_add (z w : ℂ) : Periodic.qParam 1 (z + w) =
    Periodic.qParam 1 z * Periodic.qParam 1 w := by
  simp [Periodic.qParam, mul_add, exp_add]

@[simp] theorem qParam_one : Periodic.qParam 1 1 = 1 := by simp [Periodic.qParam]

end Complex

namespace UpperHalfPlane

variable {z w : ℍ}

noncomputable def nome (z : ℍ) : ℂ := Periodic.qParam 1 z

theorem norm_nome_lt_iff : ‖z.nome‖ < ‖w.nome‖ ↔ w.im < z.im := by
    simp [nome, Periodic.norm_qParam, Real.pi_pos]

theorem range_nome : range nome = 𝔻* := Set.ext fun _ ↦
  ⟨fun ⟨z, eq⟩ ↦
    eq ▸ ⟨by simpa using! Periodic.norm_qParam_lt_one one_pos z.im_pos, Periodic.qParam_ne_zero _⟩,
    fun hq ↦ ⟨⟨_, Periodic.im_invQParam_pos_of_norm_lt_one one_pos (by simpa using hq.1) hq.2⟩,
      Periodic.qParam_right_inv one_ne_zero hq.2⟩⟩

theorem nome_mem_puncturedDisc (z : ℍ) : z.nome ∈ 𝔻* := range_nome.le ⟨z, rfl⟩

@[simp] theorem nome_ne_zero (z : ℍ) : z.nome ≠ 0 := z.nome_mem_puncturedDisc.2

@[simp] theorem nome_translation_smul (t : ℝ) (z : ℍ) :
    (translation t • z).nome = Periodic.qParam 1 t * z.nome := by
  rw [nome, coe_translation_smul, add_comm, qParam_add, nome]

theorem nome_eq_nome_iff : z.nome = w.nome ↔ ∃ n : ℤ, z = translation n • w := by
  simp only [nome, Periodic.qParam, exp_eq_exp_iff_exists_int, UpperHalfPlane.ext_iff,
    coe_translation_smul]
  exact exists_congr fun n ↦ by grind [two_pi_I_ne_zero, ofReal_one, ofReal_intCast]

theorem mdifferentiable_nome : MDiff nome :=
  Periodic.differentiable_qParam.comp_mdifferentiable mdifferentiable_coe

theorem _root_.Function.Periodic.isCoveringMapOn_qParam :
    IsCoveringMapOn (Periodic.qParam 1) {0}ᶜ := by
  convert isCoveringMapOn_exp.comp_homeomorph (.mulLeft₀ _ two_pi_I_ne_zero)
  simp [Periodic.qParam, funext_iff]

theorem isLocalHomeomorph_nome : IsLocalHomeomorph nome :=
  (Periodic.isCoveringMapOn_qParam.isLocalHomeomorph Periodic.qParam_ne_zero).comp
    isOpenEmbedding_coe.isLocalHomeomorph

theorem tendsto_nome : Tendsto nome atImInfty (𝓝[≠] 0) :=
  (Periodic.qParam_tendsto one_pos).comp tendsto_coe_atImInfty

theorem apply_eq_of_nome_eq {α : Type*} {f : ℍ → α} (periodic : translation 1 ∈ deckGroup f)
    (eq : z.nome = w.nome) : f z = f w := by
  obtain ⟨n, rfl⟩ := nome_eq_nome_iff.1 eq
  simpa [← AddChar.map_zsmul_eq_zpow] using zpow_mem periodic n w

variable (u z : ℍ)

def shift : ℍ := ⟨u + z, add_pos u.im_pos z.im_pos⟩

@[simp] theorem coe_shift : (u.shift z : ℂ) = u + z := rfl

@[simp] theorem shift_im : (u.shift z).im = u.im + z.im := rfl

@[simp] theorem nome_shift : (u.shift z).nome = u.nome * z.nome := qParam_add ..

theorem shift_smul (t : ℝ) : u.shift (translation t • z) = translation t • u.shift z :=
  UpperHalfPlane.ext (by simp [coe_translation_smul, add_assoc])

theorem mdifferentiable_shift : MDiff u.shift := fun z ↦ by
  simpa [comp_def, ← coe_shift] using (mdifferentiableAt_ofComplex (u.shift z).im_pos).comp z
    (mdifferentiable_const.add mdifferentiable_coe z)

theorem tendsto_shift : Tendsto u.shift atImInfty atImInfty :=
  tendsto_comap_iff.2 (tendsto_atTop_add_const_left _ u.im tendsto_comap)

end UpperHalfPlane

namespace UpperHalfPlane

theorem exists_im_smul_eq {γ : SL(2, ℝ)} (ne : γ 1 0 ≠ 0) :
    ∃ z : ℍ, z.im = |γ 1 0|⁻¹ ∧ (γ • z).im = z.im :=
  ⟨⟨⟨-γ 1 1 / γ 1 0, |γ 1 0|⁻¹⟩, by simpa⟩, rfl, by simp [im_smul_eq, normSq_apply, field]⟩

variable {α : Type*} (p : ℍ → α) {g g' : SL(2, ℝ)} {z : ℍ} {η : ℝ}

def scalingMatrices : Set SL(2, ℝ) := {g | (deckGroup fun w ↦ p (g⁻¹ • w)).HasWidthOneCusp}

def thickPart (η : ℝ) : Set ℍ := {z | ∀ g ∈ scalingMatrices p, (g • z).im ≤ η}

variable {p}

theorem conj_translation_mem (hg' : g' ∈ scalingMatrices p) (g) :
    (g' * g⁻¹)⁻¹ * translation 1 * (g' * g⁻¹) ∈ deckGroup fun w ↦ p (g⁻¹ • w) :=
  fun w ↦ by simpa [mul_smul] using hg'.translation_mem (g' • g⁻¹ • w)

variable (hg : g ∈ scalingMatrices p) (hg' : g' ∈ scalingMatrices p)
include hg hg'

theorem im_smul_le (zero : (g' * g⁻¹) 1 0 = 0) (z : ℍ) : ((g' * g⁻¹) • z).im ≤ z.im := by
  set γ := g' * g⁻¹
  set δ := γ⁻¹ * translation 1 * γ
  obtain ⟨upper, lower⟩ : δ 0 1 = γ 1 1 ^ 2 ∧ δ 1 0 = -γ 1 0 ^ 2 := conj_translation_apply γ
  obtain ⟨n, eq⟩ : ∃ n : ℤ, δ = translation n ∨ δ = -translation n :=
    hg.eq_translation (conj_translation_mem hg' g) (by simp [lower, zero])
  have integer : γ 1 1 ^ 2 = n.natAbs :=
    calc γ 1 1 ^ 2 = |δ 0 1| := by rw [upper, abs_sq]
      _ = n.natAbs := by obtain eq | eq := eq <;> simp [eq]
  calc (γ • z).im = z.im / γ 1 1 ^ 2 := by simp [im_smul_eq, zero, sq]
    _ = z.im * (n.natAbs : ℝ)⁻¹ := by rw [integer, div_eq_mul_inv]
    _ ≤ z.im := mul_le_of_le_one_right z.im_pos.le n.natAbs.cast_inv_le_one

theorem exists_smul_eq_vadd_of_one_lt_im (lt : 1 < (g' • z).im * (g • z).im) :
    ∃ b : ℝ, ∀ w : ℍ, g' • w = b +ᵥ g • w := by
  let γ := g' * g⁻¹
  have zero : γ 1 0 = 0 := by_contra fun ne ↦ by
    have one_le : 1 ≤ |γ 1 0| := by
      simpa [conj_translation_apply γ, ne,
        -coe_mul] using hg.one_le (γ := γ⁻¹ * _ * γ) (conj_translation_mem hg' g)
    exact lt.not_ge (by simpa [γ, mul_smul] using im_smul_mul_im_le one_le (g • z))
  have zero' : γ⁻¹ 1 0 = 0 := by simpa [Matrix.adjugate_fin_two]
  have higher : z.im ≤ (γ • z).im := by
    simpa [γ, mul_smul] using im_smul_le hg' hg (by simpa [γ, -coe_mul] using zero') (γ • z)
  obtain ⟨a, b, affine⟩ := exists_SL2_smul_eq_of_apply_zero_one_eq_zero γ zero
  obtain rfl : a = 1 := Subtype.ext <| by
    simpa [congrFun affine, z.im_ne_zero] using higher.antisymm' (im_smul_le hg hg' zero z)
  exact ⟨b, fun w ↦ by simpa [γ, mul_smul] using congrFun affine (g • w)⟩

omit hg' in
theorem mem_thickPart (mem : (g • z).im ∈ Icc η⁻¹ η) : z ∈ thickPart p η := by
  refine fun g' hg' ↦ not_lt.1 fun lt ↦ ?_
  have pos : 0 < η := (im_pos _).trans_le mem.2
  obtain ⟨b, same⟩ := exists_smul_eq_vadd_of_one_lt_im hg hg' (z := z)
    (by grw [← mem.1, ← lt, mul_inv_cancel₀ pos.ne'])
  exact mem.2.not_gt (by simpa [same] using lt)

omit hg hg'

variable (p) in
theorem isPreconnected_thickPart : IsPreconnected (thickPart p 1) := by
  let foot (g : SL(2, ℝ)) (z : ℍ) := g⁻¹ • translation (g • z).re • I
  have nearest (z) : ∃ w ∈ thickPart p 1, (∀ x ∈ thickPart p 1, dist z w ≤ dist z x) ∧
      ∀ g ∈ scalingMatrices p, 1 < (g • z).im → foot g z = w := by
    by_cases! hz : ∀ g ∈ scalingMatrices p, (g • z).im ≤ 1
    · exact ⟨z, hz, by simp, fun g hg lt ↦ absurd (hz g hg) lt.not_ge⟩
    obtain ⟨g, hg, lt⟩ := hz
    refine ⟨foot g z,
      mem_thickPart hg (by simp [foot, translation_smul]), fun x hx ↦ ?_, fun g' hg' lt' ↦ ?_⟩
    · calc dist z (foot g z) = (g • z).im.log := by
            simp [← dist_smul g z, foot, dist_of_re_eq, translation_smul, (Real.log_pos lt).le]
        _ ≤ (g • z).im.log - (g • x).im.log :=
          (le_sub_self_iff _).2 (Real.log_nonpos (im_pos _).le (hx g hg))
        _ ≤ dist z x := (le_abs_self _).trans ((dist_log_im_le ..).trans_eq (dist_smul ..))
    · obtain ⟨b, same⟩ := exists_smul_eq_vadd_of_one_lt_im hg hg' (one_lt_mul_of_lt_of_le lt' lt.le)
      simp [foot, inv_smul_eq_iff (g := g'), same, translation_smul, add_vadd]
  choose r mem le eq using nearest
  have fixes {z} (hz : z ∈ thickPart p 1) : r z = z := by simpa [eq_comm] using le z z hz
  have range_eq : range r = thickPart p 1 :=
    (range_subset_iff.2 mem).antisymm fun z hz ↦ ⟨z, fixes hz⟩
  refine range_eq ▸ isPreconnected_range (continuous_iff_continuousAt.2 fun z ↦ ?_)
  by_cases! hz : ∀ g ∈ scalingMatrices p, (g • z).im ≤ 1
  · rw [ContinuousAt, fixes hz]
    exact tendsto_id.congr_dist
      (squeeze_zero (by simp) (le · z hz) (tendsto_iff_dist_tendsto_zero.1 tendsto_id))
  · obtain ⟨g, hg, lt⟩ := hz
    have height : ContinuousAt (fun w : ℍ ↦ (g • w).im) z := by fun_prop
    exact .congr (f := foot g) (by fun_prop) ((height.eventually_const_lt lt).mono (eq · g hg))

open scoped Pointwise in
theorem isGeneratedWithin_deckGroup (hp : (deckGroup p).HasWidthOneCusp) {R : ℝ}
    (dense : ∀ z ∈ thickPart p 1, ∃ δ ∈ deckGroup p, dist z (δ • I) < R / 2) :
    (deckGroup p).IsGeneratedWithin R := by
  have ball_eq (δ : SL(2, ℝ)) : δ • ball I (R / 2) = ball (δ • I) (R / 2) := Metric.smul_ball ..
  have meets (δ) (hδ : δ ∈ deckGroup p) : (thickPart p 1 ∩ δ • ball I (R / 2)).Nonempty := by
    have thick : δ • I ∈ thickPart p 1 :=
      mem_thickPart (g := δ⁻¹) (by simpa [scalingMatrices, hδ _]) (by simp)
    obtain ⟨_, -, lt⟩ := dense _ thick
    exact ⟨_, thick, smul_mem_smul_set (mem_ball_self (dist_nonneg.trans_lt lt))⟩
  have covers : thickPart p 1 ⊆ ⋃ δ ∈ deckGroup p, δ • ball I (R / 2) := by
    simpa only [ball_eq, subset_def, mem_iUnion₂, exists_prop]
  refine (Subgroup.le_closure_of_isPreconnected (isPreconnected_thickPart p) isOpen_ball covers
    meets).trans (Subgroup.closure_mono fun γ ⟨hγ, z, near, near'⟩ ↦ ⟨hγ, ?_⟩)
  show dist (γ • I) I ≤ R
  rw [ball_eq] at near
  linarith [dist_triangle_left (γ • I) I z, mem_ball.1 near, mem_ball.1 near']

end UpperHalfPlane
