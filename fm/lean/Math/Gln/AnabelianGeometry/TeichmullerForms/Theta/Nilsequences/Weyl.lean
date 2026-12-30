import Gln.AnabelianGeometry.TeichmullerForms.Theta.Nilsequences.UniformLimits

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta.Nil
open Filter Topology Module Siegel ComplexConjugate MeasureTheory
open scoped BigOperators TensorProduct

variable {p : ℕ} [Fact p.Prime] {U V W X Y I : Type*} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U]
  [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [NormedAddCommGroup W] [NormedSpace ℚ_[p] W]
  {ω η : Curvature p U} {F G : U → ℂ} {Λ : Submodule ℚ (Dual ℚ_[p] U)}

@[simp] theorem norm_stdChar_eq_one (x : ℚ_[p]) : ‖stdChar p x‖ = 1 := by
  simp [stdChar, e, Complex.norm_exp]

theorem star_stdChar (x : ℚ_[p]) : conj (stdChar p x) = stdChar p (-x) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_stdChar_eq_one x)]

theorem stdChar_eq_one_iff_norm_le {x : ℚ_[p]} : stdChar p x = 1 ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h => ?_, fun h => by simpa using stdChar_eq (x := x) (zero_mem _) (by simpa using h)⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
  have : fract x = k := by exact_mod_cast mul_left_cancel₀ Complex.two_pi_I_ne_zero (hk.trans (mul_comm _ _))
  simpa [this] using (Padic.nonarchimedean _ _).trans (max_le (norm_sub_fract x) (Padic.norm_int_le_one k))

theorem stdChar_eq_of_norm_sub_le {x y : ℚ_[p]} (h : ‖x - y‖ ≤ 1) : stdChar p x = stdChar p y := by
  rw [← sub_add_cancel x y, AddChar.map_add_eq_mul, stdChar_eq_one_iff_norm_le.2 h, one_mul]

@[fun_prop] theorem stdChar_continuous : Continuous (stdChar p) :=
  continuous_iff_continuousAt.2 fun x => tendsto_nhds_of_eventually_eq <| by
    filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
    exact stdChar_eq_of_norm_sub_le (mem_closedBall_iff_norm.1 hy)

@[simp] theorem norm_character (ξ : Dual ℚ_[p] U) (y : U) : ‖character ξ y‖ = 1 := norm_stdChar_eq_one _

theorem character_add (ξ : Dual ℚ_[p] U) (y z : U) : character ξ (y + z) = character ξ y * character ξ z := by
  simp [character, AddChar.map_add_eq_mul]

theorem add_character (ξ ζ : Dual ℚ_[p] U) (y : U) : character (ξ + ζ) y = character ξ y * character ζ y := by
  simp [character, AddChar.map_add_eq_mul]

theorem conj_character (ξ : Dual ℚ_[p] U) (y : U) : conj (character ξ y) = character (-ξ) y := star_stdChar _

@[simp] theorem zero_character (y : U) : character (0 : Dual ℚ_[p] U) y = 1 := by simp [character]

@[simp] theorem character_zero (ξ : Dual ℚ_[p] U) : character ξ 0 = 1 := by simp [character]

@[simp] theorem cross_tmul (f g : V →ₗ[ℚ_[p]] U) (ξ ζ : Dual ℚ_[p] U) :
    cross f g (ξ ⊗ₜ ζ) = (ξ ∘ₗ f) ⊗ₜ (ζ ∘ₗ g) := rfl

@[simp] theorem contract_tmul (γ : Dual ℚ (Dual ℚ_[p] U)) (ξ ζ : Dual ℚ_[p] U) :
    contract γ (ξ ⊗ₜ ζ) = γ ξ • ζ := rfl

@[simp] theorem value_tmul (y z : U) (ξ ζ : Dual ℚ_[p] U) : value y z (ξ ⊗ₜ ζ) = ξ y * ζ z := rfl

theorem cross_id (ω : Curvature p U) : cross .id .id ω = ω := by
  induction ω using TensorProduct.inductionOn <;> simp [*]

theorem cross_cross (f g : V →ₗ[ℚ_[p]] U) (f' g' : W →ₗ[ℚ_[p]] V) (ω : Curvature p U) :
    cross f' g' (cross f g ω) = cross (f ∘ₗ f') (g ∘ₗ g') ω := by
  induction ω using TensorProduct.inductionOn <;> simp [*, LinearMap.comp_assoc]

theorem cross_add_left (f f' g : V →ₗ[ℚ_[p]] U) (ω : Curvature p U) :
    cross (f + f') g ω = cross f g ω + cross f' g ω := by
  induction ω using TensorProduct.inductionOn <;> simp [*, LinearMap.comp_add, TensorProduct.add_tmul, add_add_add_comm]

theorem cross_add_right (f g g' : V →ₗ[ℚ_[p]] U) (ω : Curvature p U) :
    cross f (g + g') ω = cross f g ω + cross f g' ω := by
  induction ω using TensorProduct.inductionOn <;> simp [*, LinearMap.comp_add, TensorProduct.tmul_add, add_add_add_comm]

theorem cross_zero_left (g : V →ₗ[ℚ_[p]] U) (ω : Curvature p U) : cross 0 g ω = 0 := by
  induction ω using TensorProduct.inductionOn <;> simp [*]

theorem cross_zero_right (f : V →ₗ[ℚ_[p]] U) (ω : Curvature p U) : cross f 0 ω = 0 := by
  induction ω using TensorProduct.inductionOn <;> simp [*]

theorem comm_cross (f g : V →ₗ[ℚ_[p]] U) (ω : Curvature p U) :
    TensorProduct.comm ℚ _ _ (cross f g ω) = cross g f (TensorProduct.comm ℚ _ _ ω) := by
  induction ω using TensorProduct.inductionOn <;> simp [*]

theorem value_cross (f g : V →ₗ[ℚ_[p]] U) (ω : Curvature p U) (y z : V) :
    value y z (cross f g ω) = value (f y) (g z) ω := by
  induction ω using TensorProduct.inductionOn <;> simp [*]

theorem contract_cross (f g : V →ₗ[ℚ_[p]] U) (ω : Curvature p U) (γ : Dual ℚ (Dual ℚ_[p] V)) (y : V) :
    contract γ (cross f g ω) y = contract (γ ∘ₗ f.dualMap.restrictScalars ℚ) ω (g y) := by
  induction ω using TensorProduct.inductionOn <;> simp [*, LinearMap.dualMap_apply']

theorem contract_comm (ω : Curvature p U) (γ δ : Dual ℚ (Dual ℚ_[p] U)) :
    δ (contract γ (TensorProduct.comm ℚ _ _ ω)) = γ (contract δ ω) := by
  induction ω using TensorProduct.inductionOn <;> simp [*, mul_comm]

theorem ext_contract (h : ∀ γ, contract γ ω = contract γ η) : ω = η := by
  let b := Basis.ofVectorSpace ℚ (Dual ℚ_[p] U)
  have key (t : Curvature p U) (i j) : (b.tensorProduct b).repr t (i, j) = b.coord j (contract (b.coord i) t) := by
    induction t using TensorProduct.inductionOn <;> simp [*, mul_comm]
  exact (b.tensorProduct b).ext_elem fun (i, j) => by rw [key, key, h]

theorem countable_span {M : Type*} [AddCommGroup M] [Module ℚ M] {s : Set M} (hs : s.Countable) :
    (Submodule.span ℚ s : Set M).Countable := by
  have := hs.to_subtype
  rw [← Subtype.range_coe (s := s), ← Finsupp.range_linearCombination]
  exact Set.countable_range _

theorem fg_support (ω : Curvature p U) : (support ω).FG := by
  obtain ⟨s, rfl⟩ := TensorProduct.exists_finset ω
  refine (Submodule.fg_span (s.finite_toSet.image Prod.snd)).of_le ?_
  rintro _ ⟨γ, rfl⟩
  rw [LinearMap.flip_apply, map_sum]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ (γ i.1) (Submodule.subset_span ⟨i, hi, rfl⟩)

theorem countable_support (ω : Curvature p U) : (support ω : Set (Dual ℚ_[p] U)).Countable :=
  let ⟨s, hs⟩ := fg_support ω; hs ▸ countable_span s.countable_toSet

theorem isIsotropic_zero : IsIsotropic (0 : Curvature p U) := ⟨by simp, by simp⟩

theorem IsIsotropic.add (hω : IsIsotropic ω) (hη : IsIsotropic η) : IsIsotropic (ω + η) :=
  ⟨by rw [map_add, hω.comm, hη.comm, neg_add], by simp [hω.value, hη.value]⟩

theorem IsIsotropic.neg (hω : IsIsotropic ω) : IsIsotropic (-ω) :=
  ⟨by rw [map_neg, hω.comm], by simp [hω.value]⟩

theorem IsIsotropic.pull (hω : IsIsotropic ω) (f : V →ₗ[ℚ_[p]] U) : IsIsotropic (pull f ω) :=
  ⟨by rw [comm_cross, hω.comm, map_neg], by simp [value_cross, hω.value]⟩

theorem IsIsotropic.exists_map_eq (hω : IsIsotropic ω) (h : support ω ≤ Λ) :
    ∃ t, TensorProduct.map Λ.subtype Λ.subtype t = ω := by
  obtain ⟨r, hr⟩ := Λ.subtype.exists_leftInverse_of_injective Λ.ker_subtype
  have hr' (γ) : (r (contract γ ω) : Dual ℚ_[p] U) = contract γ ω :=
    congrArg Subtype.val (LinearMap.congr_fun hr ⟨_, h ⟨γ, rfl⟩⟩)
  have key (γ) (t : Curvature p U) : contract γ (TensorProduct.map Λ.subtype Λ.subtype (TensorProduct.map r r t)) =
      r (contract (γ ∘ₗ Λ.subtype ∘ₗ r) t) := by
    induction t using TensorProduct.inductionOn <;> simp [*]
  refine ⟨TensorProduct.map r r ω, ext_contract fun γ => ?_⟩
  rw [key, hr']
  refine Module.eval_apply_injective ℚ (LinearMap.ext fun δ => ?_)
  rw [Dual.eval_apply, Dual.eval_apply, ← contract_comm, ← contract_comm ω δ, hω.comm]
  simp [hr']

theorem countable_support_le (hΛ : (Λ : Set (Dual ℚ_[p] U)).Countable) :
    {ω : Curvature p U | IsIsotropic ω ∧ support ω ≤ Λ}.Countable := by
  refine (countable_span (hΛ.image2 hΛ (· ⊗ₜ[ℚ] ·))).mono fun ω h => ?_
  obtain ⟨t, rfl⟩ := h.1.exists_map_eq h.2
  clear h
  induction t with
  | tmul a b => exact Submodule.subset_span ⟨a, a.2, b, b.2, rfl⟩
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

theorem tendsto_bohr {l : Filter I} {f : I → U × Dual ℚ (Dual ℚ_[p] U)} : Tendsto f l (bohr Λ) ↔
    ∀ ξ ∈ Λ, Tendsto (fun i => ((f i).2 ξ : ℝ)) l (𝓝 0) ∧
      ∀ᶠ i in l, (f i).2 ξ ∈ awayInt p ∧ ‖ξ (f i).1 - (f i).2 ξ‖ ≤ 1 := by
  simp only [bohr, tendsto_iInf, tendsto_inf, tendsto_comap_iff, tendsto_principal]
  rfl

theorem bohr_real {ξ : Dual ℚ_[p] U} (h : ξ ∈ Λ) : Tendsto (fun n => (n.2 ξ : ℝ)) (bohr Λ) (𝓝 0) :=
  (tendsto_bohr.1 tendsto_id ξ h).1

theorem bohr_integral {ξ : Dual ℚ_[p] U} (h : ξ ∈ Λ) : ∀ᶠ n in bohr Λ, n.2 ξ ∈ awayInt p ∧ ‖ξ n.1 - n.2 ξ‖ ≤ 1 :=
  (tendsto_bohr.1 tendsto_id ξ h).2

theorem tendsto_of_rat_mul {l : Filter I} {f : I → ℚ_[p]} (h : ∀ r : ℚ, ∀ᶠ i in l, ‖r * f i‖ ≤ 1) :
    Tendsto f l (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (Padic.norm_p_lt_one (p := p))
  filter_upwards [h ((p : ℚ) ^ k)⁻¹] with i hi
  push_cast at hi
  rw [norm_mul, norm_inv, norm_pow, inv_mul_le_one₀ (pow_pos (norm_pos_iff.2 (NeZero.ne _)) _)] at hi
  simpa using hi.trans_lt hk

theorem bohr_padic {ξ : Dual ℚ_[p] U} (h : ξ ∈ Λ) : Tendsto (fun n => ξ n.1 - n.2 ξ) (bohr Λ) (𝓝 0) :=
  tendsto_of_rat_mul fun r => (bohr_integral (Λ.smul_mem r h)).mono fun n hn => by
    simpa [mul_sub, Rat.smul_def] using hn.2

theorem bohr_character {ξ : Dual ℚ_[p] U} (h : ξ ∈ Λ) : Tendsto (fun n => character ξ n.1) (bohr Λ) (𝓝 1) := by
  have : Continuous fun t : ℝ => e t := by unfold e; fun_prop
  refine ((this.tendsto' 0 1 (by simp)).comp (bohr_real h)).congr' ?_
  filter_upwards [bohr_integral h] with n hn
  simp [character, stdChar_eq hn.1 hn.2]

theorem IsIsotropic.tendsto_contract (hω : IsIsotropic ω) (h : support ω ≤ Λ) (a : U) :
    Tendsto (fun n => contract n.2 ω a) (bohr Λ) (𝓝 0) := by
  suffices Tendsto (fun n => Nil.value n.1 a ω - contract n.2 ω a) (bohr Λ) (𝓝 0) by
    simpa [hω.value] using this.neg
  obtain ⟨t, rfl⟩ := hω.exists_map_eq h
  clear h hω
  induction t with
  | tmul ξ ζ => simpa [sub_mul, Rat.smul_def] using (bohr_padic ξ.2).mul_const (ζ.1 a)
  | add s t hs ht => simpa [add_sub_add_comm] using hs.add ht

theorem bohr_anti {Λ' : Submodule ℚ (Dual ℚ_[p] U)} (h : Λ ≤ Λ') : bohr Λ' ≤ bohr Λ := biInf_mono h

theorem isCountablyGenerated_bohr (h : (Λ : Set (Dual ℚ_[p] U)).Countable) : (bohr Λ).IsCountablyGenerated := by
  have : Countable Λ := h.to_subtype
  rw [bohr, iInf_subtype']
  infer_instance

section weyl
variable (ω η) (m n : U × Dual ℚ (Dual ℚ_[p] U)) (F G) (y : U)

@[simp] theorem weyl_zero : weyl (0 : Curvature p U) n F y = F (y + n.1) := by simp [weyl]

@[simp] theorem norm_weyl : ‖weyl ω n F y‖ = ‖F (y + n.1)‖ := by simp [weyl]

theorem weyl_weyl : weyl ω m (weyl ω n F) y =
    stdChar p ((contract m.2 ω n.1 - contract n.2 ω m.1) / 2) * weyl ω (m + n) F y := by
  simp only [weyl, ← mul_assoc, ← AddChar.map_add_eq_mul, Prod.fst_add, Prod.snd_add, map_add,
    LinearMap.add_apply, add_assoc y]
  congr 2; ring

theorem weyl_sub : weyl ω n (fun y => F y - G y) y = weyl ω n F y - weyl ω n G y := mul_sub _ _ _

theorem weyl_mul : weyl (ω + η) n (fun y => F y * G y) y = weyl ω n F y * weyl η n G y := by
  simp only [weyl, mul_mul_mul_comm _ (F _), ← AddChar.map_add_eq_mul, map_add, LinearMap.add_apply]
  congr 2; ring

theorem weyl_star : weyl (-ω) n (fun y => conj (F y)) y = conj (weyl ω n F y) := by
  simp only [weyl, map_mul, star_stdChar, map_neg, LinearMap.neg_apply]
  congr 2; ring

theorem weyl_translate (a : U) :
    weyl ω n (fun y => F (y + a)) y = stdChar p (contract n.2 ω a) * weyl ω n F (y + a) := by
  simp only [weyl, ← mul_assoc, ← AddChar.map_add_eq_mul, map_add, add_right_comm y a]
  congr 2; ring

end weyl

theorem hasBase_iff : HasBase Λ ω F ↔ ∀ ε > 0, ∀ᶠ n in bohr Λ, ∀ y, ‖weyl ω n F y - F y‖ ≤ ε := by
  simp only [HasBase, Metric.uniformity_basis_dist_le.tendstoUniformly_iff_of_uniformity, Set.mem_ofPred_eq,
    dist_eq_norm']

theorem hasBase_iff_tendsto : HasBase Λ ω F ↔
    Tendsto (fun q : _ × U => weyl ω q.1 F q.2 - F q.2) (comap Prod.fst (bohr Λ)) (𝓝 0) := by
  rw [HasBase, tendstoUniformly_iff_tendsto, uniformity_eq_comap_nhds_zero, tendsto_comap_iff, prod_top]
  rfl

theorem HasBase.mono {Λ' : Submodule ℚ (Dual ℚ_[p] U)} (h : HasBase Λ ω F) (hΛ : Λ ≤ Λ') : HasBase Λ' ω F :=
  fun u hu => bohr_anti hΛ (h u hu)

theorem hasBase_zero (Λ) (ω : Curvature p U) : HasBase Λ ω fun _ => 0 := by
  simp [hasBase_iff_tendsto, weyl, tendsto_const_nhds]

theorem hasBase_const (Λ) (c : ℂ) : HasBase Λ (0 : Curvature p U) fun _ => c := by
  simp [hasBase_iff_tendsto, tendsto_const_nhds]

theorem hasBase_character {ξ : Dual ℚ_[p] U} (h : ξ ∈ Λ) : HasBase Λ 0 (character ξ) :=
  hasBase_iff.2 fun ε hε => ((bohr_character h).eventually (Metric.closedBall_mem_nhds _ hε)).mono fun n hn y => by
    simpa [character_add, ← mul_sub_one, dist_eq_norm] using hn

theorem HasBase.add (hF : HasBase Λ ω F) (hG : HasBase Λ ω G) : HasBase Λ ω fun y => F y + G y := by
  rw [hasBase_iff_tendsto] at *
  simpa only [weyl, mul_add, add_sub_add_comm, add_zero] using hF.add hG

theorem HasBase.const_mul (h : HasBase Λ ω F) (c : ℂ) : HasBase Λ ω fun y => c * F y := by
  rw [hasBase_iff_tendsto] at *
  simpa only [weyl, mul_sub, mul_left_comm c, mul_zero] using h.const_mul c

theorem HasBase.mul (hF : HasBase Λ ω F) (hG : HasBase Λ η G) (bF : Bounded F) (bG : Bounded G) :
    HasBase Λ (ω + η) fun y => F y * G y := by
  rw [hasBase_iff_tendsto] at *
  convert ((hF.mul hG).add ((bF.comp Prod.snd).mul_tendsto hG)).add ((bG.comp Prod.snd).mul_tendsto hF) using 2
  · rw [weyl_mul]; ring
  · simp

theorem HasBase.star (h : HasBase Λ ω F) : HasBase Λ (-ω) fun y => conj (F y) := by
  simpa only [hasBase_iff, weyl_star, ← map_sub, RCLike.norm_conj] using h

theorem HasBase.comp (h : HasBase Λ ω F) (f : V →ₗ[ℚ_[p]] U) :
    HasBase (Λ.map (f.dualMap.restrictScalars ℚ)) (pull f ω) fun y => F (f y) := by
  have : Tendsto (fun n => (f n.1, n.2 ∘ₗ f.dualMap.restrictScalars ℚ))
      (bohr (Λ.map (f.dualMap.restrictScalars ℚ))) (bohr Λ) :=
    tendsto_bohr.2 fun ξ hξ =>
      ⟨bohr_real (Submodule.mem_map_of_mem hξ), bohr_integral (Submodule.mem_map_of_mem hξ)⟩
  refine hasBase_iff.2 fun ε hε => (this.eventually (hasBase_iff.1 h ε hε)).mono fun n hn y => ?_
  simpa only [weyl, contract_cross, map_add] using hn (f y)

theorem HasBase.translate (h : HasBase Λ ω F) (hF : IsNilsequence ω F) (hΛ : support ω ≤ Λ) (a : U) :
    HasBase Λ ω fun y => F (y + a) := by
  obtain rfl | h0 := eq_or_ne F 0
  · exact h
  refine hasBase_iff.2 fun ε hε => ?_
  filter_upwards [hasBase_iff.1 h ε hε,
    (hF.isotropic h0).tendsto_contract hΛ a (Metric.closedBall_mem_nhds _ one_pos)] with n h₁ h₂ y
  rw [weyl_translate, stdChar_eq_one_iff_norm_le.2 (mem_closedBall_zero_iff.1 h₂), one_mul]
  exact h₁ _

theorem IsUniformLimit.hasBase (h : IsUniformLimit (HasBase Λ ω) F) : HasBase Λ ω F := by
  refine hasBase_iff.2 fun ε hε => ?_
  obtain ⟨G, hG, hd⟩ := h (ε / 3) (by positivity)
  filter_upwards [hasBase_iff.1 hG (ε / 3) (by positivity)] with n hn y
  have := (norm_weyl ω (fun y => F y - G y) n y).trans_le (hd _)
  simpa [weyl_sub, add_thirds] using norm_sub_le_of_le (norm_add_le_of_le this (hn y)) (hd y)

theorem isNilsequence_zero (ω : Curvature p U) : IsNilsequence ω fun _ => 0 :=
  ⟨bounded_const _, fun h => (h rfl).elim, hasBase_zero _ _⟩

theorem isNilsequence_const (c : ℂ) : IsNilsequence (0 : Curvature p U) fun _ => c :=
  ⟨bounded_const _, fun _ => isIsotropic_zero, hasBase_const _ _⟩

theorem isNilsequence_character (ξ : Dual ℚ_[p] U) : IsNilsequence (0 : Curvature p U) (character ξ) :=
  ⟨⟨1, by simp⟩, fun _ => isIsotropic_zero, hasBase_character trivial⟩

theorem IsNilsequence.add (hF : IsNilsequence ω F) (hG : IsNilsequence ω G) :
    IsNilsequence ω fun y => F y + G y := by
  obtain rfl | h := eq_or_ne F 0
  · simpa using hG
  · exact ⟨hF.bounded.add hG.bounded, fun _ => hF.isotropic h, hF.hasBase.add hG.hasBase⟩

theorem IsNilsequence.sum {s : Finset I} {F : I → U → ℂ} (h : ∀ i ∈ s, IsNilsequence ω (F i)) :
    IsNilsequence ω fun y => ∑ i ∈ s, F i y := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => .add) (isNilsequence_zero ω) h

theorem IsNilsequence.mul (hF : IsNilsequence ω F) (hG : IsNilsequence η G) :
    IsNilsequence (ω + η) fun y => F y * G y :=
  ⟨hF.bounded.mul hG.bounded, fun h : F * G ≠ 0 =>
    (hF.isotropic (left_ne_zero_of_mul h)).add (hG.isotropic (right_ne_zero_of_mul h)),
    hF.hasBase.mul hG.hasBase hF.bounded hG.bounded⟩

theorem IsNilsequence.zero_mul (hF : IsNilsequence (0 : Curvature p U) F) (hG : IsNilsequence ω G) :
    IsNilsequence ω fun y => F y * G y := zero_add ω ▸ hF.mul hG

theorem IsNilsequence.const_mul (hF : IsNilsequence ω F) (c : ℂ) : IsNilsequence ω fun y => c * F y :=
  (isNilsequence_const c).zero_mul hF

theorem IsNilsequence.sub (hF : IsNilsequence ω F) (hG : IsNilsequence ω G) :
    IsNilsequence ω fun y => F y - G y := by
  simpa [sub_eq_add_neg] using hF.add (hG.const_mul (-1))

theorem IsNilsequence.prod {s : Finset I} {ω : I → Curvature p U} {F : I → U → ℂ}
    (h : ∀ i ∈ s, IsNilsequence (ω i) (F i)) : IsNilsequence (∑ i ∈ s, ω i) fun y => ∏ i ∈ s, F i y := by
  induction s using Finset.cons_induction with
  | empty => exact isNilsequence_const 1
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons, Finset.prod_cons] using h.1.mul (ih h.2)

theorem IsNilsequence.star (hF : IsNilsequence ω F) : IsNilsequence (-ω) fun y => conj (F y) :=
  ⟨hF.bounded.star, fun h => (hF.isotropic (by rintro rfl; exact h (by ext; simp))).neg, hF.hasBase.star⟩

theorem IsNilsequence.mul_star (hF : IsNilsequence ω F) (hG : IsNilsequence ω G) :
    IsNilsequence (0 : Curvature p U) fun y => F y * conj (G y) := add_neg_cancel ω ▸ hF.mul hG.star

theorem IsNilsequence.comp (hF : IsNilsequence ω F) (f : V →ₗ[ℚ_[p]] U) :
    IsNilsequence (pull f ω) fun y => F (f y) :=
  ⟨hF.bounded.comp _, fun h => (hF.isotropic (by rintro rfl; exact h rfl)).pull f, (hF.hasBase.comp f).mono le_top⟩

theorem IsNilsequence.translate (hF : IsNilsequence ω F) (a : U) : IsNilsequence ω fun y => F (y + a) :=
  ⟨hF.bounded.comp _, fun h => hF.isotropic (by rintro rfl; exact h rfl), hF.hasBase.translate hF le_top a⟩

theorem IsUniformLimit.isNilsequence (h : IsUniformLimit (IsNilsequence ω) F) : IsNilsequence ω F :=
  ⟨h.bounded fun _ hG => hG.bounded,
    not_imp_comm.1 fun hω => (h.mono fun _ hG => not_imp_comm.1 hG.isotropic hω).eq,
    (h.mono fun _ hG => hG.hasBase).hasBase⟩

theorem IsNilsequence.uniformContinuous [FiniteDimensional ℚ_[p] U] (hF : IsNilsequence ω F) :
    UniformContinuous F := by
  have : Tendsto (fun h : U => (h, 0)) (𝓝 0) (bohr (p := p) ⊤) := tendsto_bohr.2 fun ξ _ => ⟨by simp, by
    filter_upwards [ξ.continuous_of_finiteDimensional.tendsto 0 (Metric.closedBall_mem_nhds _ one_pos)] with h hh
    simpa using hh⟩
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 (this.eventually (hasBase_iff.1 hF.hasBase _ (half_pos hε)))
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  simpa [weyl, dist_eq_norm] using (h (y := a - b) (by simpa [dist_eq_norm] using hab) b).trans_lt (half_lt_self hε)

end MainClauses.AnabelianReciprocity.Forms.Theta.Nil
