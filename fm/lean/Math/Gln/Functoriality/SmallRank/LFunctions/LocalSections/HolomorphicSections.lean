import Gln.Functoriality.SmallRank.LFunctions.LocalSections.ZetaIntegralUntwisting
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer.LF
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {M : Mp n v ψ} {𝔣 : Fam n v} {Λ : 𝔣.Lam} {b0 : ℝ}

theorem mem_whittakerModel_iff (hΛ : 𝔣.Jac ψ Λ) {z W} :
    W ∈ 𝔣.FamilyWhittakerModel ψ z ↔ ∃ η ∈ 𝔣.InducedFamilySpace z, W = fun a => Λ z (rt a η) := by
  refine ⟨fun h => ?_, fun ⟨η, h, e⟩ => Submodule.subset_span ⟨Λ z, (hΛ.1 z).1, η, h, e⟩⟩
  induction h using Submodule.span_induction with
  | mem W h =>
    obtain ⟨Λ', h', ξ, hξ, rfl⟩ := h
    obtain ⟨c, hc⟩ := (hΛ.1 z).2.2 Λ' h'
    refine ⟨c • ξ, Submodule.smul_mem _ _ hξ, funext fun a => ?_⟩
    rw [hc _ (𝔣.isRightInvariantSpace_inducedFamilySpace z a ξ hξ), rightTranslate_smul, map_smul, smul_eq_mul]
  | zero => exact ⟨0, zero_mem _, funext fun a => by
      rw [(translate_eq_zero_iff (h := a)).2 rfl, map_zero]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a + b, add_mem ha hb, funext fun g => by rw [rightTranslate_add, map_add]; rfl⟩
  | smul c x _ hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨c • a, Submodule.smul_mem _ _ ha, funext fun g => by rw [rightTranslate_smul, map_smul]; rfl⟩
theorem flat_line (hF : StFlat M 𝔣) (hΛ : 𝔣.Jac ψ Λ) {ξ} (hξ : 𝔣.Flat ξ) (z : 𝔣.Z) (s : ℂ) (a) :
    Λ (fun i => z i + s) (rt a (ξ fun i => z i + s)) =
      ((‖a.val.det‖ : ℝ) : ℂ) ^ s * Λ z (rt a (ξ z)) := by
  rw [← hΛ.2.2 z s _ (𝔣.isRightInvariantSpace_inducedFamilySpace z a _ (hξ.1 z)), ← smul_eq_mul, ← map_smul]
  congr 1; funext g
  simp only [rt, (hF.2.1 ξ hξ).1 z s, LA.cpow_det_mul, Pi.smul_apply, smul_smul, mul_comm]
def sg (du : Bool) : ℤ := if du then -1 else 1
def PP (du : Bool) (P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) := if du then dualP P else P
theorem norm_det_cpow_mul_norm_det_twd_cpow (du : Bool) (a : GL (Fin n) (Fv F v)) (s : ℂ) :
    ((‖a.val.det‖ : ℝ) : ℂ) ^ (-(sg du * s)) * ((‖(signedDualTwist du a).val.det‖ : ℝ) : ℂ) ^ s = 1 := by
  have : ((‖a.val.det‖ : ℝ) : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, LA.det_ne]
  cases du
  · simp [sg, signedDualTwist, Complex.cpow_neg, this]
  · have h1 := LA.cpow_det_mul s a a⁻¹
    have h2 := LA.cpow_det_mul s (dSign n _) (starGL a)
    rw [norm_det_integralGLSubgroup dSign_mem_integralGLSubgroup, starGL_det] at h2
    simp only [sg, signedDualTwist, if_true, h2]
    simp only [mul_inv_cancel, Units.val_one, det_one, norm_one, Complex.ofReal_one, Complex.one_cpow] at h1
    simpa using h1.symm
theorem untwist_flat_whittakerFunctional (hF : StFlat M 𝔣) (hΛ : 𝔣.Jac ψ Λ) {ξ} (hξ : 𝔣.Flat ξ) (du) (z : 𝔣.Z) (s : ℂ) (a) :
    ((‖a.val.det‖ : ℝ) : ℂ) ^ (-(sg du * s)) * Λ (fun i => z i + s) (rt (signedDualTwist du a) (ξ fun i => z i + s)) =
      Λ z (rt (signedDualTwist du a) (ξ z)) := by
  rw [flat_line hF hΛ hξ, ← mul_assoc, norm_det_cpow_mul_norm_det_twd_cpow, one_mul]
theorem whittaker_signedDualTwist_mem (hΛ : 𝔣.Jac ψ Λ) (du) {z η} (h : η ∈ 𝔣.InducedFamilySpace z) :
    (fun a => Λ z (rt (signedDualTwist du a) η)) ∈ PP du (𝔣.FamilyWhittakerModel ψ z) := by
  cases du
  · exact (mem_whittakerModel_iff hΛ).2 ⟨η, h, rfl⟩
  · exact mem_dualWhittakerSpace.2 ⟨_, (mem_whittakerModel_iff hΛ).2 ⟨η, h, rfl⟩, rfl⟩
theorem untwist_whittaker_mem (hF : StFlat M 𝔣) (hΛ : 𝔣.Jac ψ Λ) {du} {z : 𝔣.Z} {s : ℂ} {f}
    (hf : IsInducedSection M 𝔣 du (fun i => z i + s) f) (x) :
    untwistByDetPower (sg du * s) (wh M 𝔣 Λ du (fun i => z i + s) f) x ∈ PP du (𝔣.FamilyWhittakerModel ψ z) := by
  obtain ⟨ξ, hξ, e⟩ := hF.1 _ _ (hf.1 x)
  convert whittaker_signedDualTwist_mem hΛ du (hξ.1 z) using 1
  funext a
  rw [← untwist_flat_whittakerFunctional hF hΛ hξ du z s, e]; rfl
theorem δnh_pos (μ : Fin n → ℤ) : 0 < δnh v μ :=
  Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (residueCard_pos₃ v) _
theorem whittakerSupportBound_mono {C C' : ℝ} {c c' : ℤ} {D D' : ℕ} {W : GL (Fin n) (Fv F v) → ℂ} (h : WhittakerSupportBound₂ v b0 C c D W)
    (h1 : C ≤ C') (h0 : 0 ≤ C') (h2 : c ≤ c') (h3 : D ≤ D') : WhittakerSupportBound₂ v b0 C' c' D' W := fun μ k hk => by
  refine ⟨fun a i j e => by have := (h μ k hk).1 a i j e; omega, (h μ k hk).2.trans ?_⟩
  have := δnh_pos (v := v) μ
  have := residueCard_pos₃ v
  have : (0 : ℝ) ≤ ∑ i, |(μ i : ℝ)| := by positivity
  gcongr
  linarith
theorem exists_common_whittakerSupportBound {ι : Type} [Fintype ι] {W : ι → GL (Fin n) (Fv F v) → ℂ}
    (h : ∀ i, ∃ C c D, WhittakerSupportBound₂ v b0 C c D (W i)) : ∃ C c D, 0 ≤ C ∧ ∀ i, WhittakerSupportBound₂ v b0 C c D (W i) := by
  choose C c D h using h
  refine ⟨∑ i, |C i|, ∑ i, |c i|, ∑ i, D i, by positivity, fun i => whittakerSupportBound_mono (h i) ?_ (by positivity) ?_ ?_⟩
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · exact (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  · exact Finset.single_le_sum (f := D) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
theorem whittakerSupportBound_sum {ι : Type} [Fintype ι] {W : ι → GL (Fin n) (Fv F v) → ℂ} {C c D}
    (h : ∀ i, WhittakerSupportBound₂ v b0 C c D (W i)) {r : ι → ℂ} {B : ι → ℝ} (hr : ∀ i, ‖r i‖ ≤ B i) :
    WhittakerSupportBound₂ v b0 ((∑ i, B i) * C) c D (∑ i, r i • W i) := fun μ k hk => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨fun a => ?_, (norm_sum_le _ _).trans ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero a
    exact (h i μ k hk).1 (right_ne_zero_of_mul hi)
  · simp only [mul_assoc, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hr i) (by simpa only [mul_assoc] using (h i μ k hk).2) (norm_nonneg _)
      ((norm_nonneg _).trans (hr i))
theorem exp_le (μ : Fin n → ℤ) (x : Fin n → ℝ) (h : ∀ i, |x i| ≤ b0) :
    qv v ^ (-∑ i, μ i * x i) ≤ qv v ^ (b0 * ∑ i, |(μ i : ℝ)|) := by
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ v).le ((neg_le_abs _).trans ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)
theorem exists_WBd_of_flat (h22 : WhittakerBoundGL 𝔣 ψ) (ha : InAdm 𝔣) (he : InExpGL 𝔣) (hΛ : 𝔣.Jac ψ Λ) (du) {ξ}
    (hξ : 𝔣.Flat ξ) {z : 𝔣.Z} (hz : ∀ i, |(z i).re| ≤ b0) :
    ∃ C c D, WhittakerSupportBound₂ v b0 C c D fun a => Λ z (rt (signedDualTwist du a) (ξ z)) := by
  obtain ⟨C, c, D, h⟩ := h22 ha he Λ hΛ du ξ hξ b0
  refine ⟨|C|, c, D, fun μ k hk => ⟨(h z hz μ k hk).1, ?_⟩⟩
  obtain ⟨π, hπ⟩ := (h z hz μ k hk).2
  refine hπ.trans ?_
  have := δnh_pos (v := v) μ
  have := residueCard_pos₃ v
  have := exp_le (v := v) μ (fun i => (sgn 𝔣 du z (𝔣.β.blk (π i))).re) fun i => by
    cases du <;> simpa [sgn] using hz _
  gcongr
  exact le_abs_self _
theorem fin_lifts (M : Mp n v ψ) {J : Subgroup M.K'} (hJ : IsOpen (J : Set M.K')) :
    ∃ T : Finset M.G, (∀ t ∈ T, M.pr t ∈ Kv n v) ∧ ∀ x, M.pr x ∈ Kv n v → ∃ t ∈ T, ∃ j ∈ J, x = t * M.s j := by
  classical
  have o : IsOpen ((J.map M.K'.subtype : Subgroup _) : Set (Sp n (Fv F v))) :=
    M.K'_open.isOpenMap_subtype_val _ hJ
  obtain ⟨T, h1, h2⟩ := cover_cosets o (isCompact_integralSp (n := n) (v := v))
  refine ⟨T.image M.lift ∪ T.image fun t => M.zz * M.lift t, fun t ht => ?_, fun x hx => ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image] at ht
    rcases ht with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simpa [M.proj_lift₂, M.metaplectic_pr_zz_eq_one] using h1 t ht
  · obtain ⟨t, ht, j, hj, e⟩ := h2 _ hx
    have : M.pr x = M.pr (M.lift t * M.s j) := by
      rw [map_mul, M.proj_lift₂, M.projSection]; simp only [Subgroup.coe_subtype] at e; rw [e]; group
    rcases M.eq_or_eq_central_mul_of_proj_eq this with a | a
    · exact ⟨_, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht), j, hj, a⟩
    · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht), j, hj, by rw [a, mul_assoc]⟩
def whittakerCombinationOnLine (Λ : 𝔣.Lam) (du : Bool) (z : 𝔣.Z) {m : ℕ} (r : Fin m → ℂ → ℂ) (f : Fin m → 𝔣.Z → M.G → 𝔣.Fn)
    (s : ℂ) : M.G → GL (Fin n) (Fv F v) → ℂ :=
  ∑ l, r l s • wh M 𝔣 Λ du (fun i => z i + s) (f l fun i => z i + s)
theorem sec_sum {ι : Type} (t : Finset ι) {P s} {f : ι → M.G → GL (Fin n) (Fv F v) → ℂ}
    (h : ∀ l, IsSec M P s (f l)) (r : ι → ℂ) : IsSec M P s (∑ l ∈ t, r l • f l) :=
  Finset.sum_induction _ _ (fun _ _ a b => a.add b) IsSec.zero fun l _ => (h l).smul _
theorem untwist_sum_smul {ι : Type} (t : Finset ι) (s) (f : ι → M.G → GL (Fin n) (Fv F v) → ℂ) (r : ι → ℂ) :
    untwistByDetPower s (∑ l ∈ t, r l • f l) = ∑ l ∈ t, r l • untwistByDetPower s (f l) := by
  funext x a
  simp only [untwistByDetPower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring
theorem holomorphicSection_whittakerCombinationOnLine (hF : StFlat M 𝔣) (h22 : WhittakerBoundGL 𝔣 ψ) (ha : InAdm 𝔣) (he : InExpGL 𝔣) (hΛ : 𝔣.Jac ψ Λ)
    (du) {z : 𝔣.Z} (hz : ∀ i, |(z i).re| ≤ b0) {m : ℕ} {r : Fin m → ℂ → ℂ} (hr : ∀ l, Ent (r l))
    {f : Fin m → 𝔣.Z → M.G → 𝔣.Fn} (hf : ∀ l, FlatSec M 𝔣 du (f l)) :
    HolSec M (PP du (𝔣.FamilyWhittakerModel ψ z)) b0 (sg du) fun s => untwistByDetPower (sg du * s) (whittakerCombinationOnLine Λ du z r f s) := by
  have lev : ∀ᶠ k : M.K' in 𝓝 1, ∀ l z x, f l z (x * M.s k) = f l z x :=
    eventually_all.2 fun l => IsOpen.mem_nhds (hF.2.2.2.2.2.1 du _ (hf l)).1 (by simp)
  let J := M.compactStabilizer fun x l z => f l z x
  have hJ : IsOpen (J : Set M.K') := (M.coe_compactStabilizer fun x l z => f l z x) ▸ LA.open_of_nhds M (fun x l z => f l z x) (by
    filter_upwards [lev] with k hk x
    funext l z; exact hk l z x)
  have hJ' : ∀ k ∈ J, ∀ l z x, f l z (x * M.s k) = f l z x := fun k hk l z x =>
    congrFun (congrFun ((M.coe_compactStabilizer _).subset hk x) l) z
  refine ⟨fun s _ => ?_, fun x a => ?_, ?_, fun ς _ => ?_⟩
  · simp only [whittakerCombinationOnLine, untwist_sum_smul]
    exact sec_sum _ (fun l => isSection_untwist ((hF.2.2.2.2.2.2 Λ hΛ).1 _ _ _ ((hf l).1 _)).1
      (untwist_whittaker_mem hF hΛ ((hf l).1 _))) _
  · refine Differentiable.differentiableOn ?_
    simp only [untwistByDetPower, whittakerCombinationOnLine, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Differentiable.mul (Differentiable.const_cpow (by fun_prop) (Or.inl (LA.ofReal_norm_det_ne_zero a))) ?_
    exact Differentiable.fun_sum fun l _ => (hr l).1.mul
      (line_ent (one_lt_residueCard₇ v) ((hF.2.2.2.2.2.2 Λ hΛ).2 du _ (hf l) x (signedDualTwist du a)) z).1
  · have := M.open_of_le (f := fun x (s : {s : ℂ // b0 + 1 < sg du * s.re}) =>
        untwistByDetPower (sg du * s.1) (whittakerCombinationOnLine Λ du z r f s.1) x) hJ fun k hk x => by
      funext s a
      simp only [untwistByDetPower, whittakerCombinationOnLine, Finset.sum_apply, Pi.smul_apply, wh, hJ' k hk]
    convert this using 1
    ext k
    exact ⟨fun h x => funext fun s => h s.1 s.2 x, fun h s hs x => congrFun (h x) ⟨s, hs⟩⟩
  · obtain ⟨T, h1, h2⟩ := fin_lifts M hJ
    obtain ⟨C, c, D, -, hW⟩ := exists_common_whittakerSupportBound (b0 := b0) (ι := Fin m × T)
      (W := fun p a => Λ z (rt (signedDualTwist du a) (f p.1 z p.2.1)))
      fun p => exists_WBd_of_flat h22 ha he hΛ du ((hf p.1).2 _ (h1 _ p.2.2)) hz
    choose B hB using fun l => (hr l).2 (sg du * ς) (sg du * ς)
    refine ⟨(∑ l, B l) * C, c, D, fun s hs x hx => ?_⟩
    obtain ⟨t, ht, j, hj, rfl⟩ := h2 x hx
    have e : s.re = sg du * ς := by rw [← hs]; cases du <;> simp [sg]
    convert whittakerSupportBound_sum (fun l => hW (l, ⟨t, ht⟩)) fun l => hB l s e.ge e.le using 1
    simp only [whittakerCombinationOnLine, untwist_sum_smul, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1; funext a
    simp only [untwistByDetPower, wh, hJ' j hj]
    exact untwist_flat_whittakerFunctional hF hΛ ((hf l).2 _ (h1 _ ht)) du z s a
end SymplecticTransfer.LF
