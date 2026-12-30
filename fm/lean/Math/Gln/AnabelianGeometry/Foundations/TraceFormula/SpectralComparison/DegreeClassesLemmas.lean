import Gln.AnabelianGeometry.Foundations.TraceFormula.SpectralComparison.LevelPullback
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function Cv.WhittakerUnfolding
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]
variable {X : Ce ka K} {D : WeightData ka K Om k} {Φ Ψ φ : ExtendedMatrixFamily X k → Om} {N' : B.HDiv X.kb X.L}

def IsPeriodicCuspForm (D : WeightData ka K Om k) (N' : B.HDiv X.kb X.L) (φ : ExtendedMatrixFamily X k → Om) : Prop := IsCuspFormWithoutCentralCharacter N' φ ∧ (∀ g, ¬ IsAdelicFamily g → φ g = 0) ∧ ∀ g, φ (az X D 1 * g) = φ g

theorem isPeriodicCuspForm_of_mem_cuspFormSpan (hN : 0 ≤ N') {Q} (h : φ ∈ CuspFormSpan X D N' Q) : IsPeriodicCuspForm D N' φ := by
  have z : IsPeriodicCuspForm D N' (0 : ExtendedMatrixFamily X k → Om) := ⟨⟨hN, by simp, by simp, fun _ _ _ _ _ => ⟨0, by simp⟩⟩, by simp, by simp⟩
  have l : ∀ (c : Om) a b, IsPeriodicCuspForm D N' a → IsPeriodicCuspForm D N' b → IsPeriodicCuspForm D N' (c • a + b) := fun c a b h h' =>
    ⟨HeckeRootBoundMain.c0_lin h.1 h'.1 c, fun g hg => by simp [h.2.1 g hg, h'.2.1 g hg], fun g => by simp [h.2.2, h'.2.2]⟩
  induction h using Submodule.span_induction with
  | mem f h => exact ⟨h.1, h.2.1, h.2.2.1⟩
  | zero => exact z
  | add a b _ _ h h' => simpa using l 1 a b h h'
  | smul c a _ h => simpa using l c a 0 h z

theorem mem_cuspFormSpan_of_isPeriodicCuspForm {Q} (h : IsPeriodicCuspForm D N' φ) (q : Q φ) : φ ∈ CuspFormSpan X D N' Q := Submodule.subset_span ⟨h.1, h.2.1, h.2.2, q⟩

theorem invariant_of_isC0 (h : IsCuspFormWithoutCentralCharacter N' φ) : Inv N' φ := fun g hg => ⟨h.2.1 g hg, fun c => h.2.2.1 g c hg⟩

omit [Field Om] in
theorem apply_zpow_mul_of_periodic {a : ExtendedMatrixFamily X k} (h : ∀ g, φ (a * g) = φ g) (r : ℤ) (g) : φ (a ^ r * g) = φ g := by
  let S : Subgroup (ExtendedMatrixFamily X k) := ⟨⟨⟨{c | ∀ g, φ (c * g) = φ g}, fun {a b} ha hb g => by rw [mul_assoc, ha, hb]⟩, fun g => by rw [one_mul]⟩,
    fun {a} ha g => by rw [← ha, mul_inv_cancel_left]⟩
  exact S.zpow_mem (x := a) h r g

theorem trace_eq_linearMap_trace_of_agree {Y : Submodule Om (ExtendedMatrixFamily X k → Om)} (hY : ∀ φ ∈ Y, ∀ g, ¬ IsAdelicFamily g → φ g = 0) {R} (T : Y →ₗ[Om] Y) (h : ∀ φ g, IsAdelicFamily g → (T φ).1 g = R φ.1 g) :
    trc X Y R = LinearMap.trace Om Y T := by
  have ex : ∃ T : Y →ₗ[Om] Y, ∀ φ g, IsAdelicFamily g → (T φ).1 g = R φ.1 g := ⟨T, h⟩
  refine (dif_pos ex).trans (congrArg _ (LinearMap.ext fun φ => Subtype.ext (funext fun g => ?_)))
  by_cases e : IsAdelicFamily g
  · rw [h _ _ e, ex.choose_spec _ _ e]
  · rw [hY _ (T φ).2 _ e, hY _ (Subtype.prop _) _ e]

theorem finite_levelCoset_support_of_hasFiniteSupportInDegree {d} (f : HasFiniteSupportInDegree N' d Ψ) : {c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N' | IsAdelicFamily c.out ∧ Ψ c.out ≠ 0}.Finite := by
  obtain ⟨R, f⟩ := f
  refine (R.finite_toSet.image fun t : ExtendedMatrixFamily X k => (t : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N')).subset fun c hc => ?_
  obtain ⟨-, t, p, q⟩ := f _ hc.1 hc.2
  exact ⟨t, p, (QuotientGroup.eq.2 (mem_jn_iff_kn.2 q)).trans c.out_eq'⟩

theorem Rop_eq_sum_levelCoset_support {d} (f : HasFiniteSupportInDegree N' d Ψ) (φ : ExtendedMatrixFamily X k → Om) :
    Rop X N' Ψ φ = ∑ c ∈ (finite_levelCoset_support_of_hasFiniteSupportInDegree f).toFinset, Ψ c.out • fun g => φ ((tf X)^[X.n - 1] (g * c.out)) := by
  funext g
  rw [convolution_eq_finsum_quotient, Finset.sum_apply, finsum_eq_sum_of_support_subset (s := (finite_levelCoset_support_of_hasFiniteSupportInDegree f).toFinset) _ fun c hc => by
    simpa using ite_ne_right_iff.1 (left_ne_zero_of_mul hc)]
  exact Finset.sum_congr rfl fun c hc => by rw [if_pos ((finite_levelCoset_support_of_hasFiniteSupportInDegree f).mem_toFinset.1 hc).1]; rfl

def KernelOperatorEnd {d} (f : HasFiniteSupportInDegree N' d Ψ) : Module.End Om (ExtendedMatrixFamily X k → Om) where
  toFun := Rop X N' Ψ
  map_add' a b := by ext g; simp [Rop_eq_sum_levelCoset_support f, mul_add, Finset.sum_add_distrib]
  map_smul' a b := by ext g; simp [Rop_eq_sum_levelCoset_support f, Finset.mul_sum, mul_left_comm]

theorem tf_iterate_mul_ad_degree (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (n : ℕ) (g u : ExtendedMatrixFamily X k) : (tf X)^[n] (g * u) = (tf X)^[n] g * (tf X)^[n] u ∧ (IsAdelicFamily ((tf X)^[n] g) ↔ IsAdelicFamily g) ∧
    B2.dg ((tf X)^[n] g) = B2.dg g := by
  have T := spectralTwistedFrobenius_of_premises h ka K X ℚ k hX hk
  induction n with
  | zero => exact ⟨rfl, Iff.rfl, rfl⟩
  | succ n ih =>
    simp only [iterate_succ_apply']
    refine ⟨by rw [ih.1, (T _ _).1], (T _ g).2.2.1.trans ih.2.1, Eq.trans ?_ ih.2.2⟩
    exact congrArg epsilon (funext fun d => propext ((T _ g).2.2.2.1 d))

theorem inv_rop_of_biinvariant (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N} (hP : IsPullbackDivisor X N N') (b : IsBiinvariant₂ N' Ψ) (hφ : Inv N' φ) : Inv N' (Rop X N' Ψ φ) := by
  have i := inv_comp_tf_iterate (spectralTwistedFrobenius_of_premises h) hX hk hP hφ (X.n - 1)
  refine fun g hg => ⟨fun γ => ?_, fun c hc => ?_⟩
  · refine finsum_congr fun c => finsum_congr fun e => ?_
    rw [mul_assoc]; exact congrArg _ ((i _ (ad_mul hg e)).1 γ)
  · rw [convolution_eq_finsum_quotient, convolution_eq_finsum_quotient, kernel_finsum_translate b i hg (isAdelicFamily_of_mem_level hc)]
    refine finsum_congr fun u => ?_
    split_ifs with e
    · rw [(b _ _ e (kn_inv hc)).1]
    · rfl

theorem Rop_eq_zero_of_not_adelic_and_az_periodic (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) (a : ∀ g, ¬ IsAdelicFamily g → φ g = 0) (b : ∀ g, φ (az X D 1 * g) = φ g) :
    (∀ g, ¬ IsAdelicFamily g → Rop X N' Ψ φ g = 0) ∧ ∀ g, Rop X N' Ψ φ (az X D 1 * g) = Rop X N' Ψ φ g := by
  refine ⟨fun g hg => finsum_eq_zero_of_forall_eq_zero fun c => finsum_eq_if.trans (ite_eq_right_iff.2 fun e => ?_), fun g => finsum_congr fun c => finsum_congr fun e => ?_⟩
  · rw [a _ fun z => hg ((ad_mul_iff e).1 ((tf_iterate_mul_ad_degree h hX hk _ _ 1).2.1.1 z)), mul_zero]
  · rw [mul_assoc, (tf_iterate_mul_ad_degree h hX hk _ _ _).1, iterate_fixed (tf_az_fixed h hX 1), b]

theorem isPeriodicCuspForm_operator (h : E0) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N} (hP : IsPullbackDivisor X N N') (b : IsBiinvariant₂ N' Ψ) {d} (f : HasFiniteSupportInDegree N' d Ψ) (a : IsPeriodicCuspForm D N' φ) : IsPeriodicCuspForm D N' (Rop X N' Ψ φ) := by
  have i := inv_rop_of_biinvariant h hX hk hP b (invariant_of_isC0 a.1)
  have z : ∀ n, (fun g => φ ((tf X)^[n] g)) ∈ B2.CuspidalFunctions X.kb X.L Om k := fun n => by
    induction n with
    | zero => exact ⟨a.2.1, a.1.2.2.2⟩
    | succ n ih => exact comp_twist_mem_forms h hX hk ih
  have : Rop X N' Ψ φ ∈ B2.CuspidalFunctions X.kb X.L Om k := by
    rw [Rop_eq_sum_levelCoset_support f]
    exact sum_mem fun c hc => Submodule.smul_mem _ _ (B2.mul_right_mem_cuspidalFunctions (z _) ((finite_levelCoset_support_of_hasFiniteSupportInDegree f).mem_toFinset.1 hc).1)
  exact ⟨⟨a.1.1, fun g hg => (i g hg).1, fun g c hg => (i g hg).2 c, this.2⟩, Rop_eq_zero_of_not_adelic_and_az_periodic h hX hk a.2.1 a.2.2⟩

theorem finsum_comp_eq_mul_finsum_of_ncard_fiber {A B : Type} (p : A → B) (F : B → Om) (m : ℕ) (hF : (support F).Finite) (h : ∀ a, {a' | p a' = p a}.Finite ∧ {a' | p a' = p a}.ncard = m) :
    ∑ᶠ a, F (p a) = m * ∑ᶠ b, F b * if b ∈ Set.range p then 1 else 0 := by
  have hf : ∀ b, {a | p a = b}.Finite := fun b => by
    by_cases e : b ∈ Set.range p
    · obtain ⟨a, rfl⟩ := e; exact (h a).1
    · exact Set.finite_empty.subset fun a ha => e ⟨a, ha⟩
  have := (finsum_mul_finite_and_comm F (fun b a => if p a = b then (1 : Om) else 0) hF fun b => (hf b).subset fun a ha => by simpa using ha).2
  rw [mul_finsum, ← finsum_congr (f := fun b => F b * ∑ᶠ a, if p a = b then (1 : Om) else 0) fun b => ?_, ← this]
  · refine finsum_congr fun a => ?_
    rw [finsum_eq_single _ (p a) fun b hb => by simp [hb.symm]]; simp
  · rw [mul_left_comm, finsum_eq_sum_of_support_subset (s := (hf b).toFinset) _ fun a ha => by simpa using ha,
      Finset.sum_congr rfl (g := fun _ => (1 : Om)) fun a ha => if_pos (show p a = b from (hf b).mem_toFinset.1 ha), Finset.sum_const, ← Set.ncard_eq_toFinset_card _ (hf b)]
    split_ifs with e
    · obtain ⟨a, rfl⟩ := e; simp [(h a).2]
    · rw [show {a | p a = b} = ∅ from Set.eq_empty_of_forall_notMem fun a ha => e ⟨a, ha⟩]; simp

theorem Cls_mk_eq_mk_iff_exists_doubleCoset {g u : ExtendedMatrixFamily X k} : (Quot.mk _ g : Cls N' k) = Quot.mk _ u ↔ ∃ γ c, IsInPrincipalCongruenceLevel N' c ∧ u = cst γ * g * c := by
  have m : ∀ a b : G X k, (cst (a * b) : ExtendedMatrixFamily X k) = cst a * cst b := fun _ _ => rfl
  have m' : ∀ a : G X k, (cst a⁻¹ : ExtendedMatrixFamily X k) = (cst a)⁻¹ := fun _ => rfl
  refine Equivalence.quot_mk_eq_iff ⟨fun g => ⟨1, 1, mem_jn_iff_kn.1 (one_mem _), funext fun V => by simp [cst]⟩, ?_, ?_⟩ _ _
  · rintro g _ ⟨γ, c, hc, rfl⟩
    exact ⟨γ⁻¹, c⁻¹, kn_inv hc, by rw [m']; group⟩
  · rintro g _ _ ⟨γ, c, hc, rfl⟩ ⟨γ', c', hc', rfl⟩
    exact ⟨γ' * γ, c * c', mem_jn_iff_kn.1 (mul_mem (mem_jn_iff_kn.2 hc) (mem_jn_iff_kn.2 hc')), by rw [m]; group⟩

theorem finsum_twisted_conj_eq_card_mul_Rop (h : E0) (hF : SupportedCharpolySet) (hX : X.IsValidConstantExtension) (hk : 1 ≤ k) {N} (hP : IsPullbackDivisor X N N') (b : IsBiinvariant₂ N' Ψ) (f : HasFiniteSupportInDegree N' 0 Ψ) {g : ExtendedMatrixFamily X k} (hg : IsAdelicFamily g)
    (hφ : ∀ u, IsAdelicFamily u → B2.dg u = B2.dg g → φ u = if (Quot.mk _ g : Cls N' k) = Quot.mk _ u then 1 else 0) :
    ∑ᶠ δ : G X k, Ψ (g⁻¹ * cst δ * tf X g) = Nat.card {γ // IsInPrincipalCongruenceLevel N' (g⁻¹ * cst γ * g)} * Rop X N' Ψ φ g := by
  have T := spectralTwistedFrobenius_of_premises h ka K X ℚ k hX hk
  have := hX.1
  have hB := FunctionFieldLFunctionRoots.base_holds _ _ hX.2.2.1
  have n1 := Nat.sub_add_cancel (one_le_constantExtensionDegree h hX)
  have t1 : ∀ u : ExtendedMatrixFamily X k, tf X ((tf X)^[X.n - 1] u) = u := fun u => by rw [← iterate_succ_apply' (tf X), Nat.succ_eq_add_one, n1, (T u u).2.1]
  have tb : Bijective (tg X : G X k → _) := by
    have : (tg X : G X k → _)^[X.n - 1 + 1] = id := by rw [n1]; exact funext (tg_iterate_n_eq_self h hX)
    exact ⟨Injective.of_comp (f := (tg X)^[X.n - 1]) (by rw [← iterate_succ, this]; exact injective_id),
      Surjective.of_comp (g := (tg X)^[X.n - 1]) (by rw [← iterate_succ', this]; exact surjective_id)⟩
  let t : ExtendedMatrixFamily X k →* ExtendedMatrixFamily X k := MonoidHom.mk' (tf X) fun a b => (T a b).1
  have key : ∀ a u : ExtendedMatrixFamily X k, ((g⁻¹ * tf X a : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N') = (g⁻¹ * tf X u : ExtendedMatrixFamily X k) ↔ IsInPrincipalCongruenceLevel N' (a⁻¹ * u) := fun a u => by
    rw [QuotientGroup.eq, mem_jn_iff_kn, ← (T (a⁻¹ * u) u).2.2.2.2.1 _ _ hP, (T _ _).1, show tf X a⁻¹ = (tf X a)⁻¹ from t.map_inv a]
    simp [mul_assoc]
  have := finite_rational_stabilizer₂ h hF hX hk (N' := N') hg
  rw [← finsum_comp_equiv (Equiv.ofBijective _ tb), convolution_eq_finsum_quotient]
  refine Eq.trans (finsum_congr fun γ => ?_) ((finsum_comp_eq_mul_finsum_of_ncard_fiber (fun γ : G X k => ((g⁻¹ * tf X (cst γ * g) : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N'))
    (fun c => if IsAdelicFamily c.out then Ψ c.out else 0) _ ((finite_levelCoset_support_of_hasFiniteSupportInDegree f).subset fun c hc => ite_ne_right_iff.1 hc) fun γ => ?_).trans (congrArg _ (finsum_congr fun c => ?_)))
  · obtain ⟨c, e⟩ := QuotientGroup.mk_out_eq_mul (LevelSubgroup₇ X k N') (g⁻¹ * tf X (cst γ * g))
    have hc := mem_jn_iff_kn.1 c.2
    have a := ad_inv_mul_cst_mul_tf h hX hk hg (tg X γ)
    rw [e, (T _ _).1, (T g g).2.2.2.2.2.1, ← mul_assoc, if_pos (ad_mul a (isAdelicFamily_of_mem_level hc)), (b _ _ a hc).2]; rfl
  · let e : {γ // IsInPrincipalCongruenceLevel N' (g⁻¹ * cst γ * g)} ≃ {a' | ((g⁻¹ * tf X (cst a' * g) : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N') = (g⁻¹ * tf X (cst γ * g) : ExtendedMatrixFamily X k)} :=
      Equiv.subtypeEquiv (Equiv.mulLeft γ) fun a => by
        rw [Set.mem_setOf_eq, eq_comm, key, show (cst (Equiv.mulLeft γ a) : ExtendedMatrixFamily X k) = cst γ * cst a from rfl]
        simp [mul_assoc]
    exact ⟨Set.finite_coe_iff.1 (.of_equiv _ e), (Nat.card_congr e).symm⟩
  · by_cases z : (if IsAdelicFamily c.out then Ψ c.out else 0) = 0
    · rw [z, zero_mul, zero_mul]
    obtain ⟨a, z⟩ := ite_ne_right_iff.1 z
    have i := tf_iterate_mul_ad_degree h hX hk (X.n - 1) (g * c.out) 1
    rw [hφ _ (i.2.1.2 (ad_mul hg a)) (by rw [i.2.2, (deg_mul_of_isDeg hB hg (f.choose_spec _ a z).1).1, add_zero])]
    refine congrArg _ (if_congr ?_ rfl rfl)
    rw [Cls_mk_eq_mk_iff_exists_doubleCoset]
    refine exists_congr fun γ => ?_
    have := key (cst γ * g) ((tf X)^[X.n - 1] (g * c.out))
    rw [t1, inv_mul_cancel_left, QuotientGroup.out_eq'] at this
    exact this.trans ⟨fun e => ⟨_, e, by rw [mul_inv_cancel_left]⟩, fun ⟨u, p, q⟩ => by rwa [q, inv_mul_cancel_left]⟩
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
