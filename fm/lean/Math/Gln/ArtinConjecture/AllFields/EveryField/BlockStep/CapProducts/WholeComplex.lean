import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CapProducts.Main
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace MetaplecticCaps
open Ch _root_.ArtinAllFields.Cx Lc _root_.ArtinAllFields.Cx.Blk _root_.ArtinAllFields.Cx.End EndMap AffineBundleTrace Topology Matrix
variable {p n q g : ℕ} [Fact p.Prime] [NeZero q] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {k : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q}
variable {M : ℕ} {B : Sh.Blk (n + 1) M K} {ζ : K} (co : Sh.Meta.IsCocycle X S B ζ k) {G : Type} [Group G] {𝔅 : Set (GA K n × G × R)} (ab : Absorbs p S 𝔅 (stab k))
  (hB : ∀ v, ¬ B.Has v n) (ep : ∀ x, eps p X.P R x = 1) {V : Rep.{0} R G} {c : List (ZMod q) → R}

include hB in
theorem tri_rad (w) : B.IsTri X (rad true w) 1 1 := by
  have e (i j : Fin (n + 1)) (h : j = .last n → j ≤ i) : (rad true w).val i j = (1 : Matrix _ _ (Af K)) i j := by
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [one_apply, (Fin.castSucc_ne_last _).symm] at h ⊢
  refine ⟨map_one _, fun v m i j => ?_, by simp, fun v i j l _ => by simp [e i j fun _ => l]⟩
  rw [e _ _ fun e => (hB v (by simpa [e] using Sh.Par.has_idx m j)).elim]
  simp [one_apply, (Sh.Par.idx_mono B v).injective.eq_iff]

variable (S) in
theorem exists_iwasawa_decomposition₁₃ (a : GA K (n + 1)) : ∃ u ∈ cong 1 K (n + 1), ∃ g t w, a = part Sᶜ a * part S u * part S (levi (g, 1)) * part S (levi (1, t)) * part S (rad true w) := by
  obtain ⟨b, m, h⟩ := BorelIwasawa.iwasawa a
  obtain ⟨w, l, rfl⟩ := (exists_rad_levi_iff true (g := b)).2 fun i => m (Fin.castSucc_lt_last i)
  refine ⟨_, h, l⁻¹.1, l⁻¹.2, -w, ?_⟩
  have e : levi (l⁻¹.1, 1) * levi (1, l⁻¹.2) = (levi l)⁻¹ := by rw [← map_mul, Prod.fst_mul_snd, map_inv]
  rw [eq_mul_inv_of_mul_eq e, rad_neg]
  generalize rad true w = x, levi l = y, levi ((1 : GA K n), l⁻¹.2) = z
  exact ga_ext fun v => by by_cases h : v ∈ S <;> simp [h, mul_assoc]

include co ab hB ep

theorem mult_high (γ) : Mult (coef S (cong p K (n + 1)) (X.ind S (Sh.indSub 𝔅 V) 1)) (k γ) := by
  rintro u f ⟨mem, inv, sm, C, cp, z⟩
  replace mem := ind_iff.1 mem
  obtain ⟨L, cL, eL⟩ : ∃ L : GA K n →* GA K (n + 1), Continuous L ∧ ∀ g, part S (levi (g, 1)) = L g :=
    ⟨(part S).comp (levi.comp (.inl ..)), by simp only [MonoidHom.coe_comp]; exact (continuous_part S).comp (continuous_levi.comp (.prodMk_left 1)), fun _ => rfl⟩
  have sl (x) : (fun g => f (x * L g)) ∈ Sh.indSub 𝔅 V := by simpa only [ep, eL, Units.val_one, one_smul] using (mem x).2.2
  have k₁ (a w) : k γ (a * part S (rad true w)) = k γ a := co.tri _ _ _ (tri_rad hB w) (one_mem _) (fun _ => ⟨1, by simp⟩) γ a
  have k₂ (a t) : k γ (a * part S (levi (1, t))) = k γ a := by rw [part_levi]; exact ab.snd t γ a
  have k₃ (a g b) (m : b ∈ 𝔅) : k γ (a * L (g * b.1)) = k γ (a * L g) := by rw [map_mul, ← mul_assoc, ← eL b.1, part_levi]; exact ab.fst b m γ _
  have loc (a) : ∀ᶠ x in 𝓝 a, ∀ g, u (k γ (x * L g)) • f (x * L g) = u (k γ (a * L g)) • f (a * L g) := by
    obtain ⟨C, cp, h⟩ := (sl a).2.2
    filter_upwards [((continuous_mul_const a⁻¹).tendsto' a 1 (mul_inv_cancel a)).eventually sm,
      unif (f := fun x y => k γ (x * y)) ((co.smooth γ).comp_continuous continuous_mul) (cp.image cL) a] with x e e' g
    replace e := e (a * L g)
    rw [mul_assoc, inv_mul_cancel_left] at e
    by_cases! c : ∃ b ∈ 𝔅, g * b.1 ∈ C
    · obtain ⟨b, m, c⟩ := c
      rw [e, ← k₃ _ _ b m, e' _ ⟨_, c, rfl⟩, k₃ _ _ b m]
    · rw [e, show f (a * L g) = 0 from h g c, smul_zero, smul_zero]
  have sm' : ∀ᶠ x in 𝓝 1, ∀ a, u (k γ (x * a)) • f (x * a) = u (k γ a) • f a := by
    have lc : IsLocallyConstant fun x g => u (k γ (x * L g)) • f (x * L g) := (IsLocallyConstant.iff_eventually_eq _).2 fun a => (loc a).mono fun _ => funext
    filter_upwards [sm, unif (f := fun x y g => u (k γ (x * y * L g)) • f (x * y * L g)) (lc.comp_continuous continuous_mul)
      (cp.mul ((isCompact_cong (p := 1)).image (continuous_part S))) 1] with x e e' a
    by_cases m : part Sᶜ a ∈ C
    · obtain ⟨j, l, g, t, w, h⟩ := exists_iwasawa_decomposition₁₃ S a
      rw [h, eL]
      simpa only [← mul_assoc, one_mul, k₁, k₂, (mem _).1, (mem _).2.1, MonoidHom.inv_apply, MonoidHom.mul_apply, MonoidHom.one_apply, MonoidHom.pow_apply, ep, one_pow, inv_one, Units.val_one, one_smul]
        using congrFun (e' _ (Set.mul_mem_mul m ⟨j, l, rfl⟩)) g
    · rw [e, z a m, smul_zero, smul_zero]
  refine ⟨(ind_iff (f := fun y => u (k γ y) • f y)).2 fun a => ⟨fun w => by simp only [k₁, (mem a).1], fun t => by simp only [k₂, (mem a).2.1, smul_comm (u _)], ?_⟩,
    fun j m a => by simp only [inv j m, co.off j (cong_anti (one_dvd p) m)], sm', C, cp, fun a n => smul_eq_zero_of_right _ (z a n)⟩
  simp only [ep, eL, Units.val_one, one_smul]
  refine ⟨fun b i g => ?_, ((((cL.const_mul a).mul_const a⁻¹).tendsto' 1 1 (by rw [map_one, mul_one, mul_inv_cancel])).eventually sm').mono fun x h g => ?_,
    (sl a).2.2.imp fun _ h => ⟨h.1, fun a n => smul_eq_zero_of_right _ (h.2 a n)⟩⟩
  · have := (sl a).1 b i g
    beta_reduce at this ⊢
    rw [map_smul, smul_comm, this, k₃ _ _ b i]
  · simpa only [map_mul, mul_assoc, inv_mul_cancel_left] using h (a * L g)

theorem isGauge_sys (A) : IsGauge (X.sys (coef S (cong p K (n + 1)) (X.ind S (Sh.indSub 𝔅 V) 1)) A) (fun (γ : GeneralLinearOver K (n + 1)) v => γ • v) (gauge k) where
  eqv γ a := ⟨1, (X.emb γ)⁻¹ * a, k γ⁻¹ a, fun _ => (one_smul ..).symm, fun v => by rw [gauge, gauge, ← map_inv, ← co.mul, ← _root_.mul_inv_rev]; rfl⟩
  sub _ _ := mult_high co ab hB ep _
  null _ _ _ _ m a l := smul_eq_zero_of_right _ (m a l)

theorem isGauge_rel (A₀ A) : IsGauge (X.rel (coef S (cong p K (n + 1)) (X.ind S (Sh.indSub 𝔅 V) 1)) A₀ A) (fun (γ : GeneralLinearOver K (n + 1)) v => γ • v) (gauge k) :=
  have h := isGauge_sys (V := V) co ab hB ep A
  ⟨h.eqv, fun s i u f m => ⟨h.sub s i u f m.1, fun a l => smul_eq_zero_of_right _ (m.2 a l)⟩, h.null⟩

theorem cap_endIn {𝓘} (st : X.IsStep S (Sh.indSub 𝔅 V) 1 𝓘) (cl : IsClass g c) : ∃ F : Module.End R (X.high S (Sh.indSub 𝔅 V) 1 𝓘 .univ).Ch, IsHom (-g) F ∧
    X.endIn S false (Sh.indSub 𝔅 V) 1 𝓘 _ ∘ₗ Sys.cap _ _ id g (mulBy c (gauge k)) = F ∘ₗ X.endIn S false (Sh.indSub 𝔅 V) 1 𝓘 _ := by
  have a (A) := (isGauge_sys (V := V) co ab hB ep A).isCocycle cl
  refine ⟨_, (a _).isHom X.valid_sys X.valid_sys, (LinearMap.cancel_right (st.bijective_endPart false).2).1 (Sys.hom_ext fun s ne f m => ?_)⟩
  have m' := (isMap_ends (E := {false})).sub s ne f m
  rw [List.map_id, id] at m'
  simp only [LinearMap.comp_apply]
  rw [isMap_ends.map_of m, List.map_id, id, st.endIn_of isMap_high m, (a _).cap_of X.valid_sys X.valid_sys m.1,
    ((isGauge_rel co ab hB ep _ _).isCap cl.1).cap_of X.valid_rel X.valid_rel m', List.map_id]
  by_cases z : s.take (s.length - g) = []
  · simp [z]
  exact st.endIn_of isMap_high (mulBy_mem ((isGauge_rel co ab hB ep _ _).sub _) (X.valid_rel.sub_anti z (List.take_subset ..) m) ..)

end MetaplecticCaps

end ArtinAllFields.EF.BlockStep₂
