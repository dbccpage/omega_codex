import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.CharacteristicP.FieldDecomposition

namespace AbsoluteGrothendieck.SenDataFromTilt.CharP

open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]
variable (TD : CyclotomicTiltData p Cb)

def kerChiFixedTiltField : Subfield Cb where
  carrier := tiltKerChiFixed p
  zero_mem' := fun σ _ => smul_zero σ
  one_mem' := fun σ _ => smul_one σ
  add_mem' := fun {x y} hx hy σ hσ => by rw [smul_add, hx σ hσ, hy σ hσ]
  mul_mem' := fun {x y} hx hy σ hσ => by rw [smul_mul', hx σ hσ, hy σ hσ]
  neg_mem' := fun {x} hx σ hσ => by rw [smul_neg, hx σ hσ]
  inv_mem' := fun x hx σ hσ => by rw [smul_inv'', hx σ hσ]

theorem mem_kerChiFixedTiltField_iff {x : Cb} : x ∈ kerChiFixedTiltField (p := p) (Cb := Cb) ↔ x ∈ (tiltKerChiFixed p : Set Cb) :=
  Iff.rfl

include TD in
theorem continuous_tilt_galois_smul (σ : baseGaloisGroup p) : Continuous fun x : Cb => σ • x :=
  AddMonoidHomClass.continuous_of_bound (DistribMulAction.toAddMonoidHom Cb σ) 1
    (fun x => by rw [one_mul]; exact le_of_eq (TD.isom σ x))

include TD in
theorem isClosed_tiltKerChiFixed : IsClosed (tiltKerChiFixed p : Set Cb) := by
  have : (tiltKerChiFixed p : Set Cb) = ⋂ σ ∈ cyclotomicCharKer p, {x : Cb | σ • x = x} := by
    ext x; simp [tiltKerChiFixed, isFixedBySubgroup]
  rw [this]
  exact isClosed_biInter fun σ _ => isClosed_eq (continuous_tilt_galois_smul TD σ) continuous_id

theorem cyclotomicCharKer_normal : (cyclotomicCharKer p).Normal := by
  unfold cyclotomicCharKer; infer_instance

theorem smul_mem_tiltKerChiFixed (γ : baseGaloisGroup p) {x : Cb} (hx : x ∈ (tiltKerChiFixed p : Set Cb)) :
    γ • x ∈ (tiltKerChiFixed p : Set Cb) := by
  intro τ hτ
  have h : γ⁻¹ * τ * γ ∈ cyclotomicCharKer p := by
    have := (cyclotomicCharKer_normal (p := p)).conj_mem τ hτ γ⁻¹
    rwa [inv_inv] at this
  calc τ • γ • x = γ • (γ⁻¹ * τ * γ) • x := by
        rw [← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = γ • x := by rw [hx _ h]

def gammaOnFixedTiltField (γ : baseGaloisGroup p) : (kerChiFixedTiltField (p := p) (Cb := Cb)) ≃+* (kerChiFixedTiltField (p := p) (Cb := Cb)) where
  toFun x := ⟨γ • (x : Cb), smul_mem_tiltKerChiFixed γ x.2⟩
  invFun x := ⟨γ⁻¹ • (x : Cb), smul_mem_tiltKerChiFixed γ⁻¹ x.2⟩
  left_inv x := Subtype.ext (inv_smul_smul γ (x : Cb))
  right_inv x := Subtype.ext (smul_inv_smul γ (x : Cb))
  map_mul' x y := Subtype.ext (smul_mul' γ (x : Cb) (y : Cb))
  map_add' x y := Subtype.ext (smul_add γ (x : Cb) (y : Cb))

theorem gammaOnFixedTiltField_coe (γ : baseGaloisGroup p) (x : kerChiFixedTiltField (p := p) (Cb := Cb)) :
    ((gammaOnFixedTiltField γ x : kerChiFixedTiltField (p := p) (Cb := Cb)) : Cb) = γ • (x : Cb) := rfl

theorem eps_mem_tiltKerChiFixed (n : ℕ) : TD.eps n ∈ (tiltKerChiFixed p : Set Cb) :=
  fun σ hσ => AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.smul_eps_of_mem_cyclotomicCharKer (AbsoluteGrothendieck.SenDataFromTilt.CyclotomicKernelFixedField₂.toPreTiltData TD) σ hσ n

theorem tilt_eps_ne_zero (n : ℕ) : TD.eps n ≠ 0 := by
  intro h; have := norm_tilt_eps_eq_one TD n; rw [h, norm_zero] at this; exact zero_ne_one this

def epsUnitOfFixedTiltField (n : ℕ) : (kerChiFixedTiltField (p := p) (Cb := Cb))ˣ :=
  Units.mk0 ⟨TD.eps n, eps_mem_tiltKerChiFixed TD n⟩ (fun h => tilt_eps_ne_zero TD n (congrArg Subtype.val h))

theorem epsUnitOfFixedTiltField_coe (n : ℕ) :
    (((epsUnitOfFixedTiltField TD n : (kerChiFixedTiltField (p := p) (Cb := Cb))ˣ) : kerChiFixedTiltField (p := p) (Cb := Cb)) : Cb) =
      TD.eps n := rfl

theorem tilt_norm_natCast_eq_one_of_not_dvd (k : ℕ) (hk : ¬ p ∣ k) : ‖(k : Cb)‖ = 1 := by
  have hp : p.Prime := Fact.out
  have hk0 : (k : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h1 := ZMod.pow_card_sub_one_eq_one hk0
  have h2 : (k : Cb) ^ (p - 1) = 1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) Cb) h1
    simpa using this
  have h3 : ‖(k : Cb)‖ ^ (p - 1) = 1 := by rw [← norm_pow, h2, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by have := hp.two_le; omega)).mp h3

theorem norm_eps_one_zpow_sub_one (v : ℤ) (hv : ¬ (p : ℤ) ∣ v) :
    ‖TD.eps 1 ^ v - 1‖ = ‖normFieldUniformizer p TD 1‖ := by
  have he1 := norm_tilt_eps_eq_one TD 1
  have hvp := norm_tiltUniformizer_lt_one TD 1
  have hnat : ∀ k : ℕ, ¬ p ∣ k → ‖TD.eps 1 ^ k - 1‖ = ‖normFieldUniformizer p TD 1‖ := by
    intro k hk
    have hgeo : TD.eps 1 ^ k - 1 = (TD.eps 1 - 1) * ∑ i ∈ Finset.range k, TD.eps 1 ^ i := by
      rw [mul_comm, geom_sum_mul]
    have hterm : ∀ i, ‖TD.eps 1 ^ i - 1‖ ≤ ‖normFieldUniformizer p TD 1‖ := by
      intro i
      rw [show TD.eps 1 ^ i - 1 = (TD.eps 1 - 1) * ∑ j ∈ Finset.range i, TD.eps 1 ^ j by
        rw [mul_comm, geom_sum_mul], norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
      rw [norm_pow, he1, one_pow]
    have hsum : ‖∑ i ∈ Finset.range k, TD.eps 1 ^ i‖ = 1 := by
      have e : ∑ i ∈ Finset.range k, TD.eps 1 ^ i =
          (k : Cb) + ∑ i ∈ Finset.range k, (TD.eps 1 ^ i - 1) := by
        rw [Finset.sum_sub_distrib]; simp
      have hk1 := tilt_norm_natCast_eq_one_of_not_dvd (Cb := Cb) k hk
      have hrest : ‖∑ i ∈ Finset.range k, (TD.eps 1 ^ i - 1)‖ < 1 :=
        lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
          fun i _ => hterm i) hvp
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hk1]; exact hrest.ne'),
        hk1]
      exact max_eq_left hrest.le
    rw [hgeo, norm_mul, hsum, mul_one]; rfl
  rcases Int.eq_nat_or_neg v with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast]
    exact hnat k (fun h => hv (by exact_mod_cast h))
  · have hk : ¬ p ∣ k := fun h => hv (by rw [dvd_neg]; exact_mod_cast h)
    have hne := tilt_eps_ne_zero TD 1
    rw [zpow_neg, zpow_natCast]
    have e : (TD.eps 1 ^ k)⁻¹ - 1 = -(TD.eps 1 ^ k)⁻¹ * (TD.eps 1 ^ k - 1) := by
      field_simp; ring
    rw [e, norm_mul, norm_neg, norm_inv, norm_pow, he1, one_pow, inv_one, one_mul]
    exact hnat k hk

theorem dc_T23 (hp3 : 3 ≤ p) (hEm : normFieldLevelProps p TD) (hdense : laurentUnionDense p TD)
    (descentField2 : gammaActionOnNormField p TD) : TiltTateSenConditions p TD := by
  classical
  intro m u γ hm hpu hχ
  have hm1 : 1 ≤ m := by omega
  have hp1 := one_lt_prime_cast_real (p := p)
  have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hdec := normFieldDecomposition_of_laurentUnionDense TD hEm hdense m hm
  obtain ⟨hγeps, hγEm, hγc⟩ := descentField2 m u γ hm1 hχ
  have hC2 : 1 ≤ tateSenConstTwo p m := one_le_tateSenConstTwo m
  set E0f := kerChiFixedTiltField (p := p) (Cb := Cb) with hE0f
  haveI : CompleteSpace E0f := by
    have h : IsClosed (E0f : Set Cb) := isClosed_tiltKerChiFixed TD
    exact h.completeSpace_coe
  set K := normFieldLevelSubfield TD hEm m hm1 with hK
  set A : Subring E0f := K.toSubring.comap E0f.subtype with hA
  have hmemA : ∀ x : E0f, x ∈ A ↔ (x : Cb) ∈ normFieldLevel p TD m := fun x => Iff.rfl
  have hnormLevelMemFixed : ∀ y, y ∈ normFieldLevel p TD m → y ∈ (tiltKerChiFixed p : Set Cb) :=
    fun y hy => (hEm m hm1).2.2.2.1 hy
  set ζ := epsUnitOfFixedTiltField TD with hζ
  set γS := gammaOnFixedTiltField (Cb := Cb) γ with hγS
  set r := ‖normFieldUniformizer p TD 1‖ with hr
  set ρ := (p : ℝ)⁻¹ with hρ
  have hr0 : 0 < r := norm_tiltUniformizer_pos TD 1
  have hrinv : r⁻¹ = (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := by
    rw [hr, inv_norm_tiltUniformizer_eq_tateSenConstTwo, tateSenConstTwo]; norm_num
  have hind : Topology.IsInducing (E0f.subtype) := Topology.IsInducing.subtypeVal
  have hfun : ∀ a : AbsoluteGrothendieck.tateIndex p → E0f,
      (E0f.subtype ∘ fun t => AbsoluteGrothendieck.tateIndexUnit p m ζ t * a t) =
        fun t => TD.eps (m + t.1) ^ (t.2.1 : ℕ) * (a t : Cb) := by
    intro a; funext t
    simp only [Function.comp, map_mul, map_pow, AbsoluteGrothendieck.tateIndexUnit]
    rfl
  have hyp : AbsoluteGrothendieck.tateDecompositionHyp p m (u : ℤ) E0f A ζ γS r ρ (tateSenConstTwo p m) := by
    refine ⟨hm, fun h => hpu (Int.natCast_dvd_natCast.mp h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, hr0, by positivity, ?_, ?_, ?_⟩
    · intro n
      apply Units.ext; apply Subtype.ext
      rw [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, hζ, epsUnitOfFixedTiltField_coe,
        epsUnitOfFixedTiltField_coe]
      exact TD.eps_pow n
    · intro n
      have h1 : ‖((ζ n : E0fˣ) : E0f)‖ = 1 := norm_tilt_eps_eq_one TD n
      refine ⟨h1.le, ?_⟩
      rw [Units.val_inv_eq_inv_val, norm_inv, h1, inv_one]
    · exact (hEm m hm1).2.2.2.2.2.1 m le_rfl
    · rw [hmemA, Units.val_inv_eq_inv_val, Subfield.coe_inv]
      exact (mem_normFieldLevelSubfield_iff TD hEm m hm1).mp (inv_mem (eps_mem_normFieldLevelSubfield TD hEm m hm1 m le_rfl))
    · exact isClosed_closure.preimage continuous_subtype_val
    · intro x
      obtain ⟨a, ha, hsum, hbd⟩ := hdec.1 (x : Cb) x.2
      refine ⟨fun t => ⟨a t, hnormLevelMemFixed _ (ha t)⟩, fun t => ha t, ?_, fun t => hbd t⟩
      rw [← hind.hasSum_iff, hfun]
      exact hsum
    · intro a ha hsum t
      have h2 := (hind.hasSum_iff _ _).mpr hsum
      rw [hfun, map_zero] at h2
      exact Subtype.ext (hdec.2 (fun t => (a t : Cb)) ha h2 t)
    · intro x; exact TD.isom γ x
    · intro a ha; exact hγEm _ ha
    · intro n
      apply Subtype.ext
      have he : (1 + (p : ℤ) ^ m * (u : ℤ)) = ((1 + p ^ m * u : ℕ) : ℤ) := by push_cast; ring
      rw [he, zpow_natCast, Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, gammaOnFixedTiltField_coe,
        hζ, epsUnitOfFixedTiltField_coe]
      exact hγeps n
    · rw [hρ, hr, norm_tiltUniformizer_eq_rpow, ← Real.rpow_neg_one]
      apply Real.rpow_lt_rpow_of_exponent_lt hp1
      have h1 : (p : ℝ) / ((p : ℝ) - 1) / (p : ℝ) ^ (1 : ℕ) = 1 / ((p : ℝ) - 1) := by
        rw [pow_one]; field_simp
      rw [neg_div, h1, neg_lt_neg_iff, div_lt_one (by linarith)]
      linarith
    · intro v hv
      have hne : ‖TD.eps 1 ^ v - 1‖ = r := norm_eps_one_zpow_sub_one TD v hv
      set w : E0f := ((ζ 1 ^ v : E0fˣ) : E0f) with hw
      have hwc : ((w : E0f) : Cb) = TD.eps 1 ^ v := by
        rw [hw, Units.val_zpow_eq_zpow_val]
        exact map_zpow₀ E0f.subtype ((ζ 1 : E0fˣ) : E0f) v
      have hw1 : w - 1 ≠ 0 := by
        intro h
        have : ‖((w - 1 : E0f) : Cb)‖ = r := by
          rw [Subfield.coe_sub, hwc, Subfield.coe_one, hne]
        rw [h, Subfield.coe_zero, norm_zero] at this
        exact hr0.ne this
      refine ⟨(w - 1)⁻¹, ?_, mul_inv_cancel₀ hw1, ?_⟩
      · rw [hmemA, Subfield.coe_inv, Subfield.coe_sub, hwc, Subfield.coe_one]
        exact (mem_normFieldLevelSubfield_iff TD hEm m hm1).mp (inv_mem (sub_mem
          (zpow_mem (eps_mem_normFieldLevelSubfield TD hEm m hm1 1 hm1) v) (one_mem _)))
      · rw [norm_inv]
        apply le_of_eq
        congr 1
        show ‖((w - 1 : E0f) : Cb)‖ = r
        rw [Subfield.coe_sub, hwc, Subfield.coe_one, hne]
    · have hit : ∀ n : ℕ, ∀ a ∈ A, (⇑γS)^[n] a ∈ A ∧ ‖(⇑γS)^[n] a‖ = ‖a‖ ∧
          ‖(⇑γS)^[n] a - a‖ ≤ ρ * ‖a‖ := by
        intro n
        induction n with
        | zero =>
          intro a ha
          refine ⟨ha, rfl, ?_⟩
          simp only [Function.iterate_zero, id, sub_self, norm_zero]
          positivity
        | succ n ih =>
          intro a ha
          obtain ⟨hbA, hbn, hbd⟩ := ih a ha
          set b := (⇑γS)^[n] a
          rw [Function.iterate_succ_apply']
          have hgb : ‖γS b - b‖ ≤ ρ * ‖a‖ := by
            rw [← hbn]
            exact hγc (b : Cb) hbA
          refine ⟨hγEm _ hbA, ?_, ?_⟩
          · rw [← hbn]; exact TD.isom γ (b : Cb)
          · have e : γS b - a = (γS b - b) + (b - a) := by ring
            rw [e]
            exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hgb hbd)
      intro j a ha
      exact (hit (p ^ j) a ha).2.2
  obtain ⟨-, hsurj, -⟩ := AbsoluteGrothendieck.tate_gamma_sub_one_invertible p m (u : ℤ) E0f A ζ γS r ρ (tateSenConstTwo p m) hyp
  have hdec' : ∀ x : E0f, ∃ a : AbsoluteGrothendieck.tateIndex p → E0f, (∀ t, a t ∈ A) ∧
      HasSum (fun t => AbsoluteGrothendieck.tateIndexUnit p m ζ t * a t) x ∧ ∀ t, ‖a t‖ ≤ tateSenConstTwo p m * ‖x‖ :=
    hyp.2.2.2.2.2.2.2.1
  have huniq : ∀ a : AbsoluteGrothendieck.tateIndex p → E0f, (∀ t, a t ∈ A) →
      HasSum (fun t => AbsoluteGrothendieck.tateIndexUnit p m ζ t * a t) 0 → ∀ t, a t = 0 :=
    hyp.2.2.2.2.2.2.2.2.1
  choose dA hdAm hdAs hdAb using hdec'
  set t0 := AbsoluteGrothendieck.tateIndexZero p with ht0
  have hE0 : AbsoluteGrothendieck.tateIndexUnit p m ζ t0 = 1 := by
    unfold AbsoluteGrothendieck.tateIndexUnit; exact pow_zero _
  have hadd : ∀ x y : E0f, dA (x + y) t0 = dA x t0 + dA y t0 := by
    intro x y
    have h := huniq (fun t => dA (x + y) t - dA x t - dA y t)
      (fun t => A.sub_mem (A.sub_mem (hdAm _ t) (hdAm _ t)) (hdAm _ t))
      (by
        have hs := ((hdAs (x + y)).sub (hdAs x)).sub (hdAs y)
        simpa only [mul_sub, add_sub_cancel_left, sub_self] using hs) t0
    have h' : dA (x + y) t0 - dA x t0 - dA y t0 = 0 := h
    linear_combination h'
  have hzero : dA 0 t0 = 0 := huniq (dA 0) (hdAm 0) (hdAs 0) t0
  let R0 : E0f →+ E0f := { toFun := fun x => dA x t0, map_zero' := hzero, map_add' := hadd }
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap E0f Cb)
    (LinearMap.ker_eq_bot.mpr (fun a b h => Subtype.ext h))
  have hgx : ∀ x (hx : x ∈ (tiltKerChiFixed p : Set Cb)), ((R0 (g x) : E0f) : Cb) = ((dA ⟨x, hx⟩ t0 : E0f) : Cb) := by
    intro x hx
    have h := LinearMap.congr_fun hg ⟨x, hx⟩
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    have h2 : g x = ⟨x, hx⟩ := h
    rw [h2]; rfl
  let Rc : Cb →+ Cb := (E0f.subtype.toAddMonoidHom).comp (R0.comp g.toAddMonoidHom)
  have hRc : ∀ x, Rc x = ((R0 (g x) : E0f) : Cb) := fun x => rfl
  refine ⟨Rc, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hRc, hgx x hx]; exact hdAm _ t0
  · rw [hRc, hgx x hx]; exact hdAb _ t0
  · rw [hRc, hgx x hx]
    set xs : E0f := ⟨x, hx⟩ with hxs
    set a := dA xs with ha
    have hInX : AbsoluteGrothendieck.hasZeroTateComponent p m A ζ (xs - a t0) := by
      refine ⟨Function.update a t0 0, fun t => ?_, ?_, Function.update_self _ _ _⟩
      · by_cases h : t = t0
        · rw [h, Function.update_self]; exact A.zero_mem
        · rw [Function.update_of_ne h]; exact hdAm _ t
      · have hfe : (fun t => AbsoluteGrothendieck.tateIndexUnit p m ζ t * Function.update a t0 0 t) =
            fun t => AbsoluteGrothendieck.tateIndexUnit p m ζ t * a t - (if t = t0 then a t0 else 0) := by
          funext t
          by_cases h : t = t0
          · rw [h, Function.update_self, if_pos rfl, hE0]; ring
          · rw [Function.update_of_ne h, if_neg h, sub_zero]
        rw [hfe]
        exact (hdAs xs).sub (hasSum_ite_eq t0 (a t0))
    obtain ⟨x'', -, hx''eq, hx''bd⟩ := hsurj _ hInX
    refine ⟨-(x'' : Cb), neg_mem x''.2, ?_, ?_⟩
    · have h := congrArg Subtype.val hx''eq
      rw [Subfield.coe_sub, Subfield.coe_sub, gammaOnFixedTiltField_coe] at h
      rw [smul_neg]
      have hxv : (xs : Cb) = x := rfl
      rw [hxv] at h
      rw [← h]; ring
    · rw [norm_neg]
      refine hx''bd.trans ?_
      have hxR : ‖xs - a t0‖ ≤ tateSenConstTwo p m * ‖x‖ := by
        rw [sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · show ‖x‖ ≤ _
          exact le_mul_of_one_le_left (norm_nonneg _) hC2
        · rw [norm_neg]; exact hdAb xs t0
      rw [hrinv]
      have hq : 0 ≤ tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1)) := by positivity
      calc tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1)) * ‖xs - a t0‖
          ≤ tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1)) * (tateSenConstTwo p m * ‖x‖) :=
            mul_le_mul_of_nonneg_left hxR hq
        _ = tateSenConstTwo p m * (tateSenConstTwo p m ^ 2 * (p : ℝ) ^ (1 / ((p : ℝ) - 1))) * ‖x‖ := by ring

end

end AbsoluteGrothendieck.SenDataFromTilt.CharP
