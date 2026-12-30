import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section13.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.U.M
open Filter Finset ProPGrothendieck.CurveTowers.U.V ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.U.N ProPGrothendieck.CurveTowers.U.W Multiplicative
open ProPGrothendieck.CurveTowers.A.P (Su IsModelSubfield)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {T : BranchedGaloisCover (Qb p) Y.Q} {t t' : Y.Q →* Multiplicative ℤ_[p]} {e : El T} {α : ℕ → Qb p} {Ω : Type} [Field Ω] [Algebra (Qb p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {ι : ℕ → T.KK →ₐ[Qb p] Ω} {k n : ℕ} {σ : Y.Q} {C : Subfield L.K} {V : Fin n → ValuationSubring T.KK} {f : ℕ → T.KK}
variable (t t' e α L k ι) in
def limitElementOfPlace (V : ValuationSubring T.KK) : L.K := ph (XX t t' e α L k ι) (LimitCoordinate t t' e α L k ι) (uu t t' e α L k V) (ww t t' e α L k V)
theorem exists_isTowerLimit_norm_eq_one (h : ∀ᶠ a in L.F, v (ι a (f a)) = 1) : ∃ x, IsTowerLimit L ι f x ∧ ‖x‖ = 1 := by
  have : ∀ᶠ a in L.F, 1 = v (ι a (f a)) ^ p ^ a := h.mono fun a o => by rw [o, one_pow]
  obtain ⟨x, o, -⟩ := LimitField₂.exists_hasLimitInField_norm_le (this.mono fun _ => Eq.ge)
  exact ⟨x, o, tendsto_nhds_unique o.nrm (tendsto_const_nhds.congr' this)⟩
variable (F : Fa t t' e α L C)
include F
theorem limit_cubic_coeff_mem (k : ℕ) : (ff t t' e α L k).b ∈ C ∧ (ff t t' e α L k).c ∈ C := ⟨sub_mem (neg_mem (F.ptC (F.apE k 1)).1) (F.ptC (F.apE k 2)).1, mul_mem (F.ptC (F.apE k 1)).1 (F.ptC (F.apE k 2)).1⟩
theorem isTowerLimit_add_sum_limitElementOfPlace (G : IsGenericPointOfLimitCurve t t' e α L ι 0) (hV : ∀ i, AreApartOnHighLevels t t' k e.O (V i)) {m : Fin n → ℤ} {b} (h : FamilyLimitCondition t t' e α L (f - ∑ i, m i • fs t t' e α k (V i)) b) : IsTowerLimit L ι f (b + ∑ i, m i * limitElementOfPlace t t' e α L ι k (V i)) := by
  simpa [limitElementOfPlace] using (h.2 ι G).add (isTowerLimit_sum univ fun i _ => (F.fs G (hV i)).zsmul (m i))
theorem intCast_eq_zero_of_sum_limitElementOfPlace_mem (G : IsGenericPointOfLimitCurve t t' e α L ι 0) (hV : ∀ i, AreApartOnHighLevels t t' k e.O (V i) ∧ ∀ j ≠ i, AreApartOnHighLevels t t' k (V i) (V j)) {m : Fin n → ℤ} (h : ∑ i, m i * limitElementOfPlace t t' e α L ι k (V i) ∈ C) (i) : (m i : L.K) = 0 :=
  congrArg Subtype.val (coeff_eq_zero_of_sum_slopes_eq_const (C := C) (fun o => (F.xy G k).2.2.2 (F.alg _ o)) (fun o => Y.odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 ((CharP.cast_eq_zero_iff L.K p 2).1 o)))
    ⟨_, (limit_cubic_coeff_mem F k).1⟩ ⟨_, (limit_cubic_coeff_mem F k).2⟩ ⟨_, h⟩ (fun i => ⟨_, (F.ptC (hV i).1).1⟩) (fun i => ⟨_, (F.ptC (hV i).1).2⟩) (fun i => m i) (w2_on.1 (F.xy G k).2.2.1).2.2 (fun i => (w2_on.1 (F.onp (hV i).1)).2.2)
    (fun i j a b => by_contra fun o => F.ne k _ _ (hV i).1 (hV j).1 ((hV i).2 j (Ne.symm o)) (congrArg Subtype.val a) (congrArg Subtype.val b)) rfl i)
theorem limitCoordinate_eq_sum_translates (w3 : W.W3) (s1 : t σ = 1) (s2 : t' σ = ofAdd 1) : ∃ κ, ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → XX t t' e α L 0 ι = ∑ i ∈ range p, XX t t' e α L 1 (tl ι (σ ^ i)) - κ ∧ LimitCoordinate t t' e α L 0 ι = ∑ i ∈ range p, LimitCoordinate t t' e α L 1 (tl ι (σ ^ i)) := by
  have cs : ∀ a, EllipticElementCondition T (∑ i ∈ range p, T.af (σ ^ i) (e.x (TowerLevelSubgroup t t' a 1)) - e.x (TowerLevelSubgroup t t' a 0)) := fun a => (w3 p Y T t t' e F.ab F.ok (lvO F.ab a 1) (ker_inf_ker_le_level a 1) σ p (TowerLevelSubgroup t t' a 0) hp.1.ne_zero
    (fun i => (pow_mem_lv_iff_pow_dvd s1 s2 (a := a) (k := 1) i).trans (by rw [pow_one])) (by simpa [lvO] using lv_eq_lv_add_sup_zpowers s1 s2 (a := a) (k := 0) 1)).1
  have g : ∀ {ι}, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∀ i : ℕ, IsGenericPointOfLimitCurve t t' e α L (tl ι (σ ^ i)) 0 := fun G i => G.tl F.ab F.ok (by simp [s1])
  have sx := fun ι G => (isTowerLimit_sum (range p) fun i _ => li_tl_iff_li_af_comp.1 (F.xy (g (ι := ι) G i) 1).1).sub (F.xy G 0).1
  obtain ⟨ι₁, G₁⟩ := F.ge
  have nl : FamilyLimitCondition t t' e α L _ _ := nullSequence_cs (.of_forall fun a => (cs a).elim fun c o => ⟨(α a ^ 2)⁻¹ * c, by
    simp only [Pi.sub_apply, Finset.sum_apply, Function.comp, xs, tower_action_smul₂, ← smul_sum, ← smul_sub, o]; rw [Algebra.smul_def, map_mul]⟩) (sx ι₁ G₁)
  refine ⟨_, fun ι G => ⟨eq_sub_of_add_eq (eq_add_of_sub_eq' ((sx ι G).uq (nl.2 ι G))).symm, (F.xy G 0).2.1.uq ((isTowerLimit_sum (range p) fun i _ => li_tl_iff_li_af_comp.1 (F.xy (g G i) 1).2.1).cg (.of_forall fun a => ?_))⟩⟩
  obtain ⟨c, o⟩ := cs a
  replace o := congrArg e.D o
  rw [Derivation.map_algebraMap, map_sub, map_sum, sub_eq_zero] at o
  simp only [Finset.sum_apply, Function.comp, ys, tower_action_smul₂, ← smul_sum, El.y, map_div₀, map_ofNat, ← sum_div, ← F.ok.2.1, o]
theorem isTowerLimit_limitCoordinate_on_cubic {x} (hx : IsTowerLimit L ι (xs t t' e α k) x) : IsTowerLimit L ι (ys t t' e α k) (LimitCoordinate t t' e α L k ι) ∧ LiesOnCubicCurve (ff t t' e α L k) x (LimitCoordinate t t' e α L k ι) :=
  F.on (k := k) (b := fun a => ι a (ys t t' e α k a)) hx (.of_forall fun a => by
    have := F.a1 a
    have o := (w2_on (k := T.KK)).1 (F.ok.2.2 (lvO F.ab a k) (ker_inf_ker_le_level a k)).2.1
    simp only [← (ι a).commutes, ← map_pow, ← map_sub, ← map_mul]; congr 1
    simp only [xs, ys, us, Algebra.smul_def, map_inv₀, map_pow, map_div₀, mul_pow]
    rw [show e.y (TowerLevelSubgroup t t' a k) ^ 2 = _ from o.2.2]
    simp only [El.f, Cubic.map, map_sub, map_neg, map_mul, map_zero, lvO]; field_simp; ring) rfl
end
theorem l7_sz (lu : T.K.SmoothLayersFormModPower) (l1 : W.L1) (uc : N.ConstantsAndShiftsAreRoots) (l2 : L2) (l3 : L3) : ForAllTowersWithLimitField fun _ _ Y T t t' e ζ α _ _ _ v L => ∀ (σ : Y.Q) (R : Set (ValuationSubring T.KK)), t σ = 1 → t' σ = ofAdd 1 → R.Finite →
    (∀ V ∈ insert e.O R, ∀ V' ∈ insert e.O R, V ≠ V' → AreApartOnHighLevels t t' 0 V V') → ∀ ι k, ∀ β > 1, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∀ᶠ a in L.F, SmallSizesOverCircle t t' e (v.comp (ι a).injective) ζ σ a k (α a) β R := by
  classical
  intro p hp Ω _ _ _ v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα σ R s1 s2 fi hR ι k β b G
  obtain ⟨C, F⟩ := exists_limitFieldProperties_of l1 uc l2 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα
  replace l2 := (l2 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα).2
  replace l3 := l3 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα k
  obtain ⟨n, V, hV, lg⟩ := exists_apart_places_roots s1 s2 F fi hR k
  obtain ⟨s, sm⟩ := hα.1
  choose z km using fun a => ((lu p Y T _ e.D ζ ⊤ s (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).1 (isNonarchimedean_comp_and_apply_algebraMap na hv ι₀).2 hζ sm).2.2.2 (t.comp (⊤ : Subgroup _).subtype) (a + 1) (ab.2.1.comp continuous_subtype_val)).1
  suffices ∀ ι, IsGenericPointOfLimitCurve t t' e α L ι 0 → ∀ᶠ a in L.F, (∃ s, IsSmoothWithCoordinate (v.comp (ι a).injective) e.D (fx _ T.af (TowerLevelSubgroup t t' a k)) s ∧ v (ι a (e.D s)) ≤ β * ‖α a‖) ∧
      (∀ y, Km T ζ (t.comp (⊤ : Subgroup _).subtype) (a + 1) y → v (ι a ((α a)⁻¹ • (p * e.D y / y) - 1)) ^ 2 * p ≤ 1) ∧
      ∀ y, HasRootsUnramifiedOffOrbits T (TowerLevelSubgroup t t' a k) (TowerLevelSubgroup t t' a 0) R y → T.af (σ ^ p ^ k) y = y → v (ι a ((α a)⁻¹ • (p * e.D y / y))) ^ 2 * p ≤ 1 → y ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a k) from
    l7_all fun j : ℕ → ℕ => (this _ (l7_ge F G (d := fun a => σ ^ j a) (by simp [s1]))).mono fun a o w hw => by subst hw; exact o
  intro ι G
  obtain ⟨G1, B, h⟩ := l2 ι k G
  refine .and ?_ (.and (l7_all fun y => ?_) (l7_all fun y => Ultrafilter.eventually_imp.2 fun hy => Ultrafilter.eventually_imp.2 fun hf => Ultrafilter.eventually_imp.2 fun hs => ?_))
  · filter_upwards [G1.2, h, (eventually_lt_pow_prime_pow hp.1.one_lt b B).filter_mono L.le] with a ⟨s, o⟩ h q
    exact ⟨s, o, (div_le_iff₀ (norm_pos_iff.2 (F.a0 a))).1 (lt_of_pow_lt_pow_left₀ _ (by linarith) ((h.1 s o).trans_lt q)).le⟩
  · refine ((((l3 fun a => if Km T ζ (t.comp (⊤ : Subgroup _).subtype) (a + 1) (y a) then y a else z a).1 fun a => ?_).2 ι G).mono fun a o q => ?_)
    · split_ifs with q
      exacts [q, km a]
    · simpa only [lf, if_pos q] using o
  obtain ⟨m, c, nl, -, q⟩ := (l3 y).2.2 n V hV (hy.mono fun a => lg a _)
  have z0 : IsTowerLimit L ι (lf e α y) 0 := LimitField₂.hasLimitInField_zero_of_tendsto (squeeze_zero' (.of_forall fun a => by positivity) (hs.mono fun a o => pow_le_pow_left₀ (v.nonneg _) (b := 3 / 4) (by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
      change v (ι a (lf e α y a)) ^ 2 * p ≤ 1 at o
      exact le_of_not_gt fun r => by nlinarith) _)
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_pow_atTop_atTop_of_one_lt hp.1.one_lt)).mono_left L.le))
  have e0 := (isTowerLimit_add_sum_limitElementOfPlace F G (fun i => (hV i).1) nl).uq z0
  have m0 := intCast_eq_zero_of_sum_limitElementOfPlace_mem F G hV (eq_neg_of_add_eq_zero_right e0 ▸ neg_mem ((F.mem _).2 nl.1))
  obtain ⟨j, -, r⟩ := q fun i => (CharP.intCast_eq_zero_iff L.K p _).1 (m0 i)
  filter_upwards [hy, hf, r (by simpa [m0] using e0)] with a h1 h2 h3 using mem_fixedField_level_of_fixed s1 s2 ab h1.1 h1.2.1 h2 h3
theorem eventually_circleSplitsWithKeptCusp (w3 : W.W3) (l1 : W.L1) (uc : N.ConstantsAndShiftsAreRoots) (l2 : L2) (l3 : L3) (db : EllipticAuxiliaryLemma) : ForAllTowersWithLimitField fun p _ Y T t t' e _ α _ _ _ v L => ∀ σ : Y.Q, t σ = 1 → t' σ = ofAdd 1 → ∀ᶠ ρ : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ (ϖ : ℕ → Qb p) c, L.Lc (α * ϖ) c → ‖c‖ = ρ →
    (∀ᶠ a in L.F, ‖(e.f (TowerLevelSubgroup t t' a 0)).b‖ * ‖ϖ a‖ ^ 2 < ‖α a * ϖ a‖ ∧ ‖(e.f (TowerLevelSubgroup t t' a 0)).c‖ * ‖ϖ a‖ ^ 4 < ‖α a * ϖ a‖ ^ 2) ∧ ∀ ι (X : ℕ → T.KK),
      (∀ᶠ a in L.F, IsCircleAboutOrigin (v.comp (ι a).injective) (e.f (TowerLevelSubgroup t t' a 0)) (e.x (TowerLevelSubgroup t t' a 0)) (e.y (TowerLevelSubgroup t t' a 0)) (X a) (ϖ a) ‖α a * ϖ a‖) → IsGenericPointOfLimitCurve t t' e α L ι 0 ∧ ∀ β > 1, ∀ᶠ a in L.F, CircleSplitsWithKeptCusp t t' e (v.comp (ι a).injective) σ a (α a) (ϖ a) β ∅ (X a) := by
  intro p hp Ω _ _ _ v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα σ s1 s2
  have : CharZero T.KK := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  obtain ⟨C, F⟩ := exists_limitFieldProperties_of l1 uc l2 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα
  replace l2 := (l2 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα).2
  replace l3 := l3 p Ω v p2 na hv Y T t t' e ζ α L ι₀ ab ok hζ hα 1
  obtain ⟨n, V, hV, lg⟩ := exists_apart_places_roots s1 s2 F (Set.finite_singleton e.O) (by simp) 1
  obtain ⟨κ, tr⟩ := limitCoordinate_eq_sum_translates F w3 s1 s2
  obtain ⟨ι₁, G₁⟩ := F.ge
  obtain ⟨⟨-, G2⟩, B, hB⟩ := l2 ι₁ 1 G₁
  have zm : ∀ (m : ℤ) (x : L.K) r, ‖x‖ < r → ‖m * x‖ < r := fun m x r h => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ m)).trans_lt h
  have bb : ∀ (y : ℕ → T.KK) x, (∀ᶠ a in L.F, y a ≠ 0 ∧ y a ^ p ∈ fx (Qb p) T.af (TowerLevelSubgroup t t' a 1)) → IsTowerLimit L ι₁ (lf e α y) x → ‖x‖ ≤ B := fun y x hy hx => le_of_tendsto (LimitField₂.HasLimitInField.nrm hx) (by
    filter_upwards [hy, G2, hB] with a ⟨y0, hy⟩ ⟨s, sm⟩ h
    refine (pow_le_pow_left₀ (v.nonneg _) ?_ _).trans (h.1 s sm)
    have q : v (ι₁ a (e.D (y a ^ p))) ≤ v (ι₁ a (y a ^ p)) * v (ι₁ a (e.D s)) := (sm.2.2.2.2 _ hy).2
    have r : (p * e.D (y a) / y a) = e.D (y a ^ p) / y a ^ p := by
      rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← pow_sub_one_mul hp.1.ne_zero (y a)]; field_simp
    rw [lf, r, map_smul, Algebra.smul_def, map_mul, hv, norm_inv, map_div₀, map_div₀, mul_comm, ← div_eq_mul_inv]
    gcongr
    exact div_le_of_le_mul₀ (v.nonneg _) (v.nonneg _) (q.trans_eq (mul_comm _ _)))
  have sm := fun x : ℝ => (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_gt_atTop x
  filter_upwards [sm 1, sm ‖(ff t t' e α L 0).b‖, sm ‖(ff t t' e α L 0).c‖, sm ‖(ff t t' e α L 1).b‖, sm ‖(ff t t' e α L 1).c‖, sm ‖κ‖, sm B, eventually_all.2 fun i => (sm ‖limitElementOfPlace t t' e α L ι₁ 1 (V i)‖).and (sm ‖uu t t' e α L 1 (V i)‖),
    (eventually_all_finset (range p)).2 fun j _ => sm ‖uu t t' e α L 1 (mv T (σ ^ j) e.O)‖] with ρ r1 r2 r3 r4 r5 r6 r7 r8 r9 ϖ c hc cρ
  subst cρ
  have M0 := one_pos.trans r1
  have c0 := inv_pos.1 M0
  have c1 := norm_pos_iff.1 c0
  have ρ1 := (one_lt_inv₀ c0).1 r1
  have M2 : ‖c‖⁻¹ < ‖c‖⁻¹ ^ 2 := lt_self_pow₀ r1 one_lt_two
  have u1 := (F.pt (F.apE 0 1)).1
  have u2 := (F.pt (F.apE 0 2)).1
  refine ⟨.and ?_ ?_, fun ι X hD => ?_⟩
  · refine ((((LimitField₂.HasLimitInField.neg u1).sub u2).mul (LimitField₂.HasLimitInField.pow hc 2)).lt hc (show ‖(ff t t' e α L 0).b * _‖ < _ by
      rw [norm_mul, norm_pow]; exact (mul_lt_mul_of_pos_right r2 (by positivity)).trans_eq (by field_simp))).mono fun a o => ?_
    have := F.a0 a
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.pow_apply, ← map_neg, ← map_sub, ← map_pow, ← map_mul, hv] at o
    rw [← norm_pow, ← norm_mul]; convert o using 2; simp only [El.f, us]; field_simp
  · refine (((LimitField₂.HasLimitInField.mul u1 u2).mul (LimitField₂.HasLimitInField.pow hc 4)).lt (LimitField₂.HasLimitInField.pow hc 2) (show ‖(ff t t' e α L 0).c * _‖ < _ by
      rw [norm_mul, norm_pow, norm_pow]; exact (mul_lt_mul_of_pos_right (r3.trans M2) (by positivity)).trans_eq (by field_simp))).mono fun a o => ?_
    have := F.a0 a
    simp only [Pi.mul_apply, Pi.pow_apply, ← map_pow, ← map_mul, hv] at o
    rw [← norm_pow, ← norm_pow, ← norm_mul]; convert o using 2; simp only [El.f, us]; field_simp
  have lc := isTowerLimit_algebraMap_iff (ι := ι).2 hc
  obtain ⟨ξ, lX, nξ⟩ := exists_isTowerLimit_norm_eq_one (ι := ι) (f := X) (hD.mono fun a o => show v.comp (ι a).injective (X a) = 1 by simpa using o.2.1 0)
  obtain ⟨z, lz, nz⟩ := exists_isTowerLimit_norm_eq_one (ι := ι) (f := fun a => e.x (TowerLevelSubgroup t t' a 0) * algebraMap _ _ (ϖ a) ^ 2) (hD.mono fun a o => by rw [map_mul, map_pow, AlgHom.commutes, map_mul, map_pow, hv]; exact o.2.2.1)
  have w0 : ∀ᶠ a in L.F, algebraMap _ T.KK (ϖ a) ≠ 0 := (LimitField₂.HasLimitInField.ne hc c1).mono fun a o q => o (by simp [(map_eq_zero _).1 q])
  have lx : IsTowerLimit L ι (xs t t' e α 0) (z / c ^ 2) := (lz.div (lc.pow 2) (pow_ne_zero _ c1)).cg (w0.mono fun a o => by
    have := F.a1 a
    simp only [xs, Algebra.smul_def, Pi.div_apply, Pi.pow_apply, Pi.mul_apply, map_mul, map_inv₀, map_pow]; field_simp)
  have nx : ‖z / c ^ 2‖ = ‖c‖⁻¹ ^ 2 := by rw [norm_div, nz, norm_pow, one_div, inv_pow]
  have y0 := fun a => (w2_S ok (U := lvO ab a 0) (ker_inf_ker_le_level a 0)).1
  obtain ⟨ly, on⟩ := isTowerLimit_limitCoordinate_on_cubic F lx
  have rel : c * ξ * LimitCoordinate t t' e α L 0 ι = -(z / c ^ 2) := (((lc.mul lX).mul ly).cg (hD.mono fun a o => by
    have := F.a1 a
    have q := (eq_div_iff (y0 a)).1 o.1
    simp only [xs, ys, Algebra.smul_def, Pi.neg_apply, Pi.mul_apply, map_mul, map_inv₀, map_pow, lvO] at q ⊢; field_simp; linear_combination q)).uq lx.neg
  have Y0 : LimitCoordinate t t' e α L 0 ι ≠ 0 := fun o => by
    rw [o, mul_zero, eq_comm, neg_eq_zero] at rel
    rw [rel, norm_zero] at nx; exact (M0.trans M2).ne nx
  have G : IsGenericPointOfLimitCurve t t' e α L ι 0 := by
    refine ⟨⟨_, lx, fun b hb => ?_⟩, hD.mono fun a o => ⟨X a, ?_⟩⟩
    · have xC := (F.mem _).2 ⟨b, hb⟩
      have yC := F.alg (LimitCoordinate t t' e α L 0 ι) (IsAlgebraic.of_pow two_pos (by rw [(w2_on.1 on).2.2]; exact isAlgebraic_algebraMap (⟨_, add_mem (add_mem (add_mem (pow_mem xC 3) (mul_mem (limit_cubic_coeff_mem F 0).1 (pow_mem xC 2))) (mul_mem (limit_cubic_coeff_mem F 0).2 xC)) (zero_mem _)⟩ : C)))
      obtain ⟨g, hg⟩ := (F.mem ξ).1 ((show -(z / c ^ 2) / (c * LimitCoordinate t t' e α L 0 ι) = ξ by rw [← rel]; field_simp) ▸ div_mem (neg_mem xC) (mul_mem ((F.mem _).2 ⟨_, hc⟩) yC))
      obtain ⟨a, h1, h2⟩ := ((LimitField₂.HasLimitInField.lt (lX.sub (isTowerLimit_algebraMap_iff.2 hg)) LimitField₂.hasLimitInField_one (by simp)).and hD).exists
      exact ((le_max_left _ _).trans_eq (h2.2.1 (g a)).symm).not_gt (h1.trans_eq (map_one v))
    · have k := ok.2.2 (lvO ab a 0) (ker_inf_ker_le_level a 0)
      have ga : IsGalois (fx (Qb p) T.af (TowerLevelSubgroup t t' a 0)) T.KK := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser T.lin.2 fun z hz => ⟨⟨z, tower_mem_fixedField_iff₂.2 fun d _ => hz d⟩, rfl⟩
      have dx : e.D (e.x (TowerLevelSubgroup t t' a 0)) = 2 * e.y (TowerLevelSubgroup t t' a 0) := by rw [El.y]; ring
      exact (db p T.KK _ e.D _ p2 (isNonarchimedean_comp_and_apply_algebraMap na hv (ι a)).1 (isNonarchimedean_comp_and_apply_algebraMap na hv (ι a)).2 _ _ _ _ _ _ k.2.1 k.1 ga.to_normal.toIsAlgebraic (dx ▸ mul_ne_zero two_ne_zero (y0 a)) o).1
        (dx ▸ mul_mem (ofNat_mem _ 2) (coordinates_mem_fixed ok (U := lvO ab a 0) (ker_inf_ker_le_level a 0)).2)
  rw [lx.uq (F.xy G 0).1] at nx rel
  obtain ⟨i, hi⟩ : ∃ i : ℕ, ‖c‖⁻¹ ^ 2 ≤ ‖XX t t' e α L 1 (tl ι (σ ^ i))‖ := by
    by_contra! o
    exact (ultrametric_norm_sub_lt₅ (ultrametric_norm_sum_lt₄ (M0.trans M2) fun i _ => o i) (r6.trans M2)).ne ((tr ι G).1 ▸ nx)
  have si : ∀ j : ℕ, t (σ ^ j) = 1 := by simp [s1]
  have G' := G.tl ab ok (si i)
  obtain ⟨t1, t2⟩ := tr _ G'
  rw [← add_sum_erase _ _ (mem_range.2 hp.1.pos), pow_zero, translate_embedding_one] at t1 t2
  rw [(F.per fun a => mem_level_zero_of_eq_one (si i) a).1] at t1
  rw [(F.per fun a => mem_level_zero_of_eq_one (si i) a).2] at t2
  have MX := M2.trans_le hi
  have far := @slope_hasSameLeadingTerm_of_norm_lt _ _ _ _ _ _ _ (r4.trans MX) ((r5.trans MX).trans (lt_self_pow₀ (r1.trans MX) one_lt_two)) (w2_on.1 (F.xy G' 1).2.2.1).2.2
  have lt : ∀ j ∈ (range p).erase 0, ‖XX t t' e α L 1 (tl (tl ι (σ ^ i)) (σ ^ j))‖ < ‖XX t t' e α L 1 (tl ι (σ ^ i))‖ := fun j hj => by
    have nj : ∀ a, σ ^ j ∉ TowerLevelSubgroup t t' a 1 := fun a o => (mem_erase.1 hj).1 (Nat.eq_zero_of_dvd_of_lt ((pow_mem_lv_iff_pow_dvd s1 s2 j).1 o) (by simpa using (mem_erase.1 hj).2))
    rw [(F.tr G' (si j) nj rfl).1]
    exact (far (w2_on.1 (F.onp (F.apart_move_of_eventually_not_mem ok.1 (.of_forall nj)))).2.2 ((r9 j (mem_erase.1 hj).2).trans MX)).2.2
  have Y1 := (far (u := 0) (w := 0) (by simp) (by rw [norm_zero]; exact M0.trans MX)).1
  rw [norm_zero] at Y1
  have nr := (hasSameLeadingTerm.of (ultrametric_norm_sub_lt₅ (ultrametric_norm_sum_lt₄ (M0.trans MX) lt) (r6.trans MX)) (t1.trans (add_sub_assoc _ _ _))).div
    (hasSameLeadingTerm.of (ultrametric_norm_sum_lt₄ Y1 fun j hj => (far (w2_on.1 (F.xy (G'.tl ab ok (si j)) 1).2.2.1).2.2 (lt j hj)).1) t2)
  refine ⟨G, fun β b => hD.and (.and ?_ (.and ?_ (.and (.of_forall fun _ _ o => o.elim) (.and ?_ (.mono (l7_all fun y => Ultrafilter.eventually_imp.2 fun hy => ?_) fun _ o => ⟨i, o⟩)))))⟩
  · filter_upwards [(LimitField₂.HasLimitInField.nrm hc).eventually (lt_mem_nhds (half_lt_self c0)), (eventually_lt_pow_prime_pow hp.1.one_lt b (‖c‖ / 2)⁻¹).filter_mono L.le] with a h1 h2
    rw [hv] at h1
    exact (lt_of_pow_lt_pow_left₀ (p ^ a) (norm_nonneg _) (by rw [inv_pow]; exact (inv_lt_of_inv_lt₀ (half_pos c0) h2).trans h1)).le
  · exact (LimitField₂.HasLimitInField.lt hc LimitField₂.hasLimitInField_one (by rwa [norm_one])).mono fun a o => by rwa [hv, Pi.one_apply, map_one] at o
  · filter_upwards [(eventually_all_finset _).2 fun j hj => LimitField₂.HasLimitInField.lt (F.xy (G'.tl ab ok (si j)) 1).1 (F.xy G' 1).1 (lt j hj)] with a h d hd k
    obtain ⟨j, hj, q⟩ := exists_mul_pow_inv_mem_level s1 s2 hd 1
    by_contra o
    refine (h j (mem_erase.2 ⟨fun z => o (by simpa [z] using q), by simpa using hj⟩)).ne (Eq.trans (congrArg (fun x => v (ι a x)) ?_) (k (T.af (σ ^ i) (xs t t' e α 1 a))))
    change T.af (σ ^ i) (T.af (σ ^ j) _) = _
    rw [← tower_action_mul₂, ← tower_mem_fixedField_iff₂.1 (af_mem_fx_of_normal₂ (lv_normal a 1) (coordinates_mem_fixedField_level ab ok a 1).1 _) _ q, ← tower_action_mul₂, ← tower_action_mul₂, pow_mul_comm, ← mul_assoc, inv_mul_cancel_right]
  have hy' := hy.mono fun a o => lg a _ (o.tl (lv_normal a 1) (inv_mem (mem_level_zero_of_eq_one (si i) a)))
  obtain ⟨m, g, nl, ur, -⟩ := (l3 (T.af (σ ^ i)⁻¹ ∘ y)).2.2 n V hV hy'
  have ng : ‖g‖ < ‖c‖⁻¹ := by
    simpa using ultrametric_norm_sub_lt₅ ((bb _ _ (hy'.mono fun a o => ⟨o.1, o.2.1⟩) (isTowerLimit_add_sum_limitElementOfPlace F G₁ (fun i => (hV i).1) nl)).trans_lt r7) (ultrametric_norm_sum_lt₄ (s := univ) M0 fun j _ => zm (m j) _ _ (r8 j).1)
  have ll := li_tl_iff_li_af_comp.1 (isTowerLimit_add_sum_limitElementOfPlace F G' (fun i => (hV i).1) nl)
  have yy : ∀ a, T.af (σ ^ i) (T.af (σ ^ i)⁻¹ (y a)) = y a := fun a => by rw [← tower_action_mul₂, mul_inv_cancel, tower_action_one]
  rw [← lf_af_comp_eq_af_comp_lf ok, show T.af (σ ^ i) ∘ T.af (σ ^ i)⁻¹ ∘ y = y from funext yy] at ll
  filter_upwards [ur, LimitField₂.HasLimitInField.lt (LimitField₂.HasLimitInField.sub ((lc.mul lX).mul ll) (LimitField₂.hasLimitInField_intCast (-∑ j, m j))) LimitField₂.hasLimitInField_one (by
    rw [norm_one, show _ - _ = c * ξ * g - ∑ j, m j * (XX t t' e α L 0 ι / LimitCoordinate t t' e α L 0 ι * limitElementOfPlace t t' e α L (tl ι (σ ^ i)) 1 (V j) - 1) by
      rw [eq_div_of_mul_eq Y0 rel]; simp only [mul_sub, sum_sub_distrib, mul_left_comm (m _ : L.K), ← mul_sum]; push_cast; simp only [mul_one]; ring]
    refine ultrametric_norm_sub_lt₅ (by rw [norm_mul, norm_mul, nξ, mul_one]; exact (mul_lt_mul_of_pos_left ng c0).trans_eq (mul_inv_cancel₀ c0.ne')) (ultrametric_norm_sum_lt₄ one_pos fun j _ => zm _ _ _ ?_)
    have := nr.mul (far (w2_on.1 (F.onp (hV j).1)).2.2 ((r8 j).2.trans MX)).2.1
    rwa [div_mul_div_cancel₀ (norm_pos_iff.1 Y1), div_self (norm_pos_iff.1 (M0.trans MX)), hasSameLeadingTerm, norm_one] at this)] with a h1 h2
  refine ⟨-∑ j, m j, ?_, by rw [dvd_neg, h1.1, ← ur_af_mv_iff (d := σ ^ i), Function.comp, yy]⟩
  rw [Pi.one_apply, map_one, Pi.sub_apply, Pi.intCast_apply, ← map_intCast (ι a), ← map_sub] at h2
  refine Eq.trans_lt (congrArg (fun x => v (ι a (x - _))) ?_) h2
  have := F.a1 a
  simp only [lf, Algebra.smul_def, Pi.mul_apply, map_mul, map_inv₀]; field_simp
end ProPGrothendieck.CurveTowers.U.M
namespace ProPGrothendieck.CurveTowers.U
theorem l7_of (lu : T.K.SmoothLayersFormModPower) (_ : W.W2) (w3 : W.W3) (_ : W.W5) (_ : W.BestShiftCoordinate) (_ : W.EllipticPeriodsLemma) (_ : W.SizesBecomeSmall) (_ : W.OneStepIsFrobenius) (l1 : W.L1) (uc : N.ConstantsAndShiftsAreRoots) (l2 : M.L2) (l3 : M.L3) (db : M.EllipticAuxiliaryLemma) : M.L7 :=
  fun p _ Ω _ _ _ v p2 na hv Y T t t' e ζ α L ι ab ok hζ hα σ R s1 s2 fi hR =>
    ⟨M.l7_sz lu l1 uc l2 l3 p Ω v p2 na hv Y T t t' e ζ α L ι ab ok hζ hα σ R s1 s2 fi hR, M.eventually_circleSplitsWithKeptCusp w3 l1 uc l2 l3 db p Ω v p2 na hv Y T t t' e ζ α L ι ab ok hζ hα σ s1 s2⟩
end ProPGrothendieck.CurveTowers.U
