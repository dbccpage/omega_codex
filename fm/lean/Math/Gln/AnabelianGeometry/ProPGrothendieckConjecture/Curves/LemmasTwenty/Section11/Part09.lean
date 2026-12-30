import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part29
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part05

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.K
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) (v : AbsoluteValue T.KK ℝ)

theorem derivation_action_comm (D : Derivation (Qb p) T.KK T.KK) (d : Y.Q) (hD : ∀ a ∈ fx (Qb p) T.af ⊤, T.af d (D a) = D a) (a : T.KK) : D (T.af d a) = T.af d (D a) := by
  have := tower_isGalois_fixedField_top T
  have f : ∀ m : fx (Qb p) T.af ⊤, T.af d m = m := fun m => (tower_mem_fixedField_top_iff T _).1 m.2 d
  have key : ∀ P : (fx (Qb p) T.af ⊤)[X], D (T.af d (aeval a P)) - T.af d (D (aeval a P)) = T.af d (aeval a (derivative P)) * (D (T.af d a) - T.af d (D a)) := by
    intro P
    induction P using Polynomial.induction_on with
    | C m => simp [IntermediateField.algebraMap_apply, f, hD _ m.2]
    | add P R h1 h2 => simp only [map_add]; linear_combination h1 + h2
    | monomial n m ih =>
      rw [pow_succ, ← mul_assoc]
      generalize C m * X ^ n = P at ih
      simp only [derivative_mul, derivative_X, map_mul, map_add, aeval_X, mul_one, Derivation.leibniz, smul_eq_mul]
      linear_combination (T.af d a) * ih
  have h := key (minpoly _ a)
  rw [minpoly.aeval] at h
  simp only [map_zero, sub_self] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left ((_root_.map_ne_zero _).2
    ((Algebra.IsSeparable.isSeparable (fx (Qb p) T.af ⊤) a).aeval_derivative_ne_zero (minpoly.aeval _ a))))

theorem absoluteValue_action_of_mem_inertia (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {d : Y.Q} (hd : d ∈ DistinguishedElements T v) (a : T.KK) : v (T.af d a) = v a := by
  have h1 : ∀ a, v a < 1 → v (T.af d a) < 1 := fun a ha => by
    have := hv (T.af d a - a) a
    rw [sub_add_cancel] at this
    exact this.trans_lt (max_lt (hd a ha.le) ha)
  have h2 : ∀ a, v a ≤ 1 → v (T.af d a) ≤ 1 := fun a ha => by
    have := hv (T.af d a - a) a
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hd a ha).le ha)
  let w : AbsoluteValue T.KK ℝ := v.comp (f := (T.af d).toRingHom) (T.af d).injective
  have e : v.IsEquiv w := AbsoluteValue.isEquiv_iff_lt_one_iff.2 fun a => ⟨h1 a, fun h => by
    by_contra! H
    have a0 : a ≠ 0 := fun e => by rw [e, map_zero] at H; exact absurd H (by norm_num)
    have := h2 a⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ H)
    rw [map_inv₀, map_inv₀, inv_le_one₀ (v.pos ((_root_.map_ne_zero _).2 a0))] at this
    exact absurd h (not_lt.2 this)⟩
  obtain ⟨c, c0, ec⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 e
  have vp : v p < 1 := by
    rw [← map_natCast (algebraMap (Qb p) _), hc, ← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have p0 : 0 < v p := v.pos (by
    rw [← map_natCast (algebraMap (Qb p) _)]
    exact (_root_.map_ne_zero _).2 (Nat.cast_ne_zero.2 hp.out.ne_zero))
  have e1 : v p ^ c = v p ^ (1 : ℝ) := by
    have : v p ^ c = v (T.af d p) := congrFun ec p
    rw [this, map_natCast, Real.rpow_one]
  have c1 : c = 1 := (Real.rpow_right_inj p0 vp.ne).1 e1
  have : v a ^ c = v (T.af d a) := congrFun ec a
  rw [← this, c1, Real.rpow_one]

theorem exists_closed_inertia_subgroup (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) :
    ∃ I : Subgroup Y.Q, I = DistinguishedElements T v ∧ IsClosed (I : Set Y.Q) ∧ ∀ d ∈ I, ∀ a, v (T.af d a) = v a := by
  refine ⟨⟨⟨⟨DistinguishedElements T v, fun {d e} hd he a ha => ?_⟩, fun a _ => by simp⟩, fun {d} hd a ha => ?_⟩, rfl, ?_, fun d hd => absoluteValue_action_of_mem_inertia T v hv hc hd⟩
  · have := hv (T.af d (T.af e a - a)) (T.af d a - a)
    rw [absoluteValue_action_of_mem_inertia T v hv hc hd, map_sub, sub_add_sub_cancel] at this
    rw [map_mul, RingAut.mul_apply]
    exact this.trans_lt (max_lt (he a ha) (hd a ha))
  · rw [← absoluteValue_action_of_mem_inertia T v hv hc hd, map_sub, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, v.map_sub]
    exact hd a ha
  · refine ⟨isOpen_iff_mem_nhds.2 fun d hd => ?_⟩
    obtain ⟨a, ha⟩ := not_forall.1 hd
    let S : OpenSubgroup Y.Q := ⟨(MulAction.stabilizer _ a).comap T.af, T.lin.2 a⟩
    refine mem_of_superset ((S.isOpen.preimage (continuous_const_mul d⁻¹)).mem_nhds (by simp)) fun e he h => ha ?_
    have e1 : T.af (d⁻¹ * e) a = a := he
    have e2 : T.af e a = T.af d a := by
      conv_rhs => rw [← e1, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]
    exact e2 ▸ h a
end

theorem smoothLayersFormModPower_of_smooth_layer (sl : SL) : SmoothLayersFormModPower := by
  have s0 := s0_holds
  have nd := kummerNormalForm_of s0
  have st := st_of s0
  intro p hp Y T v D ζ O s hv hc a3 sm
  have step : ∀ (V : Subgroup Y.Q) d s, IsOpen (V : Set Y.Q) → d ∉ V → d ∈ Subgroup.normalizer (V : Set Y.Q) → d ^ p ∈ V → IsSmoothWithCoordinate v D (fx _ T.af (Subgroup.zpowers d ⊔ V)) s →
      IsSmoothWithCoordinate v D (fx _ T.af V) s ∨ (∃ s, IsSmoothWithCoordinate v D (fx _ T.af V) s) ∧ ∃ c, c ∈ DistinguishedElements T v ∧ c⁻¹ * d ∈ V := by
    intro V d s hV h hn hd hs
    obtain ⟨ζ, hζ, y, hy, y0, e⟩ := kummer_exists_primitiveRoot_eigenvector_af T hV hn hd h
    have hL : ∀ z, z ∈ fx _ T.af (Subgroup.zpowers d ⊔ V) ↔ T.af d z = z ∧ z ∈ fx _ T.af V := fun z => by
      rw [tower_mem_fixedField_iff T, tower_mem_fixedField_iff T]
      refine ⟨fun h => ⟨h d (Subgroup.mem_sup_left (Subgroup.mem_zpowers d)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
      exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
    obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd hv hc s ζ hs hζ (y ^ p)
      ((hL _).2 ⟨by rw [map_pow, e, _root_.smul_pow, hζ.pow_eq_one, one_smul], pow_mem hy p⟩) (pow_ne_zero _ y0)
    have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
    have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
    have e3 : T.af d (y / g) = ζ • (y / g) := by rw [map_div₀, e, ((hL g).1 hg).1, smul_div_assoc]
    have e4 := adjoin_eigenvector_eq_fixedField T hV hn hd hζ (div_mem hy ((hL g).1 hg).2) (div_ne_zero y0 g0) e3
    let σ : T.KK ≃ₐ[fx _ T.af (Subgroup.zpowers d ⊔ V)] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => ((hL _).1 m.2).1
    rcases hη with rfl | ⟨h1, h2, h3⟩
    · exact Or.inl (e4 ▸ sl p T.KK v D _ Y.odd hv hc s ζ G (y / g) hs hζ hG vG e2)
    · have η0 : 0 < ‖η‖ := (norm_nonneg _).trans_lt h1
      obtain ⟨a1, -, -, a2⟩ := st p T.KK v D _ Y.odd hv hc ζ η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _
        ⟨hζ, h1, h2, ((s0 p T.KK v D _ Y.odd hv hc s hs).2 G hG).2.2 h3, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
      obtain ⟨c, c1, c2⟩ := exists_inertial_inv_mul_mem T v hv V hV d fun a ha va => lt_of_mul_lt_mul_right (a := ‖η‖)
        ((a2 a ha).2.1.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) va).trans_lt (by rwa [one_mul]))) η0.le
      exact Or.inr ⟨⟨_, a1⟩, c, c1, c2⟩
  have main : ∀ (O : Subgroup Y.Q) s, IsSmoothWithCoordinate v D (fx _ T.af O) s → ∀ n, ∀ V ≤ O, IsOpen (V : Set Y.Q) → V.index = n →
      (∃ s, IsSmoothWithCoordinate v D (fx _ T.af V) s) ∧ (DistinguishedElements T v ∩ O ⊆ V → IsSmoothWithCoordinate v D (fx _ T.af V) s) := by
    intro O s hs n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro V hle hV hn
      rcases hle.eq_or_lt with rfl | hl
      · exact ⟨⟨s, hs⟩, fun _ => hs⟩
      obtain ⟨d, dO, dV, dn, dp⟩ := ProPGrothendieck.CurveTowers.A.P.exists_mem_normalizer_pow_mem_of_lt Y O V hV hl
      have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
      have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
      obtain ⟨⟨s', i1⟩, i2⟩ := ih _ (hn ▸ Subgroup.index_strictAnti l) _ (sup_le (Subgroup.zpowers_le.2 dO) hle) (Subgroup.isOpen_mono l.le hV) rfl
      refine ⟨(step V d s' hV dV dn dp i1).elim (fun h => ⟨_, h⟩) And.left, fun h => (step V d s hV dV dn dp (i2 (h.trans l.le))).resolve_right ?_⟩
      rintro ⟨-, c, c1, c2⟩
      have cO : c ∈ O := by simpa using O.mul_mem dO (O.inv_mem (hle c2))
      exact dV (by simpa using V.mul_mem (h ⟨c1, cO⟩) c2)
  refine ⟨exists_closed_inertia_subgroup T v hv hc, fun d hd => derivation_action_comm T D d fun a ha => (tower_mem_fixedField_iff T _ _).1 (sm.2.2.2.2 a (tower_fixedField_top_le T _ ha)).1 d hd,
    fun V hV => main O s sm _ V hV V.isOpen rfl, fun e m ce => ?_⟩
  have z (n) := (a3 n).1.pow_eq_one
  refine ⟨exists_ne_zero_resolvent_act_eq_smul T O ⟨⟨fun d => ζ m ^ (e d).toAdd.appr m, by rw [map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z m) (by simp), pow_zero]⟩, fun a b => by
    rw [← pow_add]; exact pow_appr_eq_pow_of_toZModPow_eq (z m) (by rw [map_mul, toAdd_mul, map_add, Nat.cast_add]; rfl)⟩ ?_, fun r y hy l => ⟨ce, (eventually_ge_atTop m).mono fun n le w hw => ?_⟩⟩
  · convert (((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ m).comp_continuous (continuous_toAdd.comp ce)).comp fun a => ζ m ^ a.val).isOpen_fiber 1 using 1
    exact Set.ext fun d => Eq.congr_left (pow_appr_eq_pow_of_toZModPow_eq (z m) (ZMod.natCast_zmod_val _).symm)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    have c : ζ (m + j) ^ p ^ j = ζ m := by
      clear le hw
      induction j with
      | zero => simp
      | succ j i => rw [pow_succ', pow_mul, ← add_assoc, (a3 _).2, i]
    have y0 := hy.1
    have w0 := hw.1
    have f : w ^ p ^ j / y ∈ fx _ T.af O := (tower_mem_fixedField_iff T _ _).2 fun d o => by
      rw [map_div₀, map_pow, hy.2 ⟨d, o⟩, hw.2 ⟨d, o⟩, _root_.smul_pow, pow_right_comm, c, ← pow_appr_eq_pow_of_toZModPow_eq (z m) ((PadicInt.cast_toZModPow m _ le _).symm.trans (ZMod.cast_natCast (pow_dvd_pow p le) _)),
        Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ ((_root_.map_ne_zero _).2 (pow_ne_zero _ ((a3 m).1.ne_zero (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))))]
    refine (Eq.trans_le (congrArg v ?_) (kummerBound_le sm f (div_ne_zero (pow_ne_zero _ w0) y0) _)).trans_lt l
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_one.2 (pow_pos (Fact.out : p.Prime).pos j)
    rw [D.leibniz_div, D.leibniz_pow, pow_add (p : T.KK), ← Nat.cast_pow p j, hq]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    field_simp
    ring
end ProPGrothendieck.CurveTowers.T.K
