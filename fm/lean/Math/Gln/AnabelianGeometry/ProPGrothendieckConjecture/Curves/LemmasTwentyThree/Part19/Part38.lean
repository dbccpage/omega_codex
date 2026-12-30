import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part40

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup)
open ProPGrothendieck.CurveTowers.T.B (mem_Lk_iff isOpen_Lk)
open AbsoluteGrothendieck.L0 (Qb)
theorem cuspidalOneStepLemma_of (ft : FT) (fn : NormFormsOnRadicialLayer) (nr : ClosedNormsLemma) : CuspidalOneStepLemma := by
  rintro p hp Y T v D x₀ - na cv - x2 ζ γ r S V z mk t re ke W x τ dk - - - B s e J C σ ρ σ' ρ' ⟨ba, nm, ⟨-, rs, -, ys, ξs, ks, -, -, hs, ls, vs, ms⟩, x', co, vx, mx⟩ ⟨di, rz, kt, y, ξ, km, y1, y2, hξ, ld, vξ, mξ⟩ je lo hρ hσ
  obtain ⟨sm, d1, v1⟩ := Sm_disc_coordinate Y.odd na cv mk.2.2.2.1.1 dk
  rw [x2, v.map_one] at d1
  replace sm := (fn p Y T v D ζ ⊤ x na cv z sm B C x' 1 1 0 le_top (fun u _ => ⟨(t u)⁻¹ * u, ke.le (by simp [re.2.1.2.1]), by simpa using ba.1 ⟨u, rfl⟩⟩) (B.toSubgroup.relIndex_top_right.trans co.1) co.2.1 co.2.2).1
  have σ0 : 0 < σ := vx ▸ v.pos sm.2.2.2.1
  obtain ⟨ix, on, k⟩ := ft p Y T v D ζ B x' na cv z sm e y ξ km y1 hξ (by rw [vx, vξ]; exact mul_le_mul_of_nonneg_right y2 σ0.le) (by rw [vx, vξ]; exact mul_lt_mul_of_pos_right lo σ0)
  obtain ⟨⟨w, w1, w2⟩, k⟩ := k x' co.2.1 sm.1.2.1
  replace k : HasSameLeadingTerm₂ v ((p * D w) ^ p) (ξ ^ (p - 1) * D x') := (k w w1 w2).trans_eq (by rw [map_mul, map_pow])
  let O : OpenSubgroup Y.Q := ⟨CurveTowers.T.B.CharacterLevelSubgroup₂ e 1, isOpen_Lk ld.1 1⟩
  have le : CurveTowers.T.B.CharacterLevelSubgroup₂ e 1 ≤ B.toSubgroup := map_subtype_le _
  have fi : ((CurveTowers.T.B.CharacterLevelSubgroup₂ e 1).subgroupOf B.toSubgroup).FiniteIndex := ⟨ix.trans_ne hp.1.ne_zero⟩
  replace fn := fun l => fn p Y T v D ζ B x' na cv z sm O 1 w s l (ξs / D x') le on (ix.trans (pow_one p).symm) w1 (by rwa [pow_one])
  have sm' := (fn 1).1
  have od := hp.1.odd_of_ne_two Y.odd
  have vp : v p = (p : ℝ)⁻¹ := by rw [s0_nat cv, Padic.norm_p]
  have p0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have p1 : (p : T.KK) ≠ 0 := v.pos_iff.1 (K.absoluteValue_prime_pos_le_half cv).1
  have vw : v (D w) = σ' := by
    have := k.eq na
    rw [map_pow, map_mul, map_mul, map_pow, vξ, vx, mul_pow ρ, mul_assoc, pow_sub_one_mul hp.1.ne_zero, ← hρ, pow_right_comm, ← mul_pow, od.pow_inj, vp, inv_mul_eq_iff_eq_mul₀ p0] at this
    rw [this, hσ, mul_assoc]
  have := B.toSubgroup.quotient_finite_of_isOpen B.isOpen
  have := B.toSubgroup.finiteIndex_of_finite_quotient
  have cnt : nb S (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1) + (p - 1) * J.card = p * nb S B := by
    obtain ⟨g, m, n⟩ := SetLike.not_le_iff_exists.1 fun o => hp.1.ne_one (ix.symm.trans (relIndex_eq_one.2 o))
    refine card_doubleCoset_add_eq_mul_card (K := (S.c 0).toMonoidHom.range) (PadicInt.toZMod.toAddMonoidHom.toMultiplicative.comp e) mem_Lk_one_iff_toZMod_eq_zero le (g := ⟨g, m⟩) (mt (mem_Lk_one_iff_toZMod_eq_zero _).2 n) J
      (fun a i b j ⟨u, m, _, ⟨c, rfl⟩, o⟩ => di a i b j ⟨rfl, a, Finset.mem_singleton_self a, u, m, c, o⟩) fun q => ⟨fun ⟨d, ⟨c, o⟩, n⟩ => by_contra fun i => n ?_, ?_⟩
    · obtain o : d.1 = q * S.c 0 c * q⁻¹ := by simp [show S.c 0 c = _ from o, mul_assoc]
      rw [MonoidHom.comp_apply, rz.1.2.2 d (o ▸ conj_cusp_mem_Kf_of_not_Kp (o ▸ d.2) fun ⟨_, a, j, u, m, c, o⟩ => i ⟨a, j, u, m, _, ⟨c, rfl⟩, o⟩), map_one]
    rintro ⟨a, j, u, m, _, ⟨c, rfl⟩, rfl⟩
    obtain ⟨d, b, f, g⟩ := rz.2 a j
    exact ⟨⟨u, m⟩ * d * ⟨u, m⟩⁻¹, ⟨c⁻¹ * b * c, by rw [map_mul, map_mul, map_inv]; simp [f, mul_assoc]⟩, by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact (g.map PadicInt.toZMod).ne_zero⟩
  have cz : (nb S (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1) : ℤ) = (p - 1 : ℕ) * (nb S B - p ^ C - J.card) + (nb S B - p ^ C) + p ^ (C + 1) := by
    have := congrArg (Nat.cast (R := ℤ)) cnt
    push_cast [hp.1.one_le] at this ⊢
    linear_combination this
  have ba' : Ba S t (CurveTowers.T.B.CharacterLevelSubgroup₂ e 1) := ⟨fun d m => (mem_Lk_one_iff_toZMod_eq_zero ⟨d, ba.1 m⟩).2 (by simp [kt.2.2 ⟨d, ba.1 m⟩ m]), fun i q => (mem_Lk_one_iff_toZMod_eq_zero ⟨_, ba.2 i q⟩).2 (by simp [rz.1.2.2 ⟨_, ba.2 i q⟩ (conj_cusp_mem_Kf_of_not_Kp (ba.2 i q) fun o => i.succ_ne_zero o.1)])⟩
  have cl : ∀ J (f : O.toSubgroup →* _) μ b n (a : ℝ), CuspidalDiscAuxiliaryCondition S O J → HasUnitResiduesAt S J f → ClassKillsSubgroup t.range f → IsLeadApproximation T v D ζ f μ (v μ) → v μ = a * σ' → ‖ζ 1 - 1‖ < a → HasSameLeadingTerm₂ v ((p * μ) ^ p) (ξ ^ (p - 1) * b) → HasPowerOrderAt T v D (fx _ T.af ⊤) W x b C n →
      n = nb S B - p ^ C - J.card → HasClassOfRelativeSize S t J f T v D ζ W x (C + 1) σ' a := fun J f μ b n a h1 h2 h3 h4 h5 h6 h7 h8 h9 => by
    obtain ⟨y, a1, a2, a3, a4, a5⟩ := exists_kummerRoot_normalForm na cv z sm' h4 (vw ▸ h5) h6
    exact ⟨h1, h2, h3, y, _, a1, a2, a3, rfl, a4, (a5.eq na).trans h5, Mo_succ_of_step na cv dk.1 v1 d1 ((((HasSameLeadingTerm₂.rf p1).mul na a5).pow na p).tr na h7) mξ h8 (by rw [h9]; linear_combination cz)⟩
  obtain ⟨e', c', he⟩ := g2_div (e := e.comp (inclusion le)) (ld.1.comp (continuous_subtype_val.subtype_mk _)) 1 fun d => ((mem_Lk_iff e 1 _).1 d.2).2
  have hd : ∀ (d : B.toSubgroup) d', d'.1 = d.1 → e' d' ^ p = e d := fun d d' o => by simpa [show inclusion le d' = d from Subtype.ext o] using DFunLike.congr_fun he d'
  have tf : ∀ {a b : Multiplicative ℤ_[p]}, a ^ p = b ^ p → a = b := fun o => pow_left_injective hp.1.ne_zero o
  have k1 : ∀ d, e (inclusion le d) = 1 → e' d = 1 := fun d o => tf ((hd _ d rfl).trans (o.trans (one_pow p).symm))
  have ξ0 : ξ ≠ 0 := v.pos_iff.1 (vξ ▸ mul_pos ((pow_nonneg (norm_nonneg _) p).trans_lt lo) σ0)
  have ce := cl J e' (ξ / p) ξ _ ρ' (fun a i b j ⟨o, c, m, u, n, w⟩ => di a i b j ⟨o, c, m, u, le n, w⟩) ⟨Kl_Kf_of_trivial_on_conj_cusps c' fun d i q c n o => k1 d (rz.1.2.2 _ (show d.1 ∈ _ from o ▸ conj_cusp_mem_Kf_of_not_Kp (o ▸ le d.2) (mt (Kp_Lk_one_of_Rz rz) n))), fun a j => (rz.2 a j).elim fun d ⟨b, f, g⟩ =>
      ⟨⟨(d ^ p).1, (mem_Lk_one_iff_toZMod_eq_zero _).2 (by simp)⟩, b ^ p, by rw [map_pow (S.c 0), ← conj_pow, ← f]; rfl, by rwa [tf ((hd (d ^ p) _ rfl).trans (map_pow e d p))]⟩⟩ ⟨ba'.1, c', fun d m => k1 d (kt.2.2 _ m)⟩
    ((lead_pow_prime_pow_iff cv z (O := O) (e := e') (D := D) (ξ := ξ / p) (ρ := v (ξ / p)) 1).1 (by rw [he, pow_one, pow_one, ← map_mul, mul_div_cancel₀ _ p1]; exact lead_comp_inclusion₂ na cv z le sm' ld)) (by rw [map_div₀, vp, vξ, hσ, ← hρ, ← mul_pow_sub_one hp.1.ne_zero ρ']; field_simp)
    (od.strictMono_pow.lt_iff_lt.1 (hρ ▸ lo)) (by rw [mul_div_cancel₀ _ p1, pow_sub_one_mul hp.1.ne_zero]; exact .rf (pow_ne_zero p ξ0)) mξ rfl
  suffices ∃ s' : O.toSubgroup →* _, NormCongruentModulo s s' p ∧ HasClassOfRelativeSize S t ∅ s' T v D ζ W x (C + 1) σ' 1 ∧ (e = s → e' = s') from ⟨cnt, this.imp fun s' o => ⟨e', ⟨ba', Nm_trans₂ nm o.1, o.2.1, w, ⟨by rw [← relIndex_mul_index le, ix, co.1, pow_succ'], w1, by
    rw [pow_succ', pow_mul]; exact ((HasSameResidue.pow na ⟨sm.1.2.1, w2⟩ _).tr na ⟨v1.le, co.2.2⟩).2⟩, vw, Mo_succ_of_step na cv dk.1 v1 d1 k mξ mx (by linear_combination cz)⟩, ce, o.2.2, hd⟩⟩
  rw [one_mul] at vs
  obtain rfl | ne := eq_or_ne e s
  · obtain rfl : J = ∅ := Finset.eq_empty_of_forall_notMem fun a j => (rz.2 a j).elim fun d ⟨b, f, g⟩ => g.ne_zero (rs.1.2.2 d (f ▸ conj_cusp_mem_Kf_of_not_Kp (f ▸ d.2) (by simp [CuspIsIndexedIn])))
    have : HasSameLeadingTerm₂ v ξ ξs := by simpa only [pow_one, ← hξ, HasSameLeadingTerm₂] using abv_logDeriv_kummerRoot_sub_lead_lt na cv z sm ls km (by rw [pow_one, map_mul, vx, vs]; exact mul_lt_of_lt_one_left σ0 ((K.absoluteValue_prime_pos_le_half cv).2.trans_lt two_inv_lt_one))
    obtain rfl : ρ' = 1 := od.pow_inj.1 (hρ.trans (((mul_eq_right₀ σ0.ne').1 (vξ.symm.trans ((this.eq na).trans vs))).trans (one_pow p).symm))
    refine ⟨e', ⟨le, fi, fun d => ⟨0, (sub_eq_zero.2 (congrArg _ (tf ?_))).trans (mul_zero _).symm⟩⟩, ce, fun _ => rfl⟩
    have := transferNorm_pow_eq_mul_pow_relIndex le (l := e') (l' := e') (m := e) (n := p + 1) (fun c => by rw [pow_succ', hd (inclusion le c) c rfl]) d
    rwa [pow_succ', ix, mul_right_inj] at this
  obtain ⟨a, j⟩ := je.resolve_right ne
  obtain ⟨d, b, f, g⟩ := rz.2 a j
  obtain ⟨l, l1, _, _, l2⟩ := (nr p Y γ r S t re B s rs).1 O 0 a le (by rw [show O.toSubgroup.subgroupOf _ = _ from comap_map_eq_self_of_injective (subtype_injective _) _]; infer_instance)
    fun u m => (exists_mul_pow_inv_mem_of_isUnit g ⟨u, m⟩).elim fun n o => ⟨_, ⟨b ^ n, by rw [f, conj_pow, map_pow]⟩, o⟩
  obtain ⟨m, m1, m2⟩ : ∃ m : Y.Q →* Multiplicative ℤ_[p], Continuous m ∧ ∀ q (d : O.toSubgroup), t q = d → m q = (l d)⁻¹ :=
    ⟨(l.comp (t.codRestrict _ fun q => ba'.1 ⟨q, rfl⟩))⁻¹, (l1.1.2.1.comp (re.2.1.1.subtype_mk _)).inv, fun q d o => congrArg (fun d => (l d)⁻¹) (Subtype.ext o)⟩
  have c : Continuous (l * m.comp O.toSubgroup.subtype) := l1.1.2.1.mul (m1.comp continuous_subtype_val)
  have n : NormCongruentModulo s (l * m.comp O.toSubgroup.subtype) p := ⟨le, fi, fun d => ⟨(m d).toAdd, by
    have := transferNorm_pow_eq_mul_pow_relIndex le (l := l) (l' := l * m.comp O.toSubgroup.subtype) (m := m.comp B.toSubgroup.subtype) (n := 1) (fun c => pow_one _) d
    rw [pow_one, ix] at this
    rw [this, toAdd_mul, add_sub_right_comm, zero_dvd_iff.1 (l2 d), zero_add, toAdd_pow, nsmul_eq_mul]; rfl⟩⟩
  obtain ⟨μ, -, a1, a2⟩ := (fn _).2.2 c n (by rwa [div_mul_cancel₀ _ sm.2.2.2.1, vx, ← vs])
  have a3 : v (ξs / D x') = 1 := by rw [map_div₀, vs, vx, div_self σ0.ne']
  rw [pow_one] at a2
  have a4 : v (μ * D w) = v (D w) := by rw [map_mul, (pow_eq_one_iff_of_nonneg (v.nonneg μ) hp.1.ne_zero).1 (v.map_pow _ _ ▸ g2_one na a2 a3), one_mul]
  refine ⟨_, n, cl ∅ _ _ ξs _ 1 (by simp [CuspidalDiscAuxiliaryCondition]) ⟨Kl_Kf_of_trivial_on_conj_cusps c fun d i q c n o => show l d * m d = 1 by rw [l1.1.2.2 d (o ▸ conj_cusp_mem_Kf_of_not_Kp (o ▸ d.2) n), m2 d 1 (o ▸ map_conj_cusp_eq_one_of_Re re i q c), map_one, mul_inv_cancel], by simp⟩
    ⟨ba'.1, c, fun d ⟨q, o⟩ => show l d * m d = 1 by rw [m2 d d (o ▸ re.2.1.2.1 q), mul_inv_cancel]⟩ (a4 ▸ a1) (by rw [a4, vw, one_mul]) (norm_sub_one_pos_and_lt_one (by simpa using (z 1).1)).2 ?_ ms rfl, (ne · |>.elim)⟩
  rw [mul_left_comm, mul_pow, ← div_mul_cancel₀ ξs sm.2.2.2.1, mul_left_comm]
  exact HasSameLeadingTerm₂.mul na (a2.trans_eq a3.symm) k
end ProPGrothendieck.CurveTowers.W
