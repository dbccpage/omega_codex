import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.LimitPoints

noncomputable section
namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles Filter
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {s : S.X.Au}
def tsP (v : Fin (S.r + 1)) : S.X.PointwiseFixingSubgroup (S.M v) →* Y.Q := MonoidHom.mk' (fun γ => S.π v γ) fun a b => S.mul v _ a.2 _ b.2
theorem vertex_pi_conj_eq_of_cg (b : Fin S.k × Bool) (γ' : S.X.Au) (h : IsCanonicalInertiaGenerator S.X (tsM s (S.M (S.vx b))) (s • S.P b) γ') :
    S.π (S.vx b) (s⁻¹ * γ' * s) = S.y b (.ofAdd (((S.X.χ s)⁻¹ : ℤ_[p]ˣ) * (S.u (S.vx b) : ℤ_[p]))) := by
  obtain ⟨γ, rfl⟩ := au_conj_surjective s γ'
  obtain ⟨h1, h2, h3⟩ := h
  replace h1 : γ ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)) := (conj_mem_fx_iff apply_mem_tsM_iff).1 h1
  replace h2 := (conj_smul_smul_eq_iff _ _ _ _).1 h2
  rw [show s⁻¹ * (s * γ * s⁻¹) * s = γ by group]
  let n : ℕ → ℕ := fun k => (PadicInt.toZModPow k (S.X.χ s : ℤ_[p])).val
  have hm : ∀ k, γ ^ k ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)) := fun k => pow_mem h1 k
  obtain ⟨x, hx⟩ := exists_limit_point_frequently_eqOn S.tr (fun k => γ ^ n k) fun k => mem_Fx_iff_forall_apply_eq.1 (hm _) _ (S.curveCondition _).1
  have x1 : ∀ z m, ∃ k ≥ m, x z = (γ ^ n k) z := fun z m => by
    obtain ⟨k, a, c⟩ := frequently_atTop.1 (hx {z} (Set.finite_singleton z)) m
    exact ⟨k, a, (c z rfl).symm⟩
  have xm : x ∈ S.X.PointwiseFixingSubgroup (S.M (S.vx b)) := mem_Fx_iff_forall_apply_eq.2 fun z a => by
    obtain ⟨k, -, e⟩ := x1 z 0
    rw [e, mem_Fx_iff_forall_apply_eq.1 (hm _) z a]
  have xc : IsCanonicalInertiaGenerator S.X (S.M (S.vx b)) (S.P b) x := ⟨xm, smul_valuationSubring_eq_iff₂.2 fun z => by
      obtain ⟨k, -, e⟩ := x1 z 0
      rw [e]; exact smul_valuationSubring_eq_iff₂.1 (pow_mem (MulAction.mem_stabilizer_iff.2 h2) _) z, fun u m r a c => by
    obtain ⟨k, l, e⟩ := x1 r m
    have d := h3 (s u) m (s r) ((uniformizer_smul_apply_iff apply_mem_tsM_iff).2 a) (by rw [← map_pow, c])
    obtain ⟨w, hw⟩ := (S.X.res s).surjective (S.X.ζ m)
    simp only [AlgEquiv.mul_apply, au_inv_apply_apply] at d
    rw [← hw, c_res_eq_apply_c, ← map_mul, s.injective.eq_iff] at d
    have i : ∀ j, (γ ^ j) r = S.X.c (w ^ j) * r := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, d, mem_Fx_iff_forall_apply_eq.1 h1 (S.X.c _) ((S.M _).algebraMap_mem _), pow_succ, map_mul, mul_assoc]
    have w1 : w ^ p ^ k = 1 := (S.X.res s).injective (by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
      rw [map_pow, hw, map_one, pow_add, pow_mul, (S.X.ep m).1.pow_eq_one, one_pow])
    rw [e, i, ← hw, padicCyclotomicChar_bar k w w1]; rfl⟩
  have xv := (S.marking₂ b).2.2.2.2 x xc
  rw [← inv_mul_eq_one]
  by_contra ne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := _)) (Set.mem_compl_singleton_iff.2 (Ne.symm ne))
  refine hN (?_ : _ ∈ N.toSubgroup) rfl
  obtain ⟨e, he⟩ := Y.pro N.toOpenSubgroup
  obtain ⟨T, f, hT⟩ := S.con (S.vx b) N.toOpenSubgroup
  obtain ⟨k, l, c⟩ := frequently_atTop.1 (hx T f) e
  let q := QuotientGroup.mk' N.toSubgroup
  have c1 : q (S.π (S.vx b) γ) ^ n k = q (S.π (S.vx b) x) := by
    have : q (tsP S _ ((⟨x, xm⟩ : S.X.PointwiseFixingSubgroup _)⁻¹ * ⟨γ, h1⟩ ^ n k)) = 1 := (QuotientGroup.eq_one_iff _).2 (hT (x⁻¹ * γ ^ n k) (mem_Fx_iff_forall_apply_eq.2 fun z a => a.elim
      (fun a => by rw [AlgEquiv.mul_apply, c z a, au_inv_apply_apply]) (mem_Fx_iff_forall_apply_eq.1 (mul_mem (inv_mem xm) (hm _)) z)))
    rw [map_mul, map_mul, map_inv, map_inv, map_pow, map_pow, inv_mul_eq_one] at this
    exact this.symm
  have dv : Nat.card (Y.Q ⧸ N.toSubgroup) ∣ p ^ k := by rw [← Subgroup.index_eq_card, he]; exact pow_dvd_pow _ l
  have co : (Nat.card (Y.Q ⧸ N.toSubgroup)).Coprime (n k) :=
    ((ZMod.val_coe_unit_coprime (Units.map (PadicInt.toZModPow k).toMonoidHom (S.X.χ s))).coprime_dvd_right dv).symm
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨a, ha⟩ : (p : ℤ_[p]) ^ k ∣ n k - S.X.χ s := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  rw [← QuotientGroup.eq]
  refine (powCoprime co).injective ?_
  change q _ ^ n k = q _ ^ n k
  rw [c1, xv, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, sub_eq_iff_eq_add'.1 ha, add_mul, Units.mul_inv_cancel_left, mul_assoc, ← Nat.cast_pow, ← nsmul_eq_mul,
    ofAdd_add, ofAdd_nsmul, map_mul, map_mul, map_pow, map_pow, orderOf_dvd_iff_pow_eq_one.1 ((orderOf_dvd_natCard _).trans dv), mul_one]
theorem inv_mul_conj_mul_cancel (s γ : S.X.Au) : s⁻¹ * (s * γ * s⁻¹) * s = γ := by group
theorem exists_smul_smul_place_eq_iff (v : Fin (S.r + 1)) (V : S.X.ValuationRings) (b : Fin S.k × Bool) :
    (∃ γ ∈ S.X.PointwiseFixingSubgroup (tsM s (S.M v)), γ • s • S.P b = s • V) ↔ ∃ γ ∈ S.X.PointwiseFixingSubgroup (S.M v), γ • S.P b = V := by
  rw [(au_conj_surjective s).exists]
  exact exists_congr fun γ => and_congr (conj_mem_fx_iff apply_mem_tsM_iff) (conj_smul_smul_eq_iff _ _ _ _)
def unitMulHom (w : ℤ_[p]ˣ) : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] := AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (w : ℤ_[p]))
theorem unitMulHom_inv_apply (w : ℤ_[p]ˣ) (a : Multiplicative ℤ_[p]) : unitMulHom w⁻¹ (unitMulHom w a) = a := congrArg Multiplicative.ofAdd (w.inv_mul_cancel_left a.toAdd)
theorem continuous_unitMulHom (w : ℤ_[p]ˣ) : Continuous (unitMulHom w) := continuous_ofAdd.comp ((continuous_const_mul (w : ℤ_[p])).comp continuous_toAdd)
def tsS (hs : s S.t = S.t) (κ : MulAut Y.Q) (c : Continuous κ) (c' : Continuous κ.symm) : NodalCurveWithGroup p Y.Q Y.g where
  X := S.X
  t := S.t
  B := S.X.res s '' S.B
  r := S.r
  k := S.k
  M v := tsM s (S.M v)
  π v γ := κ (S.π v (s⁻¹ * γ * s))
  gv := S.gv
  u := S.u
  vx := S.vx
  P b := s • S.P b
  e := S.e
  y b := κ.toMonoidHom.comp ((S.y b).comp (unitMulHom (S.X.χ s)⁻¹))
  τ i := κ (S.τ i)
  tr := S.tr
  fin := ⟨S.fin.1.image _, S.fin.2.image _⟩
  curveCondition v := ⟨by rw [← hs, apply_mem_tsM_iff]; exact (S.curveCondition v).1, gn_transport_aut (S.curveCondition v).2⟩
  mul v a ha b hb := by
    rw [← map_mul, ← S.mul v _ ((mem_fixing_iff_conj_mem_fixing apply_mem_tsM_iff).1 ha) _ ((mem_fixing_iff_conj_mem_fixing apply_mem_tsM_iff).1 hb)]
    congr 2; group
  con v N := by
    obtain ⟨T, f, h⟩ := S.con v (N.comap κ.toMonoidHom c)
    exact ⟨s '' T, f.image _, fun γ m => h _ ((mem_fixing_iff_conj_mem_fixing fun z => or_congr (apply_mem_image_iff₂ T z) (apply_mem_tsM_iff z)).1 m)⟩
  et v V m γ a d := by
    obtain ⟨V, rfl⟩ := MulAction.surjective s V
    obtain ⟨γ, rfl⟩ := au_conj_surjective s γ
    exact (conj_mem_fx_iff apply_mem_tsM_iff).2 (S.et v V ((smul_mem_pp_compl_image_iff hs _).1 m) γ ((conj_mem_fx_iff (apply_mem_insert_constants_iff hs)).1 a) ((conj_smul_smul_eq_iff _ _ _ _).1 d))
  ker v γ := by
    rw [map_eq_one_iff _ κ.injective]
    refine (S.ker v ⟨_, (mem_fixing_iff_conj_mem_fixing apply_mem_tsM_iff).1 γ.2⟩).trans (tsK_conj_iff (s := s) apply_mem_tsM_iff (fun V => forall₂_congr fun b _ => ?_) rfl)
    simpa using not_congr (exists_smul_smul_place_eq_iff S (s := s) v V b)
  sep b b' h γ m d := by
    obtain ⟨γ, m, d⟩ := (exists_smul_smul_place_eq_iff S _ _ _).1 ⟨γ, m, d⟩
    exact S.sep b b' h γ m d
  marking₂ b := by
    obtain ⟨h1, h2, h3, h4, -⟩ := S.marking₂ b
    refine ⟨(smul_mem_pp_image_iff hs _).2 h1, c.comp (h2.comp (continuous_unitMulHom _)), κ.injective.comp (h3.comp (Function.LeftInverse.injective (unitMulHom_inv_apply _))), fun w a => ?_,
      fun γ h => congrArg κ (vertex_pi_conj_eq_of_cg S b γ h)⟩
    obtain ⟨w, rfl⟩ := s.surjective w
    rw [sub_ev_smul_eq_apply_sub_ev hs h1.1 h1.2.1, ← map_pow, ← map_pow, smul_valuation_apply_eq_iff, map_pow]
    exact h4 w ((uniformizer_smul_apply_iff apply_mem_tsM_iff).1 a)
  edge i a := by simpa using congrArg κ (S.edge i (unitMulHom (S.X.χ s)⁻¹ a))
  conn φ h1 h2 h3 v v' f f' := by
    simpa using S.conn (fun v f => φ v (κ f)) (fun v => (h1 v).comp_continuous c)
      (fun v f γ m => by simpa [inv_mul_conj_mul_cancel] using h2 v (κ f) _ ((conj_mem_fx_iff apply_mem_tsM_iff).2 m)) (fun i f => by simpa using h3 i (κ f)) v v' (κ.symm f) (κ.symm f')
  cnt := S.cnt
  stb := S.stb
  sur σ h1 h2 := by
    obtain ⟨φ, k1, k2, k3⟩ := S.sur (fun i f => σ i (κ f)) (fun i => (h1 i).comp_continuous c) fun i f a => by
      simpa [unitMulHom_inv_apply] using h2 i (κ f) (unitMulHom (S.X.χ s) a)
    exact ⟨fun v f => φ v (κ.symm f), fun v => (k1 v).comp_continuous c', fun v f γ m => by simpa using k2 v (κ.symm f) _ ((mem_fixing_iff_conj_mem_fixing apply_mem_tsM_iff).1 m),
      fun i f => by simpa using k3 i (κ.symm f)⟩
end
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (S : NodalCurveWithGroup p Y.Q Y.g) {s : S.X.Au} (hs : s S.t = S.t) (κ : MulAut Y.Q) (c : Continuous κ) (c' : Continuous κ.symm)
theorem isProPPuncturedSphereGroup_smul_iff (v : Fin (S.r + 1)) (V : S.X.ValuationRings) : (tsS S hs κ c c').IsMarkedPlaceAtVertex v (s • V) ↔ S.IsMarkedPlaceAtVertex v V :=
  exists_congr fun b => and_congr_right fun _ => exists_smul_smul_place_eq_iff S v V b
theorem lf_map_iff_lf (O : Subgroup Y.Q) (G G' : Y.Q → Fin (S.r + 1) → S.X.Ω) (h : ∀ f v, G' (κ f) v = s (G f v)) :
    (tsS S hs κ c c').IsLayerDualisingSection (O.map κ.toMonoidHom) G' ↔ S.IsLayerDualisingSection O G := by
  refine (and_congr_left' ?_).trans (and_congr_right fun H => ?_)
  · rw [κ.surjective.forall]
    refine forall₂_congr fun f (v : Fin (S.r + 1)) => and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))
    · rw [κ.surjective.forall]
      refine forall_congr' fun o => imp_congr (Subgroup.mem_map_iff_mem κ.injective) ?_
      change G' (κ o * κ f) v = G' (κ f) v ↔ _
      rw [← map_mul, h, h, s.injective.eq_iff]
    · refine (au_conj_surjective s).forall.trans (forall_congr' fun γ => imp_congr (conj_mem_fx_iff apply_mem_tsM_iff) ?_)
      change (s * γ * s⁻¹) (G' (κ f * κ (S.π v (s⁻¹ * (s * γ * s⁻¹) * s))) v) = G' (κ f) v ↔ _
      rw [inv_mul_conj_mul_cancel, ← map_mul, h, h, AlgEquiv.mul_apply, AlgEquiv.mul_apply, au_inv_apply_apply, s.injective.eq_iff]
    · refine (MulAction.surjective (β := S.X.ValuationRings) s).forall.trans (forall_congr' fun V => imp_congr (smul_mem_pp_compl_image_iff hs _) ?_)
      change G' (κ f) v ∈ s • V ↔ _
      rw [h]; exact apply_mem_smul_valuationSubring_iff
    · refine (MulAction.surjective (β := S.X.ValuationRings) s).forall.trans (forall_congr' fun V => (imp_congr_left (smul_mem_pp_image_iff hs _)).trans (imp_congr_right fun m => ?_))
      refine s.surjective.forall.trans (forall_congr' fun w => imp_congr ?_ (and_congr apply_mem_smul_valuationSubring_iff (or_congr (isProPPuncturedSphereGroup_smul_iff S hs κ c c' v V) valuation_smul_apply_lt_one_iff)))
      change s w = (S.t - S.X.c (S.X.ev (s • V) S.t)) * G' (κ f) v ↔ _
      rw [sub_ev_smul_eq_apply_sub_ev hs m.1 m.2.1, h, ← map_mul, s.injective.eq_iff]
    · refine (MulAction.surjective (β := S.X.ValuationRings) s).forall.trans (forall_congr' fun V => imp_congr pl_smul_iff (imp_congr (not_congr (mem_smul_iff_of_fixed hs)) ?_))
      change (s • V).valuation (S.t * G' (κ f) v) < 1 ↔ _
      rw [← valuation_smul_apply_lt_one_iff (s := s) (V := V), map_mul s, hs, h]
  · let ρ := MulSemiringAction.toRingHom _ ℂ_[p] (S.X.res s)
    have r : ∀ f (b : Fin S.k × Bool), (tsS S hs κ c c').rs G' (κ f) b = ρ (S.rs G f b) := fun f b => by
      have m := (S.marking₂ b).1
      change (S.e b : ℂ_[p]) * zC p ((S.u (S.vx b))⁻¹ : ℤ_[p]ˣ) * S.X.ev (s • S.P b) ((S.t - S.X.c (S.X.ev (s • S.P b) S.t)) * G' (κ f) (S.vx b)) = _
      rw [sub_ev_smul_eq_apply_sub_ev hs m.1 m.2.1, h, ← map_mul s, ev_smul_apply_eq_res_ev m.1 s (((H f _).2.2.2.1 _ m _ rfl).1)]
      exact ((ρ.map_mul _ _).trans (congrArg₂ (· * ·) ((ρ.map_mul _ _).trans (congrArg₂ (· * ·) (map_natCast ρ _) (padicAbsGalois_smul_algebraMap _ _))) (padicAbsGalois_smul_coe _ _))).symm
    rw [κ.surjective.forall]
    refine forall₂_congr fun f (i : Fin S.k) => ?_
    have a := r (f * S.τ i) (i, false)
    rw [map_mul κ] at a
    exact (Eq.congr_left ((congrArg₂ (· + ·) a (r f (i, true))).trans (ρ.map_add _ _).symm)).trans (map_eq_zero ρ)
end
theorem surfaceGroupAction_continuous_kappa {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (e : Z.E) : Continuous (Z.κ e) := by
  rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff, show Z.j ∘ Z.κ e = fun q => e * Z.j q * e⁻¹ from funext fun q => (Z.inn e q).1]
  have := Z.con.1
  fun_prop
theorem ts_of_curveGroupComparison_of_cornerGermSemilinear : PlaceValuesAndConjugacy → CurveGroupComparison → CornerGermSemilinear → FibreTransport := by
  rintro - - hc p _ Y Z A - X t S e ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨s, hs, hr⟩ := exists_apply_eq_self_and_res_eq S.tr (Z.pr e)
  have c' : Continuous (Z.κ e).symm := by have := surfaceGroupAction_continuous_kappa Z e⁻¹; rwa [map_inv] at this
  refine ⟨s, tsS S hs (Z.κ e) (surfaceGroupAction_continuous_kappa Z e) c', AlgEquiv.refl, Equiv.refl _, ⟨h1, fun v U => ?_, h3, h4, ?_, fun v => (relfinrank_adjoin_tsM hs _).trans_le (h6 v)⟩, rfl, hr, hs, rfl,
    by rw [← hr]; rfl, lf_map_iff_lf S hs _ _ _, fun v => ⟨apply_mem_tsM_iff, fun γ _ γ' h => ?_, fun V V' h => ?_⟩⟩
  · obtain ⟨T, f, k⟩ := h2 v (U.comap (MulAut.conj e).toMonoidHom (by change Continuous fun a => e * a * e⁻¹; fun_prop))
    refine ⟨s '' T, f.image _, fun a m => ?_⟩
    obtain ⟨a, rfl⟩ := au_conj_surjective s a
    obtain ⟨d, d1, d2, d3, d4⟩ := k a ((conj_mem_fx_iff (apply_mem_image_iff₂ T)).1 m)
    refine ⟨e * d * e⁻¹, ⟨d, d1, rfl⟩, d2, ?_, fun γ n => ?_⟩
    · change _ = S.X.res (s * a * s⁻¹)
      simp only [map_mul, map_inv, hr, d3]
    · obtain ⟨γ, rfl⟩ := au_conj_surjective s γ
      obtain ⟨g1, g2⟩ := d4 γ ((conj_mem_fx_iff apply_mem_tsM_iff).1 n)
      have q : s * a * s⁻¹ * (s * γ * s⁻¹) * (s * a * s⁻¹)⁻¹ = s * (a * γ * a⁻¹) * s⁻¹ := by group
      change s * a * s⁻¹ * (s * γ * s⁻¹) * (s * a * s⁻¹)⁻¹ ∈ S.X.PointwiseFixingSubgroup (tsM s (S.M v)) ∧ Z.κ e (S.π v (s⁻¹ * (s * a * s⁻¹ * (s * γ * s⁻¹) * (s * a * s⁻¹)⁻¹) * s)) =
        Z.κ (e * d * e⁻¹) (Z.κ e (S.π v (s⁻¹ * (s * γ * s⁻¹) * s)))
      rw [q, inv_mul_conj_mul_cancel, inv_mul_conj_mul_cancel, g2]
      exact ⟨(conj_mem_fx_iff apply_mem_tsM_iff).2 g1, by simp⟩
  · exact (Set.ncard_image_of_injective _ (S.X.res s).injective).trans_le h5
  · refine congrArg (fun a => Z.κ e (S.π v a)) (AlgEquiv.ext fun z => ?_)
    exact (congrArg (s⁻¹ : S.X.Au) (h z)).trans (au_inv_apply_apply s _)
  · obtain rfl : s • V = V' := smul_valuationSubring_eq_iff₂.2 h
    refine ⟨isProPPuncturedSphereGroup_smul_iff S hs _ _ _ v V, fun O l f z m => ?_⟩
    rw [← hr]
    refine hc p Y S O 1 l f v z V m s ∅ _ _ hs Set.finite_empty fun γ _ => ⟨(smul_one _).symm, ?_⟩
    change S.X.res s • l (Z.κ e⁻¹ (Z.κ e f * Z.κ e (S.π v (s⁻¹ * (s * γ * s⁻¹) * s)) * (Z.κ e f)⁻¹)) = _
    rw [inv_mul_conj_mul_cancel]; simp
end ProPGrothendieck.SurfaceActionWeightCriterion
