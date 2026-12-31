import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part02.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part08

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.B
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.W Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.CurveTowers.T.L (ResidueDisc₂ IsDiscParameter₂)
open ProPGrothendieck.CurveTowers.T.B (discComap)
open ProPGrothendieck.CurveTowers.X.E (LevelSubgroupAt NormsSupportedOn mem_level_iff_pow_dvd isOpen_level_of_continuous)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {U : OpenSubgroup X.P} (b : LayerProPTower X U.toSubgroup) {ζ : ℕ → Qb p} {v w : AbsoluteValue X.T.KK ℝ} {D : Derivation (Qb p) X.T.KK X.T.KK} {W : ResidueDisc₂ X.T.KK} {s : X.T.KK} {ρ : ℝ}
def LayerProPTower.curveCondition (w : AbsoluteValue X.T.KK ℝ) : AbsoluteValue b.T.KK ℝ := w.comp b.ι.toRingHom.injective
theorem LayerProPTower.inducedAbsoluteValue_apply (a) : b.curveCondition w a = w (b.ι a) := rfl
theorem LayerProPTower.mem_proPQuotientKernel_iff_map_eq_one (d : X.P) : d ∈ ProPQuotientKernel p U.toSubgroup ↔ ∃ m, b.r ⟨d, m⟩ = 1 := by
  rw [← b.ok.2.2.1]
  exact ⟨fun ⟨a, m, e⟩ => e ▸ ⟨a.2, m⟩, fun ⟨_, m⟩ => ⟨_, m, rfl⟩⟩
theorem LayerProPTower.exists_iota_eq_of_fixed_by_ker {a} (h : ∀ d : U.toSubgroup, b.r d = 1 → X.T.af d a = a) : ∃ a', b.ι a' = a := b.ok.2.2.2.1.ge ((tower_mem_fixedField_iff X.T _ _).2 fun d m => let ⟨_, o⟩ := (b.mem_proPQuotientKernel_iff_map_eq_one d).1 m; h _ o)
theorem LayerProPTower.orderComparison_ck {s'} (h : crC p W (b.ι s') ρ w) : LiesOverCircle b.T (discComap b.ι W) s' ρ (b.curveCondition w) :=
  ⟨fun x y => (congrArg w (map_add b.ι x y)).trans_le (h.1 _ _), fun c => ⟨by rw [b.inducedAbsoluteValue_apply, b.ι.commutes, (h.2.1 c).1], by rw [b.inducedAbsoluteValue_apply, map_sub, b.ι.commutes, (h.2.1 c).2]⟩, fun _ m => h.2.2 _ m⟩
theorem LayerProPTower.crR_of_ri {s' R R'} (h : HoldsNearBoundary b.T (discComap b.ι W) s' R') (k : ∀ w : AbsoluteValue X.T.KK ℝ, IsNonarchimedean w → R' (b.curveCondition w) → R w) : crR p W (b.ι s') R := h.mono fun _ a ϖ w e c => k w c.1 (a ϖ _ e (b.orderComparison_ck c))
theorem LayerProPTower.mem_inertia_iff_exists_mem_inertia (na : IsNonarchimedean w) (q : b.Y.Q) : q ∈ A.P.DistinguishedElements b.T (b.curveCondition w) ↔ ∃ d : U.toSubgroup, d.1 ∈ X.TowerInertiaSet w ∧ b.r d = q := by
  obtain ⟨-, s0, -, s1, s2, -⟩ := b.ok
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := s0 q
    have := tower_isGalois_fixedField_top X.T
    obtain ⟨R, r1, r2⟩ := exists_valuationSubring_of_isNonarchimedean w na
    obtain ⟨τ, t1, t2⟩ := SenTheoryCharts.exists_inertia_lift R (extendScalars (tower_fixedField_top_le X.T (ProPQuotientKernel p U.toSubgroup))) (AlgEquiv.ofRingEquiv (f := X.T.af d) fun m => (tower_mem_fixedField_top_iff X.T _).1 m.2 d) fun x hx hR => (r2 _).2 (by
      obtain ⟨x, rfl⟩ := s1.ge hx
      exact (congrArg w ((map_sub b.ι _ _).trans (congrArg (· - _) (s2 d x)))).symm.trans_lt (h x ((r1 _).1 hR)))
    obtain ⟨c, -, e⟩ := ((towerGaloisCorrespondence_holds _ _ X.T).2.1 ⊤ isOpen_univ).2.2 τ.toRingEquiv fun z hz => τ.commutes ⟨z, hz⟩
    have e' : ∀ z, X.T.af c z = τ z := fun z => by rw [← e]; rfl
    have f : ∀ z ∈ fx (Qb p) X.T.af (ProPQuotientKernel p U.toSubgroup), X.T.af c z = X.T.af d z := fun z hz => (e' z).trans (t2 z hz)
    exact ⟨⟨c, mem_of_forall_fixedField_act_eq X.T _ U.isOpen _ fun z hz => (f z (T1.D.fx_antitone_subgroup (Subgroup.map_subtype_le _) hz)).trans ((tower_mem_fixedField_iff X.T _ _).1 hz _ d.2)⟩, fun a ha => by rw [e']; exact (r2 _).1 (t1 a ((r1 a).2 ha)),
      b.T.inj (RingEquiv.ext fun a => b.ι.injective ((s2 _ a).trans ((f _ (s1.le ⟨a, rfl⟩)).trans (s2 d a).symm)))⟩
  rintro ⟨d, m, rfl⟩ a o
  rw [b.inducedAbsoluteValue_apply, map_sub, s2]
  exact m _ o
theorem LayerProPTower.exists_descended_padicInt_character (st : ST) {O : Subgroup U.toSubgroup} {O' : Subgroup b.Y.Q} (o : IsOpen (O : Set U.toSubgroup)) (h : ∀ d, d ∈ O ↔ b.r d ∈ O') (e : O →* Multiplicative ℤ_[p]) (c : Continuous e) :
    ∃ e' : O' →* Multiplicative ℤ_[p], Continuous e' ∧ ∀ (d : O) (d' : O'), d'.1 = b.r d → e' d' = e d := by
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  obtain ⟨c1, c2, -⟩ := b.ok
  refine A.P.exists_continuous_hom_descend c1 c2 (O.isClosed_of_isOpen o) h e c fun d k => ?_
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ((c1.isClosedMap.isQuotientMap c1 c2).isOpen_preimage.1 ((Set.ext h : (O : Set U.toSubgroup) = b.r ⁻¹' O') ▸ o)) O'.one_mem
  let C : OpenSubgroup X.P := ⟨(N.toSubgroup.comap b.r).map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ (N.isOpen.preimage c1)⟩
  have le : C.toSubgroup ≤ U.toSubgroup := Subgroup.map_subtype_le _
  have q : C.toSubgroup.subgroupOf U.toSubgroup = N.toSubgroup.comap b.r := Subgroup.comap_map_eq_self_of_injective U.toSubgroup.subtype_injective _
  have m := ((st p X U).2.1 C le (q ▸ ⟨N.isOpen.preimage c1, inferInstance, N.toSubgroup.index_comap_of_surjective c2 ▸ b.Y.pro N.toOpenSubgroup⟩)).ge ((b.mem_proPQuotientKernel_iff_map_eq_one d.1).2 ⟨_, k⟩)
  exact character_eq_one_of_mem_kn C.isOpen (e.comp ((Subgroup.inclusion le).codRestrict O fun a => (h _).2 (n (q.le a.2)))) (c.comp ((continuous_inclusion le).subtype_mk _)) ⟨_, Subgroup.map_subtype_le _ m⟩ m
section
variable {b} {O : Subgroup X.P} {O' : Subgroup b.Y.Q} {e : O →* Multiplicative ℤ_[p]} {e' : O' →* Multiplicative ℤ_[p]} {D' : Derivation (Qb p) b.T.KK b.T.KK} {ξ : b.T.KK}
theorem LayerProPTower.exists_mem_fx_iota_eq (h : ∀ d : U.toSubgroup, b.r d ∈ O' → d.1 ∈ O) {a} (m : a ∈ fx (Qb p) X.T.af O) : ∃ a' ∈ fx (Qb p) b.T.af O', b.ι a' = a := by
  rw [tower_mem_fixedField_iff] at m
  obtain ⟨a, rfl⟩ := b.exists_iota_eq_of_fixed_by_ker fun d o => m _ (h d (o ▸ one_mem _))
  exact ⟨a, (tower_mem_fixedField_iff b.T _ _).2 (b.ok.2.1.forall.2 fun d o => b.ι.injective ((b.ok.2.2.2.2.1 d a).trans (m _ (h d o)))), rfl⟩
theorem LayerProPTower.km_iota (h : ∀ d : O, ∃ m m', e' ⟨b.r ⟨d, m⟩, m'⟩ = e d) {n y} (k : Km b.T ζ e' n y) : Km X.T ζ e n (b.ι y) :=
  ⟨(map_ne_zero _).2 k.1, fun d => let ⟨m, m', o⟩ := h d; by rw [← o, ← map_smul, ← k.2]; exact (b.ok.2.2.2.2.1 ⟨d, m⟩ y).symm⟩
variable (hD : ∀ a, b.ι (D' a) = D (b.ι a))
include hD
theorem LayerProPTower.inducedAbsoluteValue_logDeriv_sub (n : ℕ) (y) : b.curveCondition w (p ^ n * D' y / y - ξ) = w (p ^ n * D (b.ι y) / b.ι y - b.ι ξ) := by rw [b.inducedAbsoluteValue_apply, map_sub, map_div₀, map_mul, map_pow, map_natCast, hD]
theorem LayerProPTower.ld_descend_crv (h : ∀ d : O, ∃ m m', e' ⟨b.r ⟨d, m⟩, m'⟩ = e d) (c : Continuous e') (l : IsLeadApproximation X.T w D ζ e (b.ι ξ) ρ) : IsLeadApproximation b.T (b.curveCondition w) D' ζ e' ξ ρ :=
  ⟨c, l.2.mono fun n a y k => (LayerProPTower.inducedAbsoluteValue_logDeriv_sub hD n y).trans_lt (a _ (LayerProPTower.km_iota h k))⟩
theorem LayerProPTower.ld_iota_of_ld_crv (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (h : ∀ (d : U.toSubgroup) m', ∃ m, e' ⟨b.r d, m'⟩ = e ⟨d, m⟩) (c : Continuous e) (l : IsLeadApproximation b.T (b.curveCondition w) D' ζ e' ξ ρ) : IsLeadApproximation X.T w D ζ e (b.ι ξ) ρ := ⟨c, l.2.mono fun n a y k => by
  obtain ⟨y, rfl⟩ := b.exists_iota_eq_of_fixed_by_ker (a := y) fun d o => let ⟨m, u⟩ := h d (o ▸ one_mem _); (k.2 ⟨d, m⟩).trans (by
    rw [← u, show (⟨b.r d, _⟩ : O') = 1 from Subtype.ext o, map_one, pow_appr_eq_pow_of_toZModPow_eq (a := 0) (z n).1.pow_eq_one (by simp), pow_zero, one_smul])
  refine (LayerProPTower.inducedAbsoluteValue_logDeriv_sub hD n y).symm.trans_lt (a y ⟨(map_ne_zero _).1 k.1, fun ⟨q, m'⟩ => b.ι.injective ?_⟩)
  obtain ⟨d, rfl⟩ := b.ok.2.1 q
  obtain ⟨m, u⟩ := h d m'
  exact (b.ok.2.2.2.2.1 d y).trans ((k.2 ⟨d, m⟩).trans (by rw [u]; exact (map_smul b.ι _ _).symm))⟩
end
variable (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (nv : H.NormalizedValueCondition p v) (hD : ∀ a ∈ fx (Qb p) X.T.af ⊤, D a ∈ fx (Qb p) X.T.af ⊤) (sm : IsSmoothWithCoordinate v D (fx _ X.T.af U) s) (dk : IsDiscParameter₂ v D (fx _ X.T.af U) W s) (ds : D s = 1)
include z nv hD sm dk ds
theorem LayerProPTower.orderComparison_ad : ∃ (D' : Derivation (Qb p) b.T.KK b.T.KK) (s' : _), (∀ a, b.ι (D' a) = D (b.ι a)) ∧ b.ι s' = s ∧ H.NormalizedValueCondition p (b.curveCondition v) ∧ IsSmoothWithCoordinate (b.curveCondition v) D' (fx _ b.T.af ⊤) s' ∧ IsDiscParameter₂ (b.curveCondition v) D' (fx _ b.T.af ⊤) (discComap b.ι W) s' ∧ D' s' = 1 ∧
    ∀ R, CurveTowers.X.ForAllCompleteCurveDiscs R → R p b.Y b.T (b.curveCondition v) D' ζ (fx _ b.T.af ⊤) (discComap b.ι W) s' := by
  obtain ⟨-, -, -, -, s2, fu, fl, α, β, sf⟩ := b.ok
  choose f hf using fun a => b.exists_iota_eq_of_fixed_by_ker (a := D (b.ι a)) fun d o => by rw [← derivation_act_comm X.T D hD, ← s2, o, map_one]; rfl
  have i : Function.Injective b.ι := b.ι.injective
  let D' : Derivation (Qb p) b.T.KK b.T.KK := .mk' ⟨⟨f, fun x y => i (by simp only [hf, map_add])⟩, fun c x => i (by simp only [hf, map_smul, D.map_smul, RingHom.id_apply])⟩ fun x y => i (by
    show b.ι (f _) = b.ι (x * f y + y * f x)
    simp only [hf, map_add, map_mul, D.leibniz, smul_eq_mul])
  obtain ⟨s, m, rfl⟩ := LayerProPTower.exists_mem_fx_iota_eq (b := b) (O' := ⊤) (fun d _ => d.2) sm.1.1
  have e : fx _ X.T.af U = (fx (Qb p) b.T.af ⊤).map b.ι := le_antisymm (fun a => LayerProPTower.exists_mem_fx_iota_eq fun d _ => d.2) fun _ ⟨a, o, k⟩ => k ▸ (tower_mem_fixedField_iff X.T _ _).2 fun d u => (s2 ⟨d, u⟩ a).symm.trans (congrArg b.ι ((tower_mem_fixedField_top_iff b.T a).1 o _))
  rw [e] at sm dk
  have n : H.NormalizedValueCondition p (b.curveCondition v) := ⟨fun x y => (congrArg v (map_add b.ι x y)).trans_le (nv.1 _ _), fun c => by rw [b.inducedAbsoluteValue_apply, b.ι.commutes, nv.2]⟩
  have d1 : D' s = 1 := i ((hf s).trans (ds.trans (map_one _).symm))
  have a1 := CurveTowers.T.B.Sm_of_Sm_map (D' := D') b.inducedAbsoluteValue_apply hf sm
  have a2 := CurveTowers.T.B.disc_discComap (D' := D') b.inducedAbsoluteValue_apply hf dk
  exact ⟨D', s, hf, rfl, n, a1, a2, d1, fun R h => h p b.Y b.T _ D' s fl n.1 n.2 m d1 ζ α β _ z sf fu a1 a2⟩
omit b in
theorem rim_of_ramified_layer (st : ST) (rj : RimOfRamifiedLayer) (O : OpenSubgroup X.P) (k : ProPQuotientKernel p U.toSubgroup ≤ O) (on : SetSubgroupPairCondition (X.TowerInertiaSet v) O U) : crR p W s (fun w => SetSubgroupPairCondition (X.TowerInertiaSet w) O U) ∧ (∀ a ∈ fx (Qb p) X.T.af O, ∀ ρ > v a, crR p W s (· a < ρ)) ∧
    (∀ a ∈ fx (Qb p) X.T.af U, W.valuation a < 1 → crR p W s (· a < 1)) ∧ ∀ (e : O.toSubgroup →* Multiplicative ℤ_[p]), ∀ ξ ∈ fx (Qb p) X.T.af O, ∀ ρ, IsLeadApproximation X.T v D ζ e ξ ρ → ∃ ρ' < ρ, crR p W s (IsLeadApproximation X.T · D ζ e ξ ρ') := by
  obtain ⟨b⟩ := (st p X U).1
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  obtain ⟨D', s, hD', rfl, -, -, -, -, ad⟩ := b.orderComparison_ad z nv hD sm dk ds
  let A := O.comap U.toSubgroup.subtype continuous_subtype_val
  have kh : b.r.ker ≤ A := fun d o => k ((b.mem_proPQuotientKernel_iff_map_eq_one d.1).2 ⟨_, o⟩)
  obtain ⟨O', h⟩ : ∃ O' : OpenSubgroup b.Y.Q, ∀ d, d ∈ A.toSubgroup ↔ b.r d ∈ O'.toSubgroup := ⟨⟨_, CurveTowers.A.P.isOpen_map_of_ker_le b.ok.1 b.ok.2.1 A kh⟩, fun d => (SetLike.ext_iff.1 (Subgroup.comap_map_eq_self kh) d).symm⟩
  obtain ⟨r1, r2, r3⟩ := ad _ rj O' (b.ok.2.1.forall.2 fun u _ => let ⟨d, d1, d2⟩ := on.2 u u.2; have m := inv_mem_iff.1 ((mul_mem_cancel_left u.2).1 (on.1 d2))
    ⟨_, (b.mem_inertia_iff_exists_mem_inertia nv.1 _).2 ⟨⟨d, m⟩, d1, rfl⟩, by rw [← map_inv, ← map_mul]; exact (h _).1 d2⟩)
  refine ⟨b.crR_of_ri r1 fun w n o => ⟨on.1, fun u m => ?_⟩, fun a m ρ l => ?_, fun a m l => ?_, fun e ξ m ρ l => ?_⟩
  · obtain ⟨q, q1, q2⟩ := o (b.r ⟨u, m⟩) trivial
    obtain ⟨d, d1, rfl⟩ := (b.mem_inertia_iff_exists_mem_inertia n q).1 q1
    rw [← map_inv, ← map_mul] at q2
    exact ⟨d, d1, (h _).2 q2⟩
  · obtain ⟨a, m', rfl⟩ := LayerProPTower.exists_mem_fx_iota_eq (fun d => (h d).2) m
    exact b.crR_of_ri (r2 a m' ρ l) fun _ _ => id
  · obtain ⟨a, m', rfl⟩ := LayerProPTower.exists_mem_fx_iota_eq (b := b) (O' := ⊤) (fun d _ => d.2) m
    exact b.crR_of_ri ((ad _ (passageToBoundary_of_generalDiscFirstLemma K.lu_holds₂ (x_c1 B.h0_of)) a m').1 ((CurveTowers.T.B.b1_lt _ _ _).2 l)) fun _ _ => id
  obtain ⟨ξ, m', rfl⟩ := LayerProPTower.exists_mem_fx_iota_eq (fun d => (h d).2) m
  obtain ⟨e', c, u⟩ := b.exists_descended_padicInt_character st A.isOpen h (e.comp ((U.toSubgroup.subtype.comp (Subgroup.subtype _)).codRestrict _ fun d => d.2)) (l.1.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  exact (r3 e' ξ m' ρ (LayerProPTower.ld_descend_crv hD' (fun d => ⟨on.1 d.2, (h _).1 d.2, u ⟨⟨d, on.1 d.2⟩, d.2⟩ _ rfl⟩) c l)).imp fun ρ' o => ⟨o.1, b.crR_of_ri o.2 fun _ _ => LayerProPTower.ld_iota_of_ld_crv hD' z (fun d m => ⟨(h d).2 m, u ⟨d, (h d).2 m⟩ _ rfl⟩) l.1⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.B
