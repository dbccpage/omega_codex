import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.FirstLemmas.Part16
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
open Filter IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
open AbsoluteGrothendieck.L0 (Qb)
theorem center_eq_bot_of_Sf_openSubgroups {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (lay : ∀ (O : OpenSubgroup P) l, l.Prime → ∃ (g : ℕ) (a b : Fin g → O.toSubgroup), IsProPSurfaceGroup l a b) : Subgroup.center P = ⊥ := by
  refine eq_bot_iff.2 fun z hz => Subgroup.mem_bot.2 (by_contra fun z1 => ?_)
  obtain ⟨N, nN, oN, hN⟩ := exists_open_normal_subgroup_subset_nhds_one (W := ({z} : Set P)ᶜ) isOpen_compl_singleton (fun o => z1 (Eq.symm o))
  have := N.quotient_finite_of_isOpen oN
  have zb1 : (QuotientGroup.mk z : P ⧸ N) ≠ 1 := fun o => hN ((QuotientGroup.eq_one_iff z).1 o) rfl
  generalize hzb : (QuotientGroup.mk z : P ⧸ N) = zb at zb1
  have lp : (orderOf zb).minFac.Prime := Nat.minFac_prime fun o => zb1 (orderOf_eq_one_iff.1 o)
  have ow := orderOf_pow_orderOf_div (orderOf_pos zb).ne' (Nat.minFac_dvd (orderOf zb))
  generalize (orderOf zb).minFac = l at lp ow
  generalize orderOf zb / l = k at ow
  have := Fact.mk lp
  have le : N ≤ (Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N) := fun n hn => Subgroup.mem_comap.2 (Set.mem_of_eq_of_mem ((QuotientGroup.eq_one_iff n).2 hn) (one_mem _))
  obtain ⟨_, a1, b1, sf⟩ := lay ⟨_, Subgroup.isOpen_mono le oN⟩ l lp
  have oO : IsOpen (((Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N) : Subgroup P) : Set P) := Subgroup.isOpen_mono le oN
  have : CompactSpace ((Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N)) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ oO).isCompact
  let t : (Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N) →* Subgroup.zpowers (zb ^ k) := ((QuotientGroup.mk' N).comp (Subgroup.subtype _)).codRestrict _ fun u => u.2
  have wO : z ^ k ∈ (Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N) := Subgroup.mem_comap.2 (by rw [map_pow]; exact hzb ▸ Subgroup.mem_zpowers _)
  have ot : IsOpen (t.ker : Set ((Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N))) := by
    have : (t.ker : Set ((Subgroup.zpowers (zb ^ k)).comap (QuotientGroup.mk' N))) = Subtype.val ⁻¹' (N : Set P) := by
      ext u
      exact ⟨fun m => (QuotientGroup.eq_one_iff u.1).1 (congrArg Subtype.val m), fun m => Subtype.ext ((QuotientGroup.eq_one_iff u.1).2 m)⟩
    rw [this]
    exact oN.preimage continuous_subtype_val
  have e := sq_kl sf (w := ⟨z ^ k, wO⟩) (fun v => Subtype.ext (Subgroup.mem_center_iff.1 (pow_mem hz k) v.1).symm) t ot fun v => ⟨1, by rw [pow_one, ← ow, ← Nat.card_zpowers]; exact pow_card_eq_one'⟩
  have e' : zb ^ k = 1 := by rw [← hzb]; exact congrArg Subtype.val e
  rw [e', orderOf_one] at ow
  exact lp.ne_one ow.symm
theorem Sf_map_continuous_mulEquiv {l : ℕ} {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] (φ : A ≃* B) (c : Continuous φ) (d : Continuous φ.symm) {g} {a b : Fin g → A} (s : IsProPSurfaceGroup l a b) : IsProPSurfaceGroup l (φ ∘ a) (φ ∘ b) :=
  ⟨s.1, (ProSigmaSurfaceGroups.rel_comp_map φ.toMonoidHom _ _).trans ((congrArg φ s.2.1).trans φ.map_one), fun P _ _ q α β r => let ⟨t, u, v⟩ := s.2.2 P q α β r
    ⟨t.comp φ.symm.toMonoidHom, ⟨u.1.comp_continuous d, by simpa [Function.comp_def] using u.2⟩, fun w o => by rw [← v (w.comp φ.toMonoidHom) ⟨o.1.comp_continuous c, o.2⟩]; ext; simp⟩⟩
variable {p : ℕ} [hp : Fact p.Prime] (X : Fr p) (V : OpenSubgroup X.P)
theorem fixedField_comp_subtype_top : fx (Qb p) (X.T.af.comp V.toSubgroup.subtype) ⊤ = fx (Qb p) X.T.af V.toSubgroup := congrArg (adjoin _) (Set.ext fun _ => ⟨fun h d m => h ⟨d, m⟩ trivial, fun h d _ => h d d.2⟩)
theorem exists_Sf_openSubgroup_of_layer (O : OpenSubgroup V.toSubgroup) (l : ℕ) (h : l.Prime) : ∃ a b : Fin (O.toSubgroup.index * (V.toSubgroup.index * (X.g - 1) + 1 - 1) + 1) → O.toSubgroup, IsProPSurfaceGroup l a b := by
  have := X.sq.2 ⟨O.toSubgroup.map V.toSubgroup.subtype, V.isOpen.isOpenMap_subtype_val _ O.isOpen⟩ l h
  rw [Nat.add_sub_cancel, ← mul_assoc, ← Subgroup.index_map_subtype]
  obtain ⟨a, b, s⟩ := this
  let φ := O.toSubgroup.equivMapOfInjective _ V.toSubgroup.subtype_injective
  have c1 : Continuous fun y : O.toSubgroup => φ y := continuous_induced_rng.2 (show Continuous fun y : O.toSubgroup => y.1.1 from continuous_subtype_val.comp continuous_subtype_val)
  have c0 : Continuous fun y => (φ.symm y).1.1 := continuous_subtype_val.congr fun y => (congrArg Subtype.val (φ.apply_symm_apply y)).symm
  have c2 : Continuous fun y => φ.symm y := (c0.subtype_mk _).subtype_mk _
  exact ⟨_, _, Sf_map_continuous_mulEquiv φ.symm c2 c1 s⟩
def towerOverGoodLayer (gn : IsFunctionFieldOfGenus (Qb p) (fx (Qb p) X.T.af V.toSubgroup) (V.toSubgroup.index * (X.g - 1) + 1)) (gd : Gd X.v X.D (fx _ X.T.af V.toSubgroup) X.x) : Fr p :=
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.1 V.isClosed.isCompact
  { P := V.toSubgroup, g := V.toSubgroup.index * (X.g - 1) + 1, v := X.v, D := X.D, x := X.x, odd := X.odd
    T := ⟨X.T.KK, X.T.af.comp V.toSubgroup.subtype, ⟨fun d => X.T.lin.1 d, fun z => (X.T.lin.2 z).preimage continuous_subtype_val⟩, X.T.inj.comp V.toSubgroup.subtype_injective, ⟨_, fixedField_comp_subtype_top X V ▸ gn⟩,
      ∅, fun O d n m => (n (Subtype.ext (X.auxiliaryFullCondition.2 O d m))).elim⟩
    auxiliaryFullCondition := ⟨(fixedField_comp_subtype_top X V ▸ gn :), fun O d m => Subtype.ext (X.auxiliaryFullCondition.2 O d m)⟩
    sq := ⟨center_eq_bot_of_Sf_openSubgroups fun O l h => ⟨_, exists_Sf_openSubgroup_of_layer X V O l h⟩, exists_Sf_openSubgroup_of_layer X V⟩
    gd := ⟨X.gd.1, X.gd.2.1, X.gd.2.2.1, (fixedField_comp_subtype_top X V ▸ gd :)⟩ }
variable {X} {N : Subfield X.T.KK} (h : X.IsModelOverPadicField N)
include h
theorem exists_normal_model_adjoin_eq_fixedField : ∃ N' ≥ N, (∃ B : Finset X.T.KK, N' = Subfield.closure (B ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))) ∧ adjoin (Qb p) (N' : Set X.T.KK) = fx _ X.T.af V.toSubgroup ∧ Normal N' X.T.KK := by
  classical
  obtain ⟨-, ⟨B₀, e⟩, ha, hn⟩ := h
  obtain ⟨B, hB⟩ := H.fg_fixedField_openSubgroup X V
  let N' : Subfield X.T.KK := Subfield.closure (((B₀ ∪ B : Finset X.T.KK) : Set X.T.KK) ∪ Set.range fun c : ℚ_[p] => algebraMap (Qb p) _ (algebraMap _ _ c))
  have le : N ≤ N' := e ▸ Subfield.closure_mono (Set.union_subset_union_left _ (Finset.coe_subset.2 Finset.subset_union_left))
  refine ⟨N', le, ⟨_, rfl⟩, le_antisymm (adjoin_le_iff.2 ((Subfield.closure_le (t := (fx (Qb p) X.T.af V.toSubgroup).toSubfield)).2 ?_))
    (hB.ge.trans (adjoin.mono _ _ _ fun a m => Subfield.subset_closure (.inl (Finset.mem_union_right _ m)))), ?_⟩
  · rintro a (m | ⟨c, rfl⟩)
    · exact (Finset.mem_union.1 m).elim (fun m => tower_fixedField_top_le X.T _ (ha.le (subset_adjoin _ _ (e.ge (Subfield.subset_closure (.inl m)))))) fun m => hB.le (subset_adjoin _ _ m)
    · exact IntermediateField.algebraMap_mem _ _
  · let _ : Algebra N N' := (Subfield.inclusion le).toAlgebra
    have : IsScalarTower N N' X.T.KK := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact Normal.tower_top_of_normal N N' _
theorem ringAut_map_mem_fixedField_top {θ : RingAut X.T.KK} (t : ∀ a ∈ N, θ a = a) {z} (m : z ∈ fx (Qb p) X.T.af ⊤) : θ z ∈ fx (Qb p) X.T.af ⊤ := by
  obtain ⟨-, ⟨B, e⟩, ha, -⟩ := h
  let _ : Algebra ℚ_[p] X.T.KK := ((algebraMap (Qb p) _).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) X.T.KK := .of_algebraMap_eq fun _ => rfl
  let g : X.T.KK ≃ₐ[ℚ_[p]] X.T.KK := .ofRingEquiv (f := θ) fun c => t _ (e.ge (Subfield.subset_closure (.inr ⟨c, rfl⟩)))
  exact (adjoin_le_iff (T := ((fx (Qb p) X.T.af ⊤).toSubfield.comap θ.toRingHom).toIntermediateField fun c => show g _ ∈ fx (Qb p) X.T.af ⊤ from
    g.restrictNormal_commutes (Qb p) c ▸ IntermediateField.algebraMap_mem _ _)).2 (fun a o => show θ a ∈ fx (Qb p) X.T.af ⊤ from (t a o).symm ▸ ha.le (subset_adjoin _ _ o)) (ha.ge m)
theorem exists_mulAut_normalising_of_fixes {θ : RingAut X.T.KK} (t : ∀ a ∈ N, θ a = a) : ∃ c : MulAut X.P, Continuous c ∧ ∀ d, θ * X.T.af d = X.T.af (c d) * θ := by
  obtain ⟨c, k⟩ := exists_mulAut_of_preserves_fixedField X.T.inj X.T.lin.2 θ fun z => by
    rw [← tower_mem_fixedField_top_iff, ← tower_mem_fixedField_top_iff]
    exact ⟨fun m => θ.symm_apply_apply z ▸ ringAut_map_mem_fixedField_top h (θ := θ.symm) (fun a o => θ.symm_apply_eq.2 (t a o).symm) m, ringAut_map_mem_fixedField_top h t⟩
  refine ⟨c, continuous_of_isLocallyConstant_action X.T.inj X.T.lin.2 c (θ.surjective.forall.2 fun w => ?_), fun d => RingEquiv.ext (k d)⟩
  simp only [← k]
  exact (isLocallyConstant_orbit_map₂ X.T.lin.2 w).comp θ
omit h
theorem newBaseStatement_of_lemmas (km : Z.TowerLayersStatement) (ly : LayerLevelsStatement) (tl : LayersOverTameLayer) (nf : NextLayerLatticeEmbeds) : NewBaseStatement := by
  intro p hp X ζ k _ ρ N₁ z rc md
  obtain ⟨U, -, u1, u2, -⟩ := exists_tame_abelian_step_derivedSeries_le ly X ⟨⊤, (inferInstance : (⊤ : Subgroup X.P).Normal)⟩ (by simpa using hp.out.ne_one) two_ne_zero fun o => X.odd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 o)
  obtain ⟨l, lp, f, lt⟩ := ((Nat.frequently_atTop_iff_infinite.2 Nat.infinite_setOfPred_prime).and_eventually ((nf p X ζ U z u1 k ρ rc (u2 one_lt_two)).and (eventually_gt_atTop p))).exists
  obtain ⟨V, e, v1, -⟩ := exists_tame_abelian_step_derivedSeries_le ly X U u1 lp.ne_zero fun o => lt.ne ((Nat.prime_dvd_prime_iff_eq hp.out lp).1 o)
  have kn : (sInf {O : Subgroup (⊤ : Subgroup X.P) | IsOpenNormalOfPrimePowerIndex p O}).Normal := ⟨fun x m g => Subgroup.mem_sInf.2 fun O o => o.2.1.conj_mem x (Subgroup.mem_sInf.1 m O o) g⟩
  obtain ⟨Λ, la, vl, -⟩ := f lp (ProPQuotientKernel p ⊤) N₁ ⊥ V.toSubgroup (e ▸ Lw_le_self) ⟨kn.map _ fun y => ⟨⟨y, trivial⟩, rfl⟩, isClosed_univ.isClosedMap_subtype_val _ (by
      rw [Subgroup.coe_sInf]; exact isClosed_biInter fun O o => O.isClosed_of_isOpen o.1), le_rfl, _, md⟩ ⟨⟨bot_le, fun E => ⟨fun m => (smul_eq_zero.1 m).resolve_left (NeZero.ne _), by
      rintro rfl _ rfl; exact ⟨0, continuous_const, by simp⟩⟩⟩, by
      rintro _ rfl
      exact ⟨fun g E o => funext fun d => o d ⟨_, U.isNormal'.conj_mem _ d.2 g⟩ rfl, fun _ _ _ _ _ _ => rfl, fun _ _ => dvd_zero _⟩⟩ e
  let X' := towerOverGoodLayer X V.toOpenSubgroup (km p X _ _ rfl).2.2.1 ((tl p X ζ V z v1).2 _ le_rfl).1
  let j : V.toSubgroup → (⊤ : Subgroup V.toSubgroup) := fun v => ⟨v, trivial⟩
  have q (E : (⊤ : Subgroup X'.P) → ℤ_[p]) (ξ) : IsFormOfClassModP X' ζ ⊤ E ξ ↔ IsFormOfClassModP X ζ V.toSubgroup (E ∘ j) ξ := exists_congr fun y => and_congr_right' (and_congr_left' ⟨fun o d => o (j d), fun o d => o d.1⟩)
  obtain ⟨N, n1, n2, n3, n4⟩ := exists_normal_model_adjoin_eq_fixedField V.toOpenSubgroup md
  refine ⟨V, X', .refl _, .refl, Λ.comap (LinearMap.funLeft ℤ_[p] _ j), v1, fun a => ⟨fun _ => rfl, rfl, rfl⟩, rfl, rfl, ⟨N, ⟨n1 md.1, n2, n3.trans (fixedField_comp_subtype_top X _).symm, n4⟩, fun a m => n1 m⟩,
    ⟨⟨fun E m => ?_, fun E => ⟨(la.1.2 (E ∘ j)).1, fun m E' m' => ?_⟩⟩, fun E m => ⟨fun g E' o => (la.2 _ m).1 g.1 _ fun d d' e => o (j d) (j d') (Subtype.ext e), fun θ c' ti d d' e => ?_,
      fun o d => (la.2 _ m).2.2 (o.imp (fun o d => o (j d)) (.imp fun ξ => .imp_left (q E ξ).1)) d.1⟩⟩, fun Y d r K R hK => ?_⟩
  · obtain ⟨a, b⟩ := mem_homClassModule_iff.1 (la.1.1 m)
    exact mem_homClassModule_iff.2 ⟨a.comp continuous_subtype_val, fun x y => b x.1 y.1⟩
  · obtain ⟨g, a, b⟩ := (la.1.2 _).2 m _ m'
    exact ⟨g ∘ Subtype.val, a.comp continuous_subtype_val, fun x y => b x.1 y.1⟩
  · obtain ⟨⟨N', a, -, b⟩, t⟩ := ti
    obtain ⟨c, c1, c2⟩ := exists_mulAut_normalising_of_fixes md (θ := θ) fun y o => b.1 y (a o)
    refine (la.2 _ m).2.1 θ c ⟨⟨N₁, le_rfl, md, fun y o => b.1 y (a o), c1, c2, b.2.2.2⟩, t⟩ d.1 d'.1 (X.T.inj (mul_right_cancel (b := θ) ?_))
    exact ((congrArg (X'.T.af · * θ) e).trans (b.2.2.1 d.1).symm).trans (c2 d.1.1)
  · obtain ⟨M, a, b⟩ := vl Y d r K (fixedField_comp_subtype_top X _ ▸ R) hK
    exact ⟨M, a.trans (congrArg (r '' ·) (Set.ext fun ξ => ⟨fun ⟨E, m, o⟩ => ⟨E ∘ Subtype.val, m, (q _ ξ).2 o⟩, fun ⟨E, m, o⟩ => ⟨_, m, (q E ξ).1 o⟩⟩)), b⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.GoodReductionTowerFrames
