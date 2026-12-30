import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part13
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.TowerRestriction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_dense_generators_of_card_characters_le (Y : ClosedProPSurfaceGroup p) {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [TotallyDisconnectedSpace K] (f : K →* Y.Q) (cf : Topology.IsInducing f) (h : ℕ)
    (fi : Finite {l : K →* Multiplicative (ZMod p) // Continuous l}) (c : Nat.card {l : K →* Multiplicative (ZMod p) // Continuous l} ≤ p ^ h) :
    ∃ z : Fin h → K, Dense (Subgroup.closure (Set.range z) : Set K) := by
  let L : Subgroup (K →* Multiplicative (ZMod p)) := { carrier := {l | Continuous l}, one_mem' := continuous_const, mul_mem' := fun a b => a.mul b, inv_mem' := fun a => a.inv }
  have : Finite L := fi
  have P : IsPGroup p L := fun l => ⟨1, Subtype.ext (MonoidHom.ext fun x => toAdd.injective (by simp))⟩
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P
  have c' : Nat.card L ≤ p ^ h := c
  obtain ⟨z, hz⟩ := a6_sep hp.out (fun s : K => (MonoidHom.eval s).ker) h L (hk ▸ pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.out.one_lt).1 (hk ▸ c'))) fun l _ a => MonoidHom.ext a
  refine ⟨z, dense_iff_closure_eq.2 ?_⟩
  have e := ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨(Subgroup.closure (Set.range z)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
  have t : (Subgroup.closure (Set.range z)).topologicalClosure = ⊤ := e.trans (sInf_eq_top.2 fun N ⟨o, hN⟩ => by
    by_contra n
    obtain ⟨W, oW, eW⟩ := cf.isOpen_iff.1 o
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oW (by simpa using eW.ge N.one_mem)
    obtain ⟨l, c, a, b⟩ := a6_char Y f cf.continuous V N (fun x m => eW.le (hV m)) n
    have := hz l c fun i => a (hN (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)))
    exact b (this ▸ MonoidHom.ker_one))
  exact congrArg (fun S : Subgroup K => (S : Set K)) t
theorem exists_restrict_openSubgroup_Rt (Y : ClosedProPSurfaceGroup p) {t : Y.Q →* Y.Q} (rt : IsRetractionOfRank Y.g t) (O : OpenSubgroup Y.Q) (k : t.ker ≤ O) :
    ∃ t' : O.toSubgroup →* O.toSubgroup, (∀ d, (t' d).1 = t d) ∧ IsRetractionOfRank (O.toSubgroup.index * (Y.g - 1) + 1) t' := by
  obtain ⟨ct, tt, z, hz⟩ := rt
  have m : ∀ d, t d ∈ O.toSubgroup ↔ d ∈ O.toSubgroup := fun d => by
    have : (t d)⁻¹ * d ∈ O.toSubgroup := k (by simp [tt])
    rw [← O.toSubgroup.mul_mem_cancel_right this, mul_inv_cancel_left]
  let t' := (t.comp O.toSubgroup.subtype).codRestrict O.toSubgroup fun d => (m d).2 d.2
  refine ⟨t', fun _ => rfl, (ct.comp continuous_subtype_val).subtype_mk _, fun y => Subtype.ext (tt y), ?_⟩
  let U := O.toSubgroup.subgroupOf t.range
  have oU : IsOpen (U : Set t.range) := O.isOpen.preimage continuous_subtype_val
  have : CompactSpace t.range := isCompact_iff_compactSpace.1 (isCompact_range ct)
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen oU).isCompact
  have := U.quotient_finite_of_isOpen oU
  have := U.finiteIndex_of_finite_quotient
  have ix : O.toSubgroup.index = U.index := by
    rw [← Subgroup.index_comap_of_surjective _ t.rangeRestrict_surjective]
    exact congrArg _ (Subgroup.ext fun d => (m d).symm)
  have zt : ∀ i, z i ∈ t.range := fun i => show z i ∈ (t.range : Set Y.Q) from hz ▸ subset_closure (Subgroup.subset_closure ⟨i, rfl⟩)
  obtain ⟨f, b⟩ := card_continuous_characters_mul_pow_index_le (A := Multiplicative (ZMod p)) (fun i => (⟨_, zt i⟩ : t.range)) (fun K c a => top_unique fun x _ => by
    have : (t.range : Set Y.Q) ⊆ K.map t.range.subtype := hz.le.trans (closure_minimal ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun i => ⟨_, a i, rfl⟩))
      (c.isCompact.image continuous_subtype_val).isClosed)
    obtain ⟨y, s, e⟩ := this x.2
    exact Subtype.ext e ▸ s) U oU
  rw [Nat.card_congr toAdd, Nat.card_zmod, show U.index * Y.g + 1 = U.index * (Y.g - 1) + 1 + U.index by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' Y.sf.1; rw [hr]; simp [mul_add]; omega, pow_add] at b
  obtain ⟨w, hw⟩ := exists_dense_generators_of_card_characters_le Y (t.range.subtype.comp U.subtype) (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal) _ f (Nat.le_of_mul_le_mul_right b (pow_pos hp.out.pos _))
  let j : U →* O.toSubgroup := (t.range.subtype.comp U.subtype).codRestrict _ fun u => u.2
  have cj : Continuous j := Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
  rw [ix]
  refine ⟨j ∘ w, ?_⟩
  rw [Set.range_comp, ← MonoidHom.map_closure, Subgroup.coe_map, cj.isClosedMap.closure_image_eq_of_continuous cj, hw.closure_eq]
  ext d
  refine ⟨?_, ?_⟩
  · rintro ⟨d, rfl⟩
    exact ⟨⟨⟨_, d, rfl⟩, (m d).2 d.2⟩, trivial, rfl⟩
  · rintro ⟨⟨⟨_, d, rfl⟩, u⟩, -, rfl⟩
    exact ⟨⟨d, (m d).1 u⟩, rfl⟩
theorem exists_continuous_character_Km_of_pow_mem {Y : ClosedProPSurfaceGroup p} (T : BranchedGaloisCover (Qb p) Y.Q) {ζ : ℕ → Qb p} (z : IsPrimitiveRoot (ζ 1) (p ^ 1)) {y : T.KK} (n : y ≠ 0) (m : y ^ p ∈ fx (Qb p) T.af ⊤) :
    ∃ e : (⊤ : OpenSubgroup Y.Q).toSubgroup →* Multiplicative ℤ_[p], Continuous e ∧ Km T ζ e 1 y := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  choose c _ hc using fun d => (z.map_of_injective (algebraMap (Qb p) T.KK).injective).eq_pow_of_pow_eq_one (ξ := T.af d y / y) (by
    rw [pow_one, div_pow, ← map_pow, (tower_mem_fixedField_iff T _ _).1 m d trivial, div_self (pow_ne_zero _ n)])
  obtain ⟨l, hl, el⟩ := AbsoluteGrothendieck.SecondMomentDistributions.MM.exists_isHom_of_isAbelianPPowerBasis p (AbsoluteGrothendieck.SecondMomentDistributions.MM.gen_of_surf p (isProPSurfaceGroup_surfaceSystem_top Y.sf)) fun i => (c (Sum.elim Y.a Y.b i) : ℤ_[p])
  let e : Y.Q →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (l d)) fun a b => congrArg ofAdd (hl.2 a trivial b trivial)
  have ce : Continuous e := continuous_ofAdd.comp (continuousOn_univ.1 hl.1)
  let χ := (g2c z.pow_eq_one).comp e
  let K : Subgroup Y.Q :=
    { carrier := {d | T.af d y = χ d • y}
      one_mem' := by simp
      mul_mem' := fun {a b} (h : _ = _) (k : _ = _) => show _ = _ by rw [map_mul, RingAut.mul_apply, k, fieldAction_smul, h, smul_smul, map_mul, mul_comm]
      inv_mem' := fun {a} (h : _ = _) => show _ = _ by
        refine (T.af a).injective ?_
        rw [fieldAction_smul, h, smul_smul, ← map_mul, ← RingAut.mul_apply, ← map_mul]
        simp }
  obtain ⟨U, oU, hU⟩ := g2_op ce 1
  have o : IsOpen (K : Set Y.Q) := Subgroup.isOpen_mono (H₁ := U ⊓ (MulAction.stabilizer _ y).comap T.af) (fun d h => Eq.trans h.2 (by
    rw [show χ d = 1 from (g2_c1 z _).2 ((hU d).1 h.1), one_smul])) (oU.inter (T.lin.2 y))
  have k := closure_minimal ((Subgroup.closure_le K).2 (Set.range_subset_iff.2 fun i => show T.af (Sum.elim Y.a Y.b i) y = _ by
    have : l (Sum.elim Y.a Y.b i) = c (Sum.elim Y.a Y.b i) := by rw [← el]; cases i <;> rfl
    rw [show χ (Sum.elim Y.a Y.b i) = ζ 1 ^ c (Sum.elim Y.a Y.b i) from g2_ap z.pow_eq_one (by simp [e, this]), Algebra.smul_def, map_pow, hc, div_mul_cancel₀ _ n])) (K.isClosed_of_isOpen o)
  exact ⟨e.comp (Subgroup.subtype _), ce.comp continuous_subtype_val, n, fun d => k (PadicSimpsonCocycles.dense_closure_of_isProPSurfaceGroup (Sum.elim Y.a Y.b) Y.pro Y.sf d.1)⟩
theorem abv_p_lt_one_of_extends_norm {F : Type} [Field F] [Algebra (Qb p) F] {v : AbsoluteValue F ℝ} (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) : v p < 1 := by
  rw [← map_natCast (algebraMap (Qb p) F), vc, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem logDeriv_mem_Xi : F.ForAllSmoothInertialTowers fun p _ _ T v D ζ t => ∀ y, y ^ p ∈ fx (Qb p) T.af ⊤ → p * D y / y ∈ LeadSet T v D ζ t := by
  intro p _ Y T v D ζ t x na vc hζ rt va it sm dx y m
  rcases eq_or_ne y 0 with rfl | n
  · simpa using (gm_head.2.1 p Y T v D ζ t x na vc hζ rt va it sm dx).1
  obtain ⟨e, ce, km⟩ := exists_continuous_character_Km_of_pow_mem T (hζ 1).1 n m
  have ld := ((kummerFormExists_holds p Y T v D ζ t x na vc hζ rt va it sm dx ⊤ e x 1 ce sm).2 1).1 y km (by simpa [dx] using abv_p_lt_one_of_extends_norm vc)
  have q : p * D y / y = D (y ^ p) / y ^ p := by rw [g2_dp D n, mul_div_assoc]
  have r := gm_head.2.2 p Y T v D ζ t x na vc hζ rt va it sm dx ⊤ ⊤ e _ inferInstance isOpen_univ (fun _ _ => trivial) (by
    have := kummerBound_le sm m (pow_ne_zero _ n) 1
    rwa [dx, one_mul, one_mul, map_one, ← q, ← pow_one (p : T.KK)] at this) ld
  have := QuotientGroup.subsingleton_quotient_top (G := t.range)
  have := uniqueOfSubsingleton (1 : t.range ⧸ (⊤ : Subgroup t.range))
  rwa [finsum_unique, pow_one, (tower_mem_fixedField_iff T ⊤ _).1 (q ▸ div_mem (sm.2.2.2.2 _ m).1 m) _ trivial] at r
theorem frobenius_abv_add_pow_pow_sub_lt_one {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) (vp : v p < 1) {a b : F} (h : v a ≤ 1) (k : v b ≤ 1) (n : ℕ) : v ((a + b) ^ p ^ n - a ^ p ^ n - b ^ p ^ n) < 1 := by
  let B : Subring F :=
    { carrier := {x | v x ≤ 1}
      mul_mem' := fun {x y} h k => (v.map_mul x y).trans_le (mul_le_one₀ h (v.nonneg y) k)
      one_mem' := v.map_one.le
      add_mem' := fun h k => (na _ _).trans (max_le h k)
      zero_mem' := v.map_zero.trans_le zero_le_one
      neg_mem' := fun h => (v.map_neg _).trans_le h }
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq hp.out (⟨a, h⟩ : B) ⟨b, k⟩ n
  have e := congrArg Subtype.val e
  push_cast at e
  convert abv_mul_lt_one_of_le_one_of_lt_one (B.mul_mem (B.mul_mem h k) r.2) vp using 2
  linear_combination e
theorem exists_mem_Xi_pow_sub_sum_prod_logDeriv_lt_one : F.ForAllSmoothInertialTowers fun p _ _ T v D ζ t => ∀ (a n : ℕ) (y : Fin n → Fin (p ^ a) → T.KK), (∀ i j, y i j ^ p ∈ fx (Qb p) T.af ⊤) →
    ∃ μ ∈ LeadSet T v D ζ t, v (μ ^ p ^ a - ∑ i, ∏ j, p * D (y i j) / y i j) < 1 := by
  intro p hp Y T v D ζ t x na vc hζ rt va it sm dx a n y m
  obtain ⟨x0, xa⟩ := gm_head.2.1 p Y T v D ζ t x na vc hζ rt va it sm dx
  refine Finset.sum_induction _ (fun s => ∃ μ ∈ LeadSet T v D ζ t, v (μ ^ p ^ a - s) < 1) ?_ ⟨0, x0, by simp [hp.out.ne_zero]⟩ fun i _ =>
    gm_head.1 p Y T v D ζ t x na vc hζ rt va it sm dx a _ fun j => logDeriv_mem_Xi p Y T v D ζ t x na vc hζ rt va it sm dx _ (m i j)
  rintro r s ⟨μ, b, c⟩ ⟨ν, d, e⟩
  refine ⟨μ + ν, by simpa using (xa μ b).2 _ ((xa 0 x0).2 ν d), ?_⟩
  convert g2_ad na (frobenius_abv_add_pow_pow_sub_lt_one na (abv_p_lt_one_of_extends_norm vc) b.1 d.1 a) (g2_ad na c e) using 2
  ring
theorem meansOverUnramifiedLayer_holds : MeansOverUnramifiedLayer := by
  intro p hp Y T v D ζ t x na vc hζ rt va it sm dx O a n y k m
  obtain ⟨h, w, sy⟩ := (systemsCocyclesSecondHomology_holds p Y O.toSubgroup).1 O.isOpen
  obtain rfl := ((systemsCocyclesSecondHomology_holds p Y O.toSubgroup).2 h w sy).1
  obtain ⟨-, z, -, sf⟩ := sy
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  let Y' : ClosedProPSurfaceGroup p := { Q := O.toSubgroup, g := _, a := z ∘ .inl, b := z ∘ .inr, odd := Y.odd, sf := sf, pro := fun U => exists_index_eq_prime_pow_of_isOpen₂ (fun U h => Y.pro ⟨U, h⟩) O.isOpen _ U.isOpen }
  obtain ⟨t', tt, rt'⟩ := exists_restrict_openSubgroup_Rt Y rt O k
  have sO := ((allLayersSmoothWithCoordinate_holds p Y T v D ζ t x na vc hζ rt va it sm dx).2 ⊤).2 O le_top (inf_le_right.trans k) x sm
  rw [← fx_comp_subtype_top] at sO m
  obtain ⟨μ, ⟨-, U, e, le, -, ce, ld⟩, b⟩ := exists_mem_Xi_pow_sub_sum_prod_logDeriv_lt_one p Y' (MetabelianQuotients.towerRestrict T O.toSubgroup O.isOpen) v D ζ t' x na vc hζ rt' (fun d => va d.1) (fun d => (Subtype.ext_iff.trans (tt d).congr_left).trans (it d.1)) sO dx a n y m
  let U' : OpenSubgroup Y.Q := ⟨U.toSubgroup.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ U.isOpen⟩
  let j : U'.toSubgroup →* U.toSubgroup := (Subgroup.inclusion (Subgroup.map_subtype_le _)).codRestrict _ fun ⟨_, u, s, rfl⟩ => s
  refine ⟨μ, U', e.comp j, ?_, ⟨ce.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _), ld.mono fun r l y s => l y ⟨s.1, fun d => s.2 ⟨_, d.1, d.2, rfl⟩⟩⟩, b⟩
  rintro _ ⟨⟨d, rfl⟩, o⟩
  exact ⟨⟨_, o⟩, le ⟨⟨_, o⟩, Subtype.ext ((tt _).trans (rt.2.1 d))⟩, rfl⟩
end ProPGrothendieck.CurveTowers.S
