import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.LatticeChain.IndexPStep
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.LatticeQuotientFinite

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

variable {S}

theorem torsion_exists_prime_pow_smul_mem_T {n : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) : ∃ k : ℕ, p ^ k • a ∈ S.T := by
  obtain ⟨k, hk⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.kummerQuotient_torsion S n ⟨a, ha⟩
  exact ⟨k, (mem_closure_T S).1 (AddSubgroup.mem_addSubgroupOf.1 hk)⟩

theorem exists_triangularChartInvariant_extension (hS : StepProperties p) (hW : W4Norm S) {n : ℕ} (k : ℕ) :
    ∀ {L : AddSubgroup (padicRationalSpace p S.h)}, S.T ⊆ (L : Set (padicRationalSpace p S.h)) → L ≤ S.lat n →
    ∀ {a : padicRationalSpace p S.h}, a ∈ S.lat n → p ^ k • a ∈ L → ∀ {Z : Fin S.g → S.PS}, triangularChartInvariant S L Z →
    ∃ (L' : AddSubgroup (padicRationalSpace p S.h)) (Z' : Fin S.g → S.PS),
      L ≤ L' ∧ a ∈ L' ∧ L' ≤ S.lat n ∧ triangularChartInvariant S L' Z' := by
  induction k with
  | zero =>
    intro L _ hL a _ hk Z hI
    exact ⟨L, Z, le_rfl, by simpa using hk, hL, hI⟩
  | succ k ih =>
    intro L hT hL a han hk Z hI
    have hpn : p • a ∈ S.lat n := nsmul_mem han p
    obtain ⟨L1, Z1, h1, hp1, hL1, hI1⟩ := ih hT hL hpn (by rwa [smul_smul, ← pow_succ]) hI
    by_cases ha : a ∈ L1
    · exact ⟨L1, Z1, h1, ha, hL1, hI1⟩
    · obtain ⟨Z2, hI2⟩ := exists_triangularChartInvariant_sup_zmultiples hS hW (fun t ht => h1 (hT ht)) hL1 han ha hp1 (torsion_exists_prime_pow_smul_mem_T hpn) hI1
      exact ⟨_, Z2, h1.trans le_sup_left,
        AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples a),
        sup_le hL1 ((AddSubgroup.zmultiples_le_of_mem han)), hI2⟩

theorem exists_triangularChartInvariant_lat (hS : StepProperties p) (hW : W4Norm S) {n : ℕ}
    (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) : ∃ Z : Fin S.g → S.PS, triangularChartInvariant S (S.lat n) Z := by
  classical
  have key : ∀ s : Finset (S.lat n), ∃ (L : AddSubgroup (padicRationalSpace p S.h)) (Z : Fin S.g → S.PS),
      S.T ⊆ (L : Set (padicRationalSpace p S.h)) ∧ (∀ a ∈ s, (a : padicRationalSpace p S.h) ∈ L) ∧ L ≤ S.lat n ∧
      triangularChartInvariant S L Z := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨smallNormSubgroup S, _, fun _ h => h, by simp, hT, triangularChartInvariant_smallNormSubgroup S⟩
    | insert a s _ ih =>
      obtain ⟨L, Z, h1, h2, h3, hI⟩ := ih
      obtain ⟨k, hk⟩ := torsion_exists_prime_pow_smul_mem_T a.2
      obtain ⟨L', Z', e1, e2, e3, hI'⟩ := exists_triangularChartInvariant_extension hS hW k h1 h3 a.2 (h1 hk) hI
      refine ⟨L', Z', fun t ht => e1 (h1 ht), fun b hb => ?_, e3, hI'⟩
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact e2
      · exact e1 (h2 b hb)
  have := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.finite_lat_quotient_closure_small S n
  have := Fintype.ofFinite (↥(S.lat n) ⧸ (AddSubgroup.closure S.T).addSubgroupOf (S.lat n))
  obtain ⟨L, Z, h1, h2, h3, hI⟩ := key (Finset.univ.image
    (fun q : ↥(S.lat n) ⧸ (AddSubgroup.closure S.T).addSubgroupOf (S.lat n) => q.out))
  have hL : L = S.lat n := by
    refine le_antisymm h3 fun a ha => ?_
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_out_eq_add
      ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) (⟨a, ha⟩ : S.lat n)
    have m1 := h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ
      (QuotientAddGroup.mk (⟨a, ha⟩ : S.lat n))))
    rw [ht, AddSubgroup.coe_add] at m1
    have m2 : ((t : S.lat n) : padicRationalSpace p S.h) ∈ L :=
      h1 ((mem_closure_T S).1 (AddSubgroup.mem_addSubgroupOf.1 t.2))
    exact (AddSubgroup.add_mem_cancel_right L m2).1 m1
  exact ⟨Z, hL ▸ hI⟩

theorem exists_restricted_pr_eq_subst_of_hasTateComponents {L : AddSubgroup (padicRationalSpace p S.h)} {Z : Fin S.g → S.PS} (hI : triangularChartInvariant S L Z)
    {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)} (hy : hasTateComponents S y) :
    ∃ f : S.PS, IsInUnitTateAlgebra f ∧ gn f ≤ S.repNorm y ∧ subgroupPartToPowerSeries S L y = subst Z f := by
  classical
  have hZ : HasSubst Z := hI.coord.hasSubst
  have : ∀ a : padicRationalSpace p S.h, ∃ f : S.PS, (IsInUnitTateAlgebra f ∧ gn f ≤ S.repNorm y) ∧
      (if a ∈ L then expCharacter S a * y.coeff a else 0) = subst Z f := by
    intro a
    split_ifs with h
    · obtain ⟨f, h1, h2, h3⟩ := hI.inn a h _ (hy a)
      exact ⟨f, ⟨h1, h2.trans (gauss_le_repNorm S y a)⟩, h3⟩
    · exact ⟨0, ⟨isInUnitTateAlgebra_zero, by rw [gaussNorm_zero₂]; exact repNorm_nonneg S y⟩,
        by rw [← coe_substAlgHom hZ, map_zero]⟩
  choose f hf e using this
  refine ⟨∑ a ∈ y.coeff.support, f a, isInUnitTateAlgebra_sum _ fun a _ => (hf a).1,
    gaussNorm_sum_le _ (repNorm_nonneg S y) fun a _ => hf a, ?_⟩
  rw [latticePartSeries_apply, ← coe_substAlgHom hZ, map_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [coe_substAlgHom, ← e a]

theorem pr_lat_eq_ta_of_mk_eq {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {x : S.Ainf}
    (hx : x ∈ S.A n ⊤) {y : AddMonoidAlgebra S.PS (padicRationalSpace p S.h)}
    (e : Ideal.Quotient.mk (Ideal.span S.rel) y = x) : subgroupPartToPowerSeries S (S.lat n) y = ainfToPowerSeries S x := by
  obtain ⟨c, -, y0, hy0, e0⟩ := exists_boundedExpSum_mk_eq_of_mem_A hx
  rw [latticePartSeries_congr_of_mk_eq S hT (e.trans e0.symm), pr_eq_groupRingToPowerSeries_of_mem_boundedExpSums hy0, ← e0, toPowerSeries_mk_eq_groupRingToPowerSeries]

theorem exists_ainfToPowerSeries_eq_subst {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {Z : Fin S.g → S.PS}
    (hI : triangularChartInvariant S (S.lat n) Z) {x : S.Ainf} (hx : x ∈ S.A n ⊤) :
    ∃ f : S.PS, IsInUnitTateAlgebra f ∧ ainfToPowerSeries S x = subst Z f := by
  obtain ⟨c, hc, y0, hy0, e0⟩ := exists_boundedExpSum_mk_eq_of_mem_A hx
  obtain ⟨f, h1, -, h3⟩ := exists_restricted_pr_eq_subst_of_hasTateComponents hI (hasTateComponents_and_repNorm_le_of_mem_boundedExpSums hc hy0).1
  exact ⟨f, h1, by rw [← h3, pr_lat_eq_ta_of_mk_eq hT hx e0]⟩

theorem le_qnorm {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {Z : Fin S.g → S.PS}
    (hI : triangularChartInvariant S (S.lat n) Z) {x : S.Ainf} (hx : x ∈ S.A n ⊤) {f : S.PS}
    (e : ainfToPowerSeries S x = subst Z f) : gn f ≤ S.qnorm x := by
  obtain ⟨c, hc, y0, hy0, e0⟩ := exists_boundedExpSum_mk_eq_of_mem_A hx
  refine le_of_forall_gt fun r hr => ?_
  obtain ⟨y, hy, hyr⟩ := exists_repNorm_lt_of_qnorm_lt S ⟨y0, (hasTateComponents_and_repNorm_le_of_mem_boundedExpSums hc hy0).1, e0⟩ hr
  obtain ⟨f', -, h2, h3⟩ := exists_restricted_pr_eq_subst_of_hasTateComponents hI hy.1
  rw [pr_lat_eq_ta_of_mk_eq hT hx hy.2, e] at h3
  rw [hI.coord.inj h3]
  exact h2.trans_lt hyr

theorem qnorm_le (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {c : ℝ} (hc : 0 ≤ c) {x : S.Ainf} (hx : x ∈ S.A n ⊤)
    (h : isBoundedExpSum S (S.lat n) c (ainfToPowerSeries S x)) : S.qnorm x ≤ c := by
  obtain ⟨y, hy, e⟩ := h
  have e1 := eq_of_latticeToPowerSeries_eq S hW hT (mk_mem_A_of_mem_boundedExpSums hy) hx (by rw [toPowerSeries_mk_eq_groupRingToPowerSeries, e])
  exact (qnorm_le_rep S ⟨(hasTateComponents_and_repNorm_le_of_mem_boundedExpSums hc hy).1, e1⟩).trans (hasTateComponents_and_repNorm_le_of_mem_boundedExpSums hc hy).2

theorem spectralNorm_eq_gaussNorm_of_eq_subst (hW : W4Norm S) {n : ℕ} (hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)))
    {Z : Fin S.g → S.PS} (hI : triangularChartInvariant S (S.lat n) Z) {x : S.Ainf} (hx : x ∈ S.A n ⊤) {f : S.PS}
    (hf : IsInUnitTateAlgebra f) (e : ainfToPowerSeries S x = subst Z f) : S.snorm x = gn f := by
  have hZ : HasSubst Z := hI.coord.hasSubst
  have ek : ∀ k : ℕ, ainfToPowerSeries S (x ^ k) = subst Z (f ^ k) := fun k => by
    rw [map_pow, subst_pow hZ, e]
  have hG0 : 0 ≤ gn f := gaussNorm_nonneg₂ f
  have hq0 : ∀ z, 0 ≤ S.qnorm z := zero_le_qnorm S
  have he : ∀ k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) = (((k + 1 : ℕ) : ℝ))⁻¹ := fun k => by
    push_cast; rw [one_div]
  apply le_antisymm
  · obtain ⟨c0, hc0, hsur⟩ := hI.sur
    set c := c0 + 1 with hcdef
    have hc : 0 < c := by positivity
    have hbound : ∀ k : ℕ, S.snorm x ≤ c ^ (1 / ((k : ℝ) + 1)) * gn f := by
      intro k
      have h1 : S.qnorm (x ^ (k + 1)) ≤ c * gn f ^ (k + 1) := by
        refine qnorm_le hW hT (by positivity) (pow_mem hx _) ?_
        rw [ek, ← gaussNorm_pow₂ hf]
        exact isBoundedExpSum_mono le_rfl (mul_le_mul_of_nonneg_right (by linarith) (gaussNorm_nonneg₂ _))
          (hsur _ (hf.pow _))
      have h2 : S.snorm x ≤ S.qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) := by
        unfold W4Base.snorm
        refine ciInf_le ⟨0, ?_⟩ k
        rintro _ ⟨j, rfl⟩
        exact Real.rpow_nonneg (hq0 _) _
      refine h2.trans ?_
      calc S.qnorm (x ^ (k + 1)) ^ (1 / ((k : ℝ) + 1))
          ≤ (c * gn f ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) :=
            Real.rpow_le_rpow (hq0 _) h1 (by positivity)
        _ = c ^ (1 / ((k : ℝ) + 1)) * gn f := by
            rw [Real.mul_rpow hc.le (pow_nonneg hG0 _), he,
              Real.pow_rpow_inv_natCast hG0 (Nat.succ_ne_zero k)]
    have hlim : Filter.Tendsto (fun k : ℕ => c ^ (1 / ((k : ℝ) + 1)) * gn f) Filter.atTop
        (nhds (gn f)) := by
      have h1 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (tendsto_const_nhds (x := c)).rpow h1 (Or.inl hc.ne')
      rw [Real.rpow_zero] at h2
      simpa using h2.mul_const (gn f)
    exact ge_of_tendsto' hlim hbound
  · unfold W4Base.snorm
    refine le_ciInf fun k => ?_
    have h1 := le_qnorm hT hI (pow_mem hx (k + 1)) (ek (k + 1))
    rw [gaussNorm_pow₂ hf] at h1
    calc gn f = (gn f ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) := by
          rw [he, Real.pow_rpow_inv_natCast hG0 (Nat.succ_ne_zero k)]
      _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hG0 _) h1 (by positivity)

theorem residueDiscPlaces_of_stepProperties (hS : StepProperties p) (h1 : IteratedMulPVanishesModMaximal p) : DiscStatement p := by
  intro Fr S hW
  refine ⟨ainfToPowerSeries S, latticeToPowerSeries_monomial S, fun n hT => ⟨fun x hx => eq_zero_of_latticeToPowerSeries_eq_zero S hW hT hx,
    fun x hx => exists_ainfToPowerSeries_eq_scale S hx, ?_⟩⟩
  obtain ⟨Z, hI⟩ := exists_triangularChartInvariant_lat hS hW hT
  obtain ⟨F, hF, hTri⟩ := hI.law
  refine ⟨Z, F, hI.coord, hF, hTri, fun x hx => exists_ainfToPowerSeries_eq_subst hT hI hx, fun f hf => ?_,
    fun x hx f hf e => spectralNorm_eq_gaussNorm_of_eq_subst hW hT hI hx hf e,
    h1 Fr.Cp S.g Z F S.norm_p hI.coord hF hTri⟩
  obtain ⟨c, -, hsur⟩ := hI.sur
  obtain ⟨y, hy, e⟩ := hsur f hf
  exact ⟨_, mk_mem_A_of_mem_boundedExpSums hy, by rw [toPowerSeries_mk_eq_groupRingToPowerSeries, e]⟩

end

end AbsoluteGrothendieck.UltrametricPolydiscs
