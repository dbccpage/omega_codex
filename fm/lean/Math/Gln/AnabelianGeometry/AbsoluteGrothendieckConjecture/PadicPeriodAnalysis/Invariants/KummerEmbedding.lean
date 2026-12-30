import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.SmallExponentSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.LatticeQuotientFinite

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AddMonoidAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem mem_smallSubgroup_iff_mem_small {t : padicRationalSpace p S.h} : t ∈ aedeca_small S ↔ t ∈ S.T :=
  ⟨fun h => gnorm_lt_of_small S h,
    fun h => aedeca_closure_le S (AddSubgroup.subset_closure h)⟩

variable (F : Subfield Cp) (n : ℕ)

def groupRingToLimitAlgebra : AddMonoidAlgebra (S.PolydiscTateAlgebra F) ↥(S.lat n) →+* S.Ainf :=
  (Ideal.Quotient.mk (Ideal.span S.rel)).comp
    ((AddMonoidAlgebra.mapDomainRingHom S.PS (S.lat n).subtype).comp
      (AddMonoidAlgebra.mapRingHom ↥(S.lat n) (S.PolydiscTateAlgebra F).subtype))

theorem groupRingToLimitAlgebra_single (a : ↥(S.lat n)) (f : S.PolydiscTateAlgebra F) :
    groupRingToLimitAlgebra S F n (single a f) = S.mono a f := by
  simp [groupRingToLimitAlgebra, W4Base.mono, AddMonoidAlgebra.mapDomain_single]

theorem groupRingToLimitAlgebra_range : (groupRingToLimitAlgebra S F n).range = S.A n F := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | single a f => rw [groupRingToLimitAlgebra_single]; exact Subring.subset_closure ⟨a, a.2, f, f.2, rfl⟩
  · refine Subring.closure_le.2 ?_
    rintro _ ⟨a, ha, f, hf, rfl⟩
    exact ⟨single ⟨a, ha⟩ ⟨f, hf⟩, groupRingToLimitAlgebra_single S F n _ _⟩

variable {n} (Tg : AddSubgroup ↥(S.lat n))

def cosetRepresentative (a : ↥(S.lat n)) : ↥(S.lat n) := (QuotientAddGroup.mk a : ↥(S.lat n) ⧸ Tg).out

theorem mk_ρ (a : ↥(S.lat n)) :
    (QuotientAddGroup.mk (cosetRepresentative S Tg a) : ↥(S.lat n) ⧸ Tg) = QuotientAddGroup.mk a :=
  QuotientAddGroup.out_eq' _

theorem cosetRepresentative_eq {a b : ↥(S.lat n)}
    (h : (QuotientAddGroup.mk a : ↥(S.lat n) ⧸ Tg) = QuotientAddGroup.mk b) :
    cosetRepresentative S Tg a = cosetRepresentative S Tg b := by
  unfold cosetRepresentative; rw [h]

theorem cosetRepresentative_ρ (a : ↥(S.lat n)) : cosetRepresentative S Tg (cosetRepresentative S Tg a) = cosetRepresentative S Tg a :=
  cosetRepresentative_eq S Tg (mk_ρ S Tg a)

theorem sub_ρ_mem (a : ↥(S.lat n)) : a - cosetRepresentative S Tg a ∈ Tg := by
  have h := (QuotientAddGroup.eq_iff_sub_mem).1 (mk_ρ S Tg a)
  have h2 := Tg.neg_mem h
  rwa [neg_sub] at h2

def subCosetRepresentative (a : ↥(S.lat n)) : Tg := ⟨a - cosetRepresentative S Tg a, sub_ρ_mem S Tg a⟩

theorem eq_cosetRep_add_remainder (a : ↥(S.lat n)) : a = cosetRepresentative S Tg a + (subCosetRepresentative S Tg a : ↥(S.lat n)) := by
  show a = cosetRepresentative S Tg a + (a - cosetRepresentative S Tg a)
  abel

theorem subCosetRepresentative_of_ρ {r : ↥(S.lat n)} (hr : cosetRepresentative S Tg r = r) : subCosetRepresentative S Tg r = 0 := by
  apply Subtype.ext
  show r - cosetRepresentative S Tg r = 0
  rw [hr, sub_self]

variable {K : Type*} [CommRing K] (ψ : S.PolydiscTateAlgebra F →+* K)
    (hE : ∀ t : Tg, S.expLin (S.lin ((t : ↥(S.lat n)) : padicRationalSpace p S.h)) ∈ S.PolydiscTateAlgebra F)
    (e : Multiplicative Tg →* Kˣ)

def expInTateRing (t : Tg) : S.PolydiscTateAlgebra F := ⟨S.expLin (S.lin ((t : ↥(S.lat n)) : padicRationalSpace p S.h)), hE t⟩

def kummerRelationIdeal : Ideal (AddMonoidAlgebra K ↥(S.lat n)) :=
  Ideal.span (Set.range fun t : Tg => single (t : ↥(S.lat n)) (1 : K) -
    single 0 ((e (Multiplicative.ofAdd t) : Kˣ) : K))

def groupRingToKummerQuotient : AddMonoidAlgebra (S.PolydiscTateAlgebra F) ↥(S.lat n) →+*
    AddMonoidAlgebra K ↥(S.lat n) ⧸ kummerRelationIdeal S Tg e :=
  (Ideal.Quotient.mk (kummerRelationIdeal S Tg e)).comp (AddMonoidAlgebra.mapRingHom ↥(S.lat n) ψ)

theorem groupRingToKummerQuotient_single (a : ↥(S.lat n)) (f : S.PolydiscTateAlgebra F) :
    groupRingToKummerQuotient S F Tg ψ e (single a f) = Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single a (ψ f)) := by
  simp [groupRingToKummerQuotient]

theorem groupRingToLimitAlgebra_shift (hTg : ∀ t : ↥(S.lat n), t ∈ Tg ↔ (t : padicRationalSpace p S.h) ∈ S.T)
    (a : ↥(S.lat n)) (f : S.PolydiscTateAlgebra F) :
    groupRingToLimitAlgebra S F n (single a f) =
      groupRingToLimitAlgebra S F n (single (cosetRepresentative S Tg a) (f * expInTateRing S F Tg hE (subCosetRepresentative S Tg a))) := by
  rw [groupRingToLimitAlgebra_single, groupRingToLimitAlgebra_single]
  have hT : (((subCosetRepresentative S Tg a : Tg) : ↥(S.lat n)) : padicRationalSpace p S.h) ∈ S.T :=
    (hTg _).1 (subCosetRepresentative S Tg a).2
  have ha : (a : padicRationalSpace p S.h) = (cosetRepresentative S Tg a : padicRationalSpace p S.h) +
      (((subCosetRepresentative S Tg a : Tg) : ↥(S.lat n)) : padicRationalSpace p S.h) := by
    conv_lhs => rw [eq_cosetRep_add_remainder S Tg a]
    rfl
  rw [ha, mono_add_T S hT]
  rfl

theorem groupRingToKummerQuotient_shift
    (he : ∀ t : Tg, ((e (Multiplicative.ofAdd t) : Kˣ) : K) = ψ (expInTateRing S F Tg hE t))
    (a : ↥(S.lat n)) (f : S.PolydiscTateAlgebra F) :
    groupRingToKummerQuotient S F Tg ψ e (single a f) =
      groupRingToKummerQuotient S F Tg ψ e (single (cosetRepresentative S Tg a) (f * expInTateRing S F Tg hE (subCosetRepresentative S Tg a))) := by
  rw [groupRingToKummerQuotient_single, groupRingToKummerQuotient_single, map_mul, ← he]
  have hgen : Ideal.Quotient.mk (kummerRelationIdeal S Tg e)
      (single ((subCosetRepresentative S Tg a : Tg) : ↥(S.lat n)) (1 : K)) =
      Ideal.Quotient.mk (kummerRelationIdeal S Tg e)
        (single 0 ((e (Multiplicative.ofAdd (subCosetRepresentative S Tg a)) : Kˣ) : K)) := by
    rw [Ideal.Quotient.eq]
    exact Ideal.subset_span ⟨subCosetRepresentative S Tg a, rfl⟩
  have h1 : (single a (ψ f) : AddMonoidAlgebra K ↥(S.lat n)) =
      single (cosetRepresentative S Tg a) (ψ f) * single ((subCosetRepresentative S Tg a : Tg) : ↥(S.lat n)) 1 := by
    rw [single_mul_single, mul_one, ← eq_cosetRep_add_remainder]
  rw [h1, map_mul, hgen, ← map_mul, single_mul_single, add_zero]

theorem exists_normal_form_groupRing_maps
    (hTg : ∀ t : ↥(S.lat n), t ∈ Tg ↔ (t : padicRationalSpace p S.h) ∈ S.T)
    (he : ∀ t : Tg, ((e (Multiplicative.ofAdd t) : Kˣ) : K) = ψ (expInTateRing S F Tg hE t))
    (y : AddMonoidAlgebra (S.PolydiscTateAlgebra F) ↥(S.lat n)) :
    ∃ c : ↥(S.lat n) →₀ S.PolydiscTateAlgebra F, (∀ r ∈ c.support, cosetRepresentative S Tg r = r) ∧
      groupRingToLimitAlgebra S F n y = c.sum (fun r u => groupRingToLimitAlgebra S F n (single r u)) ∧
      groupRingToKummerQuotient S F Tg ψ e y = c.sum (fun r u => groupRingToKummerQuotient S F Tg ψ e (single r u)) := by
  classical
  induction y using AddMonoidAlgebra.induction_linear with
  | zero =>
    exact ⟨0, by simp, by simp, by simp⟩
  | add x y hx hy =>
    obtain ⟨c1, h1, hj1, hk1⟩ := hx
    obtain ⟨c2, h2, hj2, hk2⟩ := hy
    refine ⟨c1 + c2, fun r hr => ?_, ?_, ?_⟩
    · rcases Finset.mem_union.1 (Finsupp.support_add hr) with h | h
      · exact h1 r h
      · exact h2 r h
    · rw [map_add, hj1, hj2, Finsupp.sum_add_index']
      · intro r; simp
      · intro r u v; rw [single_add, map_add]
    · rw [map_add, hk1, hk2, Finsupp.sum_add_index']
      · intro r; simp
      · intro r u v; rw [single_add, map_add]
  | single a f =>
    refine ⟨Finsupp.single (cosetRepresentative S Tg a) (f * expInTateRing S F Tg hE (subCosetRepresentative S Tg a)),
      fun r hr => ?_, ?_, ?_⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hr)]
      exact cosetRepresentative_ρ S Tg a
    · rw [Finsupp.sum_single_index (by simp)]
      exact groupRingToLimitAlgebra_shift S F Tg hE hTg a f
    · rw [Finsupp.sum_single_index (by simp)]
      exact groupRingToKummerQuotient_shift S F Tg ψ hE e he a f

def kummerCoordinates : AddMonoidAlgebra K ↥(S.lat n) →+ (↥(S.lat n) ⧸ Tg →₀ K) :=
  (Finsupp.liftAddHom fun a : ↥(S.lat n) =>
      (Finsupp.singleAddHom (QuotientAddGroup.mk a : ↥(S.lat n) ⧸ Tg)).comp
        (AddMonoidHom.mulRight ((e (Multiplicative.ofAdd (subCosetRepresentative S Tg a)) : Kˣ) : K))).comp
    (AddMonoidAlgebra.coeffAddEquiv (R := K) (M := ↥(S.lat n))).toAddMonoidHom

theorem kummerCoordinates_single (a : ↥(S.lat n)) (c : K) :
    kummerCoordinates S Tg e (single a c) = Finsupp.single (QuotientAddGroup.mk a)
      (c * ((e (Multiplicative.ofAdd (subCosetRepresentative S Tg a)) : Kˣ) : K)) := by
  simp [kummerCoordinates, AddMonoidAlgebra.coeff_single]

theorem kummerCoordinates_I {z : AddMonoidAlgebra K ↥(S.lat n)} (hz : z ∈ kummerRelationIdeal S Tg e) :
    kummerCoordinates S Tg e z = 0 := by
  let J : Ideal (AddMonoidAlgebra K ↥(S.lat n)) :=
    { carrier := {y | ∀ w, kummerCoordinates S Tg e (w * y) = 0}
      add_mem' := fun {a b} ha hb w => by rw [mul_add, map_add, ha, hb, add_zero]
      zero_mem' := fun w => by rw [mul_zero, map_zero]
      smul_mem' := fun c y hy w => by rw [smul_eq_mul, ← mul_assoc]; exact hy _ }
  have hle : kummerRelationIdeal S Tg e ≤ J := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨t, rfl⟩ w
    induction w using AddMonoidAlgebra.induction_linear with
    | zero => rw [zero_mul, map_zero]
    | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
    | single a c =>
      rw [mul_sub, single_mul_single, single_mul_single, add_zero, mul_one, map_sub,
        kummerCoordinates_single, kummerCoordinates_single]
      have hmk : (QuotientAddGroup.mk (a + (t : ↥(S.lat n))) : ↥(S.lat n) ⧸ Tg) =
          QuotientAddGroup.mk a := by
        rw [QuotientAddGroup.eq_iff_sub_mem]
        simpa using t.2
      have hτ : subCosetRepresentative S Tg (a + (t : ↥(S.lat n))) = t + subCosetRepresentative S Tg a := by
        apply Subtype.ext
        show a + (t : ↥(S.lat n)) - cosetRepresentative S Tg (a + (t : ↥(S.lat n))) =
          (t : ↥(S.lat n)) + (a - cosetRepresentative S Tg a)
        rw [cosetRepresentative_eq S Tg hmk]
        abel
      rw [hmk, hτ, ofAdd_add, map_mul, Units.val_mul, ← mul_assoc, sub_self]
  simpa using hle hz 1

theorem groupRingToKummerQuotient_eq_zero_of_limit (hW : W4Norm S)
    (hTg : ∀ t : ↥(S.lat n), t ∈ Tg ↔ (t : padicRationalSpace p S.h) ∈ S.T)
    (he : ∀ t : Tg, ((e (Multiplicative.ofAdd t) : Kˣ) : K) = ψ (expInTateRing S F Tg hE t))
    (y : AddMonoidAlgebra (S.PolydiscTateAlgebra F) ↥(S.lat n)) (hy : groupRingToLimitAlgebra S F n y = 0) :
    groupRingToKummerQuotient S F Tg ψ e y = 0 := by
  classical
  obtain ⟨c, hc, hj, hk⟩ := exists_normal_form_groupRing_maps S F Tg ψ hE e hTg he y
  rw [hj] at hy
  rw [hk]
  let s : Finset (padicRationalSpace p S.h) := c.support.map (Function.Embedding.subtype _)
  let f : padicRationalSpace p S.h → S.PS := fun v => if h : v ∈ S.lat n then ((c ⟨v, h⟩ : S.PolydiscTateAlgebra F) : S.PS) else 0
  have hsum : ∑ b ∈ s, S.mono b (f b) = 0 := by
    rw [Finset.sum_map]
    refine Eq.trans ?_ hy
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Function.Embedding.subtype_apply, f, dif_pos r.2, groupRingToLimitAlgebra_single]
  have hpair : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b := by
    intro a ha b hb hab
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨r2, hr2, rfl⟩ := Finset.mem_map.1 hb
    have hm : r1 - r2 ∈ Tg := (hTg _).2 ((mem_closure_T S).1 hab)
    have hq : (QuotientAddGroup.mk r1 : ↥(S.lat n) ⧸ Tg) = QuotientAddGroup.mk r2 :=
      (QuotientAddGroup.eq_iff_sub_mem).2 hm
    have := cosetRepresentative_eq S Tg hq
    rw [hc r1 hr1, hc r2 hr2] at this
    rw [this]
  have hz := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_partA_thm S hW s f hpair hsum
  refine Finset.sum_eq_zero fun r hr => ?_
  have h0 : c r = 0 := by
    apply Subtype.ext
    have := hz r (Finset.mem_map_of_mem _ hr)
    simpa [f, dif_pos r.2] using this
  rw [h0]; simp

theorem groupRingToLimitAlgebra_eq_zero_of_kummer (hψ : Function.Injective ψ)
    (hTg : ∀ t : ↥(S.lat n), t ∈ Tg ↔ (t : padicRationalSpace p S.h) ∈ S.T)
    (he : ∀ t : Tg, ((e (Multiplicative.ofAdd t) : Kˣ) : K) = ψ (expInTateRing S F Tg hE t))
    (y : AddMonoidAlgebra (S.PolydiscTateAlgebra F) ↥(S.lat n)) (hy : groupRingToKummerQuotient S F Tg ψ e y = 0) :
    groupRingToLimitAlgebra S F n y = 0 := by
  classical
  obtain ⟨c, hc, hj, hk⟩ := exists_normal_form_groupRing_maps S F Tg ψ hE e hTg he y
  rw [hk] at hy
  rw [hj]
  have hmem : (∑ r ∈ c.support, single r (ψ (c r)) : AddMonoidAlgebra K ↥(S.lat n)) ∈
      kummerRelationIdeal S Tg e := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
    refine Eq.trans ?_ hy
    exact Finset.sum_congr rfl fun r _ => (groupRingToKummerQuotient_single S F Tg ψ e r (c r)).symm
  have hπ := kummerCoordinates_I S Tg e hmem
  rw [map_sum] at hπ
  refine Finset.sum_eq_zero fun r0 hr0 => ?_
  have hc0 : c r0 = 0 := by
    apply hψ
    rw [map_zero]
    have h := congrArg (fun φ => φ (QuotientAddGroup.mk r0 : ↥(S.lat n) ⧸ Tg)) hπ
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply,
      kummerCoordinates_single, Finsupp.single_apply] at h
    rw [Finset.sum_eq_single r0] at h
    · rwa [if_pos rfl, subCosetRepresentative_of_ρ S Tg (hc r0 hr0), ofAdd_zero, map_one, Units.val_one,
        mul_one] at h
    · intro r hr hne
      rw [if_neg]
      intro hq
      apply hne
      have := cosetRepresentative_eq S Tg hq
      rwa [hc r hr, hc r0 hr0] at this
    · intro h'; exact absurd hr0 h'
  rw [hc0]; simp

variable (n) in
def kummerQuotientEmbedding (hW : W4Norm S)
    (hTg : ∀ t : ↥(S.lat n), t ∈ Tg ↔ (t : padicRationalSpace p S.h) ∈ S.T)
    (he : ∀ t : Tg, ((e (Multiplicative.ofAdd t) : Kˣ) : K) = ψ (expInTateRing S F Tg hE t)) :
    S.A n F →+* AddMonoidAlgebra K ↥(S.lat n) ⧸ kummerRelationIdeal S Tg e :=
  (Ideal.Quotient.lift (RingHom.ker (groupRingToLimitAlgebra S F n)) (groupRingToKummerQuotient S F Tg ψ e)
      (fun y hy => groupRingToKummerQuotient_eq_zero_of_limit S F Tg ψ hE e hW hTg he y hy)).comp
    (((RingHom.quotientKerEquivRange (groupRingToLimitAlgebra S F n)).symm.toRingHom).comp
      (RingEquiv.subringCongr (groupRingToLimitAlgebra_range S F n).symm).toRingHom)

theorem kummerQuotientEmbedding_j (hW : W4Norm S)
    (hTg : ∀ t : ↥(S.lat n), t ∈ Tg ↔ (t : padicRationalSpace p S.h) ∈ S.T)
    (he : ∀ t : Tg, ((e (Multiplicative.ofAdd t) : Kˣ) : K) = ψ (expInTateRing S F Tg hE t))
    (y : AddMonoidAlgebra (S.PolydiscTateAlgebra F) ↥(S.lat n)) (h : groupRingToLimitAlgebra S F n y ∈ S.A n F) :
    kummerQuotientEmbedding S F n Tg ψ hE e hW hTg he ⟨groupRingToLimitAlgebra S F n y, h⟩ = groupRingToKummerQuotient S F Tg ψ e y := by
  have h1 : (RingEquiv.subringCongr (groupRingToLimitAlgebra_range S F n).symm) ⟨groupRingToLimitAlgebra S F n y, h⟩ =
      RingHom.quotientKerEquivRange (groupRingToLimitAlgebra S F n) (Ideal.Quotient.mk _ y) := by
    apply Subtype.ext
    rfl
  simp only [kummerQuotientEmbedding, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h1,
    RingEquiv.symm_apply_apply, Ideal.Quotient.lift_mk]

theorem kummerQuotientEmbedding_mono (hW : W4Norm S)
    (hTg : ∀ t : ↥(S.lat n), t ∈ Tg ↔ (t : padicRationalSpace p S.h) ∈ S.T)
    (he : ∀ t : Tg, ((e (Multiplicative.ofAdd t) : Kˣ) : K) = ψ (expInTateRing S F Tg hE t))
    (a : ↥(S.lat n)) (f : S.PolydiscTateAlgebra F) (h : S.mono a f ∈ S.A n F) :
    kummerQuotientEmbedding S F n Tg ψ hE e hW hTg he ⟨S.mono a f, h⟩ =
      Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single a (ψ f)) := by
  have hx : (⟨S.mono a f, h⟩ : S.A n F) =
      ⟨groupRingToLimitAlgebra S F n (single a f), (groupRingToLimitAlgebra_single S F n a f).symm ▸ h⟩ :=
    Subtype.ext (groupRingToLimitAlgebra_single S F n a f).symm
  rw [hx, kummerQuotientEmbedding_j, groupRingToKummerQuotient_single]

theorem kummerQuotientEmbedding_injective (hW : W4Norm S) (hψ : Function.Injective ψ)
    (hTg : ∀ t : ↥(S.lat n), t ∈ Tg ↔ (t : padicRationalSpace p S.h) ∈ S.T)
    (he : ∀ t : Tg, ((e (Multiplicative.ofAdd t) : Kˣ) : K) = ψ (expInTateRing S F Tg hE t)) :
    Function.Injective (kummerQuotientEmbedding S F n Tg ψ hE e hW hTg he) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hxr : (x : S.Ainf) ∈ (groupRingToLimitAlgebra S F n).range := by rw [groupRingToLimitAlgebra_range]; exact x.2
  obtain ⟨y, hy⟩ := hxr
  have hx' : x = ⟨groupRingToLimitAlgebra S F n y, hy ▸ x.2⟩ := Subtype.ext hy.symm
  rw [hx', kummerQuotientEmbedding_j] at hx
  apply Subtype.ext
  rw [hx']
  exact groupRingToLimitAlgebra_eq_zero_of_kummer S F Tg ψ hE e hψ hTg he y hx

theorem hTg_closure (t : ↥(S.lat n)) :
    t ∈ (AddSubgroup.closure S.T).addSubgroupOf (S.lat n) ↔ (t : padicRationalSpace p S.h) ∈ S.T := by
  rw [AddSubgroup.mem_addSubgroupOf]; exact mem_closure_T S

theorem hTg_small (t : ↥(S.lat n)) :
    t ∈ (aedeca_small S).addSubgroupOf (S.lat n) ↔ (t : padicRationalSpace p S.h) ∈ S.T := by
  rw [AddSubgroup.mem_addSubgroupOf]; exact mem_smallSubgroup_iff_mem_small S

theorem exists_embedding_kummerQuotient (hW : W4Norm S) (hψ : Function.Injective ψ)
    (hTg : ∀ t : ↥(S.lat n), t ∈ Tg ↔ (t : padicRationalSpace p S.h) ∈ S.T)
    (he : ∀ t : Tg, ((e (Multiplicative.ofAdd t) : Kˣ) : K) = ψ (expInTateRing S F Tg hE t)) :
    ∃ Θ : S.A n F →+* AddMonoidAlgebra K ↥(S.lat n) ⧸ kummerRelationIdeal S Tg e,
      Function.Injective Θ ∧ ∀ (a : ↥(S.lat n)) (f : S.PolydiscTateAlgebra F) (h : S.mono a f ∈ S.A n F),
        Θ ⟨S.mono a f, h⟩ = Ideal.Quotient.mk (kummerRelationIdeal S Tg e) (single a (ψ f)) :=
  ⟨kummerQuotientEmbedding S F n Tg ψ hE e hW hTg he, kummerQuotientEmbedding_injective S F Tg ψ hE e hW hψ hTg he,
    kummerQuotientEmbedding_mono S F Tg ψ hE e hW hTg he⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
