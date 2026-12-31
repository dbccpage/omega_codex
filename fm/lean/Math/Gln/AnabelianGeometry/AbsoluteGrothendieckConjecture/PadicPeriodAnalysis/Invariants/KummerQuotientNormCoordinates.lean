import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerNormalForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.SpectralNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.QuotientNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel
  AddMonoidAlgebra

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem qnorm_groupRingToLimitAlgebra_eq_sup (hW : W4Norm S) {n : ℕ}
    [Fintype (↥(S.lat n) ⧸ (AddSubgroup.closure S.T).addSubgroupOf (S.lat n))]
    {K : Type*} [NormedField K] (ψ : S.PolydiscTateAlgebra ⊤ →+* K) (hψ : ∀ f, ‖ψ f‖ = S.gauss (f : S.PS))
    (hE : ∀ t : (AddSubgroup.closure S.T).addSubgroupOf (S.lat n),
      S.expLin (S.lin ((t : ↥(S.lat n)) : padicRationalSpace p S.h)) ∈ S.PolydiscTateAlgebra ⊤)
    (e : Multiplicative ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) →* Kˣ)
    (he : ∀ t, ((e (Multiplicative.ofAdd t) : Kˣ) : K) =
      ψ (expInTateRing S ⊤ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) hE t))
    (y : AddMonoidAlgebra (S.PolydiscTateAlgebra ⊤) ↥(S.lat n)) :
    S.qnorm (groupRingToLimitAlgebra S ⊤ n y) = ((Finset.univ.sup fun c =>
      ‖kummerCoordinates S ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) e
        (AddMonoidAlgebra.mapRingHom _ ψ y) c‖₊ : NNReal) : ℝ) := by
  classical
  have hTg : ∀ t : ↥(S.lat n), t ∈ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) ↔ (t : padicRationalSpace p S.h) ∈ S.T := hTg_closure S
  obtain ⟨c, hρ, hj, hk⟩ := exists_normal_form_groupRing_maps (S := S) (F := ⊤) (Tg := ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n))) (ψ := ψ) (hE := hE)
    (e := e) hTg he y
  have hdist : ∀ r ∈ c.support, ∀ r' ∈ c.support,
      (QuotientAddGroup.mk r : ↥(S.lat n) ⧸ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n))) = QuotientAddGroup.mk r' → r = r' := by
    intro r hr r' hr' h
    rw [← hρ r hr, ← hρ r' hr']
    exact cosetRepresentative_eq S ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) h
  set g : ↥(S.lat n) → NNReal := fun r => ⟨S.gauss ((c r : S.PolydiscTateAlgebra ⊤) : S.PS),
    gauss_nonneg₂ S _⟩ with hg
  have hR1 : kummerCoordinates S ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) e (AddMonoidAlgebra.mapRingHom _ ψ y) =
      ∑ r ∈ c.support, Finsupp.single (QuotientAddGroup.mk r : ↥(S.lat n) ⧸ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n))) (ψ (c r)) := by
    have h1 : Ideal.Quotient.mk (kummerRelationIdeal S ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) e) (AddMonoidAlgebra.mapRingHom _ ψ y) =
        Ideal.Quotient.mk (kummerRelationIdeal S ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) e) (∑ r ∈ c.support, single r (ψ (c r))) := by
      have := hk
      rw [map_sum]
      exact this.trans (Finset.sum_congr rfl fun r _ => groupRingToKummerQuotient_single S ⊤ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) ψ e r (c r))
    rw [kummerCoordinates_congr S ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) e h1, map_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [kummerCoordinates_single, subCosetRepresentative_of_ρ S ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) (hρ r hr), ofAdd_zero, map_one, Units.val_one, mul_one]
  have hval : ∀ r ∈ c.support, (∑ r' ∈ c.support, Finsupp.single
      (QuotientAddGroup.mk r' : ↥(S.lat n) ⧸ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n))) (ψ (c r'))) (QuotientAddGroup.mk r) = ψ (c r) := by
    intro r hr
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single r]
    · rw [Finsupp.single_eq_same]
    · intro r' hr' hne
      rw [Finsupp.single_apply, if_neg (fun h => hne (hdist r' hr' r hr h))]
    · intro h; exact absurd hr h
  have hval0 : ∀ q : ↥(S.lat n) ⧸ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)), (∀ r ∈ c.support, QuotientAddGroup.mk r ≠ q) →
      (∑ r' ∈ c.support, Finsupp.single
        (QuotientAddGroup.mk r' : ↥(S.lat n) ⧸ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n))) (ψ (c r'))) q = 0 := by
    intro q hq
    rw [Finsupp.finset_sum_apply]
    exact Finset.sum_eq_zero fun r hr => by rw [Finsupp.single_apply, if_neg (hq r hr)]
  have hnn : ∀ r, ‖ψ (c r)‖₊ = g r := fun r => by
    apply NNReal.eq; rw [coe_nnnorm, hψ]; rfl
  have hRHS : (Finset.univ.sup fun q =>
      ‖kummerCoordinates S ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) e (AddMonoidAlgebra.mapRingHom _ ψ y) q‖₊) = c.support.sup g := by
    rw [hR1]
    apply le_antisymm
    · refine Finset.sup_le fun q _ => ?_
      by_cases hq : ∃ r ∈ c.support, QuotientAddGroup.mk r = q
      · obtain ⟨r, hr, rfl⟩ := hq
        rw [hval r hr, hnn]
        exact Finset.le_sup hr
      · push Not at hq
        rw [hval0 q hq, nnnorm_zero]
        exact bot_le
    · refine Finset.sup_le fun r hr => ?_
      have := Finset.le_sup (f := fun q => ‖(∑ r' ∈ c.support, Finsupp.single
        (QuotientAddGroup.mk r' : ↥(S.lat n) ⧸ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n))) (ψ (c r'))) q‖₊)
        (Finset.mem_univ (QuotientAddGroup.mk r : ↥(S.lat n) ⧸ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n))))
      rw [hval r hr, hnn] at this
      exact this
  rw [hRHS]
  set y' : AddMonoidAlgebra S.PS (padicRationalSpace p S.h) :=
    ∑ r ∈ c.support, single ((r : ↥(S.lat n)) : padicRationalSpace p S.h) ((c r : S.PolydiscTateAlgebra ⊤) : S.PS) with hy'
  have hjy : groupRingToLimitAlgebra S ⊤ n y = Ideal.Quotient.mk (Ideal.span S.rel) y' := by
    rw [hj, hy', map_sum]
    exact Finset.sum_congr rfl fun r _ => groupRingToLimitAlgebra_single S ⊤ n r (c r)
  have hrep : isRestrictedRepresentative S y' := by
    rw [hy']
    induction c.support using Finset.induction_on with
    | empty => simpa using isRestrictedRepresentative_zero S
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isRestrictedRepresentative_add S (isRep_single S (c a).2) ih
  apply le_antisymm
  · rw [hjy]
    refine (qnorm_le_repNorm S hrep rfl).trans ?_
    rw [hy']
    clear hrep hjy hy' hR1 hval hval0 hRHS
    induction c.support using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Finset.sup_empty]
      refine repNorm_le S le_rfl fun a => ?_
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, gauss_zero₂]
      rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      have hs : isRestrictedRepresentative S (∑ r ∈ s, single ((r : ↥(S.lat n)) : padicRationalSpace p S.h)
          ((c r : S.PolydiscTateAlgebra ⊤) : S.PS)) := by
        clear ih ha
        induction s using Finset.induction_on with
        | empty => simpa using isRestrictedRepresentative_zero S
        | insert b t hb ih2 =>
          rw [Finset.sum_insert hb]
          exact isRestrictedRepresentative_add S (isRep_single S (c b).2) ih2
      refine (repNorm_add S (isRep_single S (c a).2) hs).trans ?_
      rw [repNorm_single, NNReal.coe_max]
      exact max_le_max le_rfl ih
  · have hQ : 0 ≤ S.qnorm (groupRingToLimitAlgebra S ⊤ n y) := zero_le_qnorm S _
    have hle : c.support.sup g ≤ (S.qnorm (groupRingToLimitAlgebra S ⊤ n y)).toNNReal := by
      refine Finset.sup_le fun r hr => ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hQ]
      show S.gauss ((c r : S.PolydiscTateAlgebra ⊤) : S.PS) ≤ _
      set s : Finset (padicRationalSpace p S.h) := c.support.map (Function.Embedding.subtype _) with hs
      set f : padicRationalSpace p S.h → S.PS := fun v =>
        if h : v ∈ S.lat n then ((c ⟨v, h⟩ : S.PolydiscTateAlgebra ⊤) : S.PS) else 0 with hf
      have hfr : ∀ r : ↥(S.lat n), f r = ((c r : S.PolydiscTateAlgebra ⊤) : S.PS) := fun r => by
        rw [hf]; simp only [dif_pos r.2]
      have hsum : ∑ v ∈ s, S.mono v (f v) = groupRingToLimitAlgebra S ⊤ n y := by
        rw [hs, Finset.sum_map, hjy, hy', map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Function.Embedding.subtype_apply, hfr]
        rfl
      have hdistV : ∀ a ∈ s, ∀ b ∈ s, a - b ∈ AddSubgroup.closure S.T → a = b := by
        intro a ha b hb hab
        rw [hs, Finset.mem_map] at ha hb
        obtain ⟨r, hr, rfl⟩ := ha
        obtain ⟨r', hr', rfl⟩ := hb
        have hmem : r - r' ∈ ((AddSubgroup.closure S.T).addSubgroupOf (S.lat n)) := AddSubgroup.mem_addSubgroupOf.mpr (by
          rw [AddSubgroup.coe_sub]; exact hab)
        have := hdist r hr r' hr' ((QuotientAddGroup.eq_iff_sub_mem).mpr hmem)
        rw [this]
      have hfmem : ∀ v ∈ s, f v ∈ S.PolydiscTateAlgebra ⊤ := by
        intro v hv
        rw [hs, Finset.mem_map] at hv
        obtain ⟨r, _, rfl⟩ := hv
        rw [Function.Embedding.subtype_apply, hfr]; exact (c r).2
      have := aedeca_partA'_thm S hW s f hdistV hfmem (r : padicRationalSpace p S.h)
        (by rw [hs, Finset.mem_map]; exact ⟨r, hr, rfl⟩)
      rw [hfr, hsum] at this
      exact this
    calc ((c.support.sup g : NNReal) : ℝ) ≤ ((S.qnorm (groupRingToLimitAlgebra S ⊤ n y)).toNNReal : ℝ) :=
          NNReal.coe_le_coe.mpr hle
      _ = S.qnorm (groupRingToLimitAlgebra S ⊤ n y) := Real.coe_toNNReal _ hQ

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
