import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.NormPreservation

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA Finset

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def groupRingToAinf (S : W4Base p Cp G) (n : ℕ) : AddMonoidAlgebra Cp (S.lat n) →+* S.Ainf :=
  (Ideal.Quotient.mk (Ideal.span S.rel)).comp
    ((AddMonoidAlgebra.mapDomainRingHom S.PS (S.lat n).subtype).comp
      (AddMonoidAlgebra.mapRingHom (S.lat n) (MvPowerSeries.C : Cp →+* S.PS)))

theorem groupRingToAinf_single (S : W4Base p Cp G) (n : ℕ) (b : S.lat n) (a : Cp) :
    groupRingToAinf S n (AddMonoidAlgebra.single b a) = S.mono b (MvPowerSeries.C a) := by
  simp [groupRingToAinf, W4Base.mono, AddMonoidAlgebra.mapDomain_single]

theorem translationCharacter_zero_eq_one (S : W4Base p Cp G) {δ : Fin (S.d + 1) → Cp} {δ' : Fin S.e → Cp}
    {Y : padicRationalSpace p S.h → Cp} (hYT : ∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) :
    Y 0 = 1 := by
  rw [hYT 0 ((mem_smallExponents_iff S).2 (zero_mem _))]
  have : lieCoordPairing S 0 δ δ' = 0 := by simp [lieCoordPairing]
  rw [this, normedFieldExpSeries_zero]

def groupRingTwistChar (S : W4Base p Cp G) (n : ℕ) (Y : padicRationalSpace p S.h → Cp)
    (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b) (hY0 : Y 0 = 1) :
    Multiplicative (S.lat n) →* AddMonoidAlgebra Cp (S.lat n) where
  toFun x := AddMonoidAlgebra.single x.toAdd (Y x.toAdd)
  map_one' := by
    show AddMonoidAlgebra.single (0 : S.lat n) (Y ((0 : S.lat n) : padicRationalSpace p S.h)) = 1
    rw [AddSubgroup.coe_zero, hY0, AddMonoidAlgebra.one_def]
  map_mul' x y := by
    show AddMonoidAlgebra.single (x.toAdd + y.toAdd)
      (Y ((x.toAdd + y.toAdd : S.lat n) : padicRationalSpace p S.h)) = _
    rw [AddMonoidAlgebra.single_mul_single, AddSubgroup.coe_add, hY _ x.toAdd.2 _ y.toAdd.2]

def groupRingTwistHom (S : W4Base p Cp G) (n : ℕ) (Y : padicRationalSpace p S.h → Cp)
    (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b) (hY0 : Y 0 = 1) :
    AddMonoidAlgebra Cp (S.lat n) →+* AddMonoidAlgebra Cp (S.lat n) :=
  (AddMonoidAlgebra.lift Cp (AddMonoidAlgebra Cp (S.lat n)) (S.lat n)
    (groupRingTwistChar S n Y hY hY0)).toRingHom

theorem groupRingTwistHom_single (S : W4Base p Cp G) (n : ℕ) (Y : padicRationalSpace p S.h → Cp)
    (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b) (hY0 : Y 0 = 1)
    (b : S.lat n) (a : Cp) :
    groupRingTwistHom S n Y hY hY0 (AddMonoidAlgebra.single b a) = AddMonoidAlgebra.single b (a * Y b) := by
  show AddMonoidAlgebra.lift Cp (AddMonoidAlgebra Cp (S.lat n)) (S.lat n)
    (groupRingTwistChar S n Y hY hY0) (AddMonoidAlgebra.single b a) = _
  rw [AddMonoidAlgebra.lift_single]
  show a • AddMonoidAlgebra.single b (Y b) = _
  rw [AddMonoidAlgebra.smul_single']

theorem addMonoidAlgebra_eq_sum_single_coeff {L : Type} [AddCommGroup L] (d : AddMonoidAlgebra Cp L) :
    d = ∑ b ∈ d.coeff.support, AddMonoidAlgebra.single b (d.coeff b) := by
  conv_lhs => rw [← AddMonoidAlgebra.ofCoeff_coeff d, ← Finsupp.sum_single d.coeff]
  rw [Finsupp.sum, AddMonoidAlgebra.ofCoeff_sum]
  rfl

theorem qnorm_groupRingTwistHom (S : W4Base p Cp G) (hW : W4Norm S) {C1 : Subfield Cp}
    (hC1c : IsClosed (C1 : Set Cp)) (hC1 : S.C ≤ C1) (hmono : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.TaMonomialOverSubfield S C1)
    {n : ℕ} (hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {δ : Fin (S.d + 1) → Cp}
    {δ' : Fin S.e → Cp} (hδC : ∀ j, δ j ∈ C1) (hδ'C : ∀ l, δ' l ∈ C1)
    (hδ : ∀ j, ‖δ j‖ ≤ ‖S.vr‖ * ‖S.ta j‖) (hδ' : ∀ l, ‖δ' l‖ ≤ ‖S.vr' l‖)
    {Y : padicRationalSpace p S.h → Cp} (hY : ∀ a ∈ S.lat n, ∀ b ∈ S.lat n, Y (a + b) = Y a * Y b)
    (hYT : ∀ t ∈ S.T, Y t = normedFieldExpSeries (lieCoordPairing S t δ δ')) (hY0 : Y 0 = 1)
    (d : AddMonoidAlgebra Cp (S.lat n)) (hd : ∀ b, d.coeff b ∈ C1) :
    S.qnorm (groupRingToAinf S n (groupRingTwistHom S n Y hY hY0 d)) = S.qnorm (groupRingToAinf S n d) := by
  set u := d.coeff.support with hu
  set A : padicRationalSpace p S.h → Cp := fun v => if h : v ∈ S.lat n then d.coeff ⟨v, h⟩ else 0 with hA
  have hAb : ∀ b : S.lat n, A b = d.coeff b := fun b => by
    rw [hA]; dsimp only; rw [dif_pos b.2]
  have e1 : groupRingToAinf S n d =
      ∑ v ∈ u.map (Function.Embedding.subtype _), S.mono v (MvPowerSeries.C (A v)) := by
    conv_lhs => rw [addMonoidAlgebra_eq_sum_single_coeff d]
    rw [map_sum, sum_map]
    refine sum_congr rfl fun b _ => ?_
    rw [groupRingToAinf_single, Function.Embedding.subtype_apply, hAb]
  have e2 : groupRingToAinf S n (groupRingTwistHom S n Y hY hY0 d) =
      ∑ v ∈ u.map (Function.Embedding.subtype _), S.mono v (MvPowerSeries.C (Y v * A v)) := by
    conv_lhs => rw [addMonoidAlgebra_eq_sum_single_coeff d]
    rw [map_sum, map_sum, sum_map]
    refine sum_congr rfl fun b _ => ?_
    rw [groupRingTwistHom_single, groupRingToAinf_single, Function.Embedding.subtype_apply, hAb, mul_comm]
  rw [e1, e2]
  refine quotientNorm_twist_translationCharacter S hW hC1c hC1 hmono hTn hδC hδ'C hδ hδ' hY hYT _ ?_ A ?_
  · intro v hv
    obtain ⟨b, _, rfl⟩ := mem_map.1 hv
    exact b.2
  · intro v _
    rw [hA]
    dsimp only
    split_ifs
    · exact hd _
    · exact zero_mem _

theorem smallTranslationIsometry_holds (S : W4Base p Cp G) : AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.smallTranslationIsometry S := by
  unfold AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.smallTranslationIsometry
  intro hW C1 hC1c hC1 _hC1F hmono n hTn δ δ' hδC hδ'C hδ hδ' Y hY hYT s cf hs hcf
  have hY0 : Y 0 = 1 := translationCharacter_zero_eq_one S hYT
  obtain ⟨c, hc⟩ : ∃ c : AddMonoidAlgebra Cp (S.lat n),
      c = ∑ b ∈ s.subtype (· ∈ S.lat n), AddMonoidAlgebra.single b (cf b) := ⟨_, rfl⟩
  have hsub : ∀ f : padicRationalSpace p S.h → S.Ainf,
      ∑ b ∈ s.subtype (· ∈ S.lat n), f b = ∑ b ∈ s, f b := by
    intro f
    rw [sum_subtype_eq_sum_filter, filter_true_of_mem hs]
  have hx : ∑ b ∈ s, S.mono b (MvPowerSeries.C (cf b)) = groupRingToAinf S n c := by
    rw [hc, map_sum]
    simp_rw [groupRingToAinf_single]
    exact (hsub fun b => S.mono b (MvPowerSeries.C (cf b))).symm
  have hx' : ∑ b ∈ s, S.mono b (MvPowerSeries.C (Y b * cf b)) =
      groupRingToAinf S n (groupRingTwistHom S n Y hY hY0 c) := by
    rw [hc, map_sum, map_sum]
    simp_rw [groupRingTwistHom_single, groupRingToAinf_single, mul_comm (cf _)]
    exact (hsub fun b => S.mono b (MvPowerSeries.C (Y b * cf b))).symm
  have hcr : c ∈ (AddMonoidAlgebra.mapRingHom (S.lat n) C1.subtype).range := by
    rw [hc]
    refine sum_mem fun b hb => ⟨AddMonoidAlgebra.single b ⟨cf b, hcf b (mem_subtype.1 hb)⟩, ?_⟩
    simp
  have hcoef : ∀ d ∈ (AddMonoidAlgebra.mapRingHom (S.lat n) C1.subtype).range, ∀ b,
      d.coeff b ∈ C1 := by
    rintro d ⟨d0, rfl⟩ b
    rw [AddMonoidAlgebra.coeff_mapRingHom]
    exact (d0.coeff b).2
  unfold W4Base.snorm
  rw [hx, hx']
  refine iInf_congr fun k => ?_
  rw [← map_pow, ← map_pow, ← map_pow,
    qnorm_groupRingTwistHom S hW hC1c hC1 hmono hTn hδC hδ'C hδ hδ' hY hYT hY0 _ (hcoef _ (pow_mem hcr _))]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation
