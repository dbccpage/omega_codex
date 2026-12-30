import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part15

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open Polynomial IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL)
open AbsoluteGrothendieck.L0 (Qb)

theorem exists_unit_denominator_clearing_poles {k : Type} [Field k] [IsAlgClosed k] {T : Fn k} {d : Derivation k T.F T.F} {y a : T.F} (hy : d y ≠ 0)
    (V : Place k T.F) (hyV : y ∈ V.1) (haV : a ∈ V.1) :
    ∃ z : T.F, z ≠ 0 ∧ ord V z = 0 ∧ ∀ V' : Place k T.F, y ∈ V'.1 → z ∈ V'.1 ∧ a * z ∈ V'.1 := by
  obtain ⟨Vi, hVi⟩ : ∃ Vi : Place k T.F, y ∉ Vi.1 := by
    by_contra hc
    push Not at hc
    have h1 := u2_pos (Y := T) hy
    have h2 : poleDivisor₄ y ≤ 0 := fun V' => by
      rw [u2_P]
      have := (AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_iff_ord V' y).1 (hc V')
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    have h3 := AbsoluteGrothendieck.ClassGroupPTorsion.C.deg_mono h2
    rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.deg_zero] at h3
    omega
  obtain ⟨γ, hγ⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.riemann (k := k) (F := T.F)
  obtain ⟨D, hD⟩ : ∃ D : Dv k T.F, D = Finsupp.single Vi (deg (poleDivisor₄ a) + 2 * γ + 1) - poleDivisor₄ a := ⟨_, rfl⟩
  have dD : deg D = 2 * γ + 1 := by rw [hD, AbsoluteGrothendieck.ClassGroupPTorsion.C.deg_sub, AbsoluteGrothendieck.ClassGroupPTorsion.C.deg_single]; ring
  have dD' : deg (D - Finsupp.single V 1) = 2 * γ := by rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.deg_sub, AbsoluteGrothendieck.ClassGroupPTorsion.C.deg_single, dD]; ring
  have r1 := AbsoluteGrothendieck.ClassGroupPTorsion.C.riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (D := D) (by omega)
  have r2 := AbsoluteGrothendieck.ClassGroupPTorsion.C.riemannRoch_of_two_mul_genus_sub_one_le_deg hγ (D := D - Finsupp.single V 1) (by omega)
  have hne : ∀ V' : Place k T.F, y ∈ V'.1 → D V' = -poleDivisor₄ a V' := fun V' h => by
    have : V' ≠ Vi := fun e => hVi (e ▸ h)
    rw [hD, Finsupp.sub_apply, Finsupp.single_eq_of_ne this, zero_sub]
  obtain ⟨z, hz, hz'⟩ : ∃ z, z ∈ LL D ∧ z ∉ LL (D - Finsupp.single V 1) := by
    by_contra hc
    push Not at hc
    have : LL D = LL (D - Finsupp.single V 1) := Set.Subset.antisymm hc (by
      rintro w (h | h)
      · exact Or.inl h
      · refine Or.inr fun V' => (?_ : _ ≤ _).trans (h V')
        rw [Finsupp.sub_apply]
        have : 0 ≤ (Finsupp.single V (1 : ℤ)) V' := by
          by_cases e : V' = V
          · rw [e, Finsupp.single_eq_same]; norm_num
          · rw [Finsupp.single_eq_of_ne e]
        omega)
    rw [this] at r1
    omega
  have z0 : z ≠ 0 := fun h => hz' (Or.inl h)
  have hz1 : ∀ V' : Place k T.F, -D V' ≤ ord V' z := hz.resolve_left z0
  have hDV : D V = 0 := by
    rw [hne V hyV, u2_P]
    have := (AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_iff_ord V a).1 haV
    omega
  refine ⟨z, z0, ?_, fun V' h => ?_⟩
  · by_contra hc
    apply hz'
    refine Or.inr fun V' => ?_
    rw [Finsupp.sub_apply]
    by_cases e : V' = V
    · rw [e, Finsupp.single_eq_same, hDV]
      have := hz1 V
      rw [hDV] at this
      omega
    · rw [Finsupp.single_eq_of_ne e, sub_zero]; exact hz1 V'
  · have h1 := hz1 V'
    rw [hne V' h, u2_P] at h1
    have a1 := le_max_left (-ord V' a) 0
    have a2 := le_max_right (-ord V' a) 0
    refine ⟨(AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_iff_ord V' z).2 (by omega), ?_⟩
    by_cases a0 : a = 0
    · rw [a0, zero_mul]; exact zero_mem _
    · rw [AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_iff_ord, AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_mul V' a0 z0]; omega

theorem char_p_curve_lemma_two_of_lemmas (rc : ReductionBasicStatement) (rf : ReductionExists) (u1 : U1) (u2 : U2) : UGc := by
  intro p _ F _ _ v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ W hW a ha haW
  obtain ⟨⟨k, _, ρ, hρ⟩, hk2⟩ := rc p
  obtain ⟨hkc, _, _⟩ := hk2 k ρ hρ
  have hSm' := (u1 p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ).1
  have hU2 := (u2 p F v D L hp2 hv hc g x hgn hgal hDx hGd L' g' hLL hgn' hgen hσ).2
  obtain ⟨T, d', r', hR'⟩ := rf p F v D L' hp2 hv hc g' x hgn' hDx hSm' k ρ hρ
  have : Algebra.IsAlgebraic L F := inferInstance
  have : Algebra.IsAlgebraic L' F := isAlgebraic_intermediateField_of_le hLL
  obtain ⟨V, hV⟩ := u2_dn hv hR' hρ hW
  have hxL' : x ∈ L' := hLL hGd.1.1.1
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hx1 : v x = 1 := le_antisymm hGd.1.1.2.1 (by
    have := hGd.1.1.2.2 0 L.zero_mem
    rwa [zero_pow hp0, sub_zero] at this)
  have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at hx1; exact zero_ne_one hx1
  obtain ⟨y, hy, hyW, hyL, vy, hDy⟩ : ∃ y, (y = x ∨ y = x⁻¹) ∧ y ∈ W ∧ y ∈ L' ∧ v y = 1 ∧ (D y ∈ L' ∧ v (D y) = 1) := by
    rcases W.mem_or_inv_mem x with h | h
    · exact ⟨x, Or.inl rfl, h, hxL', hx1, by rw [hDx]; exact ⟨L'.one_mem, map_one v⟩⟩
    · refine ⟨x⁻¹, Or.inr rfl, h, L'.inv_mem hxL', by rw [map_inv₀, hx1, inv_one], ?_⟩
      rw [Derivation.leibniz_inv, hDx, smul_eq_mul, mul_one]
      exact ⟨L'.neg_mem (pow_mem (L'.inv_mem hxL') 2), by rw [v.map_neg, map_pow, map_inv₀, hx1, inv_one, one_pow]⟩
  have va := hW.1 a haW
  have hdy : d' (r' y) ≠ 0 := by
    rw [(hR'.1 y hyL y hyL vy.le vy.le).2.2.2]
    exact fun h => by
      have := (u2_z hR' hDy.1 hDy.2.le).1 h
      rw [hDy.2] at this; exact lt_irrefl _ this
  obtain ⟨z, z0, hzV, hz⟩ := exists_unit_denominator_clearing_poles hdy V ((hV.2 y hyL vy.le).1 hyW) ((hV.2 a ha va).1 haW)
  obtain ⟨d0, hd0L, hd01, rfl⟩ := hR'.2.2 z
  have vd0 : v d0 = 1 := le_antisymm hd01 (not_lt.1 fun h => z0 ((u2_z hR' hd0L hd01).2 h))
  have d00 : d0 ≠ 0 := fun h => by rw [h, map_zero] at vd0; exact zero_ne_one vd0
  refine exists_mem_lr_abs_sub_lt_one hv L' hy (fun h hh hr => by
    obtain ⟨b, hb, hb1, _⟩ := hU2 y hy h hh hr
    exact ⟨b, hb, hb1⟩) W hW hyW ha haW hd0L d00 ?_ ?_ ?_
  · exact (hV.2 d0 hd0L hd01).2 ((AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_iff_ord V _).2 hzV.ge)
  · refine (hV.2 d0⁻¹ (L'.inv_mem hd0L) (by rw [map_inv₀, vd0, inv_one])).2 ?_
    rw [u2_inv hv hR' hd0L vd0, AbsoluteGrothendieck.ClassGroupPTorsion.C.mem_iff_ord, AbsoluteGrothendieck.ClassGroupPTorsion.C.ord_inv, hzV]; norm_num
  · intro W' hW' hyW'
    obtain ⟨V', hV'⟩ := u2_dn hv hR' hρ hW'
    have h1 := hz V' ((hV'.2 y hyL vy.le).1 hyW')
    refine ⟨(hV'.2 d0 hd0L hd01).2 h1.1, (hV'.2 _ (L'.mul_mem ha hd0L) (by rw [map_mul, vd0, mul_one]; exact va)).2 ?_⟩
    rw [(hR'.1 a ha d0 hd0L va hd01).2.1]; exact h1.2

theorem unramifiedCoveringsAreGood_of_lemmas (rc : ReductionBasicStatement) (rf : ReductionExists) (_hs : HS) (_rk : RiemannRochWithForms) (_pb : CurvePullbackStatement) (_rd : ReductionDivisorsAndGenus) (u1 : U1) (u2 : U2) (u3 : U3) : UnramifiedCoveringsAreGood :=
  ug_of_u1_u3_ugc_ugf u1 u3 (char_p_curve_lemma_two_of_lemmas rc rf u1 u2) (inertial_of_fixes_special_fibre_point rc rf u1 u2 u3)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
