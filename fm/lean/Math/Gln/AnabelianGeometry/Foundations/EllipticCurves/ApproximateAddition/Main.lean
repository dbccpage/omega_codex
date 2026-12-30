import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Units
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace ApproximateAdditionPoints
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem co_eq {L : Type} [Field L] {a : L} {P : Pt a} {x y x' y' : L} (h : HasAffineCoordinates₂ P x y) (h' : HasAffineCoordinates₂ P x' y') : x = x' ∧ y = y' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, e⟩ := h'
  exact WeierstrassCurve.Affine.Point.some.inj e
theorem co_neg' {L : Type} [Field L] {a x y : L} {P : Pt a} (h : HasAffineCoordinates₂ P x y) : HasAffineCoordinates₂ (-P) x (-y) := by
  obtain ⟨h', rfl⟩ := h
  rw [WeierstrassCurve.Affine.Point.neg_some]
  generalize_proofs hn
  refine ⟨APCl.negY_eq a x y ▸ hn, ?_⟩
  simp only [APCl.negY_eq]
theorem lt_neg (M : GaussModel b F) {i : Fin M.n} {a : κ} {u : PtL a (M.Fb i)} {x y : F} (h : M.LiftsAffineCoordinates a i u x y) : M.LiftsAffineCoordinates a i (-u) x (-y) := by
  obtain ⟨hx, hy, hc⟩ := h
  have e : M.red i (-y) = -(M.red i y) := by
    rw [show -y = ((-(⟨y, hy⟩ : M.V i) : M.V i) : F) from rfl, ReductionOfConstants.red_coe, map_neg, ← ReductionOfConstants.red_coe]
  exact ⟨hx, (M.V i).neg_mem _ hy, e ▸ co_neg' hc⟩
theorem isNearValues_neg {Q : HPlace Ω F} {x y : F} {δ : ℝ} {c : b.O} {p : Pt (b.j c)} (h : IsNearValues b Q x y δ p) : IsNearValues b Q x (-y) δ (-p) := by
  obtain ⟨c1, c2, x', y', v1, v2, co, d1, d2⟩ := h
  refine ⟨c1, -c2, x', -y', v1, APEv.val_neg v2, co_neg' co, d1, ?_⟩
  rw [show ((-c2 : b.O) : Ω) = -(c2 : Ω) from rfl, map_neg, show -y' - -b.j c2 = -(y' - b.j c2) by ring, norm_neg]
  exact d2
theorem close (hev : DiscValuesOffFinite) (hsm : ReductionZeroUniformlySmall) (M : GaussModel b F) (c : b.O) (i : Fin M.n) (u : PtL (b.r c) (M.Fb i)) (x y x'' y'' : F)
    (h : M.LiftsAffineCoordinates _ i u x y) (h'' : M.LiftsAffineCoordinates _ i u x'' y'') : ∃ δ₀ < (1 : ℝ), ∀ δ, δ₀ ≤ δ → ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i, W⟩ →
      ∀ p : Pt (b.j c), IsNearValues b Q x y δ p → IsNearValues b Q x'' y'' δ p := by
  obtain ⟨hx, hy, hc⟩ := h
  obtain ⟨hx'', hy'', hc''⟩ := h''
  obtain ⟨ex, ey⟩ := co_eq hc hc''
  let X : M.V i := ⟨x, hx⟩
  let Y : M.V i := ⟨y, hy⟩
  let X'' : M.V i := ⟨x'', hx''⟩
  let Y'' : M.V i := ⟨y'', hy''⟩
  have r1 : M.red i ((X'' - X : M.V i) : F) = 0 := by
    rw [ReductionOfConstants.red_coe, map_sub, ← ReductionOfConstants.red_coe, ← ReductionOfConstants.red_coe]; exact sub_eq_zero.2 ex.symm
  have r2 : M.red i ((Y'' - Y : M.V i) : F) = 0 := by
    rw [ReductionOfConstants.red_coe, map_sub, ← ReductionOfConstants.red_coe, ← ReductionOfConstants.red_coe]; exact sub_eq_zero.2 ey.symm
  obtain ⟨δ1, hδ1, s1⟩ := hsm _ _ _ _ b M i _ (X'' - X).2 r1
  obtain ⟨δ2, hδ2, s2⟩ := hsm _ _ _ _ b M i _ (Y'' - Y).2 r2
  refine ⟨max δ1 δ2, max_lt hδ1 hδ2, fun δ hδ => ?_⟩
  filter_upwards [s1, s2, hev _ _ _ _ b M i x'' hx'', hev _ _ _ _ b M i y'' hy''] with W t1 t2 t3 t4 Q hQ p hp
  obtain ⟨c1, c2, x', y', v1, v2, co, d1, d2⟩ := hp
  obtain ⟨g1, w1, n1⟩ := t1 Q hQ
  obtain ⟨g2, w2, n2⟩ := t2 Q hQ
  obtain ⟨e1, u1, -⟩ := t3 Q hQ
  obtain ⟨e2, u2, -⟩ := t4 Q hQ
  have k1 := APEv.val_unique w1 (APEv.val_sub u1 v1)
  have k2 := APEv.val_unique w2 (APEv.val_sub u2 v2)
  refine ⟨e1, e2, x', y', u1, u2, co, ?_, ?_⟩
  · have : x' - b.j e1 = (x' - b.j c1) - b.j ((e1 : Ω) - c1) := by rw [map_sub]; ring
    rw [this, ← k1]
    exact APCl.ns d1 (n1.trans ((le_max_left _ _).trans hδ))
  · have : y' - b.j e2 = (y' - b.j c2) - b.j ((e2 : Ω) - c2) := by rw [map_sub]; ring
    rw [this, ← k2]
    exact APCl.ns d2 (n2.trans ((le_max_right _ _).trans hδ))
theorem main (hev : DiscValuesOffFinite) (hsm : ReductionZeroUniformlySmall) (hh : APh) (hd : APd) (M : GaussModel b F) (c : b.O) (i : Fin M.n) (hOk : IsLegendreParameter (b.r c))
    {ι : Type} (S : Finset ι) : ∀ (u : ι → PtL (b.r c) (M.Fb i)) (x y : ι → F) (x' y' : F),
      (∀ s ∈ S, M.LiftsAffineCoordinates _ i (u s) (x s) (y s)) → M.LiftsAffineCoordinates _ i (∑ s ∈ S, u s) x' y' →
      ∃ δ₀ < (1 : ℝ), ∀ δ, δ₀ ≤ δ → δ < 1 → ∀ᶠ W in cofinite, ∀ Q, M.PlaceReducesTo₂ Q ⟨i, W⟩ →
        ∃ p : ι → Pt (b.j c), (∀ s ∈ S, IsNearValues b Q (x s) (y s) δ (p s)) ∧ IsNearValues b Q x' y' δ (∑ s ∈ S, p s) := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro u x y x' y' hL hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
  · rw [Finset.sum_empty] at hS
    obtain ⟨-, -, _, e⟩ := hS
    cases e
  by_cases hA : ∃ t ∈ S, t ≠ s ∧ u s + u t = 0
  · obtain ⟨t, ht, hts, hz⟩ := hA
    have htS : t ∈ S.erase s := Finset.mem_erase.2 ⟨hts, ht⟩
    have hsub : (S.erase s).erase t ⊂ S := (Finset.erase_ssubset htS).trans (Finset.erase_ssubset hs)
    have hsum : ∑ r ∈ S, u r = ∑ r ∈ (S.erase s).erase t, u r := by
      rw [← Finset.add_sum_erase S u hs, ← Finset.add_sum_erase (S.erase s) u htS, ← add_assoc, hz, zero_add]
    obtain ⟨δ1, hδ1, H1⟩ := ih _ hsub u x y x' y' (fun r hr => hL r (hsub.subset hr)) (by rw [← hsum]; exact hS)
    obtain ⟨δh, hδh, Hh⟩ := hh _ _ _ _ b M c i (u s) (x s) (y s) hOk (hL s hs)
    have hut : u t = -u s := (neg_eq_of_add_eq_zero_right hz).symm
    obtain ⟨δc, hδc, Hc⟩ := ApproximateAdditionPoints.close hev hsm M c i (u t) (x s) (-y s) (x t) (y t)
      (by rw [hut]; exact ApproximateAdditionPoints.lt_neg M (hL s hs)) (hL t ht)
    refine ⟨max δ1 (max δh δc), max_lt hδ1 (max_lt hδh hδc), fun δ hδ hδ1' => ?_⟩
    have l1 : δ1 ≤ δ := (le_max_left _ _).trans hδ
    have l2 : δh ≤ δ := ((le_max_left _ _).trans (le_max_right _ _)).trans hδ
    have l3 : δc ≤ δ := ((le_max_right _ _).trans (le_max_right _ _)).trans hδ
    filter_upwards [H1 δ l1 hδ1', Hh δ l2, Hc δ l3] with W w1 w2 w3 Q hQ
    obtain ⟨p', hp1, hp2⟩ := w1 Q hQ
    obtain ⟨P, hP⟩ := w2 Q hQ
    refine ⟨Function.update (Function.update p' s P) t (-P), fun r hr => ?_, ?_⟩
    · by_cases hrt : r = t
      · rw [hrt, Function.update_self]; exact w3 Q hQ _ (ApproximateAdditionPoints.isNearValues_neg hP)
      · rw [Function.update_of_ne hrt]
        by_cases hrs : r = s
        · rw [hrs, Function.update_self]; exact hP
        · rw [Function.update_of_ne hrs]
          exact hp1 r (Finset.mem_erase.2 ⟨hrt, Finset.mem_erase.2 ⟨hrs, hr⟩⟩)
    · have e3 : ∑ r ∈ (S.erase s).erase t, Function.update (Function.update p' s P) t (-P) r = ∑ r ∈ (S.erase s).erase t, p' r :=
        Finset.sum_congr rfl fun r hr => by
          rw [Function.update_of_ne (Finset.mem_erase.1 hr).1, Function.update_of_ne (Finset.mem_erase.1 (Finset.mem_of_mem_erase hr)).1]
      rw [← Finset.add_sum_erase S _ hs, ← Finset.add_sum_erase (S.erase s) _ htS, e3,
        Function.update_of_ne (Ne.symm hts), Function.update_self, Function.update_self, ← add_assoc, add_neg_cancel, zero_add]
      exact hp2
  by_cases hB : ∃ t ∈ S, t ≠ s
  · obtain ⟨t, ht, hts⟩ := hB
    have hw : u s + u t ≠ 0 := fun h => hA ⟨t, ht, hts, h⟩
    obtain ⟨xw, yw, nw, hwe⟩ : ∃ xw yw nw, u s + u t = WeierstrassCurve.Affine.Point.some xw yw nw := by
      rcases hq : u s + u t with _ | ⟨xw, yw, nw⟩
      · exact absurd hq hw
      · exact ⟨xw, yw, nw, rfl⟩
    obtain ⟨Xw, hXw⟩ := (M.rd i).2.2.1 xw
    obtain ⟨Yw, hYw⟩ := (M.rd i).2.2.1 yw
    have hLw : M.LiftsAffineCoordinates _ i (u s + u t) (Xw : F) (Yw : F) :=
      ⟨Xw.2, Yw.2, by rw [ReductionOfConstants.red_coe, ReductionOfConstants.red_coe, hXw, hYw, hwe]; exact ⟨nw, rfl⟩⟩
    have hsS' : s ∈ S.erase t := Finset.mem_erase.2 ⟨Ne.symm hts, hs⟩
    have hsub : S.erase t ⊂ S := Finset.erase_ssubset ht
    have hL' : ∀ r ∈ S.erase t, M.LiftsAffineCoordinates _ i (Function.update u s (u s + u t) r) (Function.update x s (Xw : F) r)
        (Function.update y s (Yw : F) r) := by
      intro r hr
      by_cases hrs : r = s
      · rw [hrs, Function.update_self, Function.update_self, Function.update_self]; exact hLw
      · rw [Function.update_of_ne hrs, Function.update_of_ne hrs, Function.update_of_ne hrs]
        exact hL r (Finset.mem_of_mem_erase hr)
    have hsum : ∑ r ∈ S.erase t, Function.update u s (u s + u t) r = ∑ r ∈ S, u r := by
      have e2 : ∑ r ∈ (S.erase t).erase s, Function.update u s (u s + u t) r = ∑ r ∈ (S.erase t).erase s, u r :=
        Finset.sum_congr rfl fun r hr => Function.update_of_ne (Finset.mem_erase.1 hr).1 _ _
      rw [← Finset.add_sum_erase (S.erase t) _ hsS', e2, Function.update_self, ← Finset.add_sum_erase S u ht,
        ← Finset.add_sum_erase (S.erase t) u hsS']
      abel
    obtain ⟨δ1, hδ1, H1⟩ := ih _ hsub _ _ _ x' y' hL' (by rw [hsum]; exact hS)
    obtain ⟨δh, hδh, Hh⟩ := hh _ _ _ _ b M c i (u s) (x s) (y s) hOk (hL s hs)
    have hAB : -u s + (u s + u t) = u t := by abel
    obtain ⟨δd, hδd, Hd⟩ := hd _ _ _ _ b M c i (-u s) (u s + u t) (x s) (-y s) Xw Yw (x t) (y t) hOk
      (ApproximateAdditionPoints.lt_neg M (hL s hs)) hLw (by rw [hAB]; exact hL t ht)
    refine ⟨max δ1 (max δh δd), max_lt hδ1 (max_lt hδh hδd), fun δ hδ hδ1' => ?_⟩
    have l1 : δ1 ≤ δ := (le_max_left _ _).trans hδ
    have l2 : δh ≤ δ := ((le_max_left _ _).trans (le_max_right _ _)).trans hδ
    have l3 : δd ≤ δ := ((le_max_right _ _).trans (le_max_right _ _)).trans hδ
    filter_upwards [H1 δ l1 hδ1', Hh δ l2, Hd δ l3 hδ1'] with W w1 w2 w3 Q hQ
    obtain ⟨p', hp1, hp2⟩ := w1 Q hQ
    obtain ⟨P, hP⟩ := w2 Q hQ
    have hps : IsNearValues b Q (Xw : F) (Yw : F) δ (p' s) := by
      have := hp1 s hsS'
      rwa [Function.update_self, Function.update_self] at this
    refine ⟨Function.update (Function.update p' s P) t (-P + p' s), fun r hr => ?_, ?_⟩
    · by_cases hrt : r = t
      · rw [hrt, Function.update_self]; exact w3 Q hQ _ _ (ApproximateAdditionPoints.isNearValues_neg hP) hps
      · rw [Function.update_of_ne hrt]
        by_cases hrs : r = s
        · rw [hrs, Function.update_self]; exact hP
        · rw [Function.update_of_ne hrs]
          have := hp1 r (Finset.mem_erase.2 ⟨hrt, hr⟩)
          rwa [Function.update_of_ne hrs, Function.update_of_ne hrs] at this
    · have e3 : ∑ r ∈ (S.erase t).erase s, Function.update (Function.update p' s P) t (-P + p' s) r =
          ∑ r ∈ (S.erase t).erase s, p' r :=
        Finset.sum_congr rfl fun r hr => by
          rw [Function.update_of_ne (Finset.mem_erase.1 (Finset.mem_of_mem_erase hr)).1, Function.update_of_ne (Finset.mem_erase.1 hr).1]
      have e : ∑ r ∈ S, Function.update (Function.update p' s P) t (-P + p' s) r = ∑ r ∈ S.erase t, p' r := by
        rw [← Finset.add_sum_erase S _ ht, ← Finset.add_sum_erase (S.erase t) _ hsS', e3,
          ← Finset.add_sum_erase (S.erase t) p' hsS', Function.update_self, Function.update_of_ne (Ne.symm hts),
          Function.update_self]
        abel
      rw [e]; exact hp2
  have hS1 : S = {s} := by
    ext r
    refine ⟨fun hr => Finset.mem_singleton.2 (by by_contra hne; exact hB ⟨r, hr, hne⟩), fun hr => ?_⟩
    rw [Finset.mem_singleton.1 hr]; exact hs
  rw [hS1, Finset.sum_singleton] at hS
  obtain ⟨δh, hδh, Hh⟩ := hh _ _ _ _ b M c i (u s) (x s) (y s) hOk (hL s hs)
  obtain ⟨δc, hδc, Hc⟩ := ApproximateAdditionPoints.close hev hsm M c i (u s) (x s) (y s) x' y' (hL s hs) hS
  refine ⟨max δh δc, max_lt hδh hδc, fun δ hδ _ => ?_⟩
  filter_upwards [Hh δ ((le_max_left _ _).trans hδ), Hc δ ((le_max_right _ _).trans hδ)] with W w1 w2 Q hQ
  obtain ⟨P, hP⟩ := w1 Q hQ
  refine ⟨fun _ => P, fun r hr => ?_, ?_⟩
  · rw [hS1, Finset.mem_singleton] at hr; rw [hr]; exact hP
  · rw [hS1, Finset.sum_singleton]; exact w2 Q hQ P hP
end ApproximateAdditionPoints
theorem ap_of_parts (hev : DiscValuesOffFinite) (hsm : ReductionZeroUniformlySmall) (hh : APh) (hd : APd) : SumsOfMapsOnDiscsStatement := by
  intro l _ Ω κ F _ _ _ _ b M c n i u x y x' y' hOk hL hS
  obtain ⟨δ₀, hδ₀, H⟩ := ApproximateAdditionPoints.main hev hsm hh hd M c i hOk Finset.univ u x y x' y' (fun s _ => hL s) hS
  have h1 : max δ₀ 0 < 1 := max_lt hδ₀ one_pos
  refine ⟨max δ₀ 0, h1, (H _ (le_max_left _ _) h1).mono fun W hW Q hQ => ?_⟩
  obtain ⟨p, hp1, hp2⟩ := hW Q hQ
  exact ⟨p, fun s => hp1 s (Finset.mem_univ s), hp2⟩
theorem approximate_addition_of_model_facts (_hND : NoDefect₂) (h1 : M1) (h2 : M2) (h3 : M3) : SumsOfMapsOnDiscsStatement :=
  have hev := discValues_of h2 h3
  have hsm := reductionZeroUniformlySmall_of h1 hev
  ap_of_parts hev hsm (approxAdditionReduction_of_discValues hev hsm) (apd_of_discValues_of_uniformlySmall hev hsm)
end PadicSections.G.LocalCurveModels
