import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.JordanBlocks.InnerCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Assembly.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Steps.Part10

noncomputable section
namespace ProPGrothendieck.SO.A
open Multiplicative ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg lw)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
open ProPGrothendieck.SO.P (IsOneWeightModulo AdjointWordsNilpotent ad K3)
open MulAut (conj)

theorem jordanBlockBottomWeights_of_frame (ju : P.NoPlaneInnerError) (fr : AffineActionFrame) : JordanBlockBottomWeights := by
  classical
  obtain ⟨cg, fm, pl, -, wl⟩ := P.logarithmWeights_statements_hold
  have ph := P.logarithmWeights_ph_holds
  unfold P.PlanesFromVectors VirtuallySolubleAction.ForAllGroupRingPairs at pl
  unfold P.NoPlaneInnerError P.ForallWeightPlanes VirtuallySolubleAction.ForAllGroupRingPairs at ju
  intro p _ Y τ s q u tp ss st hq U cr l β hl n0 n2 gw
  obtain ⟨-, h1, vu, F⟩ := fr p Y τ s q u tp ss st hq
  obtain ⟨cτ, hs, -, rel, -⟩ := tp
  generalize lm p (zC p q) = L at F ⊢
  obtain ⟨V, ω, Λ, hV, _, nd, f⟩ := fm p Y U cr
  obtain ⟨A, a1, -⟩ := f s u hs
  obtain ⟨Dt, d1, -⟩ := f (τ (ofAdd 1)) 1 h1
  replace a1 (v : V) : lg s v.1 = A v := by simpa using a1 1 one_ne_zero (by simpa using ss) v
  have d2 (v : V) : lg (τ (ofAdd 1)) v.1 = Dt v := by simpa using d1 1 one_ne_zero (by simpa using st) v
  obtain ⟨D, cp, hD, pw⟩ := exists_compact_line_inner_group_pow_mem_layer τ cτ
  have vD := Vu_of_Vu_zpowers τ cτ pw vu
  have nr := mem_normalizer_line_inner_group τ cτ hD hs.1 rel
  obtain ⟨a, a0, N, hN⟩ := vu _ (Subgroup.mem_zpowers _) U cr
  have tD : τ (ofAdd 1) ^ a ∈ D := (hD _).2 ⟨1, ofAdd 1 ^ a, by simp⟩
  have sa : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1) ^ a) := P.automorphism_condition_top_iff.2 ((P.automorphism_condition_top_iff.1 st).pow a)
  have c0 : (a : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 a0
  obtain ⟨N', hN'⟩ : ∃ N' : Module.End ℂ_[p] V, N' = (a : ℂ_[p]) • Dt := ⟨_, rfl⟩
  have e (v : V) : (N' v).1 = N v.1 := by
    have h := P.log_pow_form_eq_smul hN 1 ((hV _).1 v.2)
    rw [pow_one, one_smul] at h
    rw [← h, d1 a a0 sa v, hN', LinearMap.smul_apply, Submodule.coe_smul, Nat.cast_smul_eq_nsmul]
  have k0 : A * Dt + L • Dt = Dt * A := LinearMap.ext fun v => Subtype.ext (by
    have h := (F U cr.1 v.1 ((hV _).1 v.2)).1
    rw [a1, d2, d2, a1] at h
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul]
    rw [← h]; abel)
  have k3 : A * N' + L • N' = N' * A := by rw [hN', mul_smul_comm, smul_mul_assoc, smul_comm, ← smul_add, k0]
  obtain ⟨d, j, w1, w2, w3, w4⟩ := wl p Y D s U cp vD ss nr cr U le_rfl cr N (Submodule.subset_span ⟨_, tD, hN⟩) L fun l' h' => by
    have h := congrArg (fun B => (B ⟨l', (hV l').2 h'⟩).1) k3
    simpa only [LinearMap.add_apply, Module.End.mul_apply, Submodule.coe_add, LinearMap.smul_apply, Submodule.coe_smul, ← a1, e] using h
  obtain ⟨-, -, c2⟩ := cg p Y
  obtain ⟨cd, -, c3⟩ := c2 D cp
  obtain ⟨-, c4, -⟩ := c2 _ cd
  obtain ⟨Γ, g1, g2, g3, g4, -⟩ := (c4 inf_le_right).2 s ((c3 s).2 ss.1 nr).1 ss
  have ag := ((c2 Γ g1).2.1 (g4.trans inf_le_left)).1
  have su : ∀ k ∈ (Finsupp.single s (1 : ℂ_[p])).support ∪ d.support, k ∈ Γ := fun k h => (Finset.mem_union.1 h).elim
    (fun h => Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ g3) fun h => g2 ⟨(w1 k h).1, Subgroup.subset_closure (w1 k h).2⟩
  obtain ⟨v, hv⟩ : ∃ v : V, v.1 = l := ⟨⟨l, (hV l).2 hl⟩, rfl⟩
  rw [← hv, d2] at n0 n2 gw
  rw [d2] at n2
  have y0 : Dt v ≠ 0 := fun o => n0 (by rw [o]; rfl)
  have y2 : Dt (Dt v) = 0 := Subtype.ext n2
  have it : ∀ (m : ℕ) (x : V), (fun f => lg s f - β • f)^[m] x.1 = (((A - β • 1) ^ m) x).1 := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; rw [Function.iterate_succ_apply', ih, a1, pow_succ', Module.End.mul_apply]; rfl
  obtain ⟨m, gm⟩ := gw
  have ym : ((A - β • 1) ^ m) (Dt v) = 0 := Subtype.ext ((it m _).symm.trans gm)
  obtain ⟨w, i, v1, v2, v3, v4⟩ := exists_exact_weight_bottom A N' L β k3 v m (by rw [hN']; exact smul_ne_zero c0 y0)
    (by rw [hN']; simp [y2]) (by rw [hN']; simp [ym])
  by_contra z
  have b0 : β + L ≠ 0 := fun o => z ⟨-1, .inl rfl, by push_cast; linear_combination o⟩
  have z2 : ∀ r : ℚ, 0 ≤ r → β ≠ r * L := fun r hr o => z ⟨r, .inr hr, o⟩
  have a0' : β + L - L ≠ 0 := by simpa using z2 0 le_rfl
  have sg := ph _ (β + L - L) (β + L) 0 a0' b0 (by simpa using z2)
  obtain ⟨x, y, pn⟩ := ag _ pl _ d U su cr.1 U V A N' (β + L) L w i le_rfl
    (fun l => ⟨(hV _).1 l.2, by simpa [lw] using a1 l, (w2 _ ((hV _).1 l.2)).trans (e l).symm⟩) k3 v1 v2 v3 (by rw [add_sub_cancel_right]; exact v4)
  have E : ad (.single s 1) d 0 L = ad (.single s 1) d (β + L - L) (β + L) := by ext1; simp only [ad, sub_zero, sub_sub_cancel]
  simp only [IsOneWeightModulo, AdjointWordsNilpotent, E] at w3 w4
  have := C.normal_of_Cr cr
  have := U.quotient_finite_of_isOpen cr.1
  have M0 : ((U.index : ℕ) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 U.index_ne_zero_of_finite
  have inn : ∀ k ∈ K3 p (D ⊓ Subgroup.closure {k | HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k}) U, ∃ g : Y.Q, k = conj g := fun k hk => by
    obtain ⟨g, z', rfl⟩ := (hD k).1 hk.1.1.1
    have o := eq_one_of_trivial_on_homs τ cτ cr ((hV _).1 v.2) (by rw [d2]; exact n0) (P.preserves_and_fixes_forms_of_trivial_on_homology hk.1).2
    exact ⟨g, by rw [o, map_one, mul_one]⟩
  refine ag _ ju _ d U su cr.1 _ (β + L) x y a0' pn j g1.1 (fun S h => ?_) (fun _ => .inr w4) sg
  obtain ⟨b, o1, o2⟩ := w3 S h
  refine ⟨(((U.index : ℕ) : ℂ_[p])⁻¹ • b).mapDomain (· ^ U.index), fun k hk => ?_, fun φ hφ => (o2 φ hφ).trans ?_⟩
  · obtain ⟨k', hk', rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hk)
    obtain ⟨g, rfl⟩ := inn k' (o1 k' (Finsupp.support_smul hk'))
    exact ⟨g ^ U.index, U.pow_index_mem g, map_pow _ _ _⟩
  · rw [lw, lw, Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul]), Finsupp.sum_smul_index (by simp)]
    refine Finsupp.sum_congr fun k hk => ?_
    rw [ag _ (P.log_pow_eq_smul nodalCurveReduction_holds₇) k (g2 (o1 k hk).1.1) φ U.index (h φ hφ), smul_smul, mul_right_comm, inv_mul_cancel₀ M0, one_mul]

end ProPGrothendieck.SO.A
