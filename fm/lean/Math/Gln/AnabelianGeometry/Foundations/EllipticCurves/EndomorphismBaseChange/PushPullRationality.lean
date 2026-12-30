import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.EndomorphismBaseChange.PointHomomorphism
noncomputable section
open Classical
namespace PadicSections.G.LtL_T1_B
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.LocalCurveModels.H PadicSections.G.LtL_TR_A PadicSections.G.LtL_T0_A PadicSections.G.LtL_T0_B PadicSections.G.LtL_T0_C PadicSections.G.LtL_T0_D PadicSections.G.LtL_T1_A
open PadicSections.G.ArtinSchreierPicard (Val)
open WeierstrassCurve.Affine

variable {k M L : Type} [Field k] [Field M] [Field L] [Algebra k M] [Algebra k L]

theorem val_comap_eq (e : M →ₐ[k] L) {W : HPlace k L} {V : HPlace k M} (hWV : W.1.comap e.toRingHom = V.1)
    {z z' : M} (h : V.1.valuation z = V.1.valuation z') : W.1.valuation (e z) = W.1.valuation (e z') := by
  by_cases hz' : z' = 0
  · rw [hz', map_zero] at h ⊢
    rw [Valuation.zero_iff] at h
    rw [h, map_zero]
  have hz : z ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact hz' ((Valuation.zero_iff _).1 h.symm)
  have h1 : z / z' ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_div₀, h, div_self ((Valuation.ne_zero_iff _).2 hz')]
  have h2 : z' / z ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, map_div₀, h, div_self ((Valuation.ne_zero_iff _).2 hz')]
  rw [← hWV, ValuationSubring.mem_comap] at h1 h2
  have g1 := (W.1.valuation_le_one_iff _).2 h1
  have g2 := (W.1.valuation_le_one_iff _).2 h2
  have hez : e z ≠ 0 := fun h0 => hz (e.toRingHom.injective (by simpa using h0))
  have hez' : e z' ≠ 0 := fun h0 => hz' (e.toRingHom.injective (by simpa using h0))
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_div₀] at g1 g2
  have n1 := (Valuation.ne_zero_iff W.1.valuation).2 hez
  have n2 := (Valuation.ne_zero_iff W.1.valuation).2 hez'
  rw [div_le_one₀ (zero_lt_iff.2 n2)] at g1
  rw [div_le_one₀ (zero_lt_iff.2 n1)] at g2
  exact le_antisymm g1 g2

theorem map_constantPoint (e : M →ₐ[k] L) {a : k} (P : Pt a) : mp a e (ct a P : PtL a M) = ct a P := by
  rcases co_cases P with h0 | ⟨x0, y0, h⟩
  · rw [h0, constantPoint_zero₂, constantPoint_zero₂, mp_zero]
  · have := co_mp a e (coords_constantPoint (L := M) h)
    rw [AlgHom.commutes, AlgHom.commutes] at this
    exact co_uniq this (coords_constantPoint h)


theorem mem_tf_top_of_adjoin_eq_top {x y : M} (hadj : IntermediateField.adjoin k {x, y} = ⊤) (z : M) :
    z ∈ RationalValueSubfield (⊤ : Subfield k) ![x, y] := by
  let T' := (RationalValueSubfield (⊤ : Subfield k) ![x, y]).toIntermediateField (fun c => algebraMap_mem_tf _ (Subfield.mem_top c))
  have hle : IntermediateField.adjoin k {x, y} ≤ T' := by
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact generator_mem_tf ![z, y] 0
    · exact generator_mem_tf ![x, z] 1
  rw [hadj] at hle
  exact hle IntermediateField.mem_top

theorem pullback_single_place_of_valueAtPlace_eq (hIz : PointMapFibreStatement) [IsAlgClosed k] {a : k} (ha : IsLegendreParameter a) (hM : IsFunField k M) (e : M →ₐ[k] L)
    {g0 : PtL a M} (hNc0 : IsNonconstantPoint a g0) (hb : Function.Bijective (vp a g0))
    (hPb : ∀ Q, IsPointPullback a g0 (vp a g0 Q) (Finsupp.single Q 1)) {P : Pt a} {E : HDiv k L}
    (hE : IsPointPullback a (mp a e g0) P E) (Q : HPlace k M) (hQ : vp a g0 Q = P) : ZarhinThetaJacobians.IsDivisorPullback₂ e (Finsupp.single Q 1) E := by
  intro W V t t' hWV ht ht'
  have hvW : vp a (mp a e g0) W = vp a g0 V := ((hIz k M a hM ha g0).2.2 L e).2 V W hWV
  by_cases hVQ : V = Q
  · subst hVQ
    rw [Finsupp.single_eq_same, zpow_one]
    have hne : g0 - ct a P ≠ 0 := by
      intro h0; apply hNc0; exact ⟨P, (sub_eq_zero.1 h0).symm⟩
    rcases co_cases (g0 - ct a P) with h0 | ⟨X, Y, hXY⟩
    · exact absurd h0 hne
    have hPbV := hPb V
    rw [hQ] at hPbV
    have h1 := (hPbV V).2 hQ X Y t hXY ht
    rw [Finsupp.single_eq_same, zpow_one] at h1
    have hadd : ∀ v w : PtL a M, mp a e (v + w) = mp a e v + mp a e w := fun v w => ((hIz k M a hM ha v).2.2 L e).1 w
    let mh : PtL a M →+ PtL a L := AddMonoidHom.mk' (mp a e) hadd
    have hmp : mp a e (g0 - ct a P) = mp a e g0 - ct a P := by
      have := map_sub mh g0 (ct a P)
      simp only [mh, AddMonoidHom.mk'_apply] at this
      rw [this, map_constantPoint]
    have hco := co_mp a e hXY
    rw [hmp] at hco
    have h2 := (hE W).2 (hvW.trans hQ) (e X) (e Y) t' hco ht'
    rw [← h2, ← map_div₀]
    exact val_comap_eq e hWV h1.symm
  · rw [Finsupp.single_apply, if_neg (fun h => hVQ h.symm), zpow_zero]
    have hne : vp a (mp a e g0) W ≠ P := by
      rw [hvW, ← hQ]; exact fun h => hVQ (hb.1 h)
    rw [(hE W).1 hne, zpow_zero]


section G
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem G_re (hKE : GenericPointStatement₄) (hIz : PointMapFibreStatement) (hE2 : E2) (hE3 : E3) (hTR : SupersingularPointTraceStatement) {l : ℕ} [IsAlgClosed k] {a : k} {ε : ℤˣ}
    (hl : l.Prime) (hch : CharP k l) (hL : IsFunField k L) (hS : IsSupersingularParameter l ε a) (u v : PtL a L) (hv : IsNonconstantPoint a v) :
    ∃ r : ℕ, IsRationalEndomorphism a ((⊤ : Subfield k) : Set k) (l ^ r • (pu a u).comp (pl a v)) := by
  have ha : IsLegendreParameter a := hS.1
  obtain ⟨M, iM, iA, g0, hGn⟩ := (hKE k a ha).1
  obtain ⟨hNc0, hb, hPb, huniv⟩ := (hKE k a ha).2 M g0 hGn
  obtain ⟨hM, x, y, hu0, hadj⟩ := hGn
  obtain ⟨e, he⟩ := huniv L v hv
  obtain ⟨r, w, hw⟩ := hTR l k M L a ε e u hl hch hM hL hS
  obtain ⟨hEu, hPl, -⟩ := hE3 k L a hL ha v hv
  choose E hE using fun P => (hEu P).exists
  have hPlP : ∀ P, pl a v P = QuotientAddGroup.mk (E P - E 0) := fun P => hPl P _ _ (hE P) (hE 0)
  have hwP : ∀ P, vp a w ((Equiv.ofBijective _ hb).symm P) = l ^ r • pu a u (QuotientAddGroup.mk (E P)) := by
    intro P
    apply hw
    have hE' : IsPointPullback a (mp a e g0) P (E P) := by rw [he]; exact hE P
    exact pullback_single_place_of_valueAtPlace_eq hIz ha hM e hNc0 hb hPb hE' _ (vp_ofBijective_symm_apply hb P)
  refine ⟨r, re_of ha hM hu0 hb (w := w - ct a (GenericPointMap hb w 0)) ?_ _ ?_⟩
  · intro X Y _; exact ⟨mem_tf_top_of_adjoin_eq_top hadj X, mem_tf_top_of_adjoin_eq_top hadj Y⟩
  · intro P
    obtain ⟨f, hf⟩ := exists_addMonoidHom_valueAtPlace hE2 a hM ha ((Equiv.ofBijective _ hb).symm P)
    show l ^ r • pu a u (pl a v P) = vp a (w - ct a (GenericPointMap hb w 0)) ((Equiv.ofBijective _ hb).symm P)
    rw [← hf, map_sub, hf, hf, valueAtPlace_constantPoint, hPlP, QuotientAddGroup.mk_sub, map_sub, smul_sub, ← hwP, ← hwP]
    rfl

end G
end PadicSections.G.LtL_T1_B
