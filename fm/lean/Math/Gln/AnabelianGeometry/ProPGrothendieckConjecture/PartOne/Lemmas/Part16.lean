import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PartOne.Lemmas.Part17
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part29

noncomputable section
namespace ProPGrothendieck.PlaceModelReduction.L
open PadicSections.B PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open scoped Classical
theorem zd_holds : ProPGrothendieck.MotivicMarkedExtensions.T1.Z.PointsHaveParameterAndValues := by
  intro p _ F _ _ L v cv gw W P
  obtain ⟨na, vc, x, xL, gx⟩ := gw
  obtain ⟨κ, _, b, bj⟩ := exists_bs_j_eq_algebraMap p
  have nj : ∀ c, ‖b.j c‖ = ‖c‖ := fun c => by rw [bj]; exact PadicComplex.norm_extends p c
  have ff := isFunField_of_cv_empty cv
  have tx : Transcendental (Qb p) (⟨x, xL⟩ : L) := fun al => by
    obtain ⟨c, e⟩ := ff.2.2 _ al
    have := gx c
    rw [show algebraMap _ F c = x from congrArg Subtype.val e, sub_self, map_zero] at this
    exact (one_pos.trans_le (le_max_left _ _)).ne this
  obtain ⟨M, Mt, -⟩ := ((hM0 p (Qb p) L).2 κ b).2.2 ⟨x, xL⟩ ff tx
  have hO : ∀ c, c ∈ b.O ↔ ‖c‖ ≤ 1 := fun c => by rw [b.ok.2.2.1, nj]
  have hO' : ∀ c, c ∈ b.O ↔ v (algebraMap (Qb p) F c) ≤ 1 := fun c => by rw [hO, vc]
  have h0 : ∀ a : L, a ∈ (absoluteValueValuationSubring₂ v na).comap (algebraMap L F) ↔ v (algebraMap L F a) ≤ 1 := fun _ => Iff.rfl
  obtain ⟨i, hi⟩ := (M.ff.2.2.2 _).1 (show LiesOverGaussPoint₂ b M.t ((absoluteValueValuationSubring₂ v na).comap (algebraMap L F)) from ⟨fun c => by rw [hO, h0, ← vc c]; rfl, fun c hc => by
    rw [valuation_eq_one_iff_abs_eq_one h0, Mt]; exact (gx c).trans (max_eq_left ((hO c).1 hc))⟩)
  have hm : ∀ a : L, a ∈ M.V i ↔ v (algebraMap L F a) ≤ 1 := fun a => hi ▸ h0 a
  have l : W.comap (algebraMap L F) ≤ M.V i := fun a o => (hm a).2 (P.1 _ o)
  have m : ∀ a, (M.V i).valuation a < 1 → a ∈ W.comap (algebraMap L F) := fun a o => P.2.1 _ ((valuation_lt_one_iff_abs_lt_one hm a).1 o)
  have sj := (M.rd i).2.2.1
  have loc := (M.rd i).2.1
  have hP := fun a (h : a ∈ M.V i) => residueExtendedByZero_mem_imageValuationSubring_iff sj l m h
  have tr := valuation_isEquiv_comap_of_mem_iff (e := algebraMap L F) (U := W.comap (algebraMap L F)) (V := W) fun _ => Iff.rfl
  have lt : ∀ a : L, (W.comap (algebraMap L F)).valuation a < 1 ↔ W.valuation (a : F) < 1 := fun a => by
    by_cases a0 : a = 0
    · simp [a0]
    rw [valuation_lt_one_iff_inv_notMem _ a0, valuation_lt_one_iff_inv_notMem W (show (a : F) ≠ 0 from fun o => a0 (Subtype.ext o))]; rfl
  haveI : IsAlgClosed κ := b.ok.1.2.1
  obtain ⟨a₀, va₀, aW₀⟩ := zd_out cv.2.2.2.1 P
  have cU : ∀ c : b.O, algebraMap (Qb p) L c.1 ∈ M.V i := fun c => (hm _).2 ((hO' _).1 c.2)
  have Q1 : ∀ c : κ, algebraMap κ (M.Fb i) c ∈ imageValuationSubring sj l := fun c => by
    obtain ⟨c', rfl⟩ := b.ok.2.1 c
    rw [← (M.rd i).2.2.2 c' (cU c')]
    exact ⟨⟨_, cU c'⟩, P.2.2.1 _ ((hO _).1 c'.2), rfl⟩
  have Q2 : imageValuationSubring sj l ≠ ⊤ := fun o => aW₀ ((hP a₀ ((hm a₀).2 va₀)).1 (o ▸ ValuationSubring.mem_top _))
  obtain ⟨Q, hQ⟩ : ∃ Q : HPlace κ (M.Fb i), ∀ a ∈ M.V i, (residueExtendedByZero₂ (M.V i) (M.R i) a ∈ Q.1 ↔ a ∈ W.comap (algebraMap L F)) := ⟨⟨imageValuationSubring sj l, Q1, Q2⟩, hP⟩
  obtain ⟨-, un, dv, -, -, dg, -⟩ := curveLemma_CI1_Base κ (M.Fb i) (M.rd i).1
  have val : ∀ a : L, (a : F) ∈ W → ∃ c : b.O, W.valuation ((a : F) - algebraMap _ F c.1) < 1 := fun a aW => by
    have aU : a ∈ M.V i := l aW
    obtain ⟨k, hk⟩ := PadicSections.V.exists_value_of_deg_eq_one Q (dg Q) ((ValuationSubring.valuation_le_one_iff _ _).2 ((hQ a aU).2 aW))
    obtain ⟨c, rfl⟩ := b.ok.2.1 k
    have e : residueExtendedByZero₂ (M.V i) (M.R i) a - algebraMap κ (M.Fb i) (b.r c) = residueExtendedByZero₂ (M.V i) (M.R i) (a - algebraMap _ L c.1) := by
      rw [← (M.rd i).2.2.2 c (cU c), extendedReduction_of_mem aU, extendedReduction_of_mem (sub_mem aU (cU c)), ← map_sub]; rfl
    have hk' : Q.1.valuation (residueExtendedByZero₂ (M.V i) (M.R i) a - algebraMap κ (M.Fb i) (b.r c)) < 1 := hk
    rw [e, zd_lt hQ loc l (sub_mem aU (cU c))] at hk'
    exact ⟨c, (lt _).1 hk'⟩
  refine ⟨fun a aW => ?_, ?_⟩
  · let ι : b.O →+* W := ((algebraMap (Qb p) F).comp b.O.subtype).codRestrict W fun c => P.2.2.1 _ ((hO _).1 c.2)
    have z : ∀ y : W, IsLocalRing.residue W y = 0 ↔ W.valuation (y : F) < 1 := fun y => by rw [IsLocalRing.residue_eq_zero_iff, W.valuation_lt_one_iff]
    obtain ⟨d, hd⟩ := zd_res (L := L) W b.r b.ok.2.1 ((IsLocalRing.residue W).comp ι) (fun c hc => by
        rcases b.O.valuation_lt_one_or_eq_one c with q | q
        · exact (z _).2 (valuation_lt_one_of_pt_of_lt_one P ((valuation_lt_one_iff_abs_lt_one hO' c.1).1 q))
        · exact absurd hc (((b.O.valuation_eq_one_iff _).2 q).map b.r).ne_zero)
      (fun c hc => by
        obtain ⟨d, hd⟩ := val c hc
        refine ⟨d, sub_eq_zero.1 ?_⟩
        rw [RingHom.comp_apply, ← map_sub, z, ← Valuation.map_neg]
        exact (congrArg W.valuation (neg_sub (algebraMap _ F d.1) (c : F))).trans_lt hd) aW (cv.2.2.2.1.isAlgebraic a)
    refine ⟨d.1, ?_⟩
    have : IsLocalRing.residue W (⟨a, aW⟩ - ι d) = 0 := by rw [map_sub, ← hd]; exact sub_self _
    exact (z _).1 this
  · obtain ⟨τ, hτ⟩ := un Q
    have τ0 : τ ≠ 0 := fun o => Voc_unif_ne_zero Q hτ (by rw [o, map_zero])
    obtain ⟨t, rfl⟩ := sj τ
    have ut : (M.V i).valuation t.1 = 1 := (ValuationSubring.valuation_eq_one_iff _ _).1 (loc.map_nonunit t (isUnit_iff_ne_zero.2 τ0))
    have et : residueExtendedByZero₂ (M.V i) (M.R i) t.1 = M.R i t := extendedReduction_of_mem t.2
    obtain ⟨t1, t2⟩ := uniformizer_of_residue_uniformizer hQ loc l ut (by rw [et]; exact hτ)
    refine ⟨t.1, ⟨t.1.2, (lt _).1 t1, fun a aL o => (tr ⟨a, aL⟩ t.1).1 (t2 ⟨a, aL⟩ ((lt ⟨a, aL⟩).2 o))⟩, fun f fL f0 => ?_⟩
    obtain ⟨e, he⟩ := (hM1 p (Qb p) κ L b M M.t (Or.inl rfl)).2.1 i ⟨f, fL⟩ fun o => f0 (congrArg Subtype.val o)
    obtain ⟨D, hD⟩ := dv _ (residueExtendedByZero_ne_zero (R := M.R i) he)
    have q := (valuation_residue_eq_zpow_iff hQ he ut (D Q)).1 (by rw [et]; exact hD Q (M.R i t) hτ)
    rw [← map_zpow₀] at q
    have q' := tr.val_eq.1 q
    rw [Valuation.comap_apply, Valuation.comap_apply, map_zpow₀, map_zpow₀] at q'
    exact ⟨e, D Q, by rw [Algebra.smul_def]; exact q'⟩
end ProPGrothendieck.PlaceModelReduction.L
