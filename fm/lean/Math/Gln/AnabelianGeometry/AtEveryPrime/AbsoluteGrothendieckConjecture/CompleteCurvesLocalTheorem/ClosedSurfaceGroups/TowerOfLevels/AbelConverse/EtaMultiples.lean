import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.EtaMultiples
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.Conclusion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.AbelConverse.EtaWellDefined

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lv Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem lr_frm_etaAt_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (XX : Finset z.G.CC) (y : Fin (M.d + 1) → z.G.CC)
    (j k : Fin (M.d + 1)) : open Classical in
    z.G.frm (z.c j) (fun i => z.etaAt XX y i k) =
      ∑ x ∈ XX.filter (fun x => z.BlockHasPointAt x y), (z.m x : z.G.CC) * z.E x j k := by
  simp only [GF.frm, PtAtEveryPrime.etaAt, PtAtEveryPrime.E, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem lr_E_ne_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (hx : z.Cl x)
    (he : z.eta x ≠ 0) : z.E x ≠ 0 := fun h => he (funext fun i => funext fun k =>
  congrFun (lr_span_zero_atEveryPrime hC M z (fun i => z.eta x i k)
    (fun c hc => ((hC.cl1 X M z).2.2.2.2.2.2.2.2 x hx).2.2.1 c hc k) fun j => congrFun (congrFun h j) k) i)

theorem lr_etaAt_ne_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (XX : Finset z.G.CC) (hXX : z.Reps XX)
    (y : Fin (M.d + 1) → z.G.CC) :
    z.etaAt XX y ≠ 0 ↔ ∃ j k, z.G.frm (z.c j) (fun i => z.etaAt XX y i k) ≠ 0 := by
  classical
  refine ⟨fun h => by_contra fun hn => h (funext fun i => funext fun k => ?_), fun ⟨j, k, h⟩ h0 => h ?_⟩
  · refine congrFun (lr_span_zero_atEveryPrime hC M z (fun i => z.etaAt XX y i k) (fun c hc => ?_)
      fun j => by_contra fun h1 => hn ⟨j, k, h1⟩) i
    simp only [GF.frm, PtAtEveryPrime.etaAt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    have := ((hC.cl1 X M z).2.2.2.2.2.2.2.2 x (hXX.1 x (Finset.mem_filter.1 hx).1)).2.2.1 c hc k
    rw [← mul_zero (z.m x : z.G.CC), ← this, GF.frm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [GF.frm, h0]

theorem lr_filter_S_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hL : z.Level) (XX : Finset z.G.CC)
    (hXX : z.Reps XX) (w : z.G.CC → Fin (M.d + 1) → z.G.CC)
    (hw : ∀ x ∈ XX, z.E x = 0 ∨ (w x ≠ 0 ∧ ∃ ρ : z.G.CC, ρ ≠ 0 ∧ ∀ j k, z.E x j k = ρ * w x j * w x k))
    (y : Fin (M.d + 1) → z.G.CC) (j k : Fin (M.d + 1)) : open Classical in
    ∑ x ∈ XX.filter (fun x => z.BlockHasPointAt x y), (z.m x : z.G.CC) * z.E x j k =
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w y j k := by
  classical
  rw [Finset.sum_filter, lr_S]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := hL x (hXX.1 x hx)
  have h2 := lr_E_ne_atEveryPrime hC z x (hXX.1 x hx) h1
  obtain ⟨h3, ρ, h4, h5⟩ := (hw x hx).resolve_left h2
  have : z.BlockHasPointAt x y ↔ z.E x ≠ 0 ∧ ∃ c : z.G.CC, w x = c • y := by
    rw [PtAtEveryPrime.BlockHasPointAt, ← lr_abs_at ρ h4 _ h3]
    simp only [h5]
    exact and_congr_left' ⟨fun _ => h2, fun _ => h1⟩
  exact if_congr this rfl rfl

theorem lr_frm_S_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hL : z.Level) (XX : Finset z.G.CC)
    (hXX : z.Reps XX) (w : z.G.CC → Fin (M.d + 1) → z.G.CC)
    (hw : ∀ x ∈ XX, z.E x = 0 ∨ (w x ≠ 0 ∧ ∃ ρ : z.G.CC, ρ ≠ 0 ∧ ∀ j k, z.E x j k = ρ * w x j * w x k))
    (XX' : Finset z.G.CC) (hXX' : z.Reps XX') (y : Fin (M.d + 1) → z.G.CC) (j k : Fin (M.d + 1)) :
    z.G.frm (z.c j) (fun i => z.etaAt XX' y i k) = lr_S XX (fun x => (z.m x : z.G.CC)) z.E w y j k := by
  rw [etaAt_eq_of_reps₂_atEveryPrime hC.cl1 z hXX' hXX y, lr_frm_etaAt_atEveryPrime, lr_filter_S_atEveryPrime hC z hL XX hXX w hw]

theorem visible_iff_ne_zero_and_sum_ne_zero₂_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (hL : z.Level) (XX : Finset z.G.CC)
    (hXX : z.Reps XX) (w : z.G.CC → Fin (M.d + 1) → z.G.CC)
    (hw : ∀ x ∈ XX, z.E x = 0 ∨ (w x ≠ 0 ∧ ∃ ρ : z.G.CC, ρ ≠ 0 ∧ ∀ j k, z.E x j k = ρ * w x j * w x k))
    (y : Fin (M.d + 1) → z.G.CC) :
    z.IsVisiblePoint₂ y ↔ y ≠ 0 ∧ lr_S XX (fun x => (z.m x : z.G.CC)) z.E w y ≠ 0 := by
  refine and_congr_right fun _ => ⟨fun ⟨XX', h1, h2⟩ h0 => ?_, fun h => ⟨XX, hXX, ?_⟩⟩
  · obtain ⟨j, k, h3⟩ := (lr_etaAt_ne_atEveryPrime hC z XX' h1 y).1 h2
    exact h3 (by rw [lr_frm_S_atEveryPrime hC z hL XX hXX w hw XX' h1, h0]; rfl)
  · refine (lr_etaAt_ne_atEveryPrime hC z XX hXX y).2 (by_contra fun hn => h (funext fun j => funext fun k => ?_))
    rw [← lr_frm_S_atEveryPrime hC z hL XX hXX w hw XX hXX]
    exact by_contra fun h1 => hn ⟨j, k, h1⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.PointsSpecialisationsForms.Lr

end
