import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.RestrictedForms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.ProjectiveLine.Embedding
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem fs_le_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') : M'.V ≤ M.V := fun v hv => ((s.hV v).mp hv).1

theorem fs_conj_atEveryPrime {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M'.V) :
    v * w * v⁻¹ ∈ M'.V := by
  obtain ⟨hwV, hwk⟩ := (s.hV w).mp hw
  have hvw : v * w ∈ M.V := M.V.mul_mem hv hwV
  refine (s.hV _).mpr ⟨M.V.mul_mem hvw (M.V.inv_mem hv), fun i => ?_⟩
  rw [(ab_mul_and_continuousOn_atEveryPrime M).1 _ hvw _ (M.V.inv_mem hv), (ab_mul_and_continuousOn_atEveryPrime M).1 _ hv _ hwV, ab_inv₂_atEveryPrime M hv]
  have e : (M.ab v + M.ab w + -M.ab v) i = M.ab w i := by
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [e]
  exact hwk i

theorem action_mem_fixedField_of_step_atEveryPrime (T : Pre0AtEveryPrime A) (hE : T.E = ⊤) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') {v : X.F} (hv : v ∈ M.V)
    {a : T.KK} (ha : a ∈ T.M M'.V) : LN.lnAAtEveryPrime T hE v a ∈ T.M M'.V := by
  rw [LN.mem_fixedField_iff_lineAction_atEveryPrime T hE] at ha ⊢
  intro d hd
  have h1 := ha _ (fs_conj_atEveryPrime s (M.V.inv_mem hv) hd)
  calc LN.lnAAtEveryPrime T hE d (LN.lnAAtEveryPrime T hE v a) = LN.lnAAtEveryPrime T hE (d * v) a := (LN.lineAction_mul_atEveryPrime T hE _ _ _).symm
    _ = LN.lnAAtEveryPrime T hE (v * (v⁻¹ * d * v⁻¹⁻¹)) a := by congr 2; group
    _ = LN.lnAAtEveryPrime T hE v a := by rw [LN.lineAction_mul_atEveryPrime, h1]

theorem form_scaled_point_eq_mul_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) {z' : PtAtEveryPrime M'} (J : Set (Fin (M'.d + 1))) (N : ℕ)
    (hz : (z'.scale J N).Alg A) {g0 : Fin (M'.d + 1) → T.KK} (hg0 : OmZAtEveryPrime T.toPre0AtEveryPrime z' g0)
    {g1 : Fin (M'.d + 1) → T.KK} (hg1 : OmZAtEveryPrime T.toPre0AtEveryPrime (z'.scale J N) g1)
    (hw : ∀ l, (fun v => form (z'.c l) (M'.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M'.V) (l : Fin (M'.d + 1)) :
    g1 l = algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g0 l :=
  characterDifferential_unique_atEveryPrime h.gal h.om T M'.ex.1 ((algebraicFormsSpan_holds₉_atEveryPrime p h X A M' _ hz).1 l) (hg1 l)
    (pointDifferentials_scale_atEveryPrime h.gal h.om T z' hw hg0 J N l)

theorem restricted_form_eq_atEveryPrime (h : TowerFormsPoints.InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hz : z.Alg A)
    {g : Fin (M.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) {g0 : Fin (M'.d + 1) → T.KK} (hg0 : OmZAtEveryPrime T.toPre0AtEveryPrime z' g0)
    (j : Fin (M.d + 1)) : g0 (s.ι j) = g j := by
  have hw := (algebraicFormsSpan_holds₉_atEveryPrime p h X A M z hz).1 j
  obtain ⟨hw', hg'⟩ := characterDifferential_restrict_atEveryPrime h.gal h.om T M.ex.1 hw (hg j) M'.ex.1 (fs_le_atEveryPrime s)
  refine characterDifferential_unique_atEveryPrime h.gal h.om T M'.ex.1 hw' (characterDifferential_congr_atEveryPrime T.toPre0AtEveryPrime (hg0 (s.ι j)) fun v hv => ?_) hg'
  show form (z'.c (s.ι j)) (M'.ab v) = form (z.c j) (M.ab v)
  rw [s.hc, ← s.hπ v hv]

end

end AbsoluteGrothendieck.W83.FirstPointClasses
