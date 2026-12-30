import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.MultiplicityOne.Main

namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {A : Arith X} {M M' : Mod X}

theorem fs_le {z : Pt M} {z' : Pt M'} (s : Step z z') : M'.V ≤ M.V := fun v hv => ((s.hV v).mp hv).1

theorem fs_conj {z : Pt M} {z' : Pt M'} (s : Step z z') {v w : X.F} (hv : v ∈ M.V) (hw : w ∈ M'.V) :
    v * w * v⁻¹ ∈ M'.V := by
  obtain ⟨hwV, hwk⟩ := (s.hV w).mp hw
  have hvw : v * w ∈ M.V := M.V.mul_mem hv hwV
  refine (s.hV _).mpr ⟨M.V.mul_mem hvw (M.V.inv_mem hv), fun i => ?_⟩
  rw [(ab_mul_and_continuousOn M).1 _ hvw _ (M.V.inv_mem hv), (ab_mul_and_continuousOn M).1 _ hv _ hwV, ab_inv₂ M hv]
  have e : (M.ab v + M.ab w + -M.ab v) i = M.ab w i := by
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  rw [e]
  exact hwk i

theorem action_mem_fixedField_of_step (T : Pre0 A) (hE : T.E = ⊤) {z : Pt M} {z' : Pt M'} (s : Step z z') {v : X.F} (hv : v ∈ M.V)
    {a : T.KK} (ha : a ∈ T.M M'.V) : LN.lnA T hE v a ∈ T.M M'.V := by
  rw [LN.mem_fixedField_iff_lineAction T hE] at ha ⊢
  intro d hd
  have h1 := ha _ (fs_conj s (M.V.inv_mem hv) hd)
  calc LN.lnA T hE d (LN.lnA T hE v a) = LN.lnA T hE (d * v) a := (LN.lineAction_mul T hE _ _ _).symm
    _ = LN.lnA T hE (v * (v⁻¹ * d * v⁻¹⁻¹)) a := by congr 2; group
    _ = LN.lnA T hE v a := by rw [LN.lineAction_mul, h1]

theorem form_scaled_point_eq_mul (h : TowerFormsPoints.In p) (T : Pre A) {z' : Pt M'} (J : Set (Fin (M'.d + 1))) (N : ℕ)
    (hz : (z'.scale J N).Alg A) {g0 : Fin (M'.d + 1) → T.KK} (hg0 : OmZ T.toPre0 z' g0)
    {g1 : Fin (M'.d + 1) → T.KK} (hg1 : OmZ T.toPre0 (z'.scale J N) g1)
    (hw : ∀ l, (fun v => form (z'.c l) (M'.ab v)) ∈ WeightOneHomomorphisms A M'.V) (l : Fin (M'.d + 1)) :
    g1 l = algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g0 l :=
  characterDifferential_unique h.gal h.om T M'.ex.1 ((algebraicFormsSpan_holds₉ p h X A M' _ hz).1 l) (hg1 l)
    (pointDifferentials_scale h.gal h.om T z' hw hg0 J N l)

theorem restricted_form_eq (h : TowerFormsPoints.In p) (T : Pre A) {z : Pt M} {z' : Pt M'} (s : Step z z') (hz : z.Alg A)
    {g : Fin (M.d + 1) → T.KK} (hg : OmZ T.toPre0 z g) {g0 : Fin (M'.d + 1) → T.KK} (hg0 : OmZ T.toPre0 z' g0)
    (j : Fin (M.d + 1)) : g0 (s.ι j) = g j := by
  have hw := (algebraicFormsSpan_holds₉ p h X A M z hz).1 j
  obtain ⟨hw', hg'⟩ := characterDifferential_restrict h.gal h.om T M.ex.1 hw (hg j) M'.ex.1 (fs_le s)
  refine characterDifferential_unique h.gal h.om T M'.ex.1 hw' (characterDifferential_congr T.toPre0 (hg0 (s.ι j)) fun v hv => ?_) hg'
  show form (z'.c (s.ι j)) (M'.ab v) = form (z.c j) (M.ab v)
  rw [s.hc, ← s.hπ v hv]

end
end AbsoluteGrothendieck.W83.FirstPointClasses
