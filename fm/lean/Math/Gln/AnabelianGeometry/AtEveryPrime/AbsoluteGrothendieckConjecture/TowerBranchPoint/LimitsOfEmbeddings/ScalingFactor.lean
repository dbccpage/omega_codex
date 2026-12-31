import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.ScalingFactor
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.CoordinateFormula


namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {M M' : ModAtEveryPrime X}

theorem omZ_comp_step_embedding_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hz : z.Alg A) (hz' : z'.Alg A)
    {g : Fin (M'.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) : OmZAtEveryPrime T.toPre0AtEveryPrime z fun j => g (s.ι j) := fun j => by
  have hle : M'.V ≤ M.V := fun v hv => ((s.hV v).mp hv).1
  obtain ⟨g0, h0⟩ := exists_characterDifferential_atEveryPrime h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 j)
  have h1 := (characterDifferential_restrict_atEveryPrime h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 j) h0 M'.ex.1 hle).2
  have h2 : T.IsFormOfHomomorphism M'.V (fun v => form (z'.c (s.ι j)) (M'.ab v)) g0 :=
    characterDifferential_congr_atEveryPrime _ h1 fun v hv => by rw [s.hc, s.hπ v hv]
  have h3 := characterDifferential_unique_atEveryPrime h.h.gal h.h.om T M'.ex.1 ((h.span X A M' z' hz').1 (s.ι j)) h2 (hg (s.ι j))
  show T.IsFormOfHomomorphism M.V _ (g (s.ι j))
  rw [← h3]
  exact h0

theorem scaled_point_coordinate_eq_div_sum_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z') (hz' : z'.Alg A)
    {g : Fin (M'.d + 1) → T.KK} (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z' g) (hne : ∃ j, g (s.ι j) ≠ 0) {N : ℕ}
    {io : T.KK →+* z'.G.CC} {q : z'.G.De → X.F} (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M'.V z'.G io q)
    (h0 : ∀ k, ∑ j, z'.G.θ j * EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) q j k = 0) :
    ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io (g l)) = 0 ∧
    ∀ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 →
      ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io (Dx (g l))) ≠ 0 ∧
      ∀ j k, EptAtEveryPrime (onAtEveryPrime z' (s.pt N)) q (s.ι j) (s.ι k) = -(io (g (s.ι j)) * io (g (s.ι k))) /
        ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io (Dx (g l))) := by
  set J := Set.range s.ι
  have hsc : OmZAtEveryPrime T.toPre0AtEveryPrime (onAtEveryPrime z' (s.pt N)) fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l :=
    pointDifferentials_scale_atEveryPrime h.h.gal h.h.om T z' (h.span X A M' z' hz').1 hg J N
  have hal : (onAtEveryPrime z' (s.pt N)).Alg A := alg_scale_atEveryPrime z' J N hz'
  obtain ⟨h1, h2⟩ := (pointFormValueAtZero_of_hypotheses_atEveryPrime h X A T M').2 (onAtEveryPrime z' (s.pt N)) _ io q hal hsc hq
  have hZ := h1.mpr h0
  have hexp : ∀ l (a : T.KK), io (algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * a) = scalingFactorImage z'.G J N l * io a :=
    fun l a => by rw [map_mul, hq.1]; rfl
  have hold : ∀ j, scaledLatticeFactor p J N (s.ι j) = 1 := fun j => if_pos ⟨j, rfl⟩
  have hgne : (fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l) ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    intro h3
    have h4 := congrFun h3 (s.ι j)
    simp only [Pi.zero_apply, hold, map_one, one_mul] at h4
    exact hj h4
  refine ⟨by simpa only [hexp] using hZ, fun Dx hDx => ?_⟩
  obtain ⟨-, h4⟩ := h2 hZ hgne
  obtain ⟨h5, h6⟩ := h4 Dx hDx
  have hD : ∀ l, io (Dx (algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l)) = scalingFactorImage z'.G J N l * io (Dx (g l)) := fun l => by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul, hexp]
  simp only [hD] at h5 h6
  refine ⟨h5, fun j k => ?_⟩
  rw [h6]
  simp only [hold, map_one, one_mul]

end

end AbsoluteGrothendieck.W82.Ff
