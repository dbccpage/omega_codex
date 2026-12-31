import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.CoordinateFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.Pigeonhole

namespace AbsoluteGrothendieck.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY
noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : Ctx p} {A : Arith X}

variable {M M' : Mod X}

def scalingFactorImage {n : ℕ} (G : GaussField₂ p n) (J : Set (Fin n)) (N : ℕ) (l : Fin n) : G.CC :=
  G.io (algebraMap (Qb p) ℂ_[p] (scaledLatticeFactor p J N l))

theorem scalingFactorImage_eq_one_of_mem {n : ℕ} (G : GaussField₂ p n) {J : Set (Fin n)} (N : ℕ) {l : Fin n} (hl : l ∈ J) : scalingFactorImage G J N l = 1 := by
  simp [scalingFactorImage, scaledLatticeFactor, hl]

theorem scaleFactor_of_not_mem {n : ℕ} (G : GaussField₂ p n) {J : Set (Fin n)} (N : ℕ) {l : Fin n} (hl : l ∉ J) :
    scalingFactorImage G J N l = (p : G.CC) ^ N := by
  simp [scalingFactorImage, scaledLatticeFactor, hl]

open Classical in
theorem tendsto_scalingFactorImage {n : ℕ} (G : GaussField₂ p n) (J : Set (Fin n)) (l : Fin n) :
    Tendsto (fun N => scalingFactorImage G J N l) atTop (𝓝 (if l ∈ J then 1 else 0)) := by
  by_cases hl : l ∈ J
  · simp only [scalingFactorImage_eq_one_of_mem G _ hl, if_pos hl]
    exact tendsto_const_nhds
  · simp only [scaleFactor_of_not_mem G _ hl, if_neg hl]
    refine tendsto_pow_atTop_nhds_zero_of_norm_lt_one ?_
    rw [G.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem omZ_comp_step_embedding (h : In p) (T : Pre A) {z : Pt M} {z' : Pt M'} (s : Step z z') (hz : z.Alg A) (hz' : z'.Alg A)
    {g : Fin (M'.d + 1) → T.KK} (hg : OmZ T.toPre0 z' g) : OmZ T.toPre0 z fun j => g (s.ι j) := fun j => by
  have hle : M'.V ≤ M.V := fun v hv => ((s.hV v).mp hv).1
  obtain ⟨g0, h0⟩ := exists_characterDifferential h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 j)
  have h1 := (characterDifferential_restrict h.h.gal h.h.om T M.ex.1 ((h.span X A M z hz).1 j) h0 M'.ex.1 hle).2
  have h2 : T.IsFormOfHomomorphism M'.V (fun v => form (z'.c (s.ι j)) (M'.ab v)) g0 :=
    characterDifferential_congr _ h1 fun v hv => by rw [s.hc, s.hπ v hv]
  have h3 := characterDifferential_unique h.h.gal h.h.om T M'.ex.1 ((h.span X A M' z' hz').1 (s.ι j)) h2 (hg (s.ι j))
  show T.IsFormOfHomomorphism M.V _ (g (s.ι j))
  rw [← h3]
  exact h0

theorem scaled_point_coordinate_eq_div_sum (h : In p) (T : Pre A) {z : Pt M} {z' : Pt M'} (s : Step z z') (hz' : z'.Alg A)
    {g : Fin (M'.d + 1) → T.KK} (hg : OmZ T.toPre0 z' g) (hne : ∃ j, g (s.ι j) ≠ 0) {N : ℕ}
    {io : T.KK →+* z'.G.CC} {q : z'.G.De → X.F} (hq : IsPt T.toPre0 M'.V z'.G io q)
    (h0 : ∀ k, ∑ j, z'.G.θ j * Ept (on z' (s.pt N)) q j k = 0) :
    ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io (g l)) = 0 ∧
    ∀ Dx : Derivation (Qb p) T.KK T.KK, Dx T.x = 1 →
      ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io (Dx (g l))) ≠ 0 ∧
      ∀ j k, Ept (on z' (s.pt N)) q (s.ι j) (s.ι k) = -(io (g (s.ι j)) * io (g (s.ι k))) /
        ∑ l, z'.G.θ l * (scalingFactorImage z'.G (Set.range s.ι) N l * io (Dx (g l))) := by
  set J := Set.range s.ι
  have hsc : OmZ T.toPre0 (on z' (s.pt N)) fun l => algebraMap (Qb p) T.KK (scaledLatticeFactor p J N l) * g l :=
    pointDifferentials_scale h.h.gal h.h.om T z' (h.span X A M' z' hz').1 hg J N
  have hal : (on z' (s.pt N)).Alg A := alg_scale z' J N hz'
  obtain ⟨h1, h2⟩ := (pointFormValueAtZero_of_hypotheses h X A T M').2 (on z' (s.pt N)) _ io q hal hsc hq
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
