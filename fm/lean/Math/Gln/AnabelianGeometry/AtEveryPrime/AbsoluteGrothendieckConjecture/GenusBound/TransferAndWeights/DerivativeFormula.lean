import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.TransferAndWeights.DerivativeFormula
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement


namespace AbsoluteGrothendieck.W83.TransferAndWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_log_derivation_chain_rule_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p (n + 1))
    (io : T.KK →+* G.CC) (hOv : IsEmbeddingOverAlgClosure₃AtEveryPrime T G io) (hxC : io T.x ∉ G.C') (hAl : isAlgebraicOverSubfield G.FF (io T.x))
    (B : Finset T.KK) :
    ∃ (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
      (D : Fin (n + 1) → G.CC → G.CC), isLogDerivations (G.ext hL) D ∧ (∀ c, G.io c ∈ L) ∧ io T.x ∈ L ∧
      (∀ b ∈ B, io b ∈ L) ∧ (∃ k, D k (io T.x) ≠ 0) ∧
      ∀ (Dx : Derivation (Qb p) T.KK T.KK), Dx T.x = 1 → ∀ b, io b ∈ L → ∀ k,
        D k (io b) = io (Dx b) * D k (io T.x) := by
  obtain ⟨L0, x0, F0, hL0, D0, h1, hD0, hDer, -⟩ := finiteSetInFiniteExtension_holds_atEveryPrime p h.w _ G {io T.x} fun s hs => by
    rw [Finset.mem_singleton.mp hs]; exact hAl
  have hx0 : io T.x ∈ L0 := h1 _ (Finset.mem_singleton_self _)
  have hC0 : ∀ c, G.io c ∈ L0 := fun c => (hDer 0).2.1 ((G.memIffMemRangeEmbedding _).mpr ⟨c, rfl⟩)
  have hP := (h.w.pnt X A T).2 (n + 1) G io hOv hxC
  obtain ⟨L1, x1, F1, hL1, D1, hle, hB, hD1, -⟩ := (hP.2 L0 x0 F0 hL0 D0 hx0 hD0).2.1 B
  have hx1 : io T.x ∈ L1 := hle hx0
  have hP1 := hP.2 L1 x1 F1 hL1 D1 hx1 hD1
  exact ⟨L1, x1, F1, hL1, D1, hD1, fun c => hle (hC0 c), hx1, hB, hP1.1, hP1.2.2.2⟩

theorem matrix_entry_mul_theta_eq_neg_mul_deriv_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (B : Finset T.KK) (U : Subgroup (padicInertiaSubgroup p)) (io : T.KK →+* z.G.CC)
    (x : z.G.CC) (q : z.G.De → X.F) (hz : z.Alg A) (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (hC : IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime z B U io x q)
    {L : Subfield z.G.CC} {x0 : z.G.CC} {F : Polynomial z.G.CC} (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F)
    {D : Fin (M.d + 1) → z.G.CC → z.G.CC} (hD : isLogDerivations (z.G.ext hL) D) (hx : io T.x ∈ L)
    (j k : Fin (M.d + 1)) : z.E x j k * z.G.θ k = -(io (g j) * D k (io T.x)) := by
  have h1 := KY.pullback_form_mul_theta_eq_atEveryPrime h.w (algebraicFormsSpan_holds₉_atEveryPrime p h.w) T z hz hg z.G hC.2.1 hL hD hx j k
  have h3 : z.E x j k = - z.G.frm (z.c j) fun i => z.G.hy (fun δ => M.ab (q δ)) i k := by
    simp [PtAtEveryPrime.E, hC.2.2.1, GaussField₂.frm]
  rw [h3, neg_mul, h1]

end

end AbsoluteGrothendieck.W83.TransferAndWeights
