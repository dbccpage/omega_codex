import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.WeightOneForm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowersToLine.FormPullback


section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem frm_antitone₂_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.Frm V ⊆ T.Frm N := by
  rintro g ⟨w, hw, h⟩
  exact ⟨w, (Om_restrict_subgroup_atEveryPrime hg ho T hV hw h hN hle).1, (Om_restrict_subgroup_atEveryPrime hg ho T hV hw h hN hle).2⟩

theorem formPullback_antitone_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) {V N : Subgroup X.F}
    (hV : IsOpen (V : Set X.F)) (hN : IsOpen (N : Set X.F)) (hle : N ≤ V) : T.KY V ≤ T.KY N := by
  refine IntermediateField.adjoin.mono _ _ _ ?_
  rintro z ⟨g, hg1, g', hg2, rfl⟩
  exact ⟨g, frm_antitone₂_atEveryPrime hg ho T hV hN hle hg1, g', frm_antitone₂_atEveryPrime hg ho T hV hN hle hg2, rfl⟩

theorem tower_x_ne_algebraMap₂_atEveryPrime (T : Pre0AtEveryPrime A) (s : Qb p) : T.x ≠ algebraMap (Qb p) T.KK s := by
  intro h
  rw [Pre0AtEveryPrime.x, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK] at h
  have h2 := (algebraMap (RatFunc (Qb p)) T.KK).injective h
  have h3 := congrArg RatFunc.intDegree h2
  rw [RatFunc.intDegree_X, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at h3
  exact one_ne_zero h3

theorem formPullback_eq_bot_of_not_two_atEveryPrime (T : Pre0AtEveryPrime A) {N : Subgroup X.F} (hn : ¬ TwoAtEveryPrime T N) : T.KY N = ⊥ := by
  refine le_bot_iff.mp (IntermediateField.adjoin_le_iff.mpr ?_)
  rintro z ⟨g, hg1, g', hg2, rfl⟩
  by_cases h0 : g' = 0
  · rw [h0, div_zero]; exact (⊥ : IntermediateField (Qb p) T.KK).zero_mem
  · have hd : ¬ LinearIndependent (Qb p) ![g, g'] := fun hi => hn ⟨g, hg1, g', hg2, hi⟩
    rw [LinearIndependent.pair_iff] at hd
    push Not at hd
    obtain ⟨s, t, hst, hne⟩ := hd
    have hs : s ≠ 0 := by
      intro hs0
      rw [hs0, zero_smul, zero_add] at hst
      exact hne hs0 ((smul_eq_zero.mp hst).resolve_right h0)
    have hg : g = algebraMap (Qb p) T.KK (-(t / s)) * g' := by
      have : s • g = -(t • g') := eq_neg_of_add_eq_zero_left hst
      rw [Algebra.smul_def, Algebra.smul_def] at this
      have hs' : algebraMap (Qb p) T.KK s ≠ 0 := (map_ne_zero _).mpr hs
      rw [map_neg, map_div₀, neg_mul, div_mul_eq_mul_div, ← neg_div, ← this, mul_div_cancel_left₀ _ hs']
    rw [hg, mul_div_assoc, div_self h0, mul_one]
    exact IntermediateField.algebraMap_mem _ _

theorem exists_two_forms_of_small_level_atEveryPrime (hg : CrossedProductTowers.GaloisTheoryStatementAtEveryPrime p) (ho : DifferentialOfCharacterAtEveryPrime p) (T : PreAtEveryPrime A) (hT : T.Tower) :
    ∃ V0 : Subgroup X.F, IsOpen (V0 : Set X.F) ∧
      ∀ N : Subgroup X.F, IsOpen (N : Set X.F) → N ≤ V0 → TwoAtEveryPrime T.toPre0AtEveryPrime N := by
  obtain ⟨V0, hV0, hx⟩ := hT T.x
  refine ⟨V0, hV0, fun N hN hle => ?_⟩
  by_contra hn
  have h1 := formPullback_antitone_atEveryPrime hg ho T hV0 hN hle hx
  rw [formPullback_eq_bot_of_not_two_atEveryPrime T.toPre0AtEveryPrime hn, IntermediateField.mem_bot] at h1
  obtain ⟨s, hs⟩ := h1
  exact tower_x_ne_algebraMap₂_atEveryPrime T.toPre0AtEveryPrime s hs.symm

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_eq_form_of_mem_WK_atEveryPrime (h : InAtEveryPrime p) (hSp : AlgebraicFormsSpanAtEveryPrime p) (M : ModAtEveryPrime X) (hfull : M.IsFull) {w : X.F → ℂ_[p]}
    (hw : w ∈ WeightOneHoms₄AtEveryPrime A M.V) : ∃ c : Fin M.h → ℂ_[p], ∀ v ∈ M.V, w v = form c (M.ab v) := by
  obtain ⟨z, hz⟩ := ((h.ex.2.2.2 X).2.2 M).2.2.1 A hfull
  obtain ⟨a, ha⟩ := (hSp X A M z hz).2 w hw (Or.inl hfull)
  refine ⟨fun i => ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * z.c j i, fun v hv => ?_⟩
  rw [form_linearCombination, ha v hv]

theorem pullback_mul_deriv_eq_of_same_class_atEveryPrime (h : InAtEveryPrime p) (hSp : AlgebraicFormsSpanAtEveryPrime p) (M : ModAtEveryPrime X) (hfull : M.IsFull) {n : ℕ} (G : GaussField₂ p n)
    (T T' : PreAtEveryPrime A) (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (q q' : G.De → X.F)
    (hP : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) (hP' : IsPtAtEveryPrime T'.toPre0AtEveryPrime M.V G io' q')
    (hE : G.hy (fun δ => M.ab (q δ)) = G.hy (fun δ => M.ab (q' δ)))
    (L : Subfield G.CC) (x0 : G.CC) (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    (D : Fin n → G.CC → G.CC) (hx : io T.x ∈ L) (hx' : io' T'.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A M.V) {g : T.KK} {g' : T'.KK} (hg : T.IsDifferentialFormOf₂ M.V w g)
    (hg' : T'.IsDifferentialFormOf₂ M.V w g') (k : Fin n) : io g * D k (io T.x) = io' g' * D k (io' T'.x) := by
  have hMV : IsOpen (M.V : Set X.F) := M.ex.1
  obtain ⟨c, hc⟩ := exists_eq_form_of_mem_WK_atEveryPrime h hSp M hfull hw
  haveI := (h.gal X A T.toPre0AtEveryPrime M.V hMV).1
  have d1 := (((h.om X A T M.V hMV).1 w hw).2 g hg).1 M.h c M.ab (forall_isHom_ab_atEveryPrime M) hc
    n G io q L x0 F hL D hP.1 hP.2.1 hx hD hP.2.2.2
  haveI := (h.gal X A T'.toPre0AtEveryPrime M.V hMV).1
  have d2 := (((h.om X A T' M.V hMV).1 w hw).2 g' hg').1 M.h c M.ab (forall_isHom_ab_atEveryPrime M) hc
    n G io' q' L x0 F hL D hP'.1 hP'.2.1 hx' hD hP'.2.2.2
  have e1 := d1.2 k
  have e2 := d2.2 k
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, map_one, one_mul] at e1 e2
  rw [← e1, ← e2, hE]

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem embedding_aeval_eq_eval₂_atEveryPrime (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₄AtEveryPrime T G io) {m : ℕ}
    (g : Fin m → T.KK) (f : MvPolynomial (Fin m) (Qb p)) :
    io (MvPolynomial.aeval g f) =
      MvPolynomial.eval₂ (G.io.comp (algebraMap (Qb p) ℂ_[p])) (fun j => io (g j)) f := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
  congr 1
  exact RingHom.ext fun s => hio s

theorem same_curve_of_proportional_atEveryPrime (T T' : Pre0AtEveryPrime A) (V : Subgroup X.F) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (io' : T'.KK →+* G.CC) (hio : IsEmbeddingOverAlgClosure₄AtEveryPrime T G io) (hio' : IsEmbeddingOverAlgClosure₄AtEveryPrime T' G io') (α β : G.CC) (hα : α ≠ 0) (hβ : β ≠ 0)
    (h : ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHoms₄AtEveryPrime A V → T.IsDifferentialFormOf₂ V w g → T'.IsDifferentialFormOf₂ V w g' →
      io g * α = io' g' * β) : T.SameImageCurve T' V := by
  intro m w g g' hj k f hf
  have key : α ^ k * io (MvPolynomial.aeval g f) = β ^ k * io' (MvPolynomial.aeval g' f) := by
    rw [embedding_aeval_eq_eval₂_atEveryPrime T G io hio, embedding_aeval_eq_eval₂_atEveryPrime T' G io' hio', ← eval2_const_mul_of_isHomogeneous _ hf, ← eval2_const_mul_of_isHomogeneous _ hf]
    congr 1
    funext j
    rw [mul_comm α, mul_comm β]
    exact h _ _ _ (hj j).1 (hj j).2.1 (hj j).2.2
  constructor
  · intro h0
    rw [h0, map_zero, mul_zero] at key
    exact (map_eq_zero io').mp ((mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hβ))
  · intro h0
    rw [h0, map_zero, mul_zero] at key
    exact (map_eq_zero io).mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero _ hα))

theorem exists_common_factors_of_same_class_atEveryPrime (h : InAtEveryPrime p) (hSp : AlgebraicFormsSpanAtEveryPrime p) (hFL : FiniteSetInFiniteExtension p) (M : ModAtEveryPrime X) (hfull : M.IsFull) {n : ℕ}
    (G : GaussField₂ p n) (T T' : PreAtEveryPrime A) (io : T.KK →+* G.CC) (io' : T'.KK →+* G.CC) (q q' : G.De → X.F)
    (hP : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) (hP' : IsPtAtEveryPrime T'.toPre0AtEveryPrime M.V G io' q')
    (hE : G.hy (fun δ => M.ab (q δ)) = G.hy (fun δ => M.ab (q' δ))) :
    ∃ α β : G.CC, α ≠ 0 ∧ ∀ (w : X.F → ℂ_[p]) (g : T.KK) (g' : T'.KK), w ∈ WeightOneHoms₄AtEveryPrime A M.V → T.IsDifferentialFormOf₂ M.V w g →
      T'.IsDifferentialFormOf₂ M.V w g' → io g * α = io' g' * β := by
  classical
  obtain ⟨L, x0, F, hL, D, hsub, hD, -, hnz⟩ := hFL n G {io T.x, io' T'.x} (by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hP.2.2.1
    · rw [Finset.mem_singleton.mp hs]; exact hP'.2.2.1)
  have hx : io T.x ∈ L := hsub _ (Finset.mem_insert_self _ _)
  have hx' : io' T'.x ∈ L := hsub _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨k, hk⟩ := hnz _ hx hP.2.1
  exact ⟨_, _, hk, fun w g g' hw hg hg' =>
    pullback_mul_deriv_eq_of_same_class_atEveryPrime h hSp M hfull G T T' io io' q q' hP hP' hE L x0 F hL D hx hx' hD hw hg hg' k⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem WK_apply_conj_atEveryPrime {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHoms₄AtEveryPrime A V) {v z : X.F} (hv : v ∈ V)
    (hz : z ∈ V) : w (v * z * v⁻¹) = w z := by
  have h1 := hw.2.1
  rw [h1 _ (V.mul_mem hv hz) _ (V.inv_mem hv), h1 _ hv _ hz, CU.additiveOn_apply_inv h1 hv]
  ring

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem valuation_lt_one_iff_of_comap₃_atEveryPrime (T : Pre0AtEveryPrime A) {V : Subgroup X.F} {O : Place (Qb p) T.KK} {b : Place (Qb p) (T.M V)}
    (hb : O.1.comap (algebraMap (T.M V) T.KK) = b.1) (a : T.M V) :
    b.1.valuation a < 1 ↔ O.1.valuation (a : T.KK) < 1 := by
  rw [valuation_lt_one_iff_eq_zero_or_inv_notMem₅, valuation_lt_one_iff_eq_zero_or_inv_notMem₅, ← hb, ValuationSubring.mem_comap]
  have e1 : algebraMap (T.M V) T.KK a⁻¹ = (a : T.KK)⁻¹ := by
    rw [map_inv₀]
    rfl
  rw [e1]
  constructor
  · rintro (h0 | h0)
    · left; rw [h0]; rfl
    · right; exact h0
  · rintro (h0 | h0)
    · left; exact Subtype.ext h0
    · right; exact h0

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem coe_algebraMap_M_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (r : Qb p) :
    ((algebraMap (Qb p) (T.M V) r : T.M V) : T.KK) = algebraMap (Qb p) T.KK r := by
  first
  | rfl
  | exact (IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK r).symm
  | exact (IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK r)

end

end AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.S8

end
