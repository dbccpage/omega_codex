import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspCount.ResidueRelations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.Places
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.Statement


namespace AbsoluteGrothendieck.W83.C2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem c2_lin_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (hz : z.Alg A) (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) (a : Fin (M.d + 1) → Qb p)
    (s : Finset (Fin (M.d + 1))) :
    (fun v => ∑ j ∈ s, algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A M.V ∧
      T.IsFormOfHomomorphism M.V (fun v => ∑ j ∈ s, algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v))
        (∑ j ∈ s, algebraMap (Qb p) T.KK (a j) * g j) := by
  classical
  have hV := M.ex.1
  have := (h.w.gal X A T.toPre0AtEveryPrime M.V hV).1
  have hO := (h.w.om X A T M.V hV).1
  have hsp := (algebraicFormsSpan_holds₉_atEveryPrime p h.w X A M z hz).1
  have hlin : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A M.V, ∀ gg, T.IsFormOfHomomorphism M.V w gg → ∀ w' ∈ WeightOneHomomorphismsAtEveryPrime A M.V, ∀ g', T.IsFormOfHomomorphism M.V w' g' →
      ∀ s : Qb p, (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) ∈ WeightOneHomomorphismsAtEveryPrime A M.V ∧
        T.IsFormOfHomomorphism M.V (fun v => w v + algebraMap (Qb p) ℂ_[p] s * w' v) (gg + algebraMap (Qb p) T.KK s * g') :=
    fun w hw gg hgg => ((hO w hw).2 gg hgg).2.2.2.1
  induction s using Finset.induction_on with
  | empty =>
    have h0 := hlin _ (hsp 0) _ (hg 0) _ (hsp 0) _ (hg 0) (-1)
    have e1 : (fun v => form (z.c 0) (M.ab v) + algebraMap (Qb p) ℂ_[p] (-1) * form (z.c 0) (M.ab v)) =
        fun v => ∑ j ∈ (∅ : Finset (Fin (M.d + 1))), algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v) := by
      funext v; simp
    have e2 : g 0 + algebraMap (Qb p) T.KK (-1) * g 0 =
        ∑ j ∈ (∅ : Finset (Fin (M.d + 1))), algebraMap (Qb p) T.KK (a j) * g j := by simp
    rw [e1, e2] at h0
    exact h0
  | insert j s hj ih =>
    have h1 := hlin _ ih.1 _ ih.2 _ (hsp j) _ (hg j) (a j)
    have e1 : (fun v => ∑ i ∈ insert j s, algebraMap (Qb p) ℂ_[p] (a i) * form (z.c i) (M.ab v)) =
        fun v => (∑ i ∈ s, algebraMap (Qb p) ℂ_[p] (a i) * form (z.c i) (M.ab v)) +
          algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v) := by
      funext v; rw [Finset.sum_insert hj, add_comm]
    have e2 : ∑ i ∈ insert j s, algebraMap (Qb p) T.KK (a i) * g i =
        (∑ i ∈ s, algebraMap (Qb p) T.KK (a i) * g i) + algebraMap (Qb p) T.KK (a j) * g j := by
      rw [Finset.sum_insert hj, add_comm]
    rw [e1, e2]
    exact h1

theorem c2_res_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (hF : T.Full) (hz : z.Alg A) (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g)
    (a : Fin (M.d + 1) → Qb p) (ha : ∑ j, a j • g j = 0) {y : X.F} (hyV : y ∈ M.V) (hyC : y ∈ Cusp X.x) :
    ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab y) = 0 := by
  have hV := M.ex.1
  have := (h.w.gal X A T.toPre0AtEveryPrime M.V hV).1
  obtain ⟨hW, hOm⟩ := c2_lin_atEveryPrime h T z g hz hg a Finset.univ
  have ha' : ∑ j, algebraMap (Qb p) T.KK (a j) * g j = 0 := by simpa [Algebra.smul_def] using ha
  rw [ha'] at hOm
  obtain ⟨c, t, hy⟩ := hyC
  obtain ⟨O, hO⟩ := (hF.2.2.1 c t).exists
  obtain ⟨ν, hν, -⟩ := ((h.w.gal X A T.toPre0AtEveryPrime M.V hV).2.2.2.2.2.1 O).2
  obtain ⟨g0, hg0, hres⟩ := (((h.w.om X A T M.V hV).1 _ hW).2 0 hOm).2.1
  have hg00 : g0 = 0 := Subtype.ext (by simpa using hg0)
  have hWν := (hres (GA.fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime M.V O) O ν rfl hν).2
  have hr0 : placeResidue (GA.fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime M.V O) g0 = 0 := by
    rw [hg00]; simpa using resF_smul_eq (GA.fixedFieldPlaceAtEveryPrime T.toPre0AtEveryPrime M.V O) (0 : Qb p) (0 : T.M M.V)
  rw [hr0, map_zero] at hWν
  have hνV : ν ∈ M.V := ((hν.1 ν).mp (CoordinateOnTheLine.self_mem_cyc₅ ν)).1
  have hyν : y ∈ Cyc ν := (hν.1 y).mpr ⟨hyV, (hO y).mpr hy⟩
  exact c2_cyc hV _ hW.1 hW.2.1 hνV hWν.symm hyν

end

end AbsoluteGrothendieck.W83.C2
