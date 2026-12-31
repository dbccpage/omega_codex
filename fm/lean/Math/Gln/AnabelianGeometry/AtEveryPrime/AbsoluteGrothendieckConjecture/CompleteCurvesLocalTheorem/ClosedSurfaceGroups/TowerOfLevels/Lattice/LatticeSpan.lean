import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Lattice.LatticeSpan
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isHom_ab_coord₆_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (i : Fin M.h) : IsHom p M.V (fun y => M.ab y i) := by
  obtain ⟨act, -, -, -, hP, -⟩ := (exists_pair_foxDerivationMatrix₂_atEveryPrime M).2.2
  exact hP.2.2.1 i

theorem exists_mem_ab_eq₂_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (a : Fin M.h → ℤ_[p]) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨act, -, -, -, hP, -⟩ := (exists_pair_foxDerivationMatrix₂_atEveryPrime M).2.2
  exact hP.2.2.2.1 a

theorem ab_mul_of_mem₃_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {x y : X.F} (hx : x ∈ M.V) (hy : y ∈ M.V) :
    M.ab (x * y) = M.ab x + M.ab y := funext fun i => (isHom_ab_coord₆_atEveryPrime M i).2 x hx y hy

theorem additive_factor_through_ab_form_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {w : X.F → ℂ_[p]} (hwc : ContinuousOn w M.V)
    (hwa : ∀ v ∈ M.V, ∀ v' ∈ M.V, w (v * v') = w v + w v') (h0 : ∀ v ∈ M.V, M.ab v = 0 → w v = 0) :
    ∃ c : Fin M.h → ℂ_[p], ∀ v ∈ M.V, w v = form c (M.ab v) := by
  classical
  have hV : IsOpen (M.V : Set X.F) := (exists_pair_foxDerivationMatrix₂_atEveryPrime M).1
  have hP : ProP p X.F := X.hyp.1.2.2.1
  choose vi hvi habi using fun i : Fin M.h => exists_mem_ab_eq₂_atEveryPrime M (Pi.single i 1)
  choose E hEc hE1 _ using fun i => AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p hP (vi i)
  have hEV : ∀ i u, E i u ∈ M.V := fun i u => cyc_le_of_isOpen_of_mem hV (hvi i) (by
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p (E i) (hEc i) u; rwa [hE1] at this)
  refine ⟨fun i => w (vi i), ?_⟩
  have key : ∀ s : Finset (Fin M.h), ∀ v ∈ M.V, (∀ i ∉ s, M.ab v i = 0) →
      w v = form (fun i => w (vi i)) (M.ab v) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro v hv hz
      have : M.ab v = 0 := funext fun i => hz i (by simp)
      rw [h0 v hv this, this]; simp [form]
    · intro i s his ih v hv hz
      have hxV : E i (Multiplicative.ofAdd (M.ab v i)) ∈ M.V := hEV i _
      have habx : M.ab (E i (Multiplicative.ofAdd (M.ab v i))) = M.ab v i • Pi.single i 1 := by
        funext j
        have := AbsoluteGrothendieck.CrossedHomProP.Lift.padicHomOn_padic_power p M.V (fun y => M.ab y j) (isHom_ab_coord₆_atEveryPrime M j) (E i) (hEc i) (hEV i) (M.ab v i)
        rw [this, hE1, habi]
        simp
      have hwx : w (E i (Multiplicative.ofAdd (M.ab v i))) = GaussFieldAbelConverse.zc p (M.ab v i) * w (vi i) := by
        have := additiveOn_apply_padicPower hV hwc hwa (E i) (hEc i) (by rw [hE1]; exact hvi i) (M.ab v i)
        rwa [hE1] at this
      have hy : v * (E i (Multiplicative.ofAdd (M.ab v i)))⁻¹ ∈ M.V := M.V.mul_mem hv (M.V.inv_mem hxV)
      have hab2 := ab_mul_of_mem₃_atEveryPrime M hy hxV
      rw [inv_mul_cancel_right] at hab2
      have hw2 := hwa _ hy _ hxV
      rw [inv_mul_cancel_right] at hw2
      have hyz : ∀ j ∉ s, M.ab (v * (E i (Multiplicative.ofAdd (M.ab v i)))⁻¹) j = 0 := by
        intro j hj
        have e : M.ab (v * (E i (Multiplicative.ofAdd (M.ab v i)))⁻¹) j =
            M.ab v j - M.ab (E i (Multiplicative.ofAdd (M.ab v i))) j := by
          rw [congrFun hab2 j, Pi.add_apply]; ring
        rw [e, habx]
        by_cases hji : j = i
        · subst hji; simp
        · have := hz j (by simp [hji, hj])
          simp [hji, this]
      have h1 := ih _ hy hyz
      have hf : form (fun i => w (vi i)) (M.ab (E i (Multiplicative.ofAdd (M.ab v i)))) =
          GaussFieldAbelConverse.zc p (M.ab v i) * w (vi i) := by
        rw [habx, form, Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [hw2, h1, hwx]
      conv_rhs => rw [hab2, form_add_right₂, hf]
  intro v hv
  exact key Finset.univ v hv (fun i hi => absurd (Finset.mem_univ i) hi)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints.CU

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eq_zero_of_sum_form_ab_eq_zero_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (d : Fin (M.d + 1) → ℂ_[p])
    (hd : ∀ v ∈ M.V, ∑ j, d j * form (z.c j) (M.ab v) = 0) : d = 0 := by
  classical
  have h1 : ∑ j, d j • z.c j = 0 := by
    funext i
    obtain ⟨v, hv, hab⟩ := exists_mem_ab_eq₂_atEveryPrime M (Pi.single i 1)
    have := hd v hv
    rw [hab] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  funext j
  exact Fintype.linearIndependent_iff.1 z.c_ind d h1 j

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TowerFormsPoints.CU

end
