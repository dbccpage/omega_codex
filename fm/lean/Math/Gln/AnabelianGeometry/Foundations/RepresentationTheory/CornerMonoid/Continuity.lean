import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.SL2Surjective

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps Topology Filter

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la) [NeZero (qq X)] (j : Fin X.J)
  [hF : Fact (IsMinimalIdempotentFamily (JointWordImage H) (Slj X j) (MinRankIdempotent H j))]
  [hfin : ∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ)]

theorem cornerCoverMatrix_locallyConstant_mod_pow (a a' : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) (κ : ℕ)
    (hh : a.val κ = a'.val κ) :
    (CornerCoverMatrixHom H j a).map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})) =
      (CornerCoverMatrixHom H j a').map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})) := by
  rw [← cornerCoverMatrixHom_spec H j a κ, ← cornerCoverMatrixHom_spec H j a' κ]
  simp only [hh]

theorem cornerGroup_eventually_nhds_val_eq (κ : ℕ) (t : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) :
    ∀ᶠ t' in 𝓝 t, t'.val.val κ = t.val.val κ := by
  have ho : IsOpen ((fun a : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j) => a.val.val κ) ⁻¹'
      {t.val.val κ}) := (isOpen_discrete _).preimage (continuous_cornerGroup_apply κ)
  exact ho.mem_nhds rfl

theorem p_pow_dvd_sub_of_quotient_mk_eq {W : Subring (PadicAlgCl p)} (κ : ℕ) (x y : W)
    (h : Ideal.Quotient.mk (Ideal.span {(p : W) ^ κ}) x = Ideal.Quotient.mk (Ideal.span {(p : W) ^ κ}) y) :
    (p : W) ^ κ ∣ x - y := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  exact h

theorem continuous_cornerCoverMatrixHom_entry
    (hn : ∀ (κ : ℕ) (x : WittRingOfSource X om), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : WittRingOfSource X om) ^ κ ∣ x)
    (hnu : ¬ IsUnit (p : WittRingOfSource X om)) (i i' : Fin (IdempotentCoverRank H j)) :
    Continuous fun h : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j) =>
      CornerCoverMatrixHom H j (CornerGroupInclusion h) i i' := by
  refine continuous_of_eventually_p_pow_dvd_sub (TeichmullerWittSubring X.k om (qq X)) hn hnu _ fun κ t => ?_
  filter_upwards [cornerGroup_eventually_nhds_val_eq H j κ t] with t' ht'
  apply p_pow_dvd_sub_of_quotient_mk_eq
  exact congrFun (congrFun (cornerCoverMatrix_locallyConstant_mod_pow H j t'.val t.val κ ht') i) i'

theorem continuous_cornerTargetMatrixHom_apply (hT : TgtV Mv)
    (hn : ∀ (κ : ℕ) (x : W0), ‖(x : PadicAlgCl p)‖ ≤ ‖(p : PadicAlgCl p) ^ κ‖ ↔ (p : W0) ^ κ ∣ x)
    (hnu : ¬ IsUnit (p : W0)) (i i' : Fin 2) :
    Continuous fun h : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j) =>
      CornerTargetMatrixHom H j hT h i i' := by
  refine continuous_of_eventually_p_pow_dvd_sub W0 hn hnu _ fun κ t => ?_
  filter_upwards [cornerGroup_eventually_nhds_val_eq H j κ t] with t' ht'
  apply p_pow_dvd_sub_of_quotient_mk_eq
  exact congrFun (congrFun (cornerTargetMatrixHom_map_quotient_congr H j hT t' t κ ht') i) i'

theorem continuous_cornerGroupCharacter (g : G) :
    Continuous fun h : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j) =>
      ((CornerGroupCharacter H j g (CornerGroupInclusion h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) :=
  (continuous_of_discreteTopology (f := fun x : JointLevelMonoid Md Mu Mt Mv G PP 0 =>
    ((JointGroupCharacterComponent x g : (WittRingOfSource X om)ˣ) : WittRingOfSource X om))).comp (continuous_cornerGroup_apply 0)

theorem continuous_cornerPointCharacter (P : PP) :
    Continuous fun h : CornerGroup (JointWordImage H) (Slj X j) (MinRankIdempotent H j) =>
      ((CornerPointCharacter H j P (CornerGroupInclusion h) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) :=
  (continuous_of_discreteTopology (f := fun x : JointLevelMonoid Md Mu Mt Mv G PP 0 =>
    ((JointPointCharacterComponent x P : (WittRingOfSource X om)ˣ) : WittRingOfSource X om))).comp (continuous_cornerGroup_apply 0)

end

end Hzk
end G
end PadicSections
