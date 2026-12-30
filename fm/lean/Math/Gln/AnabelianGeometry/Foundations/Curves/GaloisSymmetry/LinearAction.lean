import Gln.AnabelianGeometry.Foundations.Parts.Part03
import Gln.AnabelianGeometry.Foundations.Statements.DigitWordLemma.WordCharacter

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] (X : Src K) (om : TeichmullerMapData X.k p) [NeZero (qq X)]
  [Finite X.k] (Gt : HzMdG.Geo (WittRingOfSource X om) (p : WittRingOfSource X om) (Idx X.J X.t) (qq X))
  (Kt : IntermediateField K (AlgebraicClosure K)) (yt : Kt) (Fs : Finset X.k) (ht : Idx X.J X.t → Kt)
  (ist : Idx X.J X.t) (b : ℕ) (rd : ∀ κ, Gt.A (κ + 1) →+* Kt)
  (act : ∀ κ, (Kt ≃ₐ[IntermediateField.adjoin X.k {yt}] Kt) →* (Gt.A κ ≃ₐ[Wkk X om κ] Gt.A κ))
  (hu : ∀ κ, Idx X.J X.t → (Gt.A κ)ˣ)

theorem natCast_p_pow_succ_eq_zero_level (κ : ℕ) :
    ((p : Gt.A (κ + 1))) ^ (κ + 1) = 0 := by
  have h : (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ (κ + 1)}) ((p : WittRingOfSource X om) ^ (κ + 1))) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have h2 := congrArg (algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1))) h
  rw [map_zero, map_pow, map_pow, map_natCast, map_natCast] at h2
  exact h2

theorem algebraMap_mk_p_eq_natCast_level (κ : ℕ) :
    algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)) (Ideal.Quotient.mk _ (p : WittRingOfSource X om)) = (p : Gt.A (κ + 1)) := by
  rw [map_natCast, map_natCast]

theorem act_generator_eq_teichmuller_mul (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) (hnz : ∀ i, ht i ≠ 0)
    (f : ℕ) (hf : qq X = p ^ f) (hf1 : 1 ≤ f) (κ : ℕ) (de : ScalingSubgroup X Kt yt ht) (i : Idx X.J X.t) :
    act (κ + 1) de.1 (Gt.H (κ + 1) i) =
      algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1))
        (Ideal.Quotient.mk _ ((TeichmullerUnitOrOne X om (AutomorphismScalingConstant X Kt yt ht de i) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) *
        Gt.H (κ + 1) i := by
  obtain ⟨-, -, hrdom, hrdker, -, -, -, -, -, hact, hhu, -⟩ := hG κ
  set c := AutomorphismScalingConstant X Kt yt ht de i with hc
  have hc0 : c ≠ 0 := automorphismScalingConstant_ne X Kt yt ht hnz de i
  set cw : WittRingOfSource X om := ((TeichmullerUnitOrOne X om c : (WittRingOfSource X om)ˣ) : WittRingOfSource X om) with hcw
  set z := algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1)) (Ideal.Quotient.mk _ cw) with hz
  set u : Gt.A (κ + 1) := (hu (κ + 1) i : Gt.A (κ + 1)) with hu'
  obtain ⟨hH, hrdu⟩ := hhu i
  have hzc : rd κ z = algebraMap X.k Kt c := hrdom cw c (teichmullerUnitOrOne_val X om hc0)
  have hd : rd κ (act (κ + 1) de.1 u - z * u) = 0 := by
    rw [map_sub, map_mul, (hact de.1).2.2.1, hrdu, hzc, automorphismScalingConstant_spec X Kt yt ht de i, sub_self]
  have hdv : (p : Gt.A (κ + 1)) ∣ act (κ + 1) de.1 u - z * u := by
    have := (hrdker _).1 hd
    rw [algebraMap_mk_p_eq_natCast_level] at this
    exact Ideal.mem_span_singleton.1 this
  have hk := dvd_sub_pow_of_dvd_sub (k := f * κ) hdv
  have hz0 : (p : Gt.A (κ + 1)) ^ (f * κ + 1) = 0 := by
    have hle : κ + 1 ≤ f * κ + 1 := by nlinarith
    rw [← Nat.sub_add_cancel hle, pow_add, natCast_p_pow_succ_eq_zero_level, mul_zero]
  rw [hz0, zero_dvd_iff, sub_eq_zero] at hk
  have hq : qq X ^ κ = p ^ (f * κ) := by rw [hf, pow_mul]
  have hzq : z ^ (p ^ (f * κ)) = z := by
    have e : c ^ (qq X ^ κ) = c := by
      haveI := Fintype.ofFinite X.k
      have := FiniteField.pow_card_pow κ c
      rwa [← Nat.card_eq_fintype_card] at this
    rw [hz, ← map_pow, ← map_pow, hcw, ← Units.val_pow_eq_pow_val, ← teichmullerUnitOrOne_pow X om c _ hc0, ← hq, e]
  rw [hH, map_pow, hq, hk, mul_pow, hzq]

def LevelLinearAction (κ : ℕ) :
    ScalingSubgroup X Kt yt ht →* (Gt.toModel.A κ ≃ₗ[Wkk X om κ] Gt.toModel.A κ) where
  toFun g := (act κ g.1).toLinearEquiv
  map_one' := by
    ext x
    show act κ (1 : ScalingSubgroup X Kt yt ht).1 x = x
    rw [OneMemClass.coe_one, map_one, AlgEquiv.one_apply]
  map_mul' a b := by
    ext x
    show act κ (a * b).1 x = act κ a.1 (act κ b.1 x)
    rw [Subgroup.coe_mul, map_mul, AlgEquiv.mul_apply]

theorem levelLinearAction_apply (κ : ℕ) (g : ScalingSubgroup X Kt yt ht) (x : Gt.A κ) :
    LevelLinearAction X om Gt Kt yt ht act κ g x = act κ g.1 x := rfl

theorem levelSymmetry_sphericalModule {W M : Type} [CommRing W] (pW : W) [AddCommGroup M]
    [Module (W ⧸ Ideal.span {pW ^ 0}) M] (x y : M) : x = y := by
  have h1 : (1 : W ⧸ Ideal.span {pW ^ 0}) = 0 := by
    rw [pow_zero, Ideal.span_singleton_one]
    exact Subsingleton.elim _ _
  calc x = (1 : W ⧸ Ideal.span {pW ^ 0}) • x := (one_smul _ x).symm
    _ = (1 : W ⧸ Ideal.span {pW ^ 0}) • y := by rw [h1, zero_smul, zero_smul]
    _ = y := one_smul _ y

theorem psi_act_comm (hGt : Gt.IsGeometricModel) (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu) (κ : ℕ)
    (g : ScalingSubgroup X Kt yt ht) (x : Gt.A (κ + 1)) :
    Gt.Ps κ (act (κ + 1) g.1 x) = act κ g.1 (Gt.Ps κ x) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hPs, -⟩ := hGt
  obtain ⟨-, -, -, -, -, -, -, -, -, hact, -, -⟩ := hG κ
  rw [hPs, hPs, ← (hact g.1).2.2.2]
  congr 1
  exact psi_map_comm_of_ringHom (Gt.D (κ + 1)) (act (κ + 1) g.1).toRingHom (hact g.1).2.1 (hact g.1).1 x

theorem letterOperator_action_twist (hGt : Gt.IsGeometricModel) (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (hnz : ∀ i, ht i ≠ 0) (f : ℕ) (hf : qq X = p ^ f) (hf1 : 1 ≤ f) (κ : ℕ)
    (g : ScalingSubgroup X Kt yt ht) (d : LetterTuple X) (x : Gt.A (κ + 1)) :
    act (κ + 1) g.1 (Gt.T d (κ + 1) x) =
      (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ (κ + 1)}) ((ScalingTeichmullerCharacter X om Kt yt ht g d : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) •
        Gt.T d (κ + 1) (act (κ + 1) g.1 x) := by
  obtain ⟨hsialg, -, -, -, -, -, -, -, hT, -⟩ := hGt
  obtain ⟨-, -, -, -, -, -, -, -, -, hact, -, -⟩ := hG κ
  rw [hT, hT]
  have e1 : PsiSemilinearData.psi (Gt.D (κ + 1)) (act (κ + 1) g.1 ((∏ i, Gt.H (κ + 1) i ^ ((d i : ℕ))) * x)) =
      act (κ + 1) g.1 (PsiSemilinearData.psi (Gt.D (κ + 1)) ((∏ i, Gt.H (κ + 1) i ^ ((d i : ℕ))) * x)) :=
    psi_map_comm_of_ringHom (Gt.D (κ + 1)) (act (κ + 1) g.1).toRingHom (hact g.1).2.1 (hact g.1).1 _
  rw [← e1, map_mul, map_prod]
  have e2 : ∀ i, act (κ + 1) g.1 (Gt.H (κ + 1) i ^ ((d i : ℕ))) =
      algebraMap (Wkk X om (κ + 1)) (Gt.A (κ + 1))
        (Ideal.Quotient.mk _ ((TeichmullerUnitOrOne X om (AutomorphismScalingConstant X Kt yt ht g i) ^ ((d i : ℕ)) : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) *
        Gt.H (κ + 1) i ^ ((d i : ℕ)) := by
    intro i
    rw [map_pow, act_generator_eq_teichmuller_mul X om Gt Kt yt Fs ht ist b rd act hu hG hnz f hf hf1 κ g i, mul_pow,
      ← map_pow, ← map_pow, Units.val_pow_eq_pow_val]
  simp_rw [e2]
  rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod, mul_assoc]
  have hs := SemilinearSection.semi_holds
  unfold PsiSemilinearData.Semi at hs
  rw [← hsialg (κ + 1), (hs _ _ (Gt.D (κ + 1)) _ 0 _).2, Algebra.smul_def]
  congr 2
  unfold ScalingTeichmullerCharacter
  rw [omU_prod X om _ _ (fun i => pow_ne_zero _ (automorphismScalingConstant_ne X Kt yt ht hnz g i))]
  simp_rw [teichmullerUnitOrOne_pow X om _ _ (automorphismScalingConstant_ne X Kt yt ht hnz g _)]
  rw [Units.coe_prod]

theorem symmetry_levelLinearAction (hGt : Gt.IsGeometricModel) (hG : IsGaloisCoverData X om Gt Kt yt Fs ht ist b rd act hu)
    (hnz : ∀ i, ht i ≠ 0) (f : ℕ) (hf : qq X = p ^ f) (hf1 : 1 ≤ f) :
    PadicSections.G.Hzk.Sym (qq X) Gt.toModel (ScalingSubgroup X Kt yt ht) (LevelLinearAction X om Gt Kt yt ht act)
      (ScalingTeichmullerCharacter X om Kt yt ht) := by
  refine ⟨fun κ g x => psi_act_comm X om Gt Kt yt Fs ht ist b rd act hu hGt hG κ g x,
    fun g d => teichmullerUnitOrOne_q X om _, ?_⟩
  intro κ g d x
  cases κ with
  | zero => exact levelSymmetry_sphericalModule (p : WittRingOfSource X om) _ _
  | succ κ => exact letterOperator_action_twist X om Gt Kt yt Fs ht ist b rd act hu hGt hG hnz f hf hf1 κ g d x

end

end Hzk
end G
end PadicSections
