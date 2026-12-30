import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.IntertwinerMatrix

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps Matrix

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la) [NeZero (qq X)] (j : Fin X.J)

theorem family_eq_word_at_level (g : ∀ κ, JointLevelMonoid Md Mu Mt Mv G PP κ) (hg : FFa (JointWordImage H) Set.univ g) (κ : ℕ) :
    ∃ v : List (LetterTuple X), (∀ x : Mu.L κ, ((JointSecondComponent (g κ) x : Mu.L κ) : Mu.A κ) = Mu.ModelWordOperator κ v x) ∧
      (∀ x : Mt.L κ, ((JointThirdComponent (g κ) x : Mt.L κ) : Mt.A κ) = Mt.ModelWordOperator κ v x) ∧
      ∀ g' : G, ((JointGroupCharacterComponent (g 0) g' : (WittRingOfSource X om)ˣ)) = wordCharacterProduct ch g' v := by
  obtain ⟨v, -, -, hE⟩ := hg κ
  refine ⟨v, fun x => ?_, fun x => ?_, fun g' => ?_⟩
  · rw [hE κ le_rfl]; rfl
  · rw [hE κ le_rfl]; rfl
  · rw [hE 0 (Nat.zero_le _)]; rfl

variable (iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ)
  (hTio : ∀ d κ x, iom κ (Mu.T d κ x) = Mt.T d κ (iom κ x))
  (hps : ∀ κ x, iom κ (Mu.ps κ x) = Mt.ps κ (iom (κ + 1) x))

def IdempotentIntertwinerMatrix : Matrix (Fin (IdempotentCoverRank H j)) (Fin (IdempotentBaseRank H j)) (WittRingOfSource X om) :=
  (exists_matrix_lift_idempotentRangeIntertwiner H j iom hTio hps).choose

theorem idempotentIntertwinerMatrix_spec (κ : ℕ) :
    (IdempotentIntertwinerMatrix H j iom hTio hps).map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})) =
      LinearMap.toMatrix (IdempotentBaseBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentRangeIntertwiner H j iom hTio κ) :=
  (exists_matrix_lift_idempotentRangeIntertwiner H j iom hTio hps).choose_spec κ

theorem idempotentIntertwinerMatrix_ax (κ : ℕ) (i : Fin (IdempotentBaseRank H j)) :
    iom κ ((IdempotentBaseBasis H j κ i : Mu.L κ) : Mu.A κ) =
      ∑ l, (Ideal.Quotient.mk _ (IdempotentIntertwinerMatrix H j iom hTio hps l i) : Wkk X om κ) •
        ((IdempotentCoverBasis H j κ l : Mt.L κ) : Mt.A κ) := by
  have h1 := (IdempotentCoverBasis H j κ).sum_repr (IdempotentRangeIntertwiner H j iom hTio κ (IdempotentBaseBasis H j κ i))
  have h2 := congrArg (fun v : LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)) => ((v : Mt.L κ) : Mt.A κ)) h1
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  rw [idempotentRangeIntertwiner_coe] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have := congrFun (congrFun (idempotentIntertwinerMatrix_spec H j iom hTio hps κ) l) i
  rw [Matrix.map_apply, LinearMap.toMatrix_apply] at this
  exact this.symm

theorem inclusionMatrix_mulVec_injective (hinj : ∀ κ, Function.Injective (iom κ)) :
    Function.Injective (IdempotentIntertwinerMatrix H j iom hTio hps).mulVec := by
  have key : ∀ v, (IdempotentIntertwinerMatrix H j iom hTio hps).mulVec v = 0 → v = 0 := by
    intro v hv
    funext i
    apply eq_of_forall_quotient_pow_eq H.hcw
    intro κ
    rw [Pi.zero_apply, map_zero]
    set c : Fin (IdempotentBaseRank H j) → Wkk X om κ := fun i => Ideal.Quotient.mk _ (v i) with hc
    set x := (IdempotentBaseBasis H j κ).equivFun.symm c
    have hrx : ⇑((IdempotentBaseBasis H j κ).repr x) = c := by
      have := (IdempotentBaseBasis H j κ).equivFun.apply_symm_apply c
      rw [Module.Basis.equivFun_apply] at this
      exact this
    have h1 := LinearMap.toMatrix_mulVec_repr (IdempotentBaseBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentRangeIntertwiner H j iom hTio κ) x
    rw [← idempotentIntertwinerMatrix_spec H j iom hTio hps κ, hrx] at h1
    have h0 : (IdempotentIntertwinerMatrix H j iom hTio hps).map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})) *ᵥ c = 0 := by
      funext l
      have := RingHom.map_mulVec (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}))
        (IdempotentIntertwinerMatrix H j iom hTio hps) v l
      rw [hv, Pi.zero_apply, map_zero] at this
      exact this.symm
    rw [h0] at h1
    have hk : IdempotentRangeIntertwiner H j iom hTio κ x = 0 := by
      apply (IdempotentCoverBasis H j κ).repr.injective
      rw [map_zero]
      ext l
      exact (congrFun h1 l).symm
    have hx : x = 0 := by
      have h3 := congrArg (fun v : LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)) => ((v : Mt.L κ) : Mt.A κ)) hk
      simp only [idempotentRangeIntertwiner_coe, ZeroMemClass.coe_zero] at h3
      have h4 : ((x : Mu.L κ) : Mu.A κ) = 0 := hinj κ (by rw [h3, map_zero])
      exact Subtype.ext (Subtype.ext h4)
    have := congrFun hrx i
    rw [hx, map_zero] at this
    exact this.symm
  intro v v' h
  have := key (v - v') (by rw [Matrix.mulVec_sub, h, sub_self])
  exact sub_eq_zero.1 this

variable [hF : Fact (IsMinimalIdempotentFamily (JointWordImage H) (Slj X j) (MinRankIdempotent H j))]
  [hfin : ∀ κ, Finite (JointLevelMonoid Md Mu Mt Mv G PP κ)]

theorem inclusionMatrix_mul_cornerBaseMatrixHom (B : CornerMonoid (JointWordImage H) (Slj X j) (MinRankIdempotent H j)) :
    IdempotentIntertwinerMatrix H j iom hTio hps * CornerBaseMatrixHom H j B = CornerCoverMatrixHom H j B * IdempotentIntertwinerMatrix H j iom hTio hps := by
  apply matrix_eq_of_forall_map_quotient_pow_eq₂ H.hcw
  intro κ
  rw [Matrix.map_mul, Matrix.map_mul, idempotentIntertwinerMatrix_spec H j iom hTio hps κ, ← cornerBaseMatrixHom_spec, ← cornerCoverMatrixHom_spec,
    ← LinearMap.toMatrix_comp (IdempotentBaseBasis H j κ) (IdempotentBaseBasis H j κ) (IdempotentCoverBasis H j κ),
    ← LinearMap.toMatrix_comp (IdempotentBaseBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ)]
  congr 1
  apply LinearMap.ext
  intro x
  apply Subtype.ext; apply Subtype.ext
  obtain ⟨w, hwu, hwt, -⟩ := family_eq_word_at_level H (MinRankIdempotent H j) (minRankIdempotent_univ H j) κ
  obtain ⟨v, hvu, hvt, -⟩ := family_eq_word_at_level H B.val B.ff κ
  show iom κ ((JointSecondComponent (MinRankIdempotent H j κ) (JointSecondComponent (B.val κ) x) : Mu.L κ) : Mu.A κ) =
    ((JointThirdComponent (MinRankIdempotent H j κ) (JointThirdComponent (B.val κ) (IdempotentRangeIntertwiner H j iom hTio κ x)) : Mt.L κ) : Mt.A κ)
  rw [hwu, hvu, hwt, hvt, idempotentRangeIntertwiner_coe, map_wordOperator_of_intertwines κ (iom κ) (fun d y => hTio d κ y),
    map_wordOperator_of_intertwines κ (iom κ) (fun d y => hTio d κ y)]

end

end Hzk
end G
end PadicSections
