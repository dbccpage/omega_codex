import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.MatrixRepresentations
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.MatrixCompatibility
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CornerMonoid.Absorption

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open HE KummerReductionSourceData TruncatedWittModel IdempotentCornerMaps

section
variable {W : Type} [CommRing W] {p : W} {Sg : Type}

theorem map_wordOperator_of_intertwines {M1 M2 : Model W p Sg} (κ : ℕ) (f : M1.A κ →ₗ[PowerQuotientRing W p κ] M2.A κ)
    (hf : ∀ d x, f (M1.T d κ x) = M2.T d κ (f x)) (u : List Sg) (x : M1.A κ) :
    f (M1.ModelWordOperator κ u x) = M2.ModelWordOperator κ u (f x) := by
  induction u using List.reverseRecOn generalizing x with
  | nil => simp [Model.ModelWordOperator]
  | append_singleton u d ih =>
    rw [lattice_wordOperator_append, lattice_wordOperator_append, Module.End.mul_apply, Module.End.mul_apply]
    have h1 : M1.ModelWordOperator κ [d] = M1.T d κ := by simp [Model.ModelWordOperator]
    have h2 : M2.ModelWordOperator κ [d] = M2.T d κ := by simp [Model.ModelWordOperator]
    rw [h1, h2, hf, ih]

theorem map_wordOperator_pow_apply {M1 M2 : Model W p Sg} (κ : ℕ) (f : M1.A κ →ₗ[PowerQuotientRing W p κ] M2.A κ)
    (hf : ∀ d x, f (M1.T d κ x) = M2.T d κ (f x)) (u : List Sg) :
    ∀ (n : ℕ) (x : M1.A κ), f ((M1.ModelWordOperator κ u ^ n) x) = (M2.ModelWordOperator κ u ^ n) (f x) := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [pow_succ, Module.End.mul_apply, ih, map_wordOperator_of_intertwines κ f hf, pow_succ, Module.End.mul_apply]

theorem idempotent_apply_eq_wordOperator_pow (M : Model W p Sg) (hAx : M.IsNonemptyWordModel) (κ : ℕ) (w : List Sg)
    (e : M.L κ →ₗ[PowerQuotientRing W p κ] M.L κ) (he : e = LatticeWordOperator M hAx κ w) (hid : e * e = e) (y : M.L κ) :
    ∀ n, 1 ≤ n → ((e y : M.L κ) : M.A κ) = (M.ModelWordOperator κ w ^ n) y := by
  have hp : ∀ m, e ^ (m + 1) = e := by
    intro m
    induction m with
    | zero => rw [pow_one]
    | succ m ih => rw [pow_succ, ih, hid]
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [← hp m, he]
  exact RestrictPowFactorial.restrict_pow_coe _ _ _ (m + 1) y

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {X : Src K} {om : TeichmullerMapData X.k p}
  {W0 : Subring (PadicAlgCl p)}
  {Md Mu Mt : Model (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X)} {Mv : Model W0 (p : W0) (SiV X)}
  {G PP : Type} {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la) [NeZero (qq X)] (j : Fin X.J)
  (iom : ∀ κ, Mu.A κ →ₗ[Wkk X om κ] Mt.A κ)
  (hTio : ∀ d κ x, iom κ (Mu.T d κ x) = Mt.T d κ (iom κ x))
  (hps : ∀ κ x, iom κ (Mu.ps κ x) = Mt.ps κ (iom (κ + 1) x))

theorem exists_word_minRankIdempotent_eq (κ : ℕ) : ∃ w : List (LetterTuple X), w ≠ [] ∧ MinRankIdempotent H j κ = JointWordImage H κ w := by
  obtain ⟨w, hw, -, hE⟩ := (minRankIdempotent_spec H j).1 κ
  exact ⟨w, hw, hE κ le_rfl⟩

include hTio in
theorem exists_thirdComponent_eq_intertwiner (κ : ℕ) (x : LinearMap.range (JointSecondComponent (MinRankIdempotent H j κ))) :
    ∃ y : Mt.L κ, ((JointThirdComponent (MinRankIdempotent H j κ) y : Mt.L κ) : Mt.A κ) =
      iom κ ((x : Mu.L κ) : Mu.A κ) := by
  obtain ⟨w, hw, hE⟩ := exists_word_minRankIdempotent_eq H j κ
  obtain ⟨y, hy⟩ := x.2
  have heu : JointSecondComponent (MinRankIdempotent H j κ) = LatticeWordOperator Mu H.hu κ w := by rw [hE]; rfl
  have het : ∀ z : Mt.L κ, ((JointThirdComponent (MinRankIdempotent H j κ) z : Mt.L κ) : Mt.A κ) = Mt.ModelWordOperator κ w z := by
    intro z; rw [hE]; rfl
  refine idempotentAbsorption_holds _ _ _ Mt H.ht κ w hw _ het _ (iom κ (y : Mu.A κ)) (fun n hn => ?_)
  rw [← hy, idempotent_apply_eq_wordOperator_pow Mu H.hu κ w _ heu (jointSecondComponent_minRankIdempotent_mul_self H j κ) y n hn]
  exact map_wordOperator_pow_apply κ (iom κ) (fun d x => hTio d κ x) w n _

include hTio in
theorem intertwiner_range_mem_lattice (κ : ℕ) (x : LinearMap.range (JointSecondComponent (MinRankIdempotent H j κ))) :
    iom κ ((x : Mu.L κ) : Mu.A κ) ∈ Mt.L κ := by
  obtain ⟨y, hy⟩ := exists_thirdComponent_eq_intertwiner H j iom hTio κ x
  rw [← hy]
  exact (JointThirdComponent (MinRankIdempotent H j κ) y).2

include hTio in
theorem intertwiner_mem_range_thirdComponent (κ : ℕ) (x : LinearMap.range (JointSecondComponent (MinRankIdempotent H j κ))) :
    (⟨iom κ ((x : Mu.L κ) : Mu.A κ), intertwiner_range_mem_lattice H j iom hTio κ x⟩ : Mt.L κ) ∈
      LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)) := by
  obtain ⟨y, hy⟩ := exists_thirdComponent_eq_intertwiner H j iom hTio κ x
  exact ⟨y, Subtype.ext hy⟩

def IdempotentRangeIntertwiner (κ : ℕ) : LinearMap.range (JointSecondComponent (MinRankIdempotent H j κ)) →ₗ[Wkk X om κ]
    LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)) where
  toFun x := ⟨⟨iom κ ((x : Mu.L κ) : Mu.A κ), intertwiner_range_mem_lattice H j iom hTio κ x⟩, intertwiner_mem_range_thirdComponent H j iom hTio κ x⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext
    show iom κ (((x + y : LinearMap.range _) : Mu.L κ) : Mu.A κ) = iom κ ((x : Mu.L κ) : Mu.A κ) + iom κ ((y : Mu.L κ) : Mu.A κ)
    rw [Submodule.coe_add, Submodule.coe_add, map_add]
  map_smul' c x := by
    apply Subtype.ext; apply Subtype.ext
    show iom κ (((c • x : LinearMap.range _) : Mu.L κ) : Mu.A κ) = c • iom κ ((x : Mu.L κ) : Mu.A κ)
    rw [Submodule.coe_smul, Submodule.coe_smul, map_smul]

theorem idempotentRangeIntertwiner_coe (κ : ℕ) (x : LinearMap.range (JointSecondComponent (MinRankIdempotent H j κ))) :
    ((IdempotentRangeIntertwiner H j iom hTio κ x : Mt.L κ) : Mt.A κ) = iom κ ((x : Mu.L κ) : Mu.A κ) := rfl

include hps in
theorem intertwiner_toMatrix_map_reduction : ∀ κ,
    (LinearMap.toMatrix (IdempotentBaseBasis H j (κ + 1)) (IdempotentCoverBasis H j (κ + 1)) (IdempotentRangeIntertwiner H j iom hTio (κ + 1))).map
      (red (WittRingOfSource X om) (p : WittRingOfSource X om) κ) =
    LinearMap.toMatrix (IdempotentBaseBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentRangeIntertwiner H j iom hTio κ) := by
  have h := matrixReductionCompatibility_holds (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X) (LetterTuple X) Mu Mt H.ht
    (fun κ => LinearMap.range (JointSecondComponent (MinRankIdempotent H j κ))) (fun κ => LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)))
    (IdempotentBaseRank H j) (IdempotentCoverRank H j) (IdempotentBaseBasis H j) (IdempotentCoverBasis H j) ?_ (IdempotentRangeIntertwiner H j iom hTio) ?_
  · exact h
  · exact idempotentCoverBasis_ps H j
  · intro κ i
    rw [idempotentRangeIntertwiner_coe, idempotentRangeIntertwiner_coe, ← hps, idempotentBaseBasis_ps]

include hps in
theorem exists_matrix_lift_idempotentRangeIntertwiner : ∃ io : Matrix (Fin (IdempotentCoverRank H j)) (Fin (IdempotentBaseRank H j)) (WittRingOfSource X om), ∀ κ,
    io.map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})) =
      LinearMap.toMatrix (IdempotentBaseBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentRangeIntertwiner H j iom hTio κ) := by
  have h := exists_matrix_lift_of_compatible H.hcw (fun κ => LinearMap.toMatrix (IdempotentBaseBasis H j κ) (IdempotentCoverBasis H j κ)
    (IdempotentRangeIntertwiner H j iom hTio κ)) ?_
  · exact h
  · exact intertwiner_toMatrix_map_reduction H j iom hTio hps

end

end Hzk
end G
end PadicSections
