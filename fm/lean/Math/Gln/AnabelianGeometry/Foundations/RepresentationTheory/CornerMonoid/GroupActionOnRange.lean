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
  {G PP : Type} [Group G] {ch : G → LetterTuple X → (WittRingOfSource X om)ˣ} {la : PP → LetterTuple X → (WittRingOfSource X om)ˣ}
  (H : HzkBtG_Hyp Md Mu Mt Mv G PP ch la) [NeZero (qq X)] (j : Fin X.J)
  (ac : ∀ κ, G →* (Mt.A κ ≃ₗ[Wkk X om κ] Mt.A κ))
  (hs : ∀ κ g d x, ac κ g (Mt.T d κ x) =
    (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) (ch g d : WittRingOfSource X om)) • Mt.T d κ (ac κ g x))
  (hsp : ∀ κ g x, Mt.ps κ (ac (κ + 1) g x) = ac κ g (Mt.ps κ x))

include hs in
theorem action_wordOperator_eq_character_smul (κ : ℕ) (g : G) (u : List (LetterTuple X)) (x : Mt.A κ) :
    ac κ g (Mt.ModelWordOperator κ u x) =
      (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ}) ((wordCharacterProduct ch g u : (WittRingOfSource X om)ˣ) : WittRingOfSource X om)) •
        Mt.ModelWordOperator κ u (ac κ g x) := by
  induction u using List.reverseRecOn generalizing x with
  | nil => simp [Model.ModelWordOperator, wordCharacterProduct]
  | append_singleton u d ih =>
    rw [lattice_wordOperator_append, Module.End.mul_apply, Module.End.mul_apply]
    have h1 : Mt.ModelWordOperator κ [d] = Mt.T d κ := by simp [Model.ModelWordOperator]
    rw [h1, hs, ih, map_smul, smul_smul, chw_append_eq_mul_rev, Units.val_mul, map_mul]
    simp [wordCharacterProduct]

theorem exists_word_eq_idempotent_character_eq_one (κ : ℕ) : ∃ w : List (LetterTuple X), w ≠ [] ∧
    (∀ x : Mt.L κ, ((JointThirdComponent (MinRankIdempotent H j κ) x : Mt.L κ) : Mt.A κ) = Mt.ModelWordOperator κ w x) ∧
    JointThirdComponent (MinRankIdempotent H j κ) = LatticeWordOperator Mt H.ht κ w ∧ ∀ g : G, wordCharacterProduct ch g w = 1 := by
  obtain ⟨w, hw, -, hE⟩ := (minRankIdempotent_spec H j).1 κ
  refine ⟨w, hw, fun x => by rw [hE κ le_rfl]; rfl, by rw [hE κ le_rfl]; rfl, fun g => ?_⟩
  have h := minRankIdempotent_groupCharacter_eq_one H j g 0
  rw [hE 0 (Nat.zero_le _)] at h
  exact congrArg Subtype.val h

include hs in
theorem exists_thirdComponent_eq_action (κ : ℕ) (g : G) (x : LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ))) :
    ∃ y : Mt.L κ, ((JointThirdComponent (MinRankIdempotent H j κ) y : Mt.L κ) : Mt.A κ) = ac κ g ((x : Mt.L κ) : Mt.A κ) := by
  obtain ⟨w, hw, het, hE, hc⟩ := exists_word_eq_idempotent_character_eq_one H j κ
  obtain ⟨y, hy⟩ := x.2
  refine idempotentAbsorption_holds _ _ _ Mt H.ht κ w hw _ het _ (ac κ g (y : Mt.A κ)) (fun n hn => ?_)
  rw [← hy, idempotent_apply_eq_wordOperator_pow Mt H.ht κ w _ hE (et_idem H j κ) y n hn]
  clear hy
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, action_wordOperator_eq_character_smul ac hs, hc, Units.val_one, map_one, one_smul]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp only [pow_zero, Module.End.one_apply, mul_one]
    · rw [ih h0, Module.End.mul_apply]

def IdempotentRangeAction (κ : ℕ) (g : G) : LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)) →ₗ[Wkk X om κ]
    LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)) where
  toFun x := ⟨⟨ac κ g ((x : Mt.L κ) : Mt.A κ), by
      obtain ⟨y, hy⟩ := exists_thirdComponent_eq_action H j ac hs κ g x
      rw [← hy]; exact (JointThirdComponent (MinRankIdempotent H j κ) y).2⟩, by
      obtain ⟨y, hy⟩ := exists_thirdComponent_eq_action H j ac hs κ g x
      exact ⟨y, Subtype.ext hy⟩⟩
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext
    show ac κ g (((x + y : LinearMap.range _) : Mt.L κ) : Mt.A κ) =
      ac κ g ((x : Mt.L κ) : Mt.A κ) + ac κ g ((y : Mt.L κ) : Mt.A κ)
    rw [Submodule.coe_add, Submodule.coe_add, map_add]
  map_smul' c x := by
    apply Subtype.ext; apply Subtype.ext
    show ac κ g (((c • x : LinearMap.range _) : Mt.L κ) : Mt.A κ) = c • ac κ g ((x : Mt.L κ) : Mt.A κ)
    rw [Submodule.coe_smul, Submodule.coe_smul, map_smul]

theorem idempotentRangeAction_coe (κ : ℕ) (g : G) (x : LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ))) :
    ((IdempotentRangeAction H j ac hs κ g x : Mt.L κ) : Mt.A κ) = ac κ g ((x : Mt.L κ) : Mt.A κ) := rfl

include hsp in
theorem exists_matrix_lift_idempotentRangeAction (g : G) : ∃ R : Matrix (Fin (IdempotentCoverRank H j)) (Fin (IdempotentCoverRank H j)) (WittRingOfSource X om), ∀ κ,
    R.map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})) =
      LinearMap.toMatrix (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentRangeAction H j ac hs κ g) := by
  have hc := matrixReductionCompatibility_holds (WittRingOfSource X om) (p : WittRingOfSource X om) (LetterTuple X) (LetterTuple X) Mt Mt H.ht
    (fun κ => LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ))) (fun κ => LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)))
    (IdempotentCoverRank H j) (IdempotentCoverRank H j) (IdempotentCoverBasis H j) (IdempotentCoverBasis H j) ?_ (fun κ => IdempotentRangeAction H j ac hs κ g) ?_
  · have h := exists_matrix_lift_of_compatible H.hcw (fun κ => LinearMap.toMatrix (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ)
      (IdempotentRangeAction H j ac hs κ g)) ?_
    · exact h
    · exact hc
  · exact idempotentCoverBasis_ps H j
  · intro κ i
    rw [idempotentRangeAction_coe, idempotentRangeAction_coe, hsp, idempotentCoverBasis_ps]

def IdempotentActionMatrix (g : G) : Matrix (Fin (IdempotentCoverRank H j)) (Fin (IdempotentCoverRank H j)) (WittRingOfSource X om) :=
  (exists_matrix_lift_idempotentRangeAction H j ac hs hsp g).choose

theorem idempotentActionMatrix_spec (g : G) (κ : ℕ) :
    (IdempotentActionMatrix H j ac hs hsp g).map (Ideal.Quotient.mk (Ideal.span {(p : WittRingOfSource X om) ^ κ})) =
      LinearMap.toMatrix (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentRangeAction H j ac hs κ g) :=
  (exists_matrix_lift_idempotentRangeAction H j ac hs hsp g).choose_spec κ

def IdempotentRangeRepresentation : Representation (WittRingOfSource X om) G (Fin (IdempotentCoverRank H j) → WittRingOfSource X om) where
  toFun g := Matrix.toLin' (IdempotentActionMatrix H j ac hs hsp g)
  map_one' := by
    have : IdempotentActionMatrix H j ac hs hsp 1 = 1 := by
      apply matrix_eq_of_forall_map_quotient_pow_eq₂ H.hcw
      intro κ
      rw [idempotentActionMatrix_spec, Matrix.map_one (n := Fin (IdempotentCoverRank H j)) (Ideal.Quotient.mk _) (map_zero _) (map_one _)]
      have : IdempotentRangeAction H j ac hs κ 1 = LinearMap.id := by
        apply LinearMap.ext; intro x; apply Subtype.ext; apply Subtype.ext
        rw [idempotentRangeAction_coe, map_one]; rfl
      rw [this, LinearMap.toMatrix_id]
    rw [this, Matrix.toLin'_one]; rfl
  map_mul' g h := by
    have : IdempotentActionMatrix H j ac hs hsp (g * h) = IdempotentActionMatrix H j ac hs hsp g * IdempotentActionMatrix H j ac hs hsp h := by
      apply matrix_eq_of_forall_map_quotient_pow_eq₂ H.hcw
      intro κ
      rw [Matrix.map_mul, idempotentActionMatrix_spec, idempotentActionMatrix_spec, idempotentActionMatrix_spec,
        ← LinearMap.toMatrix_comp (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ) (IdempotentCoverBasis H j κ)]
      congr 1
      apply LinearMap.ext; intro x; apply Subtype.ext; apply Subtype.ext
      rw [idempotentRangeAction_coe, map_mul]; rfl
    rw [this, Matrix.toLin'_mul]; rfl

theorem idempotentRangeRepresentation_mat (g : G) :
    LinearMap.toMatrix' (IdempotentRangeRepresentation H j ac hs hsp g) = IdempotentActionMatrix H j ac hs hsp g :=
  LinearMap.toMatrix'_toLin' _

theorem action_idempotentCoverBasis_eq_sum (g : G) (κ : ℕ) (i : Fin (IdempotentCoverRank H j)) :
    ac κ g ((IdempotentCoverBasis H j κ i : Mt.L κ) : Mt.A κ) =
      ∑ l, (Ideal.Quotient.mk _ (LinearMap.toMatrix' (IdempotentRangeRepresentation H j ac hs hsp g) l i) : Wkk X om κ) •
        ((IdempotentCoverBasis H j κ l : Mt.L κ) : Mt.A κ) := by
  rw [idempotentRangeRepresentation_mat]
  have h1 := (IdempotentCoverBasis H j κ).sum_repr (IdempotentRangeAction H j ac hs κ g (IdempotentCoverBasis H j κ i))
  have h2 := congrArg (fun v : LinearMap.range (JointThirdComponent (MinRankIdempotent H j κ)) => ((v : Mt.L κ) : Mt.A κ)) h1
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
  rw [idempotentRangeAction_coe] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have := congrFun (congrFun (idempotentActionMatrix_spec H j ac hs hsp g κ) l) i
  rw [Matrix.map_apply, LinearMap.toMatrix_apply] at this
  exact this.symm

end

end Hzk
end G
end PadicSections
