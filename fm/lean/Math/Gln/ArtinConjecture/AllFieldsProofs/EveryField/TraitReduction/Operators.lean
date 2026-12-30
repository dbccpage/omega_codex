import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.PatchedFunctorDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraitOperators
open CategoryTheory ArtinAllFields.EF.BlockStep₂ ArtinAllFields.EF.Sh

variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : ArtinAllFields.Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W]
  [ArtinAllFields.IsCoef p W] {C : Ctx F W} {𝔯 : Rings p W} {A : Type} [CommRing A]

theorem op_one (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* A) : P.op f ⊥ 1 = 1 := by
  unfold Step.op Num.blockPatchedOperator
  rw [patchOp_one _ _ _ _ _ fun _ _ h => h.elim]; rfl

theorem op_mul (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* A) (T T' : Num.Ops (n + 1) C.D C.S 𝔯.R) :
    P.op f ⊥ (T * T') = P.op f ⊥ T * P.op f ⊥ T' := by
  have h : C.D.blockPatchedOperator (f.comp 𝔯.x) ⊥ (T * T') P.y (up P.B) = C.D.blockPatchedOperator (f.comp 𝔯.x) ⊥ T' P.y (up P.B) ≫ C.D.blockPatchedOperator (f.comp 𝔯.x) ⊥ T P.y (up P.B) := by
    unfold Num.blockPatchedOperator patchOp
    simp only [Pi.mul_apply, Tot.nat_mul]
    exact Tot.op_comp _ _ _ _
  rw [End.mul_def]
  show (C.D.blockPatchedOperator (f.comp 𝔯.x) ⊥ (T * T') P.y (up P.B)).app P.π = (C.D.blockPatchedOperator (f.comp 𝔯.x) ⊥ T' P.y (up P.B)).app P.π ≫ (C.D.blockPatchedOperator (f.comp 𝔯.x) ⊥ T P.y (up P.B)).app P.π
  rw [h]; rfl

theorem op_list_prod (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* A) (l : List (Num.Ops (n + 1) C.D C.S 𝔯.R)) :
    P.op f ⊥ l.prod = (l.map (P.op f ⊥)).prod := by
  induction l with
  | nil => simpa using op_one P f
  | cons T l ih => simp [List.prod_cons, op_mul, ih]

theorem wordEval_op_eq_operatorCombination (P : Step C 𝔯 n M) {L : Type} [CommRing L] (y : 𝔯.Λ →+* L) {O : Type} [CommRing O] (a : O →+* L)
    {ι : Type} (κ : ι → Num.Ops (n + 1) C.D C.S 𝔯.R) (Q : List ι →₀ O) :
    evalWords a (fun ν => P.op y ⊥ (κ ν)) Q = evalLetters id (P.op y ⊥) (Q.sum fun w c => Finsupp.single (w.map κ).prod (a c)) := by
  unfold evalWords evalLetters
  rw [Finsupp.sum_sum_index (by simp) (by intros; simp [add_smul])]
  refine Finsupp.sum_congr fun w _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  simp [op_list_prod, List.map_map, Function.comp_def]

theorem disc_at (P : Step C 𝔯 n M) (f : 𝔯.Λ →+* A) : (P.at_ f).disc = f (𝔯.x P.y.disc) := by
  simp only [Step.at_, Datum.map, Datum.disc, ArtinAllFields.EF.Sh.disc, map_prod, map_sub]; rfl

end ArtinAllFieldsProofs.TraitOperators
