import Gln.GaussianModel.Cohomology.Rank.Action
import Gln.GaussianModel.Cohomology.Rank.Main
import Gln.GaussianModel.Ramanujan.LengthCategory.Product

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianCohomology.Lift.Sections

open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall
open MulOpposite (op unop unop_injective)
open scoped Neumann

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] {C D D' : Type*} [Category C] [Abelian C] [SemiLength C] [Category D] [Preadditive D] [Category D'] [Preadditive D']
  {ι κ : Type} [Fintype ι] [Fintype κ]

def Splits {T U : D} (q : ι → (U ⟶ T)) (s : ι → (T ⟶ U)) : Prop := ∑ i, q i ≫ s i = 𝟙 U

theorem Splits.map {T U : D} {q : ι → (U ⟶ T)} {s} (h : Splits q s) (F : D ⥤ D') [F.Additive] : Splits (fun i => F.map (q i)) fun i => F.map (s i) := by
  simpa [Splits] using congrArg F.map h

theorem Splits.rank_eq {T U U' : C} {q : ι → (U ⟶ T)} {s} {q' : κ → (U' ⟶ T)} {s'} (h : Splits q s) (h' : Splits q' s') (f : U ⟶ U') :
    rank f = rank (biproduct.matrix fun i j => s i ≫ f ≫ q' j) := by
  have : Epi (biproduct.desc s) := epi_of_epi_fac (biproduct.lift_desc.trans h)
  have : Mono (biproduct.lift q') := mono_of_mono_fac (biproduct.lift_desc.trans h')
  rw [← rank_comp_mono f (biproduct.lift q'), ← rank_epi_comp (biproduct.desc s)]
  congr 1; ext; simp

variable {A B R : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring R] [Norm R] [Neumann R] [Algebra k R] [Linear k C] {X : C}

structure Corner (Q : Pairing k R B A) where
  W : Wild k R
  φ : A →ₙₐ[k] W.Joint
  ψ : B →ₙₐ[k] W
  map_pair (x : R) (b : B) : φ (Q.left x * Q.right b) = W.pair.left x * W.pair.right (ψ b)

theorem mrank_flip (b : Matrix κ ι R) : mrank (b.transpose.map op) = mrank b := by
  have mul {ι κ μ : Type} [Fintype κ] (a : Matrix ι κ R) (b : Matrix κ μ R) : (a * b).transpose.map op = b.transpose.map op * a.transpose.map op := by
    ext; simp [Matrix.mul_apply]
  refine (IsMatrixRank.eq (r := fun _ _ _ _ b => mrank (b.transpose.map op)) ⟨fun a b c => ?_, fun a b => ?_⟩ b).trans (by simp)
  · rw [mul, mul]; exact (mrank_mul_le_right ..).trans (mrank_mul_le_left ..)
  · simp [Matrix.fromBlocks_transpose, Matrix.fromBlocks_map]

theorem exists_corner_of_len (Q : Pairing k R B A) (ρ : Aᵐᵒᵖ × Aᵐᵒᵖ →ₐ[k] End X) (pos : 0 < len X) :
    ∃ c : Corner Q, ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix ι κ A),
      rank (mat ρ.toRingHom (.of fun j i => (op (b i j), 0))) = len X * mrank (b.map c.φ) := by
  obtain ⟨W, φ, ψ, l, r, e⟩ := exists_wild (R := Rᵐᵒᵖ) (B := Bᵐᵒᵖ × Bᵐᵒᵖ)
    ⟨(AlgHom.op Q.left).prod (AlgHom.op Q.left), (AlgHom.op Q.right).prodMap (AlgHom.op Q.right), fun _ _ => .prod (Q.commute ..).op (Q.commute ..).op⟩ ρ pos
  let flip {A N : Type} [Ring A] [Algebra k A] [Ring N] [Algebra k N] (φ : Aᵐᵒᵖ × Aᵐᵒᵖ →ₐ[k] N) : A →ₙₐ[k] Nᵐᵒᵖ :=
    { toFun a := op (φ (op a, 0))
      map_smul' _ _ := unop_injective (by simp [← map_smul])
      map_zero' := congrArg op (map_zero φ)
      map_add' _ _ := unop_injective (by simp [← map_add])
      map_mul' _ _ := unop_injective (by simp [← map_mul]) }
  refine ⟨⟨⟨.of Wᵐᵒᵖ, .of W.Jointᵐᵒᵖ, (AlgHom.op W.pair.left).comp (AlgEquiv.opOp k R).toAlgHom, AlgHom.op W.pair.right, fun _ _ => (W.pair.commute ..).op⟩,
    flip φ, flip ψ, fun x b => unop_injective ?_⟩, fun b => ?_⟩
  · change φ (op (Q.left x * Q.right b), 0) = W.pair.right (ψ (op b, 0)) * W.pair.left (op x)
    rw [← l, ← r, ← map_mul]
    exact congrArg φ (Prod.ext rfl (by simp [AlgHom.prodMap]))
  · exact (e _).trans (congrArg _ (mrank_flip _).symm)

theorem exists_corner_of_action (Q : Pairing k R B A) (ρ : Aᵐᵒᵖ →ₐ[k] End X) : ∃ (c : Corner Q) (p : ℕ),
    ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : Matrix ι κ A), rank (mat ρ.toRingHom (.of fun j i => op (b i j))) = p * mrank (b.map c.φ) := by
  obtain ⟨E, Y, σ, e⟩ := exists_lenCat_action ρ
  simp only [← e]
  obtain z | pos := (len_nonneg Y).eq_or_lt
  · exact ⟨⟨(Pairing.unit k R).exists_wild.choose, 0, 0, by simp⟩, 0, fun b => le_antisymm ((rank_le_src _).trans (by simp [← z])) (by simp)⟩
  obtain ⟨p, lt⟩ := exists_nat_gt (len Y)
  let w : Bool → ℝ := (cond · 1 ((p - len Y) / len Y))
  have hw i : 0 < w i := by cases i; exacts [div_pos (sub_pos.2 lt) pos, one_pos]
  let F i := (E.toRescale (w i) (hw i)).toFunctor
  let Z : ∀ i, E.rescale (w i) (hw i) := fun i => (F i).obj Y
  let a i : Aᵐᵒᵖ × Aᵐᵒᵖ →ₐ[k] End (Z i) := (mapEndAlg k (F i) Y).comp (σ.comp (cond i (.fst ..) (.snd ..)))
  let τ : Aᵐᵒᵖ × Aᵐᵒᵖ →ₐ[k] End Z := ⟨⟨⟨⟨fun x i => a i x, funext fun i => (a i).map_one⟩, fun x y => funext fun i => (a i).map_mul x y⟩,
    funext fun i => (a i).map_zero, fun x y => funext fun i => (a i).map_add x y⟩, fun c => funext fun i => (a i).commutes c⟩
  have l : len Z = p := by simp [PiCat.len_eq, Z, F, len_obj, w, pos.ne']
  obtain ⟨c, h⟩ := exists_corner_of_len Q τ (l ▸ pos.trans lt)
  refine ⟨c, p, fun b => ?_⟩
  have part (i) : rank (mat τ.toRingHom (.of fun j i => (op (b i j), 0)) i) = w i * rank (mat σ.toRingHom (.of fun y x => cond i (op (b x y)) 0)) := by
    refine (rank_matrix_map (Pi.eval (fun i => E.rescale (w i) (hw i)) i) _).symm.trans ?_
    rw [← rank_map (E.toRescale (w i) (hw i)).toFunctor, mat, ← rank_matrix_map]
    cases i <;> rfl
  rw [← l, ← h, PiCat.rank_eq, Fintype.sum_bool, part, part, show mat σ.toRingHom (.of fun y x => cond false (op (b x y)) 0) = 0 by ext; simp [mat]]
  simp [w]

theorem exists_corner [Linear k D] (Φ : D ⥤ C) [Φ.Additive] [Φ.Linear k] {T : D} (Q : Pairing k R B A) (ρ : Aᵐᵒᵖ →ₐ[k] End T) :
    ∃ (c : Corner Q) (p : ℕ), ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {U U' : D} (f : U ⟶ U') {q : ι → (U ⟶ T)} {s} {q' : κ → (U' ⟶ T)} {s'}
      (b : Matrix ι κ A), Splits q s → Splits q' s' → (∀ i j, s i ≫ f ≫ q' j = ρ (op (b i j))) → rank (Φ.map f) = p * mrank (b.map c.φ) := by
  obtain ⟨c, p, h⟩ := exists_corner_of_action Q ((mapEndAlg k Φ T).comp ρ)
  refine ⟨c, p, fun f _ _ _ _ b u v e => ?_⟩
  rw [(u.map Φ).rank_eq (v.map Φ), ← h]
  simp only [← Φ.map_comp, e]; rfl

end GaussianCohomology.Lift.Sections
