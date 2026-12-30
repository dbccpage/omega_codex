import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankInduction
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.EmbeddingDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.GlobalEmbeddingRealPlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section pure
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ}

theorem emb_apply (ι : A →ₙ+* B) (x : GL (Fin n) A) (a b : Fin n) :
    (emb ι x).val a b = (1 : Matrix (Fin n) (Fin n) B) a b + ι (x.val a b - (1 : Matrix (Fin n) (Fin n) A) a b) := rfl

theorem emb_inv_apply (ι : A →ₙ+* B) (x : GL (Fin n) A) (a b : Fin n) :
    (emb ι x).inv a b = (1 : Matrix (Fin n) (Fin n) B) a b + ι (x.inv a b - (1 : Matrix (Fin n) (Fin n) A) a b) := rfl

theorem map_one_apply (π : B →+* A) (a b : Fin n) :
    π ((1 : Matrix (Fin n) (Fin n) B) a b) = (1 : Matrix (Fin n) (Fin n) A) a b := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem map_emb (ι : A →ₙ+* B) (π : B →+* A) (h : ∀ a, π (ι a) = a) (x : GL (Fin n) A) :
    GeneralLinearGroup.map π (emb ι x) = x := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  change π ((emb ι x).val i j) = x.val i j
  rw [emb_apply, map_add, h, map_one_apply]; ring

theorem map_emb_zero (ι : A →ₙ+* B) (ρ : B →+* C) (h : ∀ a, ρ (ι a) = 0) (x : GL (Fin n) A) :
    GeneralLinearGroup.map ρ (emb ι x) = 1 := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  change ρ ((emb ι x).val i j) = (1 : Matrix (Fin n) (Fin n) C) i j
  rw [emb_apply, map_add, h, map_one_apply, add_zero]

theorem emb_comp (f : B →ₙ+* C) (g : A →ₙ+* B) (h : A →ₙ+* C) (hh : ∀ a, h a = f (g a)) (x : GL (Fin n) A) :
    emb h x = emb f (emb g x) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  rw [emb_apply, emb_apply, emb_apply, add_sub_cancel_left, hh]

theorem emb_comm (ι : A →ₙ+* B) (π : B →+* A) (h2 : ∀ b a, π b = 0 → b * ι a = 0) (x : GL (Fin n) A)
    (y : GL (Fin n) B) (hy : GeneralLinearGroup.map π y = 1) : y * emb ι x = emb ι x * y := by
  have hY : ∀ i j, π ((y.val - 1) i j) = 0 := fun i j => by
    have := congrArg (fun u : GL (Fin n) A => u.val i j) hy
    change π (y.val i j) = (1 : Matrix (Fin n) (Fin n) A) i j at this
    rw [Matrix.sub_apply, map_sub, this, map_one_apply, sub_self]
  have e1 : (y.val - 1) * (x.val - 1).map ι = 0 := by
    ext i j; rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => h2 _ _ (hY i l)
  have e2 : (x.val - 1).map ι * (y.val - 1) = 0 := by
    ext i j; rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ => by rw [mul_comm]; exact h2 _ _ (hY l j)
  refine Units.ext ?_
  change y.val * (1 + (x.val - 1).map ι) = (1 + (x.val - 1).map ι) * y.val
  have : y.val = 1 + (y.val - 1) := by abel
  rw [this, mul_add, add_mul, add_mul, add_mul, mul_add, mul_add, e1, e2]
  simp

theorem transposeInv_embedding (ι : A →ₙ+* B) (x : GL (Fin n) A) : transposeInverse₃ (emb ι x) = emb ι (transposeInverse₃ x) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  change (emb ι x).inv j i = (emb ι (transposeInverse₃ x)).val i j
  rw [emb_inv_apply, emb_apply]
  change _ = (1 : Matrix (Fin n) (Fin n) B) i j + ι (x.inv j i - (1 : Matrix (Fin n) (Fin n) A) i j)
  rw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [eq_comm]
end pure

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (τ : k →+* ℂ) {n : ℕ}

def ww : {w : InfinitePlace k // w.IsReal} := ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩
def i1 : ℝ →ₙ+* EE k where
  toFun x := (Pi.single (ww τ) x, 0)
  map_zero' := Prod.ext (Pi.single_zero _) rfl
  map_add' _ _ := Prod.ext (Pi.single_add ..) (add_zero _).symm
  map_mul' _ _ := Prod.ext (Pi.single_mul ..) (mul_zero _).symm
def p1 : EE k →+* ℝ := (Pi.evalRingHom _ (ww τ)).comp (RingHom.fst _ _)
def e1 : (InfinitePlace.mk τ).Completion ≃+* ℝ :=
  InfinitePlace.Completion.ringEquivRealOfIsReal (IsTotallyReal.isReal _)
def i0 : ℝ →ₙ+* Ad k where
  toFun := fun x => (Pi.single (M := fun w : InfinitePlace k => w.Completion) (InfinitePlace.mk τ) ((e1 τ).symm x), 0)
  map_zero' := Prod.ext (by simp; rfl) rfl
  map_add' := fun x y => Prod.ext (by rw [map_add]; exact Pi.single_add ..) (add_zero _).symm
  map_mul' := fun x y => Prod.ext (by rw [map_mul]; exact Pi.single_mul ..) (mul_zero _).symm

theorem p1_i1 (x : ℝ) : p1 τ (i1 τ x) = x := by
  change (Pi.single (ww τ) x : _ → ℝ) (ww τ) = x
  exact Pi.single_eq_same ..

theorem i0_eq (x : ℝ) : i0 τ x = infiniteInclusion (i1 τ x) := by
  refine Prod.ext ?_ rfl
  refine (InfiniteAdeleRing.ringEquiv_mixedSpace k).injective ?_
  refine Eq.trans ?_ ((InfiniteAdeleRing.ringEquiv_mixedSpace k).apply_symm_apply (i1 τ x)).symm
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
  · change InfinitePlace.Completion.extensionEmbeddingOfIsReal v.2 _ = (Pi.single (ww τ) x : _ → ℝ) v
    rcases eq_or_ne v (ww τ) with rfl | h
    · rw [Pi.single_eq_same]
      change InfinitePlace.Completion.extensionEmbeddingOfIsReal _ (Pi.single (M := fun w : InfinitePlace k => w.Completion)
        (InfinitePlace.mk τ) ((e1 τ).symm x) (InfinitePlace.mk τ)) = x
      rw [Pi.single_eq_same]
      exact (e1 τ).apply_symm_apply x
    · rw [Pi.single_eq_of_ne h]
      change InfinitePlace.Completion.extensionEmbeddingOfIsReal _ (Pi.single (M := fun w : InfinitePlace k => w.Completion)
        (InfinitePlace.mk τ) ((e1 τ).symm x) v.1) = 0
      have h2 : v.1 ≠ InfinitePlace.mk τ := fun h' => h (Subtype.ext h')
      rw [Pi.single_eq_of_ne h2, map_zero]
  · change InfinitePlace.Completion.extensionEmbedding v.1 (Pi.single (M := fun w : InfinitePlace k => w.Completion)
        (InfinitePlace.mk τ) ((e1 τ).symm x) v.1) = 0
    have h : v.1 ≠ InfinitePlace.mk τ := fun h' =>
      InfinitePlace.not_isReal_iff_isComplex.2 v.2 (h' ▸ IsTotallyReal.isReal _)
    rw [Pi.single_eq_of_ne h, map_zero]

theorem emb_i0_eq (x : GL (Fin n) ℝ) : (emb (i0 τ) x : G k n) = jE (emb (i1 τ) x) :=
  emb_comp infiniteInclusion (i1 τ) (i0 τ) (i0_eq τ) x

theorem map_adeleRealComponent (g : G k n) : GeneralLinearGroup.map (grA τ) g = GeneralLinearGroup.map (p1 τ) (glInfiniteComponent g) := rfl

end GeneralLinearForms.GodementJacquet.GlobalEmbeddingRealPlace
