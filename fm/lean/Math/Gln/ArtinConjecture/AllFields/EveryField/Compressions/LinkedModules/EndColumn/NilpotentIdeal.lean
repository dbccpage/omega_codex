import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.EndColumn
open Gal Gal.Det RankInduction₂ Polynomial
variable {n c k : ℕ} {R K T V : Type} [CommRing R] [Field K] [AddCommGroup V] [Module K V] (h : c + k ≤ n) (i m : Fin (n + 1)) (a b : MatrixVectorAlgebra n R)

theorem subT_zero : blockParameter₂ c k (0 : Fin n → R) = 0 := by ext; simp [blockParameter₂]

def cut : MatrixVectorAlgebra n R →ₐ[R] MatrixVectorAlgebra k R := .ofLinearMap ⟨⟨fun a => .mk (Summands₂.sm c k a.y) (a.u ∘ Summands₂.ed h), fun _ _ => rfl⟩, fun _ _ => rfl⟩ (MatrixVectorAlgebra.ext (Summands₂.submatrix_block_one h) fun _ => rfl) fun a b =>
  MatrixVectorAlgebra.ext ((Summands₂.sm_omul_of_ends (t := 0) h (fun _ _ => rfl) a.y b.y).trans (by rw [subT_zero]; rfl)) fun j => by
    show (a * b).u (Summands₂.ed h j) = (MatrixVectorAlgebra.mk (Summands₂.sm c k a.y) (a.u ∘ Summands₂.ed h) * MatrixVectorAlgebra.mk (Summands₂.sm c k b.y) (b.u ∘ Summands₂.ed h)).u j
    simp [show sh c j.succ = (Summands₂.ed h j).succ from Fin.ext (Summands₂.sh_val h _), show sh c j.castSucc = (Summands₂.ed h j).castSucc from Fin.ext (Summands₂.sh_val h _)]

theorem cut_eq_zero {a : MatrixVectorAlgebra n R} : cut h a = 0 ↔ (∀ i l : Fin (k + 1), a.y (sh c i) (sh c l) = 0) ∧ ∀ j, a.u (Summands₂.ed h j) = 0 := MatrixVectorAlgebra.ext_iff.trans (and_congr_left' Matrix.ext_iff.symm)

def ch : MatrixVectorAlgebra n R →ₐ[R] R := .ofLinearMap ⟨⟨fun a => a.y i i, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (Matrix.one_apply_eq i) fun a b => Gal.Det.triangularAlgebraMul_zero_apply_diag a.y b.y i
theorem ch_eq : a.y i i = ch i a := rfl
theorem ch_aeval_eq_eval (f : R[X]) : ch i (aeval a f) = f.eval (ch i a) := (aeval_algHom_apply ..).symm

def pol (s : Finset (Fin (n + 1))) : R[X] := ∏ j ∈ s, (X - C (ch j a))

theorem cayley : (aeval a (pol a .univ)).y = 0 := by
  have := Ot.aeval_charpoly 0 a.y
  rw [Matrix.charpoly_of_upperTriangular, ← MatrixVectorAlgebra.toOt_eq_of, aeval_algHom_apply] at this
  · simp only [toMat_apply, wt_self, one_mul] at this; exact this
  · intro i l (x : l < i)
    rw [toMat_apply, show Gal.wt (0 : Fin n → R) i l = 0 from Finset.prod_eq_zero (Finset.mem_univ ⟨l, by omega⟩) (if_pos ⟨le_rfl, x⟩), zero_mul]

theorem mul_nil {a b : MatrixVectorAlgebra n R} (x : a.y = 0) (y : b.y = 0) : a * b = 0 := by ext1 <;> simp [x, y]

theorem exists_eta [Nontrivial R] (f : R[X]) : ∃ η, (aeval a f).y = orderPolyShift 0 η a.y := by
  obtain ⟨g, e⟩ : ∃ g : R[X], aeval a f = aeval (a - 1) g := ⟨f.comp (X + 1), by simp [aeval_comp]⟩
  have d : (pol (a - 1) .univ).natDegree = n + 1 := by rw [pol, natDegree_finset_prod_X_sub_C_eq_card, Finset.card_fin]
  have := aeval_eq_sum_range' ((natDegree_modByMonic_lt (q := pol (a - 1) .univ) g (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _) fun e => by simp [e] at d).trans_eq d) (a - 1)
  rw [Finset.sum_range] at this
  exact ⟨_, .trans (by simp [e, modByMonic_eq_sub_mul_div, cayley]) ((congrArg MatrixVectorAlgebra.y this).trans (MatrixVectorAlgebra.poly_y ..))⟩

def pp : MatrixVectorAlgebra n R := aeval a (pol a {m}ᶜ ^ 2)
def om : R := ch m a * (ch m a - ch i a) * (∏ j ∈ Finset.erase {m}ᶜ i, (ch m a - ch j a)) ^ 2

theorem mul_productPolynomial_comm : b * pp m (a * b) = pp m (b * a) * b := by
  rw [pp, pp, show pol (a * b) {m}ᶜ = pol (b * a) {m}ᶜ by simp only [pol, map_mul (ch _), mul_comm]]
  simp only [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, (SemiconjBy.pow_right (mul_assoc b a b).symm _).eq]

variable {i m}

theorem ch_pp_eq_prod_sub_sq (ne : i ≠ m) (l) : ch l (pp m a) = ((ch l a - ch i a) * ∏ j ∈ Finset.erase {m}ᶜ i, (ch l a - ch j a)) ^ 2 := by
  rw [pp, ch_aeval_eq_eval, Finset.mul_prod_erase _ (fun j => ch l a - ch j a) (by simpa)]; simp [pol, eval_prod]

variable (c k m) in
def IsEnd : Prop := ∀ i, i ≠ m ↔ ∃ j : Fin (k + 1), sh c j = i

theorem truncation_productPolynomial_eq_zero (e : IsEnd c k m) : cut h (pp m a) = 0 := by
  rw [pp, ← aeval_algHom_apply, pol, show ({m}ᶜ : Finset _) = Finset.univ.map ⟨_, Summands₂.sh_inj h⟩ by ext i; simpa using e i, Finset.prod_map, sq, map_mul]
  exact mul_nil (cayley (cut h a)) (cayley (cut h a))

theorem corner (e : IsEnd c k m) {E a : MatrixVectorAlgebra n R} (id : E * E = E) (d : ∀ j, ch j E = (Pi.single m 1 : _ → R) j) (l : E * a = a) (r : a * E = a) :
    cut h a = 0 ∧ (a - ch m a • E).y = 0 := by
  have E0 : cut h E = 0 := by
    have := truncation_productPolynomial_eq_zero h E e
    rw [pp, pol, Finset.prod_eq_pow_card (b := X) (by simp +contextual [d]), ← pow_mul, aeval_X_pow, map_pow] at this
    exact (IsIdempotentElem.map id (cut h)).eq_zero_of_isNilpotent ⟨_, this⟩
  have a0 : cut h a = 0 := by rw [← l, map_mul, E0, zero_mul]
  have z {a : MatrixVectorAlgebra n R} (z : cut h a = 0) {i l} (x : i ≠ m) (y : l ≠ m) : a.y i l = 0 := by
    obtain ⟨i, rfl⟩ := (e i).1 x; obtain ⟨l, rfl⟩ := (e l).1 y; exact ((cut_eq_zero h).1 z).1 i l
  suffices ∀ w, E * w = w → w * E = w → ch m w = 0 → w.y = 0 from ⟨a0, this _ (by simp [mul_sub, l, id]) (by simp [sub_mul, r, id]) (by simp [d])⟩
  intro w l r (o : w.y m m = 0)
  have col (i) : w.y i m = 0 := (em (i = m)).elim (fun x => by rw [x, o]) fun x => by
    rw [← l, MatrixVectorAlgebra.mul_y, orderMul_apply]
    exact Finset.sum_eq_zero fun j _ => (em (j = m)).elim (fun y => by simp [y, o]) fun y => by simp [z E0 x y]
  refine Matrix.ext fun i l => (em (l = m)).elim (fun x => by rw [x]; exact col i) fun x => ?_
  rw [← r, MatrixVectorAlgebra.mul_y, orderMul_apply]
  exact Finset.sum_eq_zero fun j _ => (em (j = m)).elim (fun y => by simp [y, col]) fun y => by simp [z E0 y x]

def HasCoordinatesIn (𝒜 : Subalgebra K (T → K)) (x : T → V) : Prop := ∀ φ : V →ₗ[K] K, (fun t => φ (x t)) ∈ 𝒜

variable {𝒜 : Subalgebra K (T → K)}

theorem HasCoordinatesIn.pair [FiniteDimensional K V] {x : T → V} (H : HasCoordinatesIn 𝒜 x) (D : T → V →ₗ[K] K) (d : ∀ v, (D · v) ∈ 𝒜) : (fun t => D t (x t)) ∈ 𝒜 := by
  have b := Module.finBasis K V
  convert 𝒜.sum_mem (t := .univ) fun i _ => mul_mem (H (b.coord i)) (d (b i)) with t
  conv_lhs => rw [← b.sum_repr (x t), map_sum]
  simp

theorem HasCoordinatesIn.pp {x : T → MatrixVectorAlgebra n K} (H : HasCoordinatesIn 𝒜 x) : HasCoordinatesIn 𝒜 fun t => pp m (x t) := by
  have mul {x y : T → MatrixVectorAlgebra n K} (a : HasCoordinatesIn 𝒜 x) (b : HasCoordinatesIn 𝒜 y) : HasCoordinatesIn 𝒜 fun t => x t * y t := fun φ => b.pair (fun t => φ ∘ₗ .mulLeft K (x t)) fun v => a (φ ∘ₗ .mulRight K v)
  have this (s) : HasCoordinatesIn 𝒜 fun t => aeval (x t) (pol (x t) s) := by
    induction s using Finset.cons_induction with
    | empty => simp only [pol, Finset.prod_empty, map_one]; exact fun φ => 𝒜.algebraMap_mem (φ 1)
    | cons j s _ ih =>
      simp only [pol, Finset.prod_cons, map_mul]
      refine mul (fun φ => ?_) ih
      simp only [map_sub, aeval_X, aeval_C]
      exact sub_mem (H φ) (H (φ ∘ₗ Algebra.linearMap K _ ∘ₗ (ch j).toLinearMap))
  simpa only [EndColumn.pp, sq, map_mul] using mul (this _) (this _)

theorem HasCoordinatesIn.om {x : T → MatrixVectorAlgebra n K} (H : HasCoordinatesIn 𝒜 x) : (fun t => om i m (x t)) ∈ 𝒜 := by
  have this (j) := H (ch j).toLinearMap
  convert mul_mem (mul_mem (this m) (sub_mem (this m) (this i))) (pow_mem (𝒜.prod_mem (t := .erase {m}ᶜ i) fun j _ => sub_mem (this m) (this j)) 2) with t
  simp [EndColumn.om]

theorem exists_dense {μ : Fin n → K} (ind : Function.Injective fun a : Fin n → ℕ => ∏ j, μ j ^ a j) :
    ∃ 𝒜 : Subalgebra K ((Fin n → K) → K), HasCoordinatesIn 𝒜 id ∧ ∀ f ∈ 𝒜, (∀ r : ℕ, f (μ ^ r) = 0) → f = 0 := by
  refine ⟨(Pi.algHom K _ fun s : Fin n → K => MvPolynomial.aeval s).range, fun φ => (AlgHom.mem_range _).2 ⟨∑ i, .X i * .C (φ fun j => if i = j then 1 else 0), funext fun s => ?_⟩, ?_⟩
  · show MvPolynomial.aeval s _ = φ s
    simp [φ.pi_apply_eq_sum_univ s]
  rintro _ ⟨P, rfl⟩ (z : ∀ r, P.eval (μ ^ r) = 0)
  have := linearIndependent_iff'.1 ((linearIndependent_monoidHom (Multiplicative ℕ) K).comp _ ((powersHom K).injective.comp (ind.comp (DFunLike.coe_injective (F := Fin n →₀ ℕ)))))
    P.support (P.coeff ·) (funext fun r => by simpa [MvPolynomial.eval_eq', ← Finset.prod_pow, pow_right_comm _ r.toAdd] using z r.toAdd)
  rw [show P = 0 from MvPolynomial.ext _ _ fun d => by simpa using this d, map_zero]

end ArtinAllFields.EF.Rat.LinkedModules.EndColumn
