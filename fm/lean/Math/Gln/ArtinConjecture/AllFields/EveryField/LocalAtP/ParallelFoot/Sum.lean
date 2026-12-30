import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Sum
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.ParallelFoot
open ArtinSoluble Gal RankInduction₂ Lo
open Summands₂ (sm Ends)
open scoped Classical Matrix
variable {p n c k : ℕ} [Fact p.Prime] {D : Setting p} {O Λ R R' : Type} [CommRing R] [CommRing R'] [CommRing O] [PComplete p O] [CommRing Λ] [Algebra O R] [Algebra Λ R]

variable (O Λ) in
structure IsFlaggedParallel (Y : TriangularComponentFamily D n R) : Prop where
  loc : ∀ v, At {} v O Λ (Y v)
  eq : par Y = Y

def summandMatrixFamily (c k : ℕ) (Y : TriangularComponentFamily D n R) : TriangularComponentFamily D k R := fun v g => sm c k (Y v g)

theorem subBlock_subBlock {c' k'} (h : c' + k' ≤ k) (y : Mat n R) : sm c' k' (sm c k y) = sm (c + c') k' y := by
  ext; simp only [Matrix.submatrix_apply, Summands₂.sh_sh h]

theorem IsFlaggedParallel.sub {Y : TriangularComponentFamily D n R} (h : IsFlaggedParallel O Λ Y) (le : c + k ≤ n) : IsFlaggedParallel O Λ (summandMatrixFamily c k Y) := by
  refine ⟨fun v => ?_, .trans ?_ (congrArg (summandMatrixFamily c k) h.eq)⟩
  · have h := h.loc v
    have tr (g) : sm c k (Y v g) ∈ tri k R (up v.1) := fun i j o => h.tri g _ _ (by simpa only [Out, Fin.lt_def, Summands₂.sh_val le, add_lt_add_iff_left] using o)
    exact ⟨tr, by rw [summandMatrixFamily, h.one, Summands₂.submatrix_block_one le], fun a b => by rw [summandMatrixFamily, h.map_mul_eq_omul 0, Summands₂.sm_omul_of_ends (t := 0) le fun _ _ => rfl, triangularAlgebraMul_eq_mul_of_triangular _ (tr a) (tr b)]; rfl,
      fun _ _ => h.cont _ _, fun g _ => h.tors g _, nofun, nofun, nofun, nofun⟩
  · funext v g; simp only [par, summandMatrixFamily]; split <;> rfl

structure Two (n : ℕ) where
  (c k : Bool → ℕ)
  h : c false = 0 ∧ c true = k false + 1 ∧ c true + k true = n ∨ c true = 0 ∧ c false = k true + 1 ∧ c false + k false = n

namespace Two
variable (C : Two n)
def edge : ℕ := C.c false + C.c true - 1
def I : Set (Fin (n + 1)) := {i | C.c true ≤ i.1 ∧ i.1 ≤ C.c true + C.k true}
theorem le (s) : C.c s + C.k s ≤ n := by have := C.h; cases s <;> omega
abbrev emb (s : Bool) (i : Fin (C.k s + 1)) : Fin (n + 1) := sh (C.c s) i
theorem emb_val (s i) : (C.emb s i).1 = C.c s + i := Summands₂.sh_val (C.le s) i
theorem mem_I {s i} : C.emb s i ∈ C.I ↔ s := by have := C.h; cases s <;> simp [I, C.emb_val] <;> omega
theorem across_emb {s s' i k} : Across {C.edge} (C.emb s i) (C.emb s' k) ↔ s ≠ s' := by
  have := C.h
  cases s <;> cases s' <;> simp [Across, edge, C.emb_val] <;> omega
theorem emb_ne {s s'} (h : s ≠ s') (i k) : C.emb s i ≠ C.emb s' k := fun e => h (Bool.eq_iff_iff.2 ((C.mem_I (i := i)).symm.trans (e ▸ C.mem_I)))
theorem ends_iff {s} {j : Fin n} : j.1 ∈ ends (C.c s) (C.k s) ↔ j.1 = C.edge := by
  have := C.h
  cases s <;> simp only [ends, Set.mem_setOf_eq, edge] <;> omega

def halves : (Σ s, Fin (C.k s + 1)) ≃ Fin (n + 1) := .ofBijective (fun a => C.emb a.1 a.2)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun ⟨s, i⟩ ⟨s', k⟩ e => by
    obtain rfl : s = s' := by_contra (C.emb_ne · _ _ e)
    rw [Summands₂.sh_inj (C.le s) (a₁ := i) e], by have := C.h; simp; omega⟩)
theorem all_emb {Φ : Fin (n + 1) → Prop} (h : ∀ s i, Φ (C.emb s i)) : ∀ i, Φ i := C.halves.surjective.forall.2 fun _ => h _ _
theorem ext_emb {α : Type} {x y : Mat n α} (h : ∀ s i s' k, x (C.emb s i) (C.emb s' k) = y (C.emb s i) (C.emb s' k)) : x = y :=
  Matrix.ext (C.all_emb fun s i => C.all_emb (h s i))

def bd (y : ∀ s, Mat (C.k s) R) : Mat n R := (Matrix.blockDiagonal' y).submatrix C.halves.symm C.halves.symm

variable {x y : ∀ s, Mat (C.k s) R} {t : Fin n → R}

@[simp] theorem bd_eq {s i k} : C.bd y (C.emb s i) (C.emb s k) = y s i k := by
  show C.bd y (C.halves ⟨s, i⟩) (C.halves ⟨s, k⟩) = _
  simp [Two.bd]
@[simp] theorem bd_ne {s s' i k} (h : s ≠ s') : C.bd y (C.emb s i) (C.emb s' k) = 0 := by
  show C.bd y (C.halves ⟨s, i⟩) (C.halves ⟨s', k⟩) = _
  simp [Two.bd, Matrix.blockDiagonal'_apply_ne _ _ _ h]
theorem subBlock_blockDiag_ranks {s} : sm (C.c s) (C.k s) (C.bd y) = y s := by ext; exact C.bd_eq
theorem bd_one (h : ∀ s, y s = 1) : C.bd y = 1 := by rw [show y = 1 from funext h]; simp [Two.bd]
theorem bd_transpose : (C.bd y)ᵀ = C.bd fun s => (y s)ᵀ := C.ext_emb (by simp)
theorem bd_map (f : R → R') (z : f 0 = 0) : (C.bd y).map f = C.bd fun s => (y s).map f := C.ext_emb (by simp [z])
theorem sum_emb (f : Fin (n + 1) → R) : ∑ i, f i = ∑ s, ∑ i, f (C.emb s i) := (C.halves.sum_comp f).symm.trans (Fintype.sum_sigma _)
theorem bd_mul : C.bd x * C.bd y = C.bd fun s => x s * y s := C.ext_emb (by simp [Matrix.mul_apply, C.sum_emb])
theorem blockDiag_twistedMul : triangularAlgebraMul t (C.bd x) (C.bd y) = C.bd fun s => triangularAlgebraMul (blockParameter₂ (C.c s) (C.k s) t) (x s) (y s) :=
  C.ext_emb (by simp [orderMul_apply, C.sum_emb, Summands₂.cst_sub (C.le _)])

theorem vandermondeDiagonals_blockDiag (z : ∀ s, Ends (C.c s) (C.k s) t) (y) : vandermondeDiagonals t (C.bd fun s => sm (C.c s) (C.k s) y) = vandermondeDiagonals t y := Matrix.ext (C.all_emb fun s k i => by
  have := (z s).chart (C.le s) (Pi.single i 1) (C.bd fun s => sm (C.c s) (C.k s) y)
  rw [C.subBlock_blockDiag_ranks, ← (z s).chart (C.le s)] at this
  simpa [orderPolyShift_diag] using congrFun₂ this k k)

theorem bd_chart (z : ∀ s, Ends (C.c s) (C.k s) t) (u : IsUnit (vandermondeDiagonals t (C.bd y)).det) (us : ∀ s, IsUnit (vandermondeDiagonals (blockParameter₂ (C.c s) (C.k s) t) (y s)).det)
    (h : ∀ s, ∃ η, x s = 1 + orderPolyShift (blockParameter₂ (C.c s) (C.k s) t) η (y s)) : ∃ η, C.bd x = 1 + orderPolyShift t η (C.bd y) := by
  obtain ⟨η, e⟩ := Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 u) fun k => C.bd x k k - 1
  refine ⟨η, C.ext_emb fun s i s' k => ?_⟩
  obtain rfl | ne := eq_or_ne s s'
  · obtain ⟨ξ, h⟩ := h s
    obtain ⟨ξ', c⟩ : ∃ ξ', _ = 1 + orderPolyShift _ ξ' _ := ⟨_, (z s).chart (C.le s) η (C.bd y)⟩
    rw [C.subBlock_blockDiag_ranks] at c
    obtain rfl : ξ = ξ' := chart_inj (us s) fun k => by rw [← c, ← h]; simp [orderPolyShift_diag, e]
    rw [C.bd_eq, h, ← c]; rfl
  · have (m : ℕ) : opow t (C.bd y - 1) m = C.bd fun s => opow (blockParameter₂ (C.c s) (C.k s) t) (y s - 1) m := by
      rw [show C.bd y - 1 = C.bd fun s => y s - 1 by rw [← C.bd_one (R := R) fun _ => rfl]; exact C.ext_emb (by simp)]
      induction m with
      | zero => rw [opow_zero, C.bd_one fun _ => opow_zero _ _]
      | succ m ih => simp only [opow_succ, ih, C.blockDiag_twistedMul]
    simp [orderPolyShift, Matrix.sum_apply, this, ne, C.emb_ne ne]

theorem splits {P : Pl D Empty n R} (z : Ends (C.c false) (C.k false) P.t) : P.Splits 0 C.I := fun i m k h h' => by
  have : cst P.t i m k = 0 := have := C.h; Finset.prod_eq_zero (Finset.mem_univ ⟨C.edge, by rw [edge]; omega⟩)
    ((if_pos (by simp only [I, edge, Set.mem_setOf_eq] at h h' ⊢; omega)).trans (z _ (C.ends_iff.2 rfl)))
  rw [Pl.mul, dmul_zero_exp_eq_omul]
  ext a b
  rw [orderMul_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun c _ => by simp only [Matrix.single_apply]; split_ifs <;> simp_all

theorem bd_cont {T : Type} [TopologicalSpace T] {y : T → ∀ s, Mat (C.k s) R} (h : ∀ s i k, IsCont Λ (y · s i k)) : ∀ i k, IsCont Λ fun g => C.bd (y g) i k :=
  C.all_emb fun s i => C.all_emb fun s' k => by
    obtain rfl | ne := eq_or_ne s s'
    · simpa only [C.bd_eq] using h s i k
    · simp only [C.bd_ne ne]; exact .const 0

def bdY (y : ∀ s, TriangularComponentFamily D (C.k s) R) : TriangularComponentFamily D n R := fun v g => C.bd (y · v g)

theorem flag_sum (t) {y : ∀ s, TriangularComponentFamily D (C.k s) R} (H : ∀ s, IsFlaggedParallel O Λ (y s)) : Lo.Flag { cut := fun _ => {C.edge} } O Λ t (C.bdY y) ∧ par (C.bdY y) = C.bdY y := by
  have h (s) := (H s).loc
  refine ⟨⟨nofun, nofun, fun v => ⟨fun g => mem_tri.2 (C.all_emb fun s i => C.all_emb fun s' k o => ?_), C.bd_one fun s => (h s v).one,
    fun _ _ => by simp only [Two.bdY, C.bd_mul, (h _ v).mul], C.bd_cont fun s => (h s v).cont, fun g => C.all_emb fun s i m => C.bd_eq.trans ((h s v).tors g i m),
    nofun, fun g => C.all_emb fun s i => C.all_emb fun s' k c => C.bd_ne (C.across_emb.1 c), nofun, nofun⟩⟩, .trans ?_ (congrArg C.bdY (funext fun s => (H s).eq))⟩
  · obtain rfl | ne := eq_or_ne s s'
    exacts [C.bd_eq.trans ((h s v).tri g i k (by simpa only [Out, Fin.lt_def, C.emb_val, add_lt_add_iff_left] using o)), C.bd_ne ne]
  · funext v g; simp only [par, Two.bdY, C.bd_transpose]; split <;> rfl

theorem exists_sum {S} {P : ∀ s, Pl D Empty (C.k s) R} (h : ∀ s, IsPlainSolution 0 D.F Λ S (P s)) (uj : ∀ s v, IsScaledMulUnit 0 (P s).t (P s).l ((P s).j v).y)
    (z : ∀ s, Ends (C.c s) (C.k s) t) (ht : ∀ s, blockParameter₂ (C.c s) (C.k s) t = (P s).t) (loc : IsPlainLocalData 0 D.F Λ (flag t (C.bdY fun s => ys (P s).toLoc)) Empty.elim)
    (u : ∀ v : TamePrime D.K, v.1 ∈ S.primes → IsUnit (vandermondeDiagonals t (C.bd fun s => (P s).r (frob v.1))).det ∧ ∀ s, IsUnit (vandermondeDiagonals (P s).t ((P s).r (frob v.1))).det) :
    ∃ x η, IsPlainSolution 0 D.F Λ S ⟨⟨flag t (C.bdY fun s => ys (P s).toLoc), x, η, fun v => ⟨C.bd fun s => ((P s).j v).y, 0⟩⟩, Empty.elim, fun g => C.bd fun s => (P s).r g⟩ := by
  have mul (x y) : scaledMul 0 t Empty.elim (C.bd x) (C.bd y) = C.bd fun s => (P s).mul 0 (x s) (y s) := by simp only [Pl.mul, dmul_zero_exp_eq_omul, C.blockDiag_twistedMul, ht]
  have st (g) {y : ∀ s, Mat (C.k s) R} (u : ∀ s, IsScaledMulUnit 0 (P s).t (P s).l (y s)) : star D 0 t Empty.elim g (C.bd y) = C.bd fun s => star D 0 (P s).t (P s).l g (y s) := by
    by_cases m : g ∈ D.E.E
    · simp only [star_of_mem m]
    · exact isAssociativeExponents_zero.star_eq m (by rw [C.bd_transpose, mul]; exact C.bd_one fun s => isAssociativeExponents_zero.mul_star m (u s))
  have (v : TamePrime D.K) : ∃ η, (v.1 ∉ S.primes → η = 0) ∧ (C.bd fun s => (P s).r (tau v.1)) = 1 + orderPolyShift t η (C.bd fun s => (P s).r (frob v.1)) := by
    by_cases m : v.1 ∈ S.primes
    · refine (C.bd_chart z (u v m).1 (by simpa only [ht] using (u v m).2) fun s => ⟨(P s).η v, ?_⟩).imp fun _ e => ⟨absurd m, e⟩
      simp only [(h s).chart, ht, Pl.mul, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, orderPolyShift]
    · exact ⟨0, fun _ => rfl, by simpa [orderPolyShift] using C.bd_one fun s => by simp [(h s).chart, (h s).η_zero v m]⟩
  choose η η0 ch using this
  refine ⟨fun g => ⟨C.bd fun s => (P s).r g, 0⟩, η, loc, fun g c => C.bd_one fun s => (h s).junk g c, fun g a k b => ?_, C.bd_cont fun s => (h s).cont,
    fun _ => rfl, fun g c => C.bd_one fun s => (h s).unr g c, fun v => ?_, η0, fun _ => rfl, fun v g => ?_, fun v m => ?_⟩ <;>
    dsimp only [Pl.mul, flag, Two.bdY]
  · rw [st g fun s => (h s).unit_r isAssociativeExponents_zero k, mul]; exact congrArg C.bd (funext fun s => (h s).mul g a k b)
  · simp only [ch, dmul_zero_exp_eq_omul, iterate_omul_one_eq_opow, orderPolyShift]
  · rw [mul, mul]; exact congrArg C.bd (funext fun s => (h s).frame v g)
  · rw [st _ fun s => uj s _, mul]; exact congrArg C.bd (funext fun s => (h s).j_link v m)
end Two
end ArtinAllFields.EF.LocalAtP.ParallelFoot
