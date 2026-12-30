import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.KTheory.CohomologyTheory
noncomputable section
namespace ArtinAllFields.ComplexKTheory.GysinRankTwoProjectiveBundle
open Matrix Topology
open scoped ComplexOrder

variable {X Y ι κ : Type} [TopologicalSpace X] [TopologicalSpace Y] [Fintype ι] [Fintype κ]

theorem star_entry (e : ComplexProjectiveSpace ι) (i j : ι) : star (e.1 i j) = e.1 j i := congrFun₂ e.2.2.1 j i

theorem re_diag (e : ComplexProjectiveSpace ι) (i : ι) : ((e.1 i i).re : ℂ) = e.1 i i := Complex.conj_eq_iff_re.1 (star_entry e i i)

theorem sum_col (e : ComplexProjectiveSpace ι) (j : ι) : ∑ i, star (e.1 i j) * e.1 i j = e.1 j j := by
  simp only [star_entry]; exact congrFun₂ e.2.1 j j

theorem norm_le (e : ComplexProjectiveSpace ι) (i j : ι) : ‖e.1 i j‖ ≤ 1 := by
  have h : ∑ j, ∑ i, star (e.1 i j) * e.1 i j = 1 := by simp only [sum_col]; exact e.2.2.2
  simp only [Complex.star_def, Complex.conj_mul'] at h
  have h : ∑ z : ι × ι, ‖e.1 z.2 z.1‖ ^ 2 = 1 := by rw [Fintype.sum_prod_type]; exact_mod_cast h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 <| h ▸
    Finset.single_le_sum (f := fun z : ι × ι => ‖e.1 z.2 z.1‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ (j, i))

instance compactSpace_complexProjectiveSpace : CompactSpace (ComplexProjectiveSpace ι) := by
  refine (isCompact_iff_compactSpace (s := {e : Matrix ι ι ℂ | e * e = e ∧ eᴴ = e ∧ e.trace = 1})).1 ?_
  refine (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset ?_ fun e he i j => by simpa using norm_le ⟨e, he⟩ i j
  refine .and ?_ (.and ?_ ?_) <;> exact isClosed_eq (by fun_prop) (by fun_prop)

theorem eq_vecMulVec (e : ComplexProjectiveSpace ι) {s : ι → ℂ} (h : e.1 *ᵥ s = s) (h1 : star s ⬝ᵥ s = 1) : e.1 = vecMulVec s (star s) := by
  have h' : star s ᵥ* e.1 = star s := by rw [← e.2.2.1, ← star_mulVec, h]
  rw [← sub_eq_zero, ← trace_conjTranspose_mul_self_eq_zero_iff]
  simp [e.2.2.1, Matrix.sub_mul, Matrix.mul_sub, e.2.1, vecMulVec_mul_vecMulVec, h1, mul_vecMulVec e.1, vecMulVec_mul _ _ e.1,
    h, h', e.2.2.2, dotProduct_comm s]

theorem exists_pos (e : ComplexProjectiveSpace ι) : ∃ i, 0 < (e.1 i i).re := by
  by_contra! h
  have h1 : ∑ i, (e.1 i i).re = 1 := by simpa [trace] using congrArg Complex.re e.2.2.2
  linarith [Finset.sum_nonpos (s := .univ) fun i _ => h i]

theorem exists_section (e : C(Y, ComplexProjectiveSpace ι)) (j : ι) (h : ∀ y, 0 < ((e y).1 j j).re) :
    ∃ s : Y → ι → ℂ, Continuous s ∧ ∀ y, (e y).1 *ᵥ s y = s y ∧ star (s y) ⬝ᵥ s y = 1 := by
  have hc i j : Continuous fun y => (e y).1 i j := e.continuous.subtype_val.matrix_elem i j
  refine ⟨fun y => (√((e y).1 j j).re)⁻¹ • fun i => (e y).1 i j, ?_, fun y => ⟨?_, ?_⟩⟩
  · exact ((Complex.continuous_re.comp (hc j j)).sqrt.inv₀ fun y => (Real.sqrt_pos.2 (h y)).ne').smul (continuous_pi fun i => hc i j)
  · rw [mulVec_smul]; exact congrArg _ (funext fun i => congrFun₂ (e y).2.1 i j)
  · have : (star fun i => (e y).1 i j) ⬝ᵥ (fun i => (e y).1 i j) = ((e y).1 j j).re := (sum_col _ j).trans (re_diag _ j).symm
    rw [star_smul, smul_dotProduct, dotProduct_smul, this, smul_smul, star_trivial, ← mul_inv, Real.mul_self_sqrt (h y).le]
    simp [(h y).ne']

theorem pull_hopf_eq (f : C(Y, ComplexProjectiveSpace ι)) (g : C(Y, ComplexProjectiveSpace κ)) (a : Y → Matrix ι κ ℂ) (b : Y → Matrix κ ι ℂ) (ha : Continuous a)
    (hb : Continuous b) (h : ∀ y, a y * b y = (f y).1) (h' : ∀ y, b y * a y = (g y).1) : pull f (hopf ι) = pull g (hopf κ) := by
  unfold pull hopf
  rw [map_cls, map_cls]
  refine cls_eq _ _ (.of fun i j => ⟨_, ha.matrix_elem i j⟩) (.of fun i j => ⟨_, hb.matrix_elem i j⟩) ?_ ?_ <;> ext i j y
  · simpa [Matrix.mul_apply] using congrFun₂ (h y) i j
  · simpa [Matrix.mul_apply] using congrFun₂ (h' y) i j

theorem hopf_unit : hopf Unit = 1 := by
  refine (cls_eq _ (mul_one (1 : Matrix Unit Unit _)) 1 1 ?_ (mul_one 1)).trans (cls_one.trans (by simp))
  ext i j e
  rw [Matrix.mul_one]
  exact e.2.2.2.symm.trans (Fintype.sum_unique _)

def push (S : Matrix κ ι ℂ) (q : ComplexProjectiveSpace ι) (h : Sᴴ * S * q.1 = q.1) : ComplexProjectiveSpace κ :=
  ⟨S * q.1 * Sᴴ, by
    rw [show S * q.1 * Sᴴ * (S * q.1 * Sᴴ) = S * (q.1 * (Sᴴ * S * q.1)) * Sᴴ by simp only [Matrix.mul_assoc], h, q.2.1],
    by simp [q.2.2.1, Matrix.mul_assoc], by rw [trace_mul_cycle, h, q.2.2.2]⟩

theorem continuous_push {S : Y → Matrix κ ι ℂ} {q : Y → ComplexProjectiveSpace ι} (hS : Continuous S) (hq : Continuous q) (h : ∀ y, _) :
    Continuous fun y => push (S y) (q y) (h y) :=
  ((hS.matrix_mul hq.subtype_val).matrix_mul hS.matrix_conjTranspose).subtype_mk _

theorem pull_push [DecidableEq ι] (f : C(Y, ComplexProjectiveSpace ι)) (g : C(Y, ComplexProjectiveSpace κ)) (S : Y → Matrix κ ι ℂ) (hS : Continuous S)
    (h1 : ∀ y, (S y)ᴴ * S y = 1) (h : ∀ y, S y * (f y).1 * (S y)ᴴ = (g y).1) : pull g (hopf κ) = pull f (hopf ι) :=
  pull_hopf_eq g f _ _ (hS.matrix_mul f.continuous.subtype_val) hS.matrix_conjTranspose h fun y => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

theorem pull_bijective (φ : X ≃ₜ Y) : Function.Bijective (pull (φ : C(X, Y))) :=
  Function.bijective_iff_has_inverse.2 ⟨pull (φ.symm : C(Y, X)), fun x => by simp [pull_pull], fun x => by simp [pull_pull]⟩

variable (E : C(X, Matrix κ κ ℂ))

abbrev PB := {z : X × ComplexProjectiveSpace κ // E z.1 * z.2.1 = z.2.1}

def base : C(PB E, X) := ⟨fun z => z.1.1, by fun_prop⟩

def taut : K (PB E) := pull ⟨fun z => z.1.2, by fun_prop⟩ (hopf κ)

instance [CompactSpace X] : CompactSpace (PB E) :=
  isCompact_iff_compactSpace.1 (isClosed_eq (by fun_prop) (by fun_prop)).isCompact

theorem isFreeOn_of_frame [CompactSpace Y] [T2Space Y] (f : C(Y, X)) (S : Y → Matrix κ (Fin 2) ℂ) (hS : Continuous S)
    (h1 : ∀ y, (S y)ᴴ * S y = 1) (h2 : ∀ y, S y * (S y)ᴴ = E (f y)) :
    IsFreeOn (Fib.fst f (base E)) fun i => pull (Fib.snd f (base E)) (![1, taut E - 1] i) := by
  have h3 (z : Fib f (base E)) : S z.1.1 * (S z.1.1)ᴴ * z.1.2.1.2.1 = z.1.2.1.2.1 := by rw [h2, z.2]; exact z.1.2.2
  have h4 y {μ : Type} (M : Matrix (Fin 2) μ ℂ) : (S y)ᴴ * (S y * M) = M := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  let φ : Y × ComplexProjectiveSpace (Fin 2) ≃ₜ Fib f (base E) :=
    { toFun z := ⟨(z.1, ⟨(f z.1, push (S z.1) z.2 (by simp [h1])), by simp [push, ← h2, Matrix.mul_assoc, h4]⟩), rfl⟩
      invFun z := (z.1.1, push (S z.1.1)ᴴ z.1.2.1.2 (by simpa using h3 z))
      left_inv z := by simp [push, Matrix.mul_assoc, h4, h1]
      right_inv z := by
        refine Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext z.2 (Subtype.ext ?_))))
        have := congrArg conjTranspose (h3 z)
        simp only [conjTranspose_mul, conjTranspose_conjTranspose, z.1.2.1.2.2.2.1, ← Matrix.mul_assoc] at this
        simpa [push, ← Matrix.mul_assoc, h3] using this
      continuous_toFun := by exact (continuous_fst.prodMk ((f.continuous.fst'.prodMk (continuous_push hS.fst' continuous_snd _)).subtype_mk _)).subtype_mk _
      continuous_invFun := by exact Continuous.prodMk (by fun_prop) (continuous_push (by fun_prop) (by fun_prop) _) }
  have ht : pull (toContinuousMap φ) (pull (Fib.snd f (base E)) (taut E)) = pull .snd (hopf (Fin 2)) := by
    rw [taut, pull_pull, pull_pull]
    exact pull_push _ _ (fun z => S z.1) hS.fst' (fun _ => h1 _) fun _ => rfl
  have hb x : pull (toContinuousMap φ) (pull (Fib.fst f (base E)) x) = pull .fst x := pull_pull _ _ _
  refine ((pull_bijective φ).of_comp_iff' _).1 ?_
  convert (bott Y).comp (finTwoArrowEquiv (K Y)).bijective using 1
  ext x
  simp [ht, hb]

theorem exists_pole [DecidableEq ι] (e : C(X, ComplexProjectiveSpace ι)) (S : Matrix κ ι ℂ) (h1 : Sᴴ * S = 1) (h : ∀ x, E x * (S * (e x).1) = S * (e x).1) :
    ∃ σ : C(X, PB E), (∀ a, pull σ (pull (base E) a) = a) ∧ pull σ (taut E) = pull e (hopf ι) ∧
      ∀ x, (σ x).1.2.1 = S * (e x).1 * Sᴴ := by
  let q : C(X, ComplexProjectiveSpace κ) := ⟨_, continuous_push (S := fun _ => S) continuous_const e.continuous fun x => by rw [h1, Matrix.one_mul]⟩
  have hq x : E x * (q x).1 = (q x).1 := (Matrix.mul_assoc _ _ _).symm.trans (congrArg (· * Sᴴ) (h x))
  refine ⟨⟨fun x => ⟨(x, q x), hq x⟩, by fun_prop⟩,
    fun a => (pull_pull _ _ _).trans (pull_id a), ?_, fun _ => rfl⟩
  rw [taut, pull_pull]
  exact pull_push _ _ (fun _ => S) continuous_const (fun _ => h1) fun _ => rfl

variable (e : C(X, ComplexProjectiveSpace ι))

def plus : C(X, Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℂ) := ⟨fun x => fromBlocks (e x).1 0 0 1, by fun_prop⟩

theorem isFreeOn_plus [CompactSpace X] [T2Space X] : IsFreeOn (base (plus e)) ![1, taut (plus e) - 1] := by
  refine leray_hirsch _ _ fun x => ?_
  obtain ⟨j, hj⟩ := exists_pos (e x)
  refine ⟨{x | 0 < ((e x).1 j j).re},
    (isOpen_lt continuous_const (Complex.continuous_re.comp (e.continuous.subtype_val.matrix_elem j j))).mem_nhds hj,
    fun Y _ _ _ f hf => ?_⟩
  obtain ⟨s, hs, h⟩ := exists_section (e.comp f) j hf
  refine isFreeOn_of_frame _ f (fun y => .of (Sum.elim (fun i => ![s y i, 0]) fun _ => ![0, 1])) ?_ (fun y => ?_) fun y => ?_
  · refine continuous_matrix ?_
    rintro (i | i) k <;> fin_cases k <;> simp <;> fun_prop
  · have : ∑ i, (starRingEnd ℂ) (s y i) * s y i = 1 := (h y).2
    ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, this]
  · have := eq_vecMulVec (e (f y)) (h y).1 (h y).2
    ext (a | a) (b | b) <;> simp [Matrix.mul_apply, plus, this, vecMulVec_apply]

theorem equator_mapsTo_circleBundle (z : PB (plus e)) (h : (z.1.2.1 (.inr ()) (.inr ())).re = 1 / 2) :
    (e z.1.1).1 = vecMulVec (fun i => z.1.2.1 (.inl i) (.inr ()) * 2) (star fun i => z.1.2.1 (.inl i) (.inr ()) * 2) := by
  obtain ⟨⟨x, q⟩, hz⟩ := z
  dsimp only at h hz ⊢
  refine eq_vecMulVec _ (funext fun i => ?_) ?_
  · simpa [Matrix.mul_apply, plus, mulVec, dotProduct, ← mul_assoc, ← Finset.sum_mul] using congrFun₂ hz (.inl i) (.inr ())
  · have h1 : q.1 (.inr ()) (.inr ()) = 1 / 2 := by rw [← re_diag, h]; simp
    have h2 := sum_col q (.inr ())
    simp only [Fintype.sum_sum_type, Fintype.sum_unique, star_entry, PUnit.default_eq_unit, h1] at h2
    simp only [dotProduct, Pi.star_apply, star_mul', star_entry, star_ofNat, mul_mul_mul_comm _ (2 : ℂ) (q.1 _ _), ← Finset.sum_mul]
    linear_combination 4 * h2

end ArtinAllFields.ComplexKTheory.GysinRankTwoProjectiveBundle
