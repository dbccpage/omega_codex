import Gln.GaussianModel.Cohomology.GenericBundles.ComplexAction
import Gln.GaussianModel.Cohomology.GenericBundles.CorankLimits.Pencil
import Gln.GaussianModel.Cohomology.Rank.Ultraproduct

noncomputable section

namespace GaussianCohomology.Angles.Exact

open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall.Angles GaussianFoundations.Laurent

variable {R O ι : Type} [OpField R] [Ring O] [Fintype ι] {D : Type*} [Category D] [Preadditive D] (Φ : Frame R O D) (b : ι → O) (j : R →+* R) (y : ι → R)

def graph : AddSubgroup ((Φ.G.obj (unit R) ⟶ Φ.G.obj (unit R)) × R) := AddMonoidHom.range <|
  .mk' (fun a : ι → R => ∑ i, (Φ.G.map (scalar (a i)) ≫ (Φ.op.act (b i)).app _, j (a i) * y i)) (by simp [← Finset.sum_add_distrib, add_mul])

theorem mem_graph (r : R) (n : ι → ℤ) : (Φ.G.map (scalar r) ≫ (Φ.op.act (∑ i, n i • b i)).app _, j r * ∑ i, n i • y i) ∈ graph Φ b j y :=
  ⟨(n · • r), by simp [-zsmul_eq_mul, Preadditive.comp_sum, Finset.mul_sum, prod_mk_sum, smul_mul_assoc, mul_smul_comm]⟩

variable [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (F : RankFn D) (c : ℝ)

def Agrees : Prop := ∀ {p q : Type} [Fintype p] [Fintype q] (A : p → q → ι → R),
  F.r (biproduct.matrix fun s t => ∑ i, Φ.G.map (scalar (A s t i)) ≫ (Φ.op.act (b i)).app _) = c * mrank (.of fun s t => ∑ i, j (A s t i) * y i)

variable {Φ b j y F c}

theorem Agrees.rank (h : Agrees Φ b j y F c) {p q : Type} [Fintype p] [Fintype q] (f : p → q → _) (M : Matrix p q R) (m : ∀ s t, (f s t, M s t) ∈ graph Φ b j y) :
    F.r (biproduct.matrix f) = c * mrank M := by
  choose A e using m
  simp only [AddMonoidHom.mk'_apply, ← prod_mk_sum, Prod.mk.injEq] at e
  simpa only [e] using! h A

variable (span : Submodule.span ℤ (.range b) = ⊤)
include span

theorem Agrees.exists_hom (h : Agrees Φ b odds (fun i => evens (y i)) F c) (pos : 0 < c) : ∃ (κ : O →ₙ+* R) (d e : R), ∀ i, y i * d = κ (b i) ∧ κ (b i) * e = y i := by
  classical
  let P (o) (z : R) := ((Φ.op.act o).app _, evens z) ∈ graph Φ b odds fun i => evens (y i)
  have sum (n : ι → ℤ) : P (∑ i, n i • b i) (∑ i, n i • y i) := by simpa [P, scalar_one] using mem_graph Φ b odds (fun i => evens (y i)) 1 n
  have rank {p : Type} [Fintype p] (m : Matrix p p O) (M : Matrix p p R) (k : ∀ s t, P (m s t) (M s t)) :=
    (h.rank (fun s t => (Φ.op.act (m s t)).app _) (M.map evens) k).trans (congrArg _ (mrank_map M evens))
  have unique {o z w} (u : P o z) (v : P o w) : z = w := by
    have := rank (p := Unit) 0 (.of fun _ _ => z - w) fun _ _ => by simpa [P] using sub_mem u v
    rw [show biproduct.matrix _ = 0 by ext; simp, F.zero] at this
    simpa [pos.ne', mrank_unique, sub_eq_zero] using this
  choose Y m using fun o => show ∃ z, P o z from let ⟨n, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (span.ge (x := o) trivial); ⟨_, e ▸ sum n⟩
  have add (o o') : Y (o + o') = Y o + Y o' := unique (m _) (by simpa [P] using add_mem (m o) (m o'))
  obtain ⟨d, u, v⟩ := exists_reflexive (Y 1)
  have mul (o o') : Y (o * o') = Y o * d * Y o' := by
    let M : Matrix (Fin 2) (Fin 2) R := .of fun s t => Y (![1, o] s * ![1, o'] t)
    have le : mrank M ≤ mrank (.of fun _ _ : Unit => Y 1) := le_of_mul_le_mul_left (by
      rw [← rank _ M fun _ _ => m _, ← rank _ (.of fun _ _ : Unit => Y 1) fun _ _ => m _]
      refine le_of_eq_of_le (congrArg F.r ?_) ((F.right (biproduct.matrix fun s _ => (Φ.op.act (![1, o] s)).app _) _).trans
        (F.left _ (biproduct.matrix fun _ t => (Φ.op.act (![1, o'] t)).app _)))
      ext; simp [Φ.op.mul, biproduct.matrix_desc]) pos
    have := isMatrixRank_mrank.pivot M (z := .diagonal ![d, 0]) (by ext s t; fin_cases s <;> fin_cases t <;> simp [M, v])
    have := norm_le_mrank (M - M * .diagonal ![d, 0] * M) 1 1 |>.trans (show _ ≤ 0 by
      have := u ▸ rank_mul_le_mid (Y 1) d (Y 1)
      simp_all only [mrank_unique, mrank_diagonal, Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, norm_zero]; linarith)
    simpa [Matrix.mul_apply, M, sub_eq_zero] using this
  refine ⟨⟨⟨(Y · * d), by simp [mul, mul_assoc]⟩, by simp [show Y 0 = 0 by simpa using add 0 0], by simp [add, add_mul]⟩, d, Y 1, fun i => ?_⟩
  rw [← unique (w := y i) (m (b i)) (by simpa [Pi.single_apply] using sum (Pi.single i 1))]
  exact ⟨rfl, (mul ..).symm.trans (by rw [mul_one])⟩

theorem Agrees.realises {κ : O →ₙ+* R} {x : R} (h : Agrees Φ b j (fun i => κ (b i) * x) F c) (comm : ∀ o r, Commute (κ o) (j r)) (i : x * x = x)
    (one : κ 1 * x = x) (k : ∀ o, Commute (κ o) x) (l : ∀ r, Commute (j r) x) : Realises Φ.words F c (FreeRing.lift (Sum.elim j κ)) x := by
  have mem (r o) : (Φ.G.map (scalar r) ≫ (Φ.op.act o).app _, j r * (κ o * x)) ∈ graph Φ b j fun i => κ (b i) * x := by
    obtain ⟨n, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (span.ge (x := o) trivial)
    simpa only [map_sum κ, map_zsmul κ, Finset.sum_mul, smul_mul_assoc] using mem_graph Φ b j (fun i => κ (b i) * x) r n
  have mul (w : Word R O) : ∀ z ∈ graph Φ b j fun i => κ (b i) * x,
      (Φ.words.act w ≫ z.1, FreeRing.lift (Sum.elim j κ) w * z.2) ∈ graph Φ b j fun i => κ (b i) * x := by
    refine w.induction_on (fun z m => by simpa using show (-z.1, -z.2) ∈ _ from neg_mem m) ?_ (fun _ _ p q z m => by simpa [add_mul] using add_mem (p z m) (q z m))
      fun _ _ p q z m => by simpa [Operates.mul, mul_assoc] using p _ (q z m)
    rintro s _ ⟨a, rfl⟩
    simp only [AddMonoidHom.mk'_apply, Prod.fst_sum, Prod.snd_sum, Preadditive.comp_sum, Finset.mul_sum, prod_mk_sum]
    refine sum_mem fun i _ => ?_
    obtain r | o := s
    · simpa [Frame.words, scalar_mul, mul_assoc] using mem (r * a i) (b i)
    · simpa [Frame.words, Operates.mul, mul_assoc, (comm o _).left_comm] using mem (a i) (o * b i)
  refine ⟨i, fun w => w.induction_on (by simp) (by simp [k, l]) (by simp +contextual) (by simp +contextual), fun m => h.rank _ _ fun s t => ?_⟩
  simpa [scalar_one, one] using mul (m s t) _ (mem 1 1)

end GaussianCohomology.Angles.Exact
