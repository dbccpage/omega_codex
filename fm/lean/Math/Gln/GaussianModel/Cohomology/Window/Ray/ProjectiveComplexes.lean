import Gln.GaussianModel.Cohomology.Window.Ray.Algebra

noncomputable section
namespace GaussianCohomology
open RamanujanBound RamanujanBound.Variety Function Finset
variable {k : Type} [Field k] {X : Variety k} {Λ B σ p l m n : Type} [Ring Λ] [Algebra k Λ] [Ring B] [Algebra k B] [Fintype p] [Fintype l] [Fintype m]

namespace WindowAlgebraModule
variable (V : WindowAlgebraModule k Λ B)

theorem mat_diagonal [DecidableEq m] (e : m → B) (v) : V.mat (.diagonal e) v = fun i => V.act (e i) (v i) := funext fun j => by
  rw [mat_apply, Fintype.sum_eq_single j] <;> simp +contextual

theorem mat_stack (a : Matrix l n B) (b : Matrix m n B) (v) : V.mat (.of (Sum.elim a b)) v = V.mat a (v ∘ .inl) + V.mat b (v ∘ .inr) :=
  funext fun j => (V.mat_apply ..).trans ((Fintype.sum_sum_type _).trans (congrArg₂ (· + ·) (V.mat_apply a _ j) (V.mat_apply b _ j)).symm)

theorem mat_triangle {q : Type} (a : Matrix l n B) (b : Matrix l q B) (c : Matrix m q B) (v w) :
    V.mat (.fromBlocks a b 0 c) (Sum.elim v w) = Sum.elim (V.mat a v) (V.mat b v + V.mat c w) := by ext (j | j) <;> simp [mat_apply]

theorem mat_act {a : Matrix m n B} {e} (h : ∀ i j, e * a i j = a i j) (v : m → V) : V.mat a (fun i => V.act e (v i)) = V.mat a v := by
  ext; simp [mat_apply, ← act_mul, h]

theorem act_mat {a : Matrix m n B} {e} (h : ∀ i j, a i j * e = a i j) (v j) : V.act e (V.mat a v j) = V.mat a v j := by simp [mat_apply, ← act_mul, h]

end WindowAlgebraModule

namespace Test
variable {d : Test B}

variable (k d) in
structure Corner (e : B) (b : Matrix l m B) (a : Matrix m n B) : Prop where
  idem : e * e = e
  left (i j) : b i j * e = b i j
  right (i j) : e * a i j = a i j
  exact ⦃Λ : Type⦄ [Ring Λ] [Algebra k Λ] ⦃V : WindowAlgebraModule k Λ B⦄ : d.Regular V → ∀ v : m → V, (∀ i, V.act e (v i) = v i) → (V.mat a v = 0 ↔ ∃ w, V.mat b w = v)

variable {e f : B} {c : Matrix p l B} {b : Matrix l m B} {a : Matrix m n B}

theorem Corner.resolves [DecidableEq m] (h : d.Corner k e b a) : d.Resolves k (.of (Sum.elim b (Matrix.diagonal fun _ => 1 - e))) a := fun Λ _ _ V r v => by
  have idem (v) : V.act e (V.act e v) = V.act e v := by rw [← V.act_mul, h.idem]
  rw [← V.mat_act h.right, h.exact r _ fun _ => idem _]
  refine ⟨fun ⟨w, q⟩ => ⟨Sum.elim w v, ?_⟩, fun ⟨w, q⟩ => ⟨w ∘ .inl, ?_⟩⟩
  · rw [V.mat_stack, V.mat_diagonal]; ext; simp [q]
  · rw [← q, V.mat_stack, V.mat_diagonal]; ext; simp [idem, V.act_mat h.left]

theorem Corner.resolved (h : d.Corner k e b a) (h' : d.Corner k f c b) : d.Resolved k a := by
  classical
  obtain ⟨p, _, c, g⟩ : d.Flat k b := ⟨_, inferInstance, _, h'.resolves⟩
  refine ⟨_, inferInstance, _, h.resolves, _, inferInstance, .fromBlocks c 0 0 (.diagonal fun _ : m => e), fun Λ _ _ V r v => ?_⟩
  have idem (v) : V.act e (V.act e v) = V.act e v := by rw [← V.act_mul, h.idem]
  rw [V.mat_stack, V.mat_diagonal]
  refine ⟨fun z => ?_, ?_⟩
  · have o : V.mat b (v ∘ .inl) = 0 := funext fun i => by simpa [idem, V.act_mat h.left] using congr(V.act e ($z i))
    obtain ⟨w, q⟩ := (g r _).1 o
    refine ⟨Sum.elim w (v ∘ .inr), ?_⟩
    rw [V.mat_triangle, V.mat_diagonal, q]
    ext (i | i)
    exacts [rfl, .symm (by simpa [o, sub_eq_zero] using congrFun z i)]
  · rintro ⟨w, rfl⟩
    rw [← Sum.elim_comp_inl_inr w, V.mat_triangle, V.mat_diagonal]
    ext; simp [idem, (g r).apply_apply_eq_zero]

theorem exists_corner [DecidableEq m] (a : Matrix m m B) (e : m → B) (level : m → ℕ) (idem : ∀ i, e i * e i = e i) (l : .diagonal e * a = a) (r : a * .diagonal e = a) (sq : a * a = 0)
    (z : ∀ i j, level j ≠ level i + 1 → a i j = 0) : ∃ d : Test B, ∀ (Λ : Type) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ B),
      d.Regular V ↔ ∀ v, V.mat (.diagonal e) v = v → V.mat a v = 0 → ∃ w, V.mat (.diagonal e) w = w ∧ V.mat a w = v := by
  refine ⟨⟨m ⊕ m, .fromBlocks a (1 - .diagonal e) 0 a, by simp [Matrix.fromBlocks_multiply, mul_sub, sub_mul, *], Sum.elim level (level · + 1), ?_⟩, fun Λ _ _ V => ?_⟩
  · rintro (i | i) (j | j) h
    exacts [z i j h, by simp [show i ≠ j by rintro rfl; exact h rfl], rfl, z i j (by simpa using h)]
  have s : Surjective fun p : (m → V) × (m → V) => Sum.elim p.1 p.2 := fun f => ⟨(_, _), Sum.elim_comp_inl_inr f⟩
  have sub (v) : V.mat (1 - .diagonal e) v = v - V.mat (.diagonal e) v := by rw [← Matrix.diagonal_one, Matrix.diagonal_sub, V.mat_diagonal, V.mat_diagonal]; ext; simp
  have ee (v) : V.mat (.diagonal e) (V.mat (.diagonal e) v) = V.mat (.diagonal e) v := by simp [V.mat_mat, idem]
  have ea (v) : V.mat a (V.mat (.diagonal e) v) = V.mat a v := by rw [V.mat_mat, l]
  have ae (v) : V.mat (.diagonal e) (V.mat a v) = V.mat a v := by rw [V.mat_mat, r]
  have o (v w : m → V) : Sum.elim v w = 0 ↔ v = 0 ∧ w = 0 := by rw [← Sum.elim_zero_zero, Sum.elim_eq_iff]
  simp only [Regular, s.forall, s.exists, Prod.forall, Prod.exists, V.mat_triangle, Sum.elim_eq_iff, o, sub]
  refine ⟨fun h v p q => ?_, fun h v w ⟨p, q⟩ => ?_⟩
  · obtain ⟨w, _, rfl, -⟩ := h v 0 (by simp [p, q])
    exact ⟨_, ee w, ea w⟩
  · have c : V.mat a w = 0 := by simpa [ee, ae] using congr(V.mat (.diagonal e) $q)
    obtain ⟨x, hx, rfl⟩ := h v (.symm (by simpa [c, sub_eq_zero] using q)) p
    obtain ⟨y, -, hy⟩ := h _ (ee w) ((ea w).trans c)
    exact ⟨x + (w - V.mat (.diagonal e) w), y, by simp [ee, ea, hx, hy]⟩

end Test

namespace Window.Ray
variable [Fintype σ] [LinearOrder σ] (S : X.System σ) (n : ℕ)

omit [Fintype σ] [LinearOrder σ] in
theorem mem_range_e {S : X.System σ} {n} {V : WindowAlgebraModule k Λ (Alg S n)} {i v} : v ∈ (V.act ((univ S n).e i)).range.toAddSubgroup ↔ V.act ((univ S n).e i) v = v :=
  ⟨by rintro ⟨v, rfl⟩; rw [← V.act_mul, ((univ S n).ortho.idem i).eq], fun e => ⟨v, e⟩⟩

theorem exists_strand (g : ℤ) : ∃ d : Test (Alg S n), ∀ (Λ : Type) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ (Alg S n)), d.Regular V ↔ Koszul V g := by
  let r := univ S n
  let c (T U : Finset σ) : MvPolynomial σ k := RamanujanBound.Koszul.coef MvPolynomial.X U T
  have comm (T U) : r.x (c T U) * r.e (g + #U) = r.e (g + #T) * r.x (c T U) := by
    simp only [c, RamanujanBound.Koszul.coef, map_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun i h => ?_
    split_ifs with q
    · rw [map_zsmul, smul_mul_assoc, mul_smul_comm, r.e_x, ← card_erase_add_one h, q, Nat.cast_succ, add_assoc]
    · simp
  have sq (T U) : ∑ R, c T R * c R U = 0 := by
    simpa [RamanujanBound.Koszul.d_eq_sum, Pi.single_apply, c, mul_comm, -RamanujanBound.Koszul.d_d] using congrFun (RamanujanBound.Koszul.d_d (MvPolynomial.X (R := k)) (Pi.single T (1 : MvPolynomial σ k))) U
  obtain ⟨d, h⟩ := Test.exists_corner (k := k) (.of fun T U => r.e (g + #T) * r.x (c T U)) (fun T => r.e (g + #T)) card (fun _ => r.ortho.idem _)
    (by ext; simp [← mul_assoc, (r.ortho.idem _).eq]) (by ext; rw [Matrix.mul_diagonal, Matrix.of_apply, mul_assoc, comm, ← mul_assoc, (r.ortho.idem _).eq])
    (Matrix.ext fun T U => by
      have this (R : Finset σ) : r.e (g + #T) * r.x (c T R) * (r.e (g + #R) * r.x (c R U)) = r.e (g + #T) * r.x (c T R * c R U) := by
        rw [← mul_assoc, mul_assoc (r.e _), comm, ← mul_assoc, (r.ortho.idem _).eq, map_mul, mul_assoc]
      simp only [Matrix.mul_apply, Matrix.of_apply, this, ← mul_sum, ← map_sum, sq]; simp)
    fun T U q => by simp [c, RamanujanBound.Koszul.coef_eq_zero _ q]
  refine ⟨d, fun Λ _ _ V => (h Λ V).trans ?_⟩
  have val {v : Finset σ → V} (h : ∀ T, V.act (r.e (g + #T)) (v T) = v T) :
      V.mat (.of fun T U => r.e (g + #T) * r.x (c T U)) v = kos (fun s => (V.act (r.x (.X s))).toAddMonoidHom) v := funext fun U => by
    simp only [V.mat_apply, Matrix.of_apply, V.act_mul, h, c, RamanujanBound.Koszul.coef, map_sum, LinearMap.sum_apply]
    refine sum_comm.trans (sum_congr rfl fun i _ => ?_)
    rw [Fintype.sum_eq_single (U.erase i) fun _ h => by simp [h.symm], ite_eq_left rfl, map_zsmul, map_zsmul]; rfl
  have fix (v : Finset σ → V) : V.mat (.diagonal fun T => r.e (g + #T)) v = v ↔ ∀ T, V.act (r.e (g + #T)) (v T) = v T := by rw [V.mat_diagonal, funext_iff]
  simp only [Koszul, Strand, mem_range_e, fix]
  exact forall₂_congr fun v h => imp_congr (by rw [val h]; exact funext_iff) (exists_congr fun w => and_congr_right fun h => by rw [val h]; exact funext_iff)

variable {S n} in
def Tests (d : Test (Alg S n)) : Prop :=
  ∀ ⦃Λ : Type⦄ [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ (Alg S n)), d.Regular V ↔ ∀ g : ℤ, 0 < g → g + Fintype.card σ ≤ n → Koszul V g

theorem exists_test : ∃ d : Test (Alg S n), Tests d := by
  suffices ∀ s : Finset ℤ, ∃ d : Test (Alg S n), ∀ (Λ : Type) [Ring Λ] [Algebra k Λ] (V : WindowAlgebraModule k Λ (Alg S n)), d.Regular V ↔ ∀ g ∈ s, Koszul V g from
    (this (Ioc 0 (n - Fintype.card σ))).imp fun d h Λ _ _ V => by simp [h, le_sub_iff_add_le]
  refine Finset.induction ⟨⟨Empty, 0, by simp, nofun, fun _ => rfl⟩, fun _ _ _ _ => iff_of_true (fun _ _ => ⟨0, funext nofun⟩) (by simp)⟩ fun g s _ ⟨d, h⟩ => ?_
  obtain ⟨e, q⟩ := exists_strand S n g
  exact ⟨e.add d, fun Λ _ _ V => by rw [Test.regular_add, h, q, forall_mem_insert]⟩

end Window.Ray
end GaussianCohomology
