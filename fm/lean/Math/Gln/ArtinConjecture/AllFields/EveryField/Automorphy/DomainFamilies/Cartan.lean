import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamiliesDefs
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.DomainFamilyAlgebra
open ArtinSoluble ArtinSoluble.L Gal IsLocalRing Topology Filter
open scoped NNReal
open Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A B N : Mat n (PadicAlgCl p)} {r s t : ℝ≥0}

def EntriesNormLe₁₅ (A : Mat n (PadicAlgCl p)) (r : ℝ≥0) : Prop := ∀ i k, ‖A i k‖₊ ≤ r

theorem EntriesNormLe₁₅.mono (h : EntriesNormLe₁₅ A r) (l : r ≤ s) : EntriesNormLe₁₅ A s := fun i k => (h i k).trans l
theorem EntriesNormLe₁₅.neg (h : EntriesNormLe₁₅ A r) : EntriesNormLe₁₅ (-A) r := by simpa [EntriesNormLe₁₅] using h
theorem EntriesNormLe₁₅.add (h : EntriesNormLe₁₅ A r) (g : EntriesNormLe₁₅ B r) : EntriesNormLe₁₅ (A + B) r := fun i k => (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le (h i k) (g i k))
theorem EntriesNormLe₁₅.sub (h : EntriesNormLe₁₅ A r) (g : EntriesNormLe₁₅ B r) : EntriesNormLe₁₅ (A - B) r := sub_eq_add_neg A B ▸ h.add g.neg
theorem EntriesNormLe₁₅.one (h : 1 ≤ r) : EntriesNormLe₁₅ (1 : Mat n (PadicAlgCl p)) r := fun i k => by rw [Matrix.one_apply]; split <;> simp [h]
theorem le_single {x : PadicAlgCl p} (i k : Fin (n + 1)) (h : ‖x‖₊ ≤ r) : EntriesNormLe₁₅ (single i k x) r := fun a b => by rw [Matrix.single_apply]; split <;> simp [h]

theorem EntriesNormLe₁₅.mul (h : EntriesNormLe₁₅ A r) (g : EntriesNormLe₁₅ B s) : EntriesNormLe₁₅ (A * B) (r * s) := fun i k => by
  rw [Matrix.mul_apply]; exact IsUltrametricDist.nnnorm_sum_le_of_forall_le fun j _ => by rw [nnnorm_mul]; exact mul_le_mul' (h i j) (g j k)

theorem cartan {Q : Mat n (PadicAlgCl p) → Prop} (diag : ∀ d, Q (diagonal d)) (left : ∀ N M, N * N = 0 → EntriesNormLe₁₅ N 1 → Q ((1 + N) * M) → Q M)
    (right : ∀ N M, N * N = 0 → EntriesNormLe₁₅ N 1 → Q (M * (1 + N)) → Q M) (M) : Q M := by
  suffices ∀ (s : Finset (Fin (n + 1))) (M : Mat n (PadicAlgCl p)), (∀ a b, a ≠ b → a ∉ s → M a b = 0 ∧ M b a = 0) → Q M from this .univ M (by simp)
  intro s
  induction s using Finset.eraseInduction with | H s ih =>
  have key (i) (hi : i ∈ s) (M : Mat n (PadicAlgCl p)) (z : ∀ a b, a ≠ b → a ∉ s → M a b = 0 ∧ M b a = 0) (le : ∀ a ∈ s, ∀ b ∈ s, ‖M a b‖₊ ≤ ‖M i i‖₊) : Q M := by
    have le (a) : ‖M a i‖₊ ≤ ‖M i i‖₊ ∧ ‖M i a‖₊ ≤ ‖M i i‖₊ := by
      by_cases m : a ∈ s
      exacts [⟨le a m i hi, le i hi a m⟩, by simp [z a i (ne_of_mem_of_not_mem hi m).symm m]]
    have u (a) : M a i / M i i * M i i = M a i := div_mul_cancel_of_imp fun z => by simpa [z] using (le a).1
    have v (a) : M i i * (M i a / M i i) = M i a := mul_div_cancel_of_imp' fun z => by simpa [z] using (le a).2
    refine left (.of fun a b => if b = i then if a = i then 0 else -(M a i / M i i) else 0) _ (by ext; simp only [Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul, Fintype.sum_ite_eq']; simp) (fun a b => ?_)
      (right (.of fun a b => if a = i then if b = i then 0 else -(M i b / M i i) else 0) _ (by ext; simp [Matrix.mul_apply]) (fun a b => ?_) (ih i hi _ fun a b ne m => ?_))
    · rw [Matrix.of_apply]; split_ifs <;> simp [div_le_one_of_le₀ (le a).1]
    · rw [Matrix.of_apply]; split_ifs <;> simp [div_le_one_of_le₀ (le b).2]
    rw [mul_add, mul_one, add_mul, one_mul]
    obtain rfl | h := eq_or_ne a i
    · simp [Matrix.mul_apply, ne.symm, u, v]
    have m : a ∉ s := by simpa [h] using m
    simp [Matrix.mul_apply, z a b ne m, z a i h m]
  intro M z
  obtain rfl | ne := s.eq_empty_or_nonempty
  · exact IsDiag.diagonal_diag (A := M) (fun a b h => (z a b h (by simp)).1) ▸ diag _
  obtain ⟨⟨i, j⟩, m, le⟩ := (s ×ˢ s).exists_max_image (fun a => ‖M a.1 a.2‖₊) (ne.product ne)
  obtain ⟨hi : i ∈ s, hj : j ∈ s⟩ := Finset.mem_product.1 m
  have le (a) (ha : a ∈ s) (b) (hb : b ∈ s) : ‖M a b‖₊ ≤ ‖M i j‖₊ := le (a, b) (Finset.mk_mem_product ha hb)
  obtain h | h := le_or_gt ‖M i j‖₊ ‖M i i‖₊
  · exact key i hi M z fun a ha b hb => (le a ha b hb).trans h
  have ne : i ≠ j := by rintro rfl; exact h.false
  have e (a b) : (M * (1 + single j i 1) : Mat n _) a b = if b = i then M a i + M a j else M a b := by by_cases h : b = i <;> simp [mul_add, h]
  refine right (single j i 1) _ (by simp [ne]) (le_single _ _ (by simp)) (key i hi _ (fun a b ab m => ?_) fun a ha b hb => ?_)
  · have x := (ne_of_mem_of_not_mem hi m).symm
    simp [e, z a b ab m, x, z a i x m, z a j (ne_of_mem_of_not_mem hj m).symm m]
  · rw [e, e, if_pos rfl, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm h.ne, max_eq_right h.le]; split
    exacts [(IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le (le a ha i hi) (le a ha j hj)), le a ha b hb]

variable {G : Type} [Group G] [TopologicalSpace G] {c c' : G → Mat n (PadicAlgCl p)} (Ψ : (G → Mat n (PadicAlgCl p)) → Prop)

variable (c r) in
structure Within : Prop where
  mul : ∀ g h, c (g * h) = c g * c h
  cont : Continuous c
  le : ∀ g, EntriesNormLe₁₅ (c g - 1) r

theorem Within.lift (h : Within r c) (l : r < 1) : IsLiftQ c := ⟨h.mul, h.cont, fun g i k => (h.le g i k).trans_lt l⟩

theorem eventually_within [CompactSpace G] (h : IsLiftQ c) : ∀ᶠ r in 𝓝 1, Within r c := by
  refine (eventually_all.2 fun i => eventually_all.2 fun k => ?_).mono fun r (l : ∀ i k g, ‖(c g - 1) i k‖₊ ≤ r) => ⟨h.mul, h.cont, fun g i k => l i k g⟩
  obtain ⟨g, -, m⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty ((h.cont.sub (continuous_const (y := 1))).matrix_elem i k).nnnorm.continuousOn
  exact (eventually_ge_nhds (show ‖(c g - 1) i k‖₊ < 1 from h.res g i k)).mono fun r l x => le_trans (m (Set.mem_univ x)) l

theorem Within.conj (h : Within r c) (e : A * B = 1) (le : ∀ g, EntriesNormLe₁₅ (A * (c g - 1) * B) s) : Within s fun g => A * c g * B :=
  ⟨fun _ _ => by simp only [h.mul, mul_assoc, ← mul_assoc B A, mul_eq_one_comm.1 e, one_mul], (continuous_const.mul h.cont).mul continuous_const,
    by simpa [mul_sub, sub_mul, e] using le⟩

def Moves (t : ℝ≥0) (A : Mat n (PadicAlgCl p)) : Prop :=
  1 ≤ t ∧ ∃ B, A * B = 1 ∧ EntriesNormLe₁₅ A t ∧ EntriesNormLe₁₅ B t ∧ ∀ r c, t * r * t < 1 → Within r c → Ψ c → Ψ fun g => A * c g * B

def Stable : Prop := ∀ N t r c, N * N = 0 → EntriesNormLe₁₅ N t → 1 ≤ t → t * r * t < 1 → Within r c → Ψ c → Ψ fun g => (1 + N) * c g * (1 - N)

variable {Ψ}

theorem sq_inv (z : N * N = 0) : (1 + N) * (1 - N) = 1 := by simp [add_mul, mul_sub, z]

theorem Moves.one (h : 1 ≤ t) : Moves Ψ t 1 := ⟨h, 1, mul_one _, .one h, .one h, by simp⟩

theorem Moves.mul : Moves Ψ s A → Moves Ψ t B → Moves Ψ (s * t) (A * B) := by
  rintro ⟨s1, A', e, a, a', h⟩ ⟨t1, B', f, b, b', k⟩
  refine ⟨one_le_mul s1 t1, B' * A', by rw [mul_assoc, ← mul_assoc B, f, one_mul, e], a.mul b, mul_comm t s ▸ b'.mul a', fun r c l w q => ?_⟩
  have l : s * (t * r * t) * s < 1 := by convert l using 1; ring
  simpa only [mul_assoc] using h _ _ l (w.conj f fun g => (b.mul (w.le g)).mul b') (k r c (((le_mul_of_one_le_left' s1).trans (le_mul_of_one_le_right' s1)).trans_lt l) w q)

namespace Stable
variable (H : Stable Ψ)
include H

theorem coroot (i j : Fin (n + 1)) {u : PadicAlgCl p} (u0 : u ≠ 0) (t1 : 1 ≤ t) (a : ‖u‖₊ ≤ t) (b : ‖u⁻¹‖₊ ≤ t) :
    Moves Ψ (t * t * t * t) (diagonal (Pi.mulSingle i u * Pi.mulSingle j u⁻¹)) := by
  obtain rfl | ne := eq_or_ne i j
  · simpa [← Pi.mulSingle_mul, u0] using Moves.one (Ψ := Ψ) (one_le_mul (one_le_mul (one_le_mul t1 t1) t1) t1)
  have T {i j : Fin (n + 1)} (ne : i ≠ j) (x : PadicAlgCl p) (h : ‖x‖₊ ≤ t) : Moves Ψ t (1 + single i j x) :=
    have z : single i j x * single i j x = 0 := by simp [ne.symm]
    ⟨t1, _, sq_inv z, (EntriesNormLe₁₅.one t1).add (le_single i j h), (EntriesNormLe₁₅.one t1).sub (le_single i j h), fun r c => H _ t r c z (le_single i j h) t1⟩
  have s {x : PadicAlgCl p} (h : ‖x‖₊ ≤ t) : ‖x + -1‖₊ ≤ t := (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le h (by simpa))
  convert (((T ne.symm _ (s b)).mul (T ne 1 (by simpa))).mul (T ne.symm _ (s a))).mul (T ne (-u⁻¹) (by rwa [nnnorm_neg])) using 1
  simp only [mul_add, add_mul, one_mul, mul_one, single_mul_single_same, single_mul_single_of_ne _ _ _ _ ne, single_mul_single_of_ne _ _ _ _ ne.symm, add_zero]
  ext x y
  simp only [Matrix.add_apply, Matrix.single_apply, Matrix.one_apply, diagonal_apply, Pi.mul_apply, Pi.mulSingle_apply]
  clear T s a b t1 H
  by_cases a : i = x <;> by_cases b : j = x <;> by_cases c : i = y <;> by_cases d : j = y <;> grind

theorem diag_near {u : Fin (n + 1) → PadicAlgCl p} (u0 : ∀ i, u i ≠ 0) (t1 : 1 ≤ t) (le : ∀ i, ‖u i‖₊ ≤ t ∧ ‖(u i)⁻¹‖₊ ≤ t)
    (l : (t * t * t * t) ^ ((n + 1) * (n + 1)) * r * (t * t * t * t) ^ ((n + 1) * (n + 1)) < 1) (w : Within r c) (q : Ψ c) : Ψ fun g => diagonal (u ^ (n + 1)) * c g * diagonal (u ^ (n + 1))⁻¹ := by
  have key (s : Finset (Fin (n + 1) × Fin (n + 1))) : Moves Ψ ((t * t * t * t) ^ s.card) (diagonal (∏ a ∈ s, Pi.mulSingle a.1 (u a.1) * Pi.mulSingle a.2 (u a.1)⁻¹)) := by
    induction s using Finset.cons_induction with
    | empty => simpa using Moves.one (Ψ := Ψ) le_rfl
    | cons a s _ ih =>
      have := (H.coroot a.1 a.2 (u0 a.1) t1 (le _).1 (le _).2).mul ih
      rw [diagonal_mul_diagonal] at this; rwa [Finset.card_cons, pow_succ', Finset.prod_cons]
  have e : (∏ a : Fin (n + 1) × Fin (n + 1), Pi.mulSingle a.1 (u a.1) * Pi.mulSingle a.2 (u a.1)⁻¹) = (∏ i, (u i)⁻¹) • u ^ (n + 1) := by
    rw [Finset.prod_mul_distrib]; ext; simp [Fintype.prod_prod_type, Pi.mulSingle_apply, mul_comm]
  obtain ⟨-, B, i, -, -, h⟩ := key .univ
  rw [e, diagonal_smul] at i h
  rw [smul_mul_assoc, ← mul_smul_comm] at i
  rw [left_inv_eq_right_inv (b := diagonal (u ^ (n + 1))⁻¹) (by simp [u0]) i]
  simpa using h r c (by simpa using l) w q

theorem diag {d : Fin (n + 1) → PadicAlgCl p} (d0 : ∀ i, d i ≠ 0) (l : r < 1) (w : Within r c) (w' : Within r c') (e : ∀ g, c' g * diagonal d = diagonal d * c g) (q : Ψ c) : Ψ c' := by
  have n0 : (n + 1) ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨t, t1, lt⟩ := (((show Continuous fun t : ℝ≥0 => (t * t * t * t) ^ ((n + 1) * (n + 1)) * r * (t * t * t * t) ^ ((n + 1) * (n + 1)) by fun_prop).tendsto' 1 r (by simp)).eventually_lt_const l).exists_gt
  have T := tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ t1 n0)
  obtain ⟨m, m0, le⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun i => (T.eventually_ge_atTop ‖d i‖₊).and (T.eventually_ge_atTop ‖(d i)⁻¹‖₊))).exists
  have nm := mul_ne_zero n0 m0
  choose u hu using fun i => IsAlgClosed.exists_pow_nat_eq (d i) (Nat.pos_of_ne_zero nm)
  have u0 (i) : u i ≠ 0 := ne_zero_pow nm (hu i ▸ d0 i)
  simp only [← hu, ← inv_pow, nnnorm_pow, ← pow_mul, pow_le_pow_iff_left₀ (zero_le (α := ℝ≥0)) zero_le nm] at le
  let C (j : ℕ) (x : Mat n (PadicAlgCl p)) := diagonal (u ^ ((n + 1) * j)) * x * diagonal (u ^ ((n + 1) * j))⁻¹
  have hC (j x i k) : C j x i k = ((u i / u k) ^ (n + 1)) ^ j * x i k := by simp [C]; ring
  have last (g) : C m (c g) = c' g := by simp only [C, show u ^ ((n + 1) * m) = d from funext hu, ← e]; simp [mul_assoc, d0]
  suffices ∀ j ≤ m, Ψ fun g => C j (c g) by simpa only [last] using this m le_rfl
  intro j h
  induction j with
  | zero => simpa [C]
  | succ j ih =>
    have wj : Within r fun g => C j (c g) := w.conj (by simp [u0]) fun g i k => by
      have b := w'.le g i k
      rw [show c' g - 1 = C m (c g - 1) by simp [← last, C, mul_sub, sub_mul, u0]] at b
      change ‖C j _ i k‖₊ ≤ r
      rw [hC, nnnorm_mul, nnnorm_pow] at b ⊢
      obtain x | x := le_total ‖(u i / u k) ^ (n + 1)‖₊ 1
      exacts [mul_le_of_le_one_of_le (pow_le_one' x _) (w.le g i k), le_trans (mul_le_mul' (pow_le_pow_right' x (by omega)) le_rfl) b]
    convert H.diag_near u0 t1.le le lt wj (ih (by omega)) using 2
    ext; simp [hC]; ring

theorem conj [CompactSpace G] (h : IsLiftQ c) (h' : IsLiftQ c') : Conj c' c → Ψ c → Ψ c' := by
  rintro ⟨M, u, e⟩
  have := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one' ℝ≥0⟩
  obtain ⟨r, l, w, w'⟩ := ((eventually_within h).and (eventually_within h')).exists_lt
  have key {N c} (z : N * N = 0) (le : EntriesNormLe₁₅ N 1) (w : Within r c) : Within r (fun g : G => (1 + N) * c g * (1 - N)) ∧ ((Ψ fun g => (1 + N) * c g * (1 - N)) ↔ Ψ c) := by
    have v := w.conj (s := r) (sq_inv z) fun g => by simpa only [one_mul, mul_one] using (((EntriesNormLe₁₅.one le_rfl).add le).mul (w.le g)).mul ((EntriesNormLe₁₅.one le_rfl).sub le)
    refine ⟨v, fun q => ?_, H N 1 r c z le le_rfl (by simpa) w⟩
    have i := mul_eq_one_comm.1 (sq_inv z)
    simpa only [sub_neg_eq_add, ← sub_eq_add_neg, mul_assoc, i, ← mul_assoc (1 - N) (1 + N), one_mul, mul_one] using H (-N) 1 r _ (by simpa) le.neg le_rfl (by simpa) v q
  clear h h'
  induction M using cartan generalizing c c' with
  | diag d => exact H.diag (fun i => ((isUnit_diagonal.1 u).apply i).ne_zero) l w w' e
  | left N M z le ih =>
    rw [← (key z le w').2]
    exact ih ((IsUnit.of_mul_eq_one _ (sq_inv z)).mul u) (fun g => by simp only [mul_assoc, ← mul_assoc (1 - N) (1 + N), mul_eq_one_comm.1 (sq_inv z), one_mul, e]) w (key z le w').1
  | right N M z le ih =>
    have k := key (N := -N) (by simpa) le.neg w
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at k; rw [← k.2]
    exact ih (u.mul (.of_mul_eq_one _ (sq_inv z))) (fun g => by rw [← mul_assoc, e]; simp only [mul_assoc, ← mul_assoc (1 + N) (1 - N), sq_inv z, one_mul]) k.1 w'

end Stable
end ArtinAllFields.EF.EveryFieldAutomorphy.DomainFamilyAlgebra
