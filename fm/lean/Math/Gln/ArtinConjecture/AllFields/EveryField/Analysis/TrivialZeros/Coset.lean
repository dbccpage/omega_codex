import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Measure.UltrametricEstimates
noncomputable section
namespace ArtinAllFields.EF.An.TrivialZeros
open IsUltrametricDist
variable {N : ℕ} {K : Type} [NormedField K] [IsUltrametricDist K] {o : Bool} {D : Set (Fin N)} {a b : Matrix (Fin N) (Fin N) K} {r : Fin N}

def OrientedLt (o : Bool) (i j : Fin N) : Prop := if o then j < i else i < j

variable (o D a) in
structure Tr : Prop where
  le : ∀ i j, ‖a i j‖ ≤ 1
  lt : ∀ i j, OrientedLt o i j → ‖a i j‖ < 1
  eq : ∀ i ∈ D, ‖a i i‖ = 1

theorem OrientedLt.ne {i j : Fin N} (h : OrientedLt o i j) : i ≠ j := by rintro rfl; simp [OrientedLt] at h
theorem Tr.of_univ (h : Tr o .univ a) : Tr o D a := ⟨h.le, h.lt, fun i _ => h.eq i trivial⟩
theorem sum_lt {s : Finset (Fin N)} {f : Fin N → K} (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 :=
  s.sum_induction f (‖·‖ < 1) (fun _ _ a b => (norm_add_le_max _ _).trans_lt (max_lt a b)) (by simp) h
theorem mul_lt {x y : K} (h : ‖x‖ < 1) (k : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := (norm_mul_le_of_le le_rfl k).trans_lt (by simpa)

theorem Tr.mul (h : Tr o D a) (k : Tr o D b) : Tr o D (a * b) := by
  have sm {i l j} (e : OrientedLt o i l ∨ OrientedLt o l j) : ‖a i l * b l j‖ < 1 :=
    e.elim (fun e => mul_lt (h.lt _ _ e) (k.le _ _)) fun e => mul_comm (b l j) _ ▸ mul_lt (k.lt _ _ e) (h.le _ _)
  refine ⟨fun i j => norm_sum_le_of_forall_le_of_nonneg (s := .univ) (f := fun l => a i l * b l j) zero_le_one fun l _ => (norm_mul_le_of_le (h.le _ _) (k.le _ _)).trans_eq (one_mul _),
    fun i j e => sum_lt (s := .univ) (f := fun l => a i l * b l j) fun l _ => sm (by cases o <;> simp [OrientedLt] at e ⊢ <;> omega), fun i m => ?_⟩
  have A : ‖a i i * b i i‖ = 1 := by rw [norm_mul, h.eq i m, k.eq i m, one_mul]
  have B : ‖∑ l ∈ {i}ᶜ, a i l * b l i‖ < 1 := sum_lt fun l e => sm (by cases o <;> simp [OrientedLt] at e ⊢ <;> omega)
  rw [Matrix.mul_apply, Fintype.sum_eq_add_sum_compl i, norm_add_eq_max_of_norm_ne_norm (A ▸ B.ne'), A, max_eq_left B.le]

theorem Tr.rows (h : Tr o {r}ᶜ a) (e : ∀ i ≠ r, b i = a i) (le : ‖b r r‖ ≤ 1) (eq : r ∈ D → ‖b r r‖ = 1) (lt : ∀ j ≠ r, ‖b r j‖ < 1) : Tr o D b := by
  constructor <;> intro i <;> obtain rfl | n := eq_or_ne i r <;> try rw [e i n]
  exacts [fun j => (eq_or_ne j i).elim (fun e => e.symm ▸ le) fun n => (lt j n).le, h.le i, fun j l => lt j l.ne.symm, h.lt i, eq, fun _ => h.eq i n]

theorem tr_one : Tr o D (1 : Matrix (Fin N) (Fin N) K) := ⟨fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun i j l => by simp [l.ne], by simp⟩

def cor (r : Fin N) : Kˣ →* GL (Fin N) K :=
  Units.map ((Matrix.diagonalRingHom (Fin N) K).toMonoidHom.comp (MonoidHom.mulSingle (fun _ => K) r))
theorem val_cor (z : Kˣ) : (cor r z).val = .diagonal fun i => if i = r then z.val else 1 := congrArg Matrix.diagonal (funext (Pi.mulSingle_apply r z.val))

structure IsPlus {X : Type} [Group X] (J : Subgroup X) (T : Set X) (y : X) : Prop where
  le : ↑J ⊆ T
  mem : y ∈ T
  mul : ∀ {a b}, a ∈ T → b ∈ T → a * b ∈ T
  inv : y⁻¹ ∉ T
  ex : ∀ x ∈ T, x ∉ J → ∃ k ∈ J, x * k * y⁻¹ ∈ T
  un : ∀ x ∈ T, ∀ k ∈ J, x * (y * k * y⁻¹) ∈ T → y * k * y⁻¹ ∈ J

theorem isPlus {J : Subgroup (GL (Fin N) K)} (hJ : ∀ a, Tr o .univ a ↔ ∃ x ∈ J, x.val = a) (hr : ∀ j ≠ r, OrientedLt o r j) {ϖ : Kˣ}
    (hϖ : ∀ x : K, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.val‖) : IsPlus J {x | Tr o {r}ᶜ x.val} (cor r ϖ) := by
  have mem {x : GL (Fin N) K} : x ∈ J ↔ Tr o .univ x.val := by simp [hJ, Units.val_inj]
  have lt := (hϖ _).2 le_rfl
  have pos := norm_pos_iff.2 ϖ.ne_zero
  have upd {a : Matrix (Fin N) (Fin N) K} (h : Tr o {r}ᶜ a) : ∃ k ∈ J, ∀ b : Matrix (Fin N) (Fin N) K, ∀ i ≠ r, (k.val * b) i = (a * b : Matrix (Fin N) (Fin N) K) i :=
    ((hJ (a.updateRow r (Pi.single r 1))).1 (h.rows (fun i n => Matrix.updateRow_ne n) (by simp) (by simp) fun j n => by simp [n])).imp fun k ⟨m, e⟩ =>
      ⟨m, fun b i n => by ext; simp [e, Matrix.mul_apply, n]⟩
  refine ⟨fun _ h => (mem.1 h).of_univ, ?_, Tr.mul, fun h => ?_, fun x h n => ?_, fun x h k m h' => ?_⟩
  · exact (tr_one (D := {r}ᶜ)).rows (fun i n => by ext; simp [val_cor, Matrix.diagonal_apply, Matrix.one_apply, n]) (by simp [val_cor, lt.le]) (by simp) fun j n => by simp [val_cor, n.symm]
  · have := h.le r r
    rw [← map_inv, val_cor] at this
    exact lt.not_ge ((inv_le_one₀ pos).1 (by simpa using this))
  · obtain ⟨k, m, e⟩ := upd h
    have row (j) : ‖x r j‖ < 1 := by
      obtain rfl | ne := eq_or_ne j r
      exacts [(h.le _ _).lt_of_ne fun e => n (mem.2 (h.rows (fun _ _ => rfl) e.le (fun _ => e) fun l n => h.lt _ _ (hr l n))), h.lt _ _ (hr j ne)]
    have sm (j) : ‖(x.val * k⁻¹.val) r j‖ < 1 := sum_lt (s := .univ) (f := fun l => x.val r l * k⁻¹.val l j) fun l _ => mul_lt (row l) ((mem.1 (inv_mem m)).le _ _)
    refine ⟨k⁻¹, inv_mem m, ?_⟩
    replace e := e k⁻¹.val
    rw [k.mul_inv] at e
    rw [Set.mem_setOf, ← map_inv, Units.val_mul, Units.val_mul, val_cor]
    generalize x.val * k⁻¹.val = c at e sm
    refine (tr_one (D := {r}ᶜ)).rows (fun i n => funext fun j => ?_) (by simpa [mul_inv_le_iff₀ pos] using (hϖ _).1 (sm r)) (by simp) fun j n => by simpa [n] using sm j
    rw [Matrix.mul_diagonal, ← e i n]
    by_cases h : j = r <;> simp [h, n]
  · obtain ⟨c, mc, e⟩ := (hJ (x.val.updateRow r (Pi.single r 1))).1 (h.rows (fun i n => Matrix.updateRow_ne n) (by simp) (by simp) fun j n => by simp [n])
    have row (j) : (c * (cor r ϖ * k * (cor r ϖ)⁻¹)).val r j = ϖ * k r j * if j = r then ϖ.val⁻¹ else 1 := by
      rw [Units.val_mul, Matrix.mul_apply, ← map_inv, e]
      simp only [Matrix.updateRow_self, Pi.single_apply, ite_mul, zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      simp only [Units.val_mul, val_cor, Matrix.mul_diagonal, Matrix.diagonal_mul, if_true, Units.val_inv_eq_inv_val]
    have one : ‖(c * (cor r ϖ * k * (cor r ϖ)⁻¹)).val r r‖ = 1 := by rw [row]; simp [(mem.1 m).eq r trivial]
    refine (J.mul_mem_cancel_left mc).1 (mem.2 (h'.rows (fun i n => funext fun j => ?_) one.le (fun _ => one) fun j n => ?_))
    · rw [Units.val_mul c, Units.val_mul x, Matrix.mul_apply, Matrix.mul_apply, e, Matrix.updateRow_ne n]
    · rw [row, if_neg n, mul_one]; exact mul_lt lt ((mem.1 m).le _ _)

open Classical in
theorem IsPlus.sum {X V : Type} [Group X] [AddCommMonoid V] {J : Subgroup X} {T} {y ζ : X} (h : IsPlus J T (ζ * y)) (c : ∀ x, Commute ζ x) (x : X) (v : V) :
    (∑ᶠ q : X ⧸ J, if (∃ g ∈ J, ∃ k ∈ J, q.out⁻¹ = g * y * k) ∧ x * q.out * ζ⁻¹ ∈ T then v else 0) = if x ∈ T ∧ x ∉ J then v else 0 := by
  have key (q : X ⧸ J) : (∃ g ∈ J, ∃ k ∈ J, q.out⁻¹ = g * y * k) ∧ x * q.out * ζ⁻¹ ∈ T ↔ ∃ k ∈ J, x * k * (ζ * y)⁻¹ ∈ T ∧ q = ↑(k * y⁻¹) := by
    constructor
    · rintro ⟨⟨g, mg, k, hk, e⟩, m⟩
      have := h.mul m (h.le mg)
      rw [(c g).inv_left.right_comm, inv_eq_iff_eq_inv.1 e] at this
      exact ⟨k⁻¹, inv_mem hk, by simpa [mul_assoc] using this, q.out_eq'.symm.trans (QuotientGroup.eq.2 (by simpa [e, mul_assoc]))⟩
    · rintro ⟨k, hk, m, rfl⟩
      obtain ⟨g, e⟩ := QuotientGroup.mk_out_eq_mul J (k * y⁻¹)
      rw [e]
      exact ⟨⟨_, inv_mem g.2, _, inv_mem hk, by group⟩, by simpa [mul_assoc, (c g).inv_left.eq] using h.mul m (h.le g.2)⟩
  simp only [key]
  split_ifs with m
  · obtain ⟨k, hk, e⟩ := h.ex x m.1 m.2
    refine (finsum_eq_single _ (↑(k * y⁻¹) : X ⧸ J) fun q n => if_neg ?_).trans (if_pos ⟨k, hk, e, rfl⟩)
    rintro ⟨k', hk', e', rfl⟩
    have := h.un _ e' _ (mul_mem (inv_mem hk') hk) (by simpa [mul_assoc] using e)
    simp only [mul_assoc] at this
    rw [(c _).eq] at this
    exact n (QuotientGroup.eq.2 (by simpa [mul_assoc] using this))
  · refine finsum_eq_zero_of_forall_eq_zero fun q => if_neg fun ⟨k, hk, e, _⟩ => m ⟨?_, fun mx => h.inv ?_⟩
    · simpa [mul_assoc] using h.mul (h.mul e h.mem) (h.le (inv_mem hk))
    · simpa [mul_assoc] using h.mul (h.le (inv_mem (mul_mem mx hk))) e
end ArtinAllFields.EF.An.TrivialZeros
