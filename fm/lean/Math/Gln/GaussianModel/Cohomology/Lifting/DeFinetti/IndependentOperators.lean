import Gln.GaussianModel.Ramanujan.Field.Spaces.Rank

namespace GaussianCohomology.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter
variable {ι N : Type} [Ring N] [Norm N] {s t : Set ι} {r : ι → ℝ} {p q : ℝ}

structure Splits (t : Set ι) (X : ι → N) (r : ι → ℝ) (y : ι → N) (Z : ι → Subring N) : Prop where
  quasi {i} : i ∈ t → X i * y i * X i = X i
  mem {i j} : i ∈ t → j ∈ t → i ≠ j → X i ∈ Z j ∧ y i ∈ Z j
  commute {i z} : i ∈ t → z ∈ Z i → Commute (X i) z ∧ Commute (y i) z
  norm {i z} : i ∈ t → z ∈ Z i → ‖X i * z‖ = r i * ‖z‖

def Indep (t : Set ι) (X : ι → N) (r : ι → ℝ) : Prop := ∃ y Z, Splits t X r y Z

theorem Splits.mono {X y : ι → N} {Z} (h : Splits t X r y Z) (l : s ⊆ t) : Splits s X r y Z :=
  ⟨fun m => h.quasi (l m), fun m n => h.mem (l m) (l n), fun m => h.commute (l m), fun m => h.norm (l m)⟩

variable {M : Lin} [Ranked M]

theorem norm_op_le (a x b : Op M) : ‖a * x * b‖ ≤ ‖x‖ :=
  (rk_mono Op.range_mul_le).trans (by
    simpa only [Op.rk_ker, Op.rk_range, sub_le_sub_iff_left] using rk_mono (show x.ker ≤ (a * x).ker from fun _ => by simp +contextual))

theorem norm_op_add {e f : Op M} (i : e * e = e) (j : f * f = f) (a : e * f = 0) (b : f * e = 0) : ‖e + f‖ = ‖e‖ + ‖f‖ := by
  have : e.range ⊓ f.range = ⊥ := bot_unique fun v m => by
    rw [Lin.Sub.mem_inf, Op.mem_range_idem i, Op.mem_range_idem j] at m
    simpa [m.1, m.2, unit_fun_eq] using congr($a (v ()))
  simpa [← Op.range_add i j a b, this] using rk_sup_add_inf e.range f.range

section
variable {A : Type} {N : A → Type} [∀ a, Ring (N a)] [∀ a, Norm (N a)]

structure IsMean (l : Filter A) (Ψ : (∀ a, N a) →+* Op M) : Prop where
  congr {x y : ∀ a, N a} : (∀ᶠ a in l, x a = y a) → Ψ x = Ψ y
  norm {x y : ∀ a, N a} {c : ℝ} : (∀ᶠ a in l, ‖x a‖ = c * ‖y a‖) → ‖Ψ x‖ = c * ‖Ψ y‖

variable {l : Filter A} {Ψ : (∀ a, N a) →+* Op M} (h : IsMean l Ψ)
include h

theorem IsMean.commute {x y : ∀ a, N a} (c : ∀ᶠ a in l, Commute (x a) (y a)) : Commute (Ψ x) (Ψ y) := by
  rw [commute_iff_eq, ← map_mul, ← map_mul]; exact h.congr c

theorem IsMean.indep {X : ι → ∀ a, N a} (e : ∀ᶠ a in l, Indep t (X · a) r) : Indep t (fun i => Ψ (X i)) r := by
  obtain ⟨y, e⟩ := skolem.1 e
  obtain ⟨Z, e⟩ := skolem.1 e
  classical
  have mem {x : ∀ a, N a} {j} (m : ∀ᶠ a in l, x a ∈ Z a j) : Ψ x ∈ (⨅ a, (Z a j).comap (Pi.evalRingHom N a)).map Ψ :=
    ⟨fun a => if x a ∈ Z a j then x a else 0, Subring.mem_iInf.2 fun a => by by_cases n : x a ∈ Z a j <;> simp [n],
      h.congr (m.mono fun _ n => by simp [n])⟩
  refine ⟨fun i => Ψ (y · i), _, fun m => ?_, fun m n w => ⟨mem (e.mono fun _ e => (e.mem m n w).1), mem (e.mono fun _ e => (e.mem m n w).2)⟩, ?_, ?_⟩
  · rw [← map_mul, ← map_mul]; exact h.congr (e.mono fun _ e => e.quasi m)
  all_goals rintro i _ m ⟨z, n, rfl⟩; replace n := Subring.mem_iInf.1 n
  · exact ⟨h.commute (e.mono fun a e => (e.commute m (n a)).1), h.commute (e.mono fun a e => (e.commute m (n a)).2)⟩
  · rw [← map_mul]; exact h.norm (e.mono fun a e => e.norm m (n a))
end

variable (X y : ι → Op M) (Z : ι → Subring (Op M)) in
structure Event (t : Set ι) (e : Op M) (p : ℝ) : Prop where
  idem : IsIdempotentElem e
  mem (A : Subring (Op M)) : (∀ i ∈ t, X i ∈ A ∧ y i ∈ A) → e ∈ A
  norm {z} : (∀ i ∈ t, z ∈ Z i) → IsIdempotentElem z → ‖e * z‖ = p * ‖z‖

namespace Splits
variable {X y : ι → Op M} {Z : ι → Subring (Op M)} {e f z : Op M} {i : ι}

theorem commute_event (h : Splits t X r y Z) (a : Event X y Z t e p) (m : ∀ i ∈ t, z ∈ Z i) : Commute e z :=
  Eq.symm (a.mem (.centralizer {z}) (fun i n => have c := h.commute n (m i n); ⟨by rintro _ rfl; exact c.1.symm, by rintro _ rfl; exact c.2.symm⟩) z rfl)

theorem compl (h : Splits t X r y Z) (a : Event X y Z t e p) : Event X y Z t (1 - e) (1 - p) :=
  ⟨a.idem.one_sub, fun A m => sub_mem (one_mem A) (a.mem A m), fun {z} m i => by
    have c := h.commute_event a m
    have d := (Commute.one_left z).sub_left c
    have := norm_op_add (a.idem.mul_of_commute c i) (a.idem.one_sub.mul_of_commute d i)
      (by rw [d.symm.mul_mul_mul_comm, a.idem.mul_one_sub_self, zero_mul]) (by rw [c.symm.mul_mul_mul_comm, a.idem.one_sub_mul_self, zero_mul])
    rw [← add_mul, add_sub_cancel, one_mul, a.norm m i] at this; linarith⟩

theorem range (h : Splits {i} X r y Z) : ∃ e, Event X y Z {i} e (r i) ∧ e.range = (X i).range := by
  have q := h.quasi rfl
  refine ⟨X i * y i, ⟨by rw [IsIdempotentElem, ← mul_assoc, q], fun A m => mul_mem (m i rfl).1 (m i rfl).2, fun {z} m _ => ?_⟩,
    Op.range_mul_le.antisymm (by simpa only [q] using Op.range_mul_le (x := X i * y i) (y := X i))⟩
  have ⟨c, d⟩ := h.commute rfl (m i rfl)
  rw [← h.norm rfl (m i rfl)]
  exact le_antisymm (by simpa only [one_mul, d.symm.right_comm] using norm_op_le 1 (X i * z) (y i))
    (by simpa only [one_mul, c.symm.right_comm, q] using norm_op_le 1 (X i * y i * z) (X i))

theorem ker (h : Splits {i} X r y Z) : ∃ e, Event X y Z {i} e (1 - r i) ∧ e.range = (X i).ker := by
  have q := h.quasi rfl
  have j : y i * X i * (y i * X i) = y i * X i := by rw [mul_assoc, ← mul_assoc (X i), q]
  refine ⟨_, h.compl ⟨j, fun A m => mul_mem (m i rfl).2 (m i rfl).1, fun {z} m _ => ?_⟩, (Op.range_one_sub j).trans ?_⟩
  · rw [← h.norm rfl (m i rfl)]
    exact le_antisymm (by simpa only [mul_one, mul_assoc] using norm_op_le (y i) (X i * z) 1)
      (by simpa only [mul_one, ← mul_assoc, q] using norm_op_le (X i) (y i * X i * z) 1)
  · ext v; simp only [Op.mem_ker, Op.mul_apply]
    exact ⟨fun k => by simpa [k] using congr($q (v ())).symm, by simp +contextual⟩

variable (h : Splits (s ∪ t) X r y Z) (d : Disjoint s t) (a : Event X y Z s e p) (b : Event X y Z t f q)
include h d b

theorem event_mem (i) (m : i ∈ s) : f ∈ Z i := b.mem _ fun _ n => h.mem (.inr n) (.inl m) (d.ne_of_mem m n).symm

include a

theorem mul : Event X y Z (s ∪ t) (e * f) (p * q) :=
  ⟨a.idem.mul_of_commute ((h.mono le_sup_left).commute_event a (h.event_mem d b)) b.idem,
    fun A m => mul_mem (a.mem A fun i n => m i (.inl n)) (b.mem A fun i n => m i (.inr n)), fun m j => by
    rw [mul_assoc, a.norm (fun i n => mul_mem (h.event_mem d b i n) (m i (.inl n)))
      (b.idem.mul_of_commute ((h.mono le_sup_right).commute_event b fun i n => m i (.inr n)) j), b.norm (fun i n => m i (.inr n)) j, mul_assoc]⟩

theorem inf : ∃ g, Event X y Z (s ∪ t) g (p * q) ∧ g.range = e.range ⊓ f.range := by
  have c := (h.mono le_sup_left).commute_event a (h.event_mem d b)
  refine ⟨_, h.mul d a b, (le_inf Op.range_mul_le (c.eq ▸ Op.range_mul_le)).antisymm fun v m => ?_⟩
  rw [Lin.Sub.mem_inf, Op.mem_range_idem a.idem, Op.mem_range_idem b.idem] at m
  exact Op.mem_range.2 ⟨v (), by simp [m.1, m.2]⟩

theorem sup : ∃ g, Event X y Z (s ∪ t) g (1 - (1 - p) * (1 - q)) ∧ g.range = e.range ⊔ f.range := by
  have c := (h.mono le_sup_left).commute_event a (h.event_mem d b)
  refine ⟨_, h.compl (h.mul d ((h.mono le_sup_left).compl a) ((h.mono le_sup_right).compl b)), ?_⟩
  rw [show 1 - (1 - e) * (1 - f) = e * (1 - f) + f by noncomm_ring]
  refine (Op.range_add_le.trans (sup_le_sup_right Op.range_mul_le _)).antisymm (sup_le ?_ ?_)
  · convert Op.range_mul_le (y := e); simp [add_mul, mul_sub, sub_mul, ← c.eq, c.symm.right_comm, a.idem.eq]
  · convert Op.range_mul_le (y := f); simp [add_mul, mul_assoc, b.idem.one_sub_mul_self, b.idem.eq]

end Splits
end GaussianCohomology.DeFinettiTheory
