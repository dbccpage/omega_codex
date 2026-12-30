import Gln.GaussianModel.AllRanks.Families.PolytopeSlices
import Gln.GaussianModel.AllRanks.Families.Koszul

noncomputable section

namespace Grand

open Finset Toric ParametrisedFamilies

variable {E L R M : Type} [AddCommGroup E] [AddCommGroup L] [Ring R] [AddCommGroup M] [Module R M] {N : (Val E → ℝ) → Submodule R M}
  {Δ D : Val E → ℝ}

namespace ParametrisedFamilies

variable {P Q : Val (E × L) → ℝ} {f : L →₀ M} {m n : L} {x : M}

def torus (N : (Val E → ℝ) → Submodule R M) (Λ : Val (E × L) → ℝ) : Submodule R (L →₀ M) := ⨅ m, (onSlice ⊥ N Λ m).comap (Finsupp.lapply m)

theorem mem_torus : f ∈ torus N P ↔ ∀ m, f m ∈ onSlice ⊥ N P m := by simp [torus]

theorem single_mem_torus (h : x ∈ onSlice ⊥ N P m) : Finsupp.single m x ∈ torus N P :=
  mem_torus.2 fun n => by obtain rfl | c := eq_or_ne m n <;> simp [*]

theorem mem_shadow_of_ne (h : f ∈ torus N P) (n : f m ≠ 0) : m ∈ shadow P := by_contra fun c => n (by simpa [onSlice, c] using mem_torus.1 h m)

@[simp] theorem torus_bot : torus (fun _ : Val E → ℝ => (⊥ : Submodule R M)) P = ⊥ := by ext; simp [mem_torus, onSlice, Finsupp.ext_iff]

theorem filter_mem_torus (p : L → Prop) [DecidablePred p] (h : f ∈ torus N P) : f.filter p ∈ torus N P :=
  mem_torus.2 fun m => by by_cases c : p m <;> simp [c, mem_torus.1 h m]

variable (R M) in
def shift (n : L) : (L →₀ M) →ₗ[R] L →₀ M := (Finsupp.domLCongr (Equiv.addRight n)).toLinearMap

@[simp] theorem shift_apply : shift R M n f m = f (m - n) := by simp [shift, sub_eq_add_neg]

@[simp] theorem shift_single : shift R M n (.single m x) = .single (m + n) x := by simp [shift]

@[simp] theorem shift_shift : shift R M m (shift R M n f) = shift R M (m + n) f := by ext; simp [sub_sub]

@[simp] theorem shift_zero : shift R M 0 f = f := by ext; simp

variable [Module ℚ E]

@[elab_as_elim] theorem torus_induction {C : (L →₀ M) → Prop} (p : IsPolytope P) (h : f ∈ torus N P) (zero : C 0) (add : ∀ f g, C f → C g → C (f + g))
    (single : ∀ m D, IsPolytope D → (∀ G w, D G + w m ≤ P (.coprod G w)) → ∀ x ∈ N D, C (.single m x)) : C f := by
  refine f.sum_single ▸ sum_induction _ C add zero fun m n => ?_
  have s := mem_shadow_of_ne h (Finsupp.mem_support_iff.1 n)
  exact single m _ (isPolytope_slice p s) (slice_add_le p s) _ (onSlice_of_mem (f := N) s ▸ mem_torus.1 h m)

end ParametrisedFamilies

namespace ExactFrom

variable [Module ℚ E] {P Q : Val (E × L) → ℝ} {f : L →₀ M} {m n : L} {x : M} (h : ExactFrom N Δ)
include h

theorem single_mem (p : IsPolytope P) (d : IsPolytope D) (l : ∀ G w, D G + w m ≤ P (.coprod G w)) (hx : x ∈ N D) : .single m x ∈ torus N P :=
  have ⟨s, l⟩ := (le_slice_iff p).2 l
  single_mem_torus ((onSlice_of_mem (f := N) s).ge (h.mono d (isPolytope_slice p s) l hx))

theorem shift_mem (p : IsPolytope P) (q : IsPolytope Q) (l : ∀ G, P G + G (0, n) ≤ Q G) (m : f ∈ torus N P) : shift R M n f ∈ torus N Q := by
  refine torus_induction p m (by simp) (by simp +contextual [add_mem]) fun m D d k x hx => ?_
  rw [shift_single]
  exact h.single_mem q d (fun G w => le_trans (by simpa [← add_assoc] using k G w) (l _)) hx

protected theorem torus : ExactFrom (torus N) (left L Δ) := by
  have key {P Q : Val (E × L) → ℝ} := onSlice_rel (P := P) (Q := Q) (z := ⊥) (f := fun P => N (Δ + P)) (fun a b s i => s ≤ a ⊔ b ∧ a ⊓ b ≤ i) (by simp)
    fun _ _ p q m => ⟨h.sup p q m, h.inf p q m⟩
  refine ⟨isPolytope_left h.polytope, fun p q l f m => by simpa using h.shift_mem (n := 0) p q (fun G => by simpa [← Prod.zero_eq_mk] using l G) m,
    fun p q r f hf => ?_, fun p q r f hf => ?_⟩
  · refine f.sum_single ▸ Submodule.sum_mem _ fun m _ => ?_
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 ((key p q r m).1 (onSlice_left_add (f := N) h.polytope (p.sup q) ▸ mem_torus.1 hf m))
    rw [← e, Finsupp.single_add]
    exact Submodule.add_mem_sup (single_mem_torus (by rwa [onSlice_left_add h.polytope p])) (single_mem_torus (by rwa [onSlice_left_add h.polytope q]))
  · simp only [Submodule.mem_inf, mem_torus, onSlice_left_add h.polytope, p, q, r] at hf ⊢
    exact fun m => (key p q r m).2 ⟨hf.1 m, hf.2 m⟩

end ExactFrom

namespace Blocks

variable (V : Blocks) {b : V.β} {j : V.ι ⊕ V.β} {J : Finset V.β} {P Q : Val (E × V.Lat) → ℝ} {f a : V.Lat →₀ M}

def sgn : V.ι ⊕ V.β → ℤ := Sum.elim 1 (-1)

variable (R M)

def rel (b : V.β) : (V.Lat →₀ M) →ₗ[R] V.Lat →₀ M := ∑ j ∈ V.terms b, V.sgn j • shift R M (Pi.single j 1)

def ideal (J : Finset V.β) : Submodule R (V.Lat →₀ M) := J.sup fun b => (V.rel R M b).range

variable {R M V}

@[fun_prop] theorem isPolytope_simplex (b : V.β) : IsPolytope (V.simplex E b) := .fun_finsetSup' _ fun _ _ => isPolytope_unit _

theorem le_simplex (m : j ∈ V.terms b) (G : Val (E × V.Lat)) : G (0, Pi.single j 1) ≤ V.simplex E b G := le_sup' (fun j => G (0, Pi.single j 1)) m

theorem eq_of_mem_terms {c : V.β} (h : j ∈ V.terms b) (k : j ∈ V.terms c) : b = c := by
  rcases j with i | a <;> simp only [terms, inl_mem_disjSum, inr_mem_disjSum, mem_singleton] at h k
  exacts [V.eq_of_mem h k, h.symm.trans k]

theorem rel_apply (m) : V.rel R M b f m = ∑ j ∈ V.terms b, V.sgn j • f (m - Pi.single j 1) := by simp [rel]

theorem rel_eq : V.rel R M b f = ∑ i ∈ V.block b, shift R M (Pi.single (.inl i) 1) f - shift R M (Pi.single (.inr b) 1) f := by
  simp [rel, terms, sgn, sub_eq_add_neg]

theorem rel_mem (m : b ∈ J) (f) : V.rel R M b f ∈ V.ideal R M J := le_sup (f := fun b => (V.rel R M b).range) m ⟨f, rfl⟩

theorem ideal_insert : V.ideal R M (insert b J) = V.ideal R M J ⊔ (V.rel R M b).range := by rw [ideal, sup_insert, sup_comm]; rfl

@[elab_as_elim] theorem ideal_induction {C : (V.Lat →₀ M) → Prop} (h : f ∈ V.ideal R M J) (zero : C 0) (add : ∀ f g, C f → C g → C (f + g))
    (rel : ∀ b ∈ J, ∀ f, C (V.rel R M b f)) : C f := by
  rw [ideal, Finset.sup_eq_iSup, iSup_subtype'] at h
  exact Submodule.iSup_induction (motive := C) _ h (fun b _ ⟨f, e⟩ => e ▸ rel b b.2 f) zero add

theorem shift_mem_ideal (n) (h : f ∈ V.ideal R M J) : shift R M n f ∈ V.ideal R M J := by
  refine ideal_induction h (by simp) (by simp +contextual [add_mem]) fun b m f => ?_
  convert rel_mem (R := R) m (shift R M n f) using 1
  ext; simp [rel_apply, sub_right_comm]

theorem filter_mem_ideal (new : b ∉ J) (t : j ∈ V.terms b) (c : ℤ) (h : f ∈ V.ideal R M J) : f.filter (c ≤ · j) ∈ V.ideal R M J := by
  refine ideal_induction h (by simp [Finsupp.filter_zero]) (by simp +contextual [add_mem]) fun a m f => ?_
  convert rel_mem (R := R) m (f.filter (c ≤ · j)) using 1
  have : ∀ i ∈ V.terms a, j ≠ i := fun i h e => new (eq_of_mem_terms h (e ▸ t) ▸ m)
  ext; simp +contextual [rel_apply, Finsupp.filter_apply, this]

def partly (N : (Val E → ℝ) → Submodule R M) (J : Finset V.β) (Λ : Val (E × V.Lat) → ℝ) := torus N Λ ⊔ V.ideal R M J

variable [Module ℚ E] (h : ExactFrom N Δ)
include h

theorem shift_mem_partly {n} (p : IsPolytope P) (q : IsPolytope Q) (l : ∀ G, P G + G (0, n) ≤ Q G) (m : f ∈ partly N J P) :
    shift R M n f ∈ partly N J Q := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 m
  rw [map_add]
  exact Submodule.add_mem_sup (h.shift_mem p q l ha) (shift_mem_ideal n hb)

theorem rel_mem_partly (p : IsPolytope P) (m : f ∈ partly N J P) : V.rel R M b f ∈ partly N J (P + V.simplex E b) := by
  rw [rel, LinearMap.sum_apply]
  exact sum_mem fun j t => zsmul_mem (shift_mem_partly h p (by fun_prop) (fun G => by simpa using le_simplex t G) m) _

theorem mem_of_rel_mem (k : ExactFrom (partly N J) P) (new : b ∉ J) (m : V.rel R M b a ∈ partly N J (P + V.simplex E b)) : a ∈ partly N J P := by
  have p := k.polytope
  let D (j : V.ι ⊕ V.β) (G : Val (E × V.Lat)) := V.simplex E b G - G (0, Pi.single j 1)
  have d (j) (n : ℕ) : IsPolytope (n • D j) := ((isPolytope_simplex b).sub_unit _).nsmul n
  have sub (G : Val (E × V.Lat)) (m n) : G (0, m - n) = G (0, m) - G (0, n) := map_sub (G.comp (.inr E V.Lat)) m n
  have : ∀ j ∈ V.terms b, ∃ n : ℕ, a ∈ partly N J (P + n • D j) := fun j t => by
    obtain ⟨T, bound⟩ := (a.support.image fun m => (m j).natAbs).exists_le
    simp only [forall_mem_image, Finsupp.mem_support_iff] at bound
    suffices ∀ n : ℕ, a.filter ((T : ℤ) + 1 - n ≤ · j) ∈ partly N J (P + n • D j) by
      have := this (2 * T + 1)
      rw [(Finsupp.filter_eq_self_iff _ a).2] at this
      exacts [⟨_, this⟩, fun m n => by have := bound n; omega]
    intro n
    induction n with
    | zero => rw [(Finsupp.filter_eq_zero_iff _ a).2 fun m l => by_contra fun n => by have := bound n; omega]; exact zero_mem _
    | succ n ih =>
      generalize e : (T : ℤ) + 1 - n = c at ih
      have top : (V.rel R M b a).filter (c ≤ · j) ∈ partly N J (P + V.simplex E b) := by
        obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 m
        rw [← e, Finsupp.filter_add]
        exact Submodule.add_mem_sup (filter_mem_torus _ hx) (filter_mem_ideal new t c hy)
      have A := shift_mem_partly h (n := 0 - Pi.single j 1) (by fun_prop) (p.add (d j (n + 1))) (fun G => by
        rw [sub]; simp [D, ← Prod.zero_eq_mk]; nlinarith [le_simplex t G, n.cast_nonneg (α := ℝ)]) top
      have B := fun i (m : i ∈ (V.terms b).erase j) => zsmul_mem (shift_mem_partly h (n := Pi.single i 1 - Pi.single j 1) (p.add (d j n))
        (p.add (d j (n + 1))) (fun G => by rw [sub]; simp [D]; linarith [le_simplex (mem_of_mem_erase m) G]) ih) (V.sgn i)
      convert zsmul_mem (sub_mem A (sum_mem B)) (V.sgn j) using 1
      ext m
      have s : V.sgn j * V.sgn j = 1 := by cases j <;> rfl
      have o : ∀ i ∈ (V.terms b).erase j, (Pi.single i 1 : V.Lat) j = 0 := fun i m => Pi.single_eq_of_ne' (ne_of_mem_erase m) _
      rw [show (T : ℤ) + 1 - (n + 1 : ℕ) = c - 1 by omega]
      by_cases l : c ≤ m j + 1 <;>
        simp +contextual [Finsupp.filter_apply, o, l, rel_apply, ← add_sum_erase _ _ t, -sum_erase_eq_sub, -mem_erase, sub_sub_eq_add_sub, smul_smul, s]
  choose! n H using this
  simpa using k.mem_of_forall (ι := V.terms b) .zero (fun j => d j (n j)) (fun G => by
    obtain ⟨j, t, e⟩ := exists_mem_eq_sup' (s := V.terms b) ⟨.inr b, by simp [terms]⟩ fun j => G (0, Pi.single j 1)
    exact ⟨⟨j, t⟩, by simp [D, simplex, e]⟩) fun j => H j j.2

theorem exact_partly (J : Finset V.β) : ExactFrom (partly N J) (left V.Lat Δ + ∑ b ∈ J, V.simplex E b) := by
  induction J using Finset.induction with
  | empty => simpa using h.torus.congr (N' := partly N (∅ : Finset V.β)) (by simp [partly, ideal])
  | insert b J new k =>
    rw [sum_insert new, add_comm (V.simplex E b), ← add_assoc]
    generalize left V.Lat Δ + ∑ b ∈ J, V.simplex E b = Λ at k
    have e (P : Val (E × V.Lat) → ℝ) : partly N (insert b J) P = partly N J P ⊔ (V.rel R M b).range := by simp [partly, ideal_insert, sup_assoc]
    have k' := k.add (isPolytope_simplex b)
    refine ⟨k'.polytope, fun p q l => ?_, fun p q m => ?_, fun {P Q} p q m x => ?_⟩ <;> simp only [e]
    · exact sup_le_sup_right (k.mono p q l) _
    · rw [← sup_sup_distrib_right]; exact sup_le_sup_right (k'.sup p q m) _
    simp only [Submodule.mem_inf, Submodule.mem_sup]
    rintro ⟨⟨u, hu, _, ⟨a, rfl⟩, rfl⟩, v, hv, _, ⟨c, rfl⟩, f⟩
    obtain ⟨s, hs, t, ht, g⟩ := Submodule.mem_sup.1 <| k.sup p q m <| mem_of_rel_mem (a := c - a) h (k.add (p.sup q)) new <| by
      rw [add_right_comm, map_sub, show V.rel R M b c - V.rel R M b a = u - v by rw [sub_eq_sub_iff_add_eq_add, ← f, add_comm]]
      exact sub_mem (k'.le p (p.sup q) le_sup_left hu) (k'.le q (p.sup q) le_sup_right hv)
    refine ⟨u - V.rel R M b s, k'.inf p q m ⟨sub_mem hu (add_right_comm Λ P _ ▸ rel_mem_partly h (k.polytope.add p) hs), ?_⟩, _, ⟨a + s, rfl⟩, by simp⟩
    rw [show u - V.rel R M b s = v + V.rel R M b t by rw [eq_sub_of_add_eq' g, eq_sub_of_add_eq f]; simp only [map_sub]; abel]
    exact add_mem hv (add_right_comm Λ Q _ ▸ rel_mem_partly h (k.polytope.add q) ht)

end Blocks

end Grand
