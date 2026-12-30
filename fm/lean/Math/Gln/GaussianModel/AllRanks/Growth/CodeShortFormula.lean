import Gln.GaussianModel.Foundations.Sheaves.Reduction.Specialisation
import Mathlib.Analysis.SpecialFunctions.Exp

noncomputable section

namespace Grand.Growth

open GaussianFoundations Lin.Sub Finset Real

theorem le_exp_of_pascal {f : ℕ → ℕ → ℝ} {u θ : ℝ} {m : ℕ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (small : |θ| ≤ 1)
    (step : ∀ i < m, ∀ d, f (i + 1) (d + 1) ≤ (1 - u) * f i (d + 1) + u * f i d)
    (edge : ∀ i d : ℕ, i = 0 ∨ d = 0 → |θ| * f i d ≤ max (θ * (d - i * u)) 0) (d : ℕ) : |θ| * f m d ≤ exp (θ * (d - m * u) + m * θ ^ 2) := by
  have start (i d : ℕ) (h : i = 0 ∨ d = 0) : |θ| * f i d ≤ exp (θ * (d - i * u) + i * θ ^ 2) :=
    (edge i d h).trans (max_le (le_trans (by linarith [show 0 ≤ i * θ ^ 2 by positivity]) (add_one_le_exp _)) (exp_nonneg _))
  induction m generalizing d with
  | zero => exact start _ _ (.inl rfl)
  | succ m ih =>
    obtain _ | d := d
    · exact start _ _ (.inr rfl)
    have ih := ih fun i h => step i (by omega)
    have b := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -θ) (by simpa))).2
    have c : 1 - u + u * exp (-θ) ≤ exp (-θ * u + θ ^ 2) := le_trans (by nlinarith [sq_nonneg θ]) (add_one_le_exp _)
    calc _ ≤ (1 - u) * (|θ| * f m (d + 1)) + u * (|θ| * f m d) := by nlinarith [step m (by omega) d, abs_nonneg θ]
      _ ≤ (1 - u) * exp (θ * ((d + 1 : ℕ) - m * u) + m * θ ^ 2) + u * exp (θ * (d - m * u) + m * θ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.2 u1)) (mul_le_mul_of_nonneg_left (ih _) u0)
      _ = (1 - u + u * exp (-θ)) * exp (θ * ((d + 1 : ℕ) - m * u) + m * θ ^ 2) := by
        rw [add_mul (1 - u), mul_assoc u, ← exp_add]; congr 3; push_cast; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right c (exp_nonneg _)).trans_eq (by rw [← exp_add]; congr 1; push_cast; ring)

theorem le_of_le_exp {x y η : ℝ} {m : ℕ} (p : 0 < η) (big : 1 ≤ m * η ^ 4) (h : η * x ≤ exp y) (l : y ≤ -(m * η ^ 2)) : x ≤ η := by
  have a := mul_le_mul_of_nonneg_right (h.trans (exp_le_exp.2 l)) (exp_nonneg (m * η ^ 2))
  rw [← exp_add, neg_add_cancel, exp_zero] at a
  by_contra! no
  have : η * η * (m * η ^ 2 + 1) ≤ η * x * exp (m * η ^ 2) := by have := p.trans no; gcongr; exact add_one_le_exp _
  nlinarith [mul_pos p p]

variable {Ω Ω' : Lin} {ι κ : Type} {d i m : ℕ} {N N' Z : Ω.Sub Unit} {I I' : ℕ → Ω.Sub Unit} {u c η : ℝ}

def Saturated (Ω : Lin) : Prop := ∀ (X : Ω.Sub Unit) (a : ℤ) x, a ≠ 0 → a • x ∈ X → x ∈ X

def intMat [Fintype ι] (c : κ → ι → ℤ) : Mat ι κ := .of (fun x k => ∑ i, c k i • x i) (by intros; simp [map_sum])

@[simp] theorem intMat_app [Fintype ι] {M : Type} [AddCommGroup M] (c : κ → ι → ℤ) (x : ι → M) : (intMat c).app x = fun k => ∑ i, c k i • x i :=
  Mat.of_app ..

def valueAt (d a : ℕ) : Mat (Fin d) Unit := intMat fun _ j => (a : ℤ) ^ j.1

def quotientAt (d a : ℕ) : Mat (Fin (d + 1)) (Fin d) := intMat fun j l => if j.1 < l.1 then (a : ℤ) ^ (l.1 - 1 - j.1) else 0

theorem valueAt_quotientAt (a b : ℕ) (x : Fin (d + 1) → Ω.M) :
    (b - a : ℤ) • (valueAt d b).app ((quotientAt d a).app x) = (valueAt _ b).app x - (valueAt _ a).app x := by
  ext
  simp only [valueAt, quotientAt, intMat_app, Pi.smul_apply, Pi.sub_apply, smul_sum, smul_smul, ← sum_sub_distrib, ← sub_smul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← sum_smul, ← mul_sum, ← geom_sum₂_mul, mul_comm,
    Fin.sum_univ_eq_sum_range fun j => (b : ℤ) ^ j * if j < l.1 then (a : ℤ) ^ (l.1 - 1 - j) else 0]
  simp only [mul_ite, mul_zero, ← sum_filter]
  congr 3; ext; simp; omega

theorem eq_zero_of_quotientAt {a : ℕ} {x : Fin (d + 1) → Ω.M} (h : (valueAt _ a).app x = 0) (q : (quotientAt d a).app x = 0) : x = 0 := by
  funext l
  induction l using WellFoundedGT.induction with | _ l ih
  simp only [valueAt, quotientAt, intMat_app, funext_iff] at h q
  induction l using Fin.cases with
  | zero => have := h (); rw [sum_eq_single 0 (fun j _ n => by simp [ih j (Fin.pos_iff_ne_zero.2 n)]) (by simp)] at this; simpa using this
  | succ l =>
    have := q l
    rw [sum_eq_single l.succ (fun j _ n => ?_) (by simp)] at this
    · simpa using this
    split_ifs with lt
    · simp [ih j (lt_of_le_of_ne lt n.symm)]
    · simp

def solutions (N : Ω.Sub Unit) (I : ℕ → Ω.Sub Unit) (i d : ℕ) : Ω.Sub (Fin d) := N.pow _ ⊓ (range i).inf fun b => (I b).comap (valueAt d b)

def code (N : Ω.Sub Unit) (I : ℕ → Ω.Sub Unit) (i d : ℕ) : Ω.Sub Unit := (solutions N I i d).map (valueAt d i)

theorem mem_solutions {x} : x ∈ solutions N I i d ↔ x ∈ N.pow _ ∧ ∀ b < i, (valueAt d b).app x ∈ I b := by simp [solutions]

theorem intMat_mem_pow [Fintype ι] [Finite κ] (c : κ → ι → ℤ) {x} (h : x ∈ N.pow ι) : (intMat c).app x ∈ N.pow κ := mem_pow.2 fun k => by
  convert sum_mem fun i (_ : i ∈ univ) => zsmul_mem (mem_pow.1 h i) (c k i) using 1
  ext; simp

theorem valueAt_mem {x} (h : x ∈ N.pow (Fin d)) (a : ℕ) : (valueAt d a).app x ∈ N := mem_pow.1 (intMat_mem_pow _ h) ()

theorem code_mono (l : N ≤ N') (h : ∀ b < i, I b ≤ I' b) : code N I i d ≤ code N' I' i d :=
  Lin.Sub.map_mono _ fun _ m => have m := mem_solutions.1 m; mem_solutions.2 ⟨mem_pow.2 fun j => l (mem_pow.1 m.1 j), fun b k => h b k (m.2 b k)⟩

theorem code_mem {P : Class Ω} (n : P N) (h : ∀ b < i, P (I b)) : P (code N I i d) :=
  P.map (P.inf (P.pow n) (P.finsetInf fun b m => P.comap (h b (mem_range.1 m))))

variable [Ranked Ω]

theorem rk_solutions_succ : rk (solutions N I (i + 1) d) = rk (solutions N I i d) - exc (code N I i d) (I i) := by
  rw [code, ← Reduction.rk_inf_comap, solutions, range_add_one, inf_insert, inf_comm (comap _ _), ← inf_assoc, solutions]

theorem rk_solutions_edge (h : i = 0 ∨ d = 0) : rk (solutions N I i d) = d * rk N := by
  obtain rfl | rfl := h
  · simp [solutions]
  · exact le_antisymm (by simpa using rk_le_card (solutions N I i 0)) (by simp)

theorem le_rk_code (s : Saturated Ω) : rk (solutions N I i (d + 1)) - rk (solutions N I i d) ≤ rk (code N I i (d + 1)) := by
  suffices rk (solutions N I i (d + 1) ⊓ ker (valueAt _ i)) ≤ rk (solutions N I i d) by
    rw [code]; linarith [rk_exact (valueAt _ i) (solutions N I i (d + 1))]
  rw [← rk_map_eq (f := quotientAt d i) fun x m => eq_zero_of_quotientAt (by simpa using (mem_inf.1 m).2)]
  refine rk_mono (map_le_iff.2 fun x m => ?_)
  simp only [Lin.Sub.mem_inf, mem_solutions, mem_comap, mem_bot] at m ⊢
  refine ⟨intMat_mem_pow _ m.1.1, fun b l => s _ (b - i) _ (by omega) ?_⟩
  rw [valueAt_quotientAt, m.2, sub_zero]; exact m.1.2 b l

structure IsStep (Z : Ω.Sub Unit) (I : ℕ → Ω.Sub Unit) (m : ℕ) (u c : ℝ) : Prop where
  nonneg : 0 ≤ u
  le_one : u ≤ 1
  exc_eq : ∀ i < m, exc Z (I i) = c
  min : ∀ i < m, ∃ P : Class Ω, P Z ∧ (∀ b < i, P (I b)) ∧ ∀ F, P F → c - u * rk Z ≤ exc F (I i) - u * rk F

variable (s : Saturated Ω) (p : 0 < η) (small : η ≤ 1) (big : 1 ≤ m * η ^ 4)
include s p small big

theorem IsStep.excess_code_le (h : IsStep Z I m u c) (l : d ≤ m * (u - 2 * η)) : exc (code ⊤ I m d) Z ≤ η := by
  let J b := I b ⊔ Z
  have key := le_exp_of_pascal (f := fun i d => rk (solutions ⊤ J i d) - d * rk Z) (θ := η) (m := m) h.nonneg h.le_one (by rwa [abs_of_pos p])
    (fun i lt d => ?_) (fun i d e => ?_) d
  · rw [abs_of_pos p] at key
    refine le_trans ?_ (le_of_le_exp p big key (by nlinarith))
    have a : Z.pow _ ≤ solutions ⊤ J m d := fun x k => mem_solutions.2 ⟨by simp, fun b _ => le_sup_right (a := I b) (valueAt_mem k b)⟩
    calc _ ≤ exc (code ⊤ J m d) ((Z.pow _).map (valueAt d m)) :=
          excess_mono₃ (code_mono le_rfl fun _ _ => le_sup_left) (map_le_iff.2 fun _ k => valueAt_mem k m)
      _ ≤ _ := (excess_map_le₃ ..).trans (by simp [excess_of_ge₂ a])
  · obtain ⟨P, z, o, min⟩ := h.min i lt
    have a := min _ (P.sup (code_mem (d := d + 1) P.top fun b k => P.sup (o b k) z) z)
    have b := (le_rk_code (N := ⊤) (I := J) (i := i) (d := d) s).trans (rk_mono (le_sup_left (b := Z)))
    rw [← h.exc_eq i lt] at a
    simp only [rk_solutions_succ, exc, sup_assoc, sup_comm Z, J] at a b ⊢
    push_cast; nlinarith [h.nonneg]
  · simp only [rk_solutions_edge e, abs_of_pos p]
    obtain rfl | rfl := e
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left (by simp; positivity [rk_nonneg Z]) p.le)
    · simp

theorem IsStep.excess_le_code (h : IsStep Z I m u c) (l : m * (u + 2 * η) ≤ d) : exc Z (code ⊤ I m (d + 1)) ≤ η := by
  have low (e : ℕ) : ∀ i ≤ m, e * rk Z - i * c ≤ rk (solutions Z I i e) := fun i => by
    induction i with
    | zero => simp [rk_solutions_edge]
    | succ i ih =>
      intro lt
      have : exc (code Z I i e) (I i) ≤ c := h.exc_eq i lt ▸ excess_mono₃ (map_le_iff.2 fun _ k => valueAt_mem (mem_solutions.1 k).1 i) le_rfl
      rw [rk_solutions_succ]; push_cast; linarith [ih (by omega)]
  have key := le_exp_of_pascal (f := fun i d => rk (solutions Z I i d) - d * rk Z + i * c) (θ := -η) (m := m) h.nonneg h.le_one
    (by rwa [abs_neg, abs_of_pos p]) (fun i lt d => ?_) (fun i d e => ?_) d
  · rw [abs_neg, abs_of_pos p] at key
    refine le_trans ?_ (le_of_le_exp p big key (by nlinarith))
    refine (excess_mono₃ le_rfl (code_mono (N := Z) le_top fun _ _ => le_rfl)).trans ?_
    rw [excess_of_ge₂ (show code Z I m (d + 1) ≤ Z from map_le_iff.2 fun _ k => valueAt_mem (mem_solutions.1 k).1 m)]
    have := low (d + 1) m le_rfl
    push_cast at this; linarith [le_rk_code (N := Z) (I := I) (i := m) (d := d) s]
  · obtain ⟨P, z, o, min⟩ := h.min i lt
    simp only [rk_solutions_succ]
    push_cast; nlinarith [h.nonneg, min _ (code_mem (d := d + 1) z o), le_rk_code (N := Z) (I := I) (i := i) (d := d) s]
  · simp only [rk_solutions_edge e, abs_neg, abs_of_pos p]
    obtain rfl | rfl := e
    · simp
    obtain ⟨P, -, -, min⟩ := h.min 0 (Nat.pos_of_ne_zero fun z => by norm_num [z] at big)
    have a := min _ P.bot
    rw [excess_eq_zero₂.2 bot_le, rk_bot] at a
    have : c ≤ u := by nlinarith [h.nonneg, rk_le_one Z]
    exact le_max_of_le_left (by push_cast; nlinarith [show 0 ≤ η * i by positivity])

end Grand.Growth
