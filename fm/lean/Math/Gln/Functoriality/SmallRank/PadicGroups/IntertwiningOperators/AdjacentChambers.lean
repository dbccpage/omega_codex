import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.HeightFunctions
import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.OpenCell
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {l l' ν lam : Fin n → ℤ} {s s' : ℤ} {g u : Sp n (Fv F v)}
def sI (a : DoubledIndex₂ n) : ℤ := wtL (fun _ => 1) a
structure AD (l l' ν : Fin n → ℤ) (s s' : ℤ) : Prop where
  k1 : ∀ a b, wtL ν a < wtL ν b → wtL l a < wtL l b ∧ wtL l' a < wtL l' b
  k2 : ∀ a b, wtL ν a = wtL ν b → 2 * (wtL l a - wtL l b) = s * (sI a - sI b) ∧
    2 * (wtL l' a - wtL l' b) = s' * (sI a - sI b)
  ss : s * s' < 0
theorem AD.symm (A : AD l l' ν s s') : AD l' l ν s' s :=
  ⟨fun a b h => (A.k1 a b h).symm, fun a b h => (A.k2 a b h).symm, mul_comm s s' ▸ A.ss⟩
theorem AD.par (A : AD l l' ν s s') : parabolicSp v l ≤ parabolicSp v ν := fun _ h =>
  mem_parabolicSp.2 fun a b e => mem_parabolicSp.1 h a b (A.k1 a b e).1
theorem AD.ule (A : AD l l' ν s s') : localUnipotentRadicalSp v ν ≤ localUnipotentRadicalSp v l := fun _ h =>
  mem_uSp.2 fun a b e => mem_uSp.1 h a b (le_of_not_gt fun c => (A.k1 b a c).1.not_ge e)
theorem one_ne {a b : DoubledIndex₂ n} {f : DoubledIndex₂ n → ℤ} (h : f a ≠ f b) : (1 : Matrix _ _ (Fv F v)) a b = 0 :=
  one_apply_ne fun d => h (by rw [d])
theorem AD.S_lev (A : AD l l' ν s s') (h : u ∈ localUnipotentRadicalSp v l' ⊓ localUnipotentRadicalSp v (-l)) : u ∈ leviSp v ν :=
  mem_leviSp.2 fun a b e => by
    rw [← one_ne e]
    rcases e.lt_or_gt with c | c
    · exact mem_uSp.1 h.1 a b (A.k1 a b c).2.le
    · exact mem_uSp.1 h.2 a b (by rw [doubledWeight_neg, doubledWeight_neg]; exact neg_le_neg (A.k1 b a c).1.le)
theorem AD.opp (A : AD l l' ν s s') {a b} (c : wtL ν a = wtL ν b) :
    wtL l b ≤ wtL l a → wtL l' a ≤ wtL l' b := fun e => by
  obtain ⟨h1, h2⟩ := A.k2 a b c
  have := A.ss
  by_contra d
  have h3 : 0 < s' * (sI a - sI b) := by omega
  have h4 : 0 ≤ s * (sI a - sI b) := by omega
  have h5 : sI a - sI b ≠ 0 := fun e => by simp [e] at h3
  nlinarith [mul_nonneg h4 h3.le, mul_self_pos.2 h5]
theorem AD.S_of (A : AD l l' ν s s') (h : u ∈ leviSp v ν) (h' : u ∈ localUnipotentRadicalSp v l') : u ∈ localUnipotentRadicalSp v l' ⊓ localUnipotentRadicalSp v (-l) :=
  ⟨h', mem_uSp.2 fun a b e => by
    rw [doubledWeight_neg, doubledWeight_neg, neg_le_neg_iff] at e
    by_cases c : wtL ν a = wtL ν b
    · exact mem_uSp.1 h' a b (A.opp c e)
    · rw [mem_leviSp.1 h a b c, one_ne c]⟩
theorem AD.dec (A : AD l l' ν s s') (h : u ∈ localUnipotentRadicalSp v l') :
    ∃ x ∈ localUnipotentRadicalSp v ν, ∃ y ∈ localUnipotentRadicalSp v l' ⊓ localUnipotentRadicalSp v (-l), u = x * y :=
  have c := A.symm.par (uSp_le _ h)
  ⟨_, mul_leviProjection_inv_mem_radical c, _, A.S_of (leviProjection_mem_leviSp c) (pj_mem_uSp_of_mem_uSp c h), by group⟩
theorem par_neg (h : g ∈ parabolicSp v lam) (h' : g ∈ localUnipotentRadicalSp v (-lam)) : g = 1 :=
  Subtype.ext (Matrix.ext fun a b => by
    rcases lt_or_ge (wtL lam a) (wtL lam b) with c | c
    · rw [mem_parabolicSp.1 h a b c]; exact (one_ne c.ne).symm
    · exact mem_uSp.1 h' a b (by rw [doubledWeight_neg, doubledWeight_neg]; omega))
theorem exists_bigCell_decomposition_of_congruence {c : ℤ} (hc : c ≠ 0) (hg : g ∈ Kvc n v 1) : ∃ p ∈ parabolicSp v fun _ => c,
    ∃ y ∈ localUnipotentRadicalSp v (-fun _ => c), y ∈ Kv n v ∧ g = p * y := by
  rcases hc.lt_or_gt with hc | hc
  · obtain ⟨a, -, b, β, hβ, e⟩ := LA.iwahori one_pos (Kvc_conj weylElement_mem_integralSp hg)
    refine ⟨(wSp n _)⁻¹ * (mS a * nS b) * wSp n _, mem_parabolicSp.2 ?_, nS β, mem_uSp.2 ?_, siegelUnipotent_mem_Kv_iff.2 hβ, ?_⟩
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, siegelLevi_mul_siegelUnipotent_val, wSp_inv_val, wSp_val]
      rintro (x | x) (y | y) <;> simp [wtL, fromBlocks_multiply] <;> omega
    · rintro (x | x) (y | y) <;> simp [wtL, siegelUnipotent_val, one_apply] <;> omega
    · rw [mul_assoc, mul_assoc, ← mul_assoc (mS a * nS b), ← e]; group
  · obtain ⟨a, -, b, β, hβ, e⟩ := LA.iwahori one_pos hg
    refine ⟨mS a * nS b, mem_parabolicSp.2 ?_, wSp n _ * nS β * (wSp n _)⁻¹, mem_uSp.2 ?_,
      mul_mem (mul_mem weylElement_mem_integralSp (siegelUnipotent_mem_Kv_iff.2 hβ)) (inv_mem weylElement_mem_integralSp), ?_⟩
    · rw [siegelLevi_mul_siegelUnipotent_val]
      rintro (x | x) (y | y) <;> simp [wtL] <;> omega
    · rw [Submonoid.coe_mul, Submonoid.coe_mul, siegelUnipotent_val, wSp_inv_val, wSp_val]
      rintro (x | x) (y | y) <;> simp [wtL, fromBlocks_multiply, one_apply] <;> omega
    · rw [← mul_assoc, ← mul_assoc, ← e]; group
theorem wt_const (c : ℤ) (a : DoubledIndex₂ n) : wtL (fun _ => c) a = c * sI a := by cases a <;> simp [wtL, sI]
theorem tt_conj_u (μ) (h : u ∈ localUnipotentRadicalSp v lam) : tt v μ * u * (tt v μ)⁻¹ ∈ localUnipotentRadicalSp v lam := u_conj (tt_par μ) h
theorem AD.cell (A : AD l l' ν s s') (hg : g ∈ Kvc n v 1) (h : g ∈ parabolicSp v ν) :
    ∃ p ∈ parabolicSp v l, ∃ y ∈ localUnipotentRadicalSp v l' ⊓ localUnipotentRadicalSp v (-l), y ∈ Kv n v ∧ g = p * y := by
  have hs : s ≠ 0 := fun e => by simpa [e] using A.ss
  obtain ⟨p, hp, y, hy, hk, e⟩ := exists_bigCell_decomposition_of_congruence hs (pj_mem_Kvc h hg)
  have c := tt_comm (leviProjection_mem_leviSp h)
  have hp' := mul_mem (mul_mem (tt_par ν) hp) (inv_mem (tt_par ν))
  have e2 : p⁻¹ * (tt v ν * p * (tt v ν)⁻¹) = y * (tt v ν * y * (tt v ν)⁻¹)⁻¹ := by
    have : p * y = tt v ν * (p * y) * (tt v ν)⁻¹ := by rw [← e, c]; group
    calc _ = p⁻¹ * (tt v ν * (p * y) * (tt v ν)⁻¹) * (tt v ν * y * (tt v ν)⁻¹)⁻¹ := by group
      _ = _ := by rw [← this]; group
  have e3 := par_neg (e2 ▸ mul_mem (inv_mem hp) hp') (mul_mem hy (inv_mem (tt_conj_u ν hy)))
  have yl : y ∈ leviSp v ν := lev_of_comm (by rw [mul_inv_eq_one] at e3; rw [← mul_inv_eq_iff_eq_mul, ← e3])
  have pl : p ∈ leviSp v ν := (Subgroup.mul_mem_cancel_right _ yl).1 (e ▸ leviProjection_mem_leviSp h)
  refine ⟨g * (pj ν g)⁻¹ * p, mul_mem (uSp_le _ (A.ule (mul_leviProjection_inv_mem_radical h))) (mem_parabolicSp.2 fun a b d => ?_), y,
    A.S_of yl (mem_uSp.2 fun a b d => ?_), hk, by rw [mul_assoc, ← e]; group⟩
  · by_cases c : wtL ν a = wtL ν b
    · have := (A.k2 a b c).1
      exact mem_parabolicSp.1 hp a b (by rw [wt_const, wt_const]; linarith)
    · exact mem_leviSp.1 pl a b c
  · by_cases c : wtL ν a = wtL ν b
    · have := (A.k2 a b c).1
      have := A.symm.opp c.symm d
      exact mem_uSp.1 hy a b (by rw [doubledWeight_neg, doubledWeight_neg, wt_const, wt_const]; linarith)
    · rw [mem_leviSp.1 yl a b c, one_ne c]
def pw (π : Equiv.Perm (DoubledIndex₂ n)) (lam : Fin n → ℤ) : Fin n → ℤ := fun x => wtL lam (π (.inl x))
variable {w : Sp n (Fv F v)} {π : Equiv.Perm (DoubledIndex₂ n)} {ε : DoubledIndex₂ n → Fv F v}
theorem doubledWeight_permWeight (h : IsSignedPermutationOf w π ε) (a) : wtL (pw π lam) a = wtL lam (π a) := by
  rcases a with a | a
  · rfl
  · rw [show Sum.inr a = (Sum.inl a : DoubledIndex₂ n).swap from rfl, h.swap, doubledWeight_swap, doubledWeight_swap]; rfl
theorem AD.sum_ne (A : AD l l' ν s s') (h : IsSignedPermutationOf w π ε) (hw : w ∈ parabolicSp v ν) (hw' : w ∉ parabolicSp v l') :
    ∑ x, (pw π l' x - l' x) ≠ 0 := fun e => hw' (by
  have h1 : ∀ a, wtL ν (π a) ≤ wtL ν a := fun a => le_of_not_gt fun c =>
    h.ne a (by simpa [h.2] using mem_parabolicSp.1 hw a _ c)
  have h2 : ∀ a, wtL ν (π a) = wtL ν a := fun a =>
    (Finset.sum_eq_sum_iff_of_le fun a _ => h1 a).1 (Equiv.sum_comp π _) a (Finset.mem_univ a)
  have hs : s' ≠ 0 := fun e => by simpa [e] using A.ss
  have h3 : ∀ x, 2 * (pw π l' x - l' x) = s' * (sI (π (.inl x)) - 1) := fun x => (A.k2 _ _ (h2 (.inl x))).2
  have h4 : ∑ x, (1 - sI (π (.inl x))) = 0 := by
    have : s' * ∑ x, (1 - sI (π (.inl x))) = -(2 * ∑ x, (pw π l' x - l' x)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => by rw [h3]; ring
    simpa [e, hs] using this
  rw [Finset.sum_eq_zero_iff_of_nonneg fun x _ => by
    rcases π (.inl x) with y | y <;> simp [sI, wtL]] at h4
  have h5 : pw π l' = l' := funext fun x => by
    have := h3 x; rw [show sI (π (.inl x)) - 1 = 0 by linarith [h4 x (Finset.mem_univ x)]] at this; omega
  refine mem_parabolicSp.2 fun a b c => ?_
  rw [h.2, if_neg]; rintro rfl
  rw [← doubledWeight_permWeight h, h5] at c; exact c.false)
theorem signedPerm_conj_torusElement (h : IsSignedPermutationOf w π ε) (lam) : w * tt v lam * w⁻¹ = tt v (pw π lam) :=
  Subtype.ext (Matrix.ext fun a b => by
    rw [h.conj, torusElement_val_eq_diagonal_unif_zpow, torusElement_val_eq_diagonal_unif_zpow]
    by_cases c : a = b
    · subst c; simp [h.sq, doubledWeight_permWeight h]
    · simp [c])
theorem signedPerm_conj_mem_unipotentRadical_iff (h : IsSignedPermutationOf w π ε) : w * g * w⁻¹ ∈ localUnipotentRadicalSp v (pw π lam) ↔ g ∈ localUnipotentRadicalSp v lam := by
  simp only [mem_uSp, doubledWeight_permWeight h, h.conj]
  refine (Equiv.forall₂_congr π π fun {a b} => imp_congr_right fun _ => ?_)
  by_cases c : a = b
  · subst c; simp [h.sq]
  · simp [c, h.ne]
variable {𝔣 : Fam n v}
theorem adj_AD {i j} {l l' : 𝔣.Ch} (h : 𝔣.Adj i j l l') : ∃ ν, AD (𝔣.up l) (𝔣.up l') ν (l i + l j) (l' i + l' j) ∧
    ∀ d : 𝔣.Z, d i + d j = 0 → ∃ χ, IsCh ν χ ∧ ∀ μ, χ (tt v μ) = ch 𝔣 d (tt v μ) := by
  obtain ⟨r, r', h1, h2, h3⟩ := h
  have s0 := (r i j).1; have s0' := (r' i j).1
  have hA : 0 < |l' i + l' j| := abs_pos.2 s0'
  have hB : 0 < |l i + l j| := abs_pos.2 s0
  have ss : (l i + l j) * (l' i + l' j) < 0 := by
    rcases s0.lt_or_gt with c | c
    · exact mul_neg_of_neg_of_pos c (by have := h2.2; omega)
    · exact mul_neg_of_pos_of_neg c (h2.1 c)
  have z : |l' i + l' j| * (l i + l j) + |l i + l j| * (l' i + l' j) = 0 := by
    rcases s0.lt_or_gt with c | c
    · rw [abs_of_neg c, abs_of_pos (by have := h2.2; omega)]; ring
    · rw [abs_of_pos c, abs_of_neg (h2.1 c)]; ring
  generalize |l' i + l' j| = A at *
  generalize |l i + l j| = B at *
  have key : ∀ x x' : ℤ, (0 < x ↔ 0 < x') → (x < 0 ↔ x' < 0) →
      (A * x + B * x' < 0 → x < 0 ∧ x' < 0) ∧ (A * x + B * x' = 0 → x = 0 ∧ x' = 0) := fun x x' a b => by
    rcases lt_trichotomy x 0 with c | c | c
    · have := b.1 c; exact ⟨fun _ => ⟨c, this⟩, fun _ => by nlinarith⟩
    · have : x' = 0 := by omega
      simp [c, this]
    · have := a.1 c; constructor <;> intro <;> nlinarith
  have k1 : ∀ a b, (A * (l a - l b) + B * (l' a - l' b) < 0 → l a - l b < 0 ∧ l' a - l' b < 0) ∧
      (A * (l a - l b) + B * (l' a - l' b) = 0 → l a - l b = 0 ∧ l' a - l' b = 0) := fun a b =>
    key _ _ (by have := h1 b a; omega) (by have := h1 a b; omega)
  have k2 : ∀ a b, (l a + l b = l i + l j ∧ l' a + l' b = l' i + l' j ∧ s(a, b) = s(i, j)) ∨
      ((A * (l a + l b) + B * (l' a + l' b) < 0 → l a + l b < 0 ∧ l' a + l' b < 0) ∧
      (A * -(l a + l b) + B * -(l' a + l' b) < 0 → -(l a + l b) < 0 ∧ -(l' a + l' b) < 0) ∧
      A * (l a + l b) + B * (l' a + l' b) ≠ 0) := fun a b => by
    by_cases c : s(a, b) = s(i, j)
    · left; rcases Sym2.eq_iff.1 c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [add_comm]
    · have := h3 a b c; have := (r a b).1; have := (r' a b).1
      exact .inr ⟨(key _ _ (by omega) (by omega)).1, (key _ _ (by omega) (by omega)).1,
        fun e => by have := (key _ _ (by omega) (by omega)).2 e; omega⟩
  refine ⟨fun a => A * 𝔣.up l a + B * 𝔣.up l' a, ⟨?_, ?_, ss⟩, fun d hd => ?_⟩
  · rintro (a | a) (b | b) <;> simp only [wtL, Fam.up, Sum.elim_inl, Sum.elim_inr] <;> intro e
    · have := (k1 (𝔣.β.blk a) (𝔣.β.blk b)).1 (by linarith); omega
    · rcases k2 (𝔣.β.blk a) (𝔣.β.blk b) with ⟨x, y, -⟩ | ⟨x, -, -⟩
      · rw [← x, ← y] at z; linarith
      · have := x (by linarith); omega
    · rcases k2 (𝔣.β.blk a) (𝔣.β.blk b) with ⟨x, y, -⟩ | ⟨-, x, -⟩
      · rw [← x, ← y] at z; linarith
      · have := x (by linarith); omega
    · have := (k1 (𝔣.β.blk b) (𝔣.β.blk a)).1 (by linarith); omega
  · rintro (a | a) (b | b) <;> simp only [sI, wtL, Fam.up, Sum.elim_inl, Sum.elim_inr] <;> intro e
    · have := (k1 (𝔣.β.blk a) (𝔣.β.blk b)).2 (by linarith); constructor <;> linarith [this.1, this.2]
    · rcases k2 (𝔣.β.blk a) (𝔣.β.blk b) with ⟨x, y, -⟩ | ⟨-, -, x⟩
      · constructor <;> linarith
      · exact absurd (by linarith) x
    · rcases k2 (𝔣.β.blk a) (𝔣.β.blk b) with ⟨x, y, -⟩ | ⟨-, -, x⟩
      · constructor <;> linarith
      · exact absurd (by linarith) x
    · have := (k1 (𝔣.β.blk b) (𝔣.β.blk a)).2 (by linarith); constructor <;> linarith [this.1, this.2]
  · simp only [blockCharacter_torusElement]
    refine exists_unramifiedCharacter_extension _ (fun x => d (𝔣.β.blk x)) (fun x y e => ?_) fun x y e => ?_ <;> simp only [Fam.up] at e
    · have := (k1 (𝔣.β.blk x) (𝔣.β.blk y)).2 (by linarith)
      rw [show 𝔣.β.blk x = 𝔣.β.blk y from by_contra fun c => (r _ _).2 c (by omega)]
    · rcases k2 (𝔣.β.blk x) (𝔣.β.blk y) with ⟨-, -, c⟩ | ⟨-, -, c⟩
      · rcases Sym2.eq_iff.1 c with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> linear_combination hd
      · exact absurd (by linarith) c
end SymplecticTransfer.G4
