import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.DoubleCosetOrdering
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.SignedPermutations
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ParabolicSubgroups
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.G1 AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
abbrev SymplecticIndex₂ (n : ℕ) := Fin n ⊕ Fin n
theorem J_vec (y : SymplecticIndex₂ n → Fv F v) (a) : (Matrix.J (Fin n) (Fv F v) *ᵥ y) a = -sg _ a * y a.swap := by
  rcases a with a | a <;> simp [Matrix.J, fromBlocks_mulVec, sg, neg_mulVec]
theorem symplecticSign_mul_self₂ (a : SymplecticIndex₂ n) : sg (Fv F v) a * sg _ a = 1 := by cases a <;> simp [sg]
theorem symplecticSign_ne_zero (a : SymplecticIndex₂ n) : sg (Fv F v) a ≠ 0 := left_ne_zero_of_mul_eq_one (symplecticSign_mul_self₂ a)
theorem swap_ne (a : SymplecticIndex₂ n) : a.swap ≠ a := by cases a <;> simp
theorem symplecticForm_antisymm₅ (x y : SymplecticIndex₂ n → Fv F v) :
    x ⬝ᵥ (Matrix.J (Fin n) (Fv F v) *ᵥ y) = -(y ⬝ᵥ (Matrix.J (Fin n) (Fv F v) *ᵥ x)) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]
theorem symplecticForm_self_eq_zero (x : SymplecticIndex₂ n → Fv F v) : x ⬝ᵥ (Matrix.J (Fin n) (Fv F v) *ᵥ x) = 0 := by
  have := symplecticForm_antisymm₅ x x
  rwa [CharZero.eq_neg_self_iff] at this
theorem eichler (f y : SymplecticIndex₂ n → Fv F v) (h : f ⬝ᵥ (Matrix.J (Fin n) (Fv F v) *ᵥ y) = 0) :
    1 + vecMulVec (Matrix.J (Fin n) (Fv F v) *ᵥ f) y + vecMulVec (Matrix.J (Fin n) (Fv F v) *ᵥ y) f ∈
      Sp n (Fv F v) := by
  have h' : y ⬝ᵥ (Matrix.J (Fin n) (Fv F v) *ᵥ f) = 0 := by rw [symplecticForm_antisymm₅, h, neg_zero]
  have e : ∀ x : SymplecticIndex₂ n → Fv F v, x ᵥ* Matrix.J (Fin n) (Fv F v) = -(Matrix.J (Fin n) (Fv F v) *ᵥ x) := fun x => by
    rw [← mulVec_transpose, J_transpose, neg_mulVec]
  rw [SymplecticGroup.mem_iff]
  simp only [transpose_add, transpose_one, transpose_vecMulVec, add_mul, mul_add, one_mul, mul_one,
    vecMulVec_mul, mul_vecMulVec, e, add_mulVec, vecMulVec_mulVec]
  simp [vecMulVec_neg, dotProduct_comm (Matrix.J (Fin n) (Fv F v) *ᵥ _), h, h', symplecticForm_self_eq_zero]
theorem clear (x : SymplecticIndex₂ n → Fv F v) (b0 : SymplecticIndex₂ n) (h : x b0 ≠ 0) : ∃ T : Sp n (Fv F v),
    (∀ b ≠ b0, (x ᵥ* T.val) b = 0) ∧ (x ᵥ* T.val) b0 = x b0 ∧
      ((∀ b, ‖x b‖ ≤ ‖x b0‖) → T ∈ Kv n v) ∧ ∀ a b, T.val a b ≠ (1 : Matrix _ _ (Fv F v)) a b →
      (a = b0 ∧ x b ≠ 0) ∨ (b = b0.swap ∧ x a.swap ≠ 0 ∧ a.swap ≠ b0) := by
  let y : SymplecticIndex₂ n → Fv F v := fun b => if b = b0 then 0 else if b = b0.swap then -x b / (2 * x b0) else -x b / x b0
  let f : SymplecticIndex₂ n → Fv F v := Pi.single b0.swap (-sg _ b0)
  have y0 : y b0 = 0 := if_pos rfl
  have y1 : y b0.swap = -x b0.swap / (2 * x b0) := by simp [y, swap_ne]
  have y2 : ∀ b, y b ≠ 0 → x b ≠ 0 ∧ b ≠ b0 := fun b hb =>
    ⟨fun e => hb (by simp [y, e]), fun e => hb (e ▸ y0)⟩
  have jf : Matrix.J (Fin n) (Fv F v) *ᵥ f = Pi.single b0 1 := funext fun a => by
    rw [J_vec]
    by_cases e : a = b0
    · subst e; simp [f, symplecticSign_mul_self₂]
    · simp [f, e, Pi.single_eq_of_ne (Sum.swap_leftInverse.injective.ne e)]
  have ex : x = -x b0 • y + x b0 • Pi.single b0 1 + (x b0.swap / 2) • Pi.single b0.swap 1 := funext fun b => by
    by_cases e : b = b0
    · subst e; simp [y0, (swap_ne b).symm]
    by_cases e' : b = b0.swap
    · subst e'; simp [y1, e]; field_simp; ring
    · simp [y, e, e']; field_simp
  have om : x ⬝ᵥ (Matrix.J (Fin n) (Fv F v) *ᵥ y) = sg _ b0 * x b0.swap / 2 := by
    rw [ex]; nth_rw 1 [add_dotProduct, add_dotProduct, smul_dotProduct, symplecticForm_self_eq_zero]
    rw [← ex]
    simp [J_vec, y0, y1]; field_simp
  have ev : ∀ b, (x ᵥ* (1 + vecMulVec (Matrix.J (Fin n) (Fv F v) *ᵥ f) y +
      vecMulVec (Matrix.J (Fin n) (Fv F v) *ᵥ y) f)) b = x b + x b0 * y b + sg _ b0 * x b0.swap / 2 * f b := fun b => by
    simp [vecMul_add, vecMul_vecMulVec, om, jf]
  refine ⟨⟨_, eichler f y (by simp [f, J_vec, y0])⟩, fun b e => ?_, ?_, fun hm => mem_integralSp_iff.2 fun a b => ?_,
    fun a b hab => ?_⟩
  · rw [ev]
    by_cases e' : b = b0.swap
    · subst e'
      have := symplecticSign_mul_self₂ (v := v) b0
      simp only [y1, f, Pi.single_eq_same]; field_simp; linear_combination (-x b0.swap) * this
    · simp [y, e, e', f]; field_simp; ring
  · rw [ev]; simp [y0, f, (swap_ne b0).symm]
  · have n1 : ∀ b, ‖-x b / x b0‖ ≤ 1 := fun b => by
      rw [norm_div, norm_neg]; exact div_le_one_of_le₀ (hm b) (norm_nonneg _)
    have n2 : ∀ b ≠ b0.swap, ‖y b‖ ≤ 1 := fun b e => by
      simp only [y, if_neg e]; split_ifs
      exacts [by simp, n1 b]
    have ns : ∀ a : SymplecticIndex₂ n, ‖sg (Fv F v) a‖ = 1 := fun a => by cases a <;> simp [sg]
    simp only [Matrix.add_apply, vecMulVec_apply, jf, J_vec]
    by_cases e : b = b0.swap
    · subst e
      by_cases e' : a = b0
      · subst e'
        convert n1 a.swap using 2
        have := symplecticSign_mul_self₂ (v := v) a
        simp only [y1, f, Pi.single_eq_same, one_apply_ne (swap_ne a).symm]; field_simp
        linear_combination (-x a.swap) * this
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa [e'] using IsIntegralMatrix₃.one a _) ?_)
        simpa [f, ns] using n2 _ (Sum.swap_leftInverse.injective.ne e')
    · rw [show f b = 0 by simp [f, e], mul_zero, add_zero]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (IsIntegralMatrix₃.one a _) ?_)
      by_cases e' : a = b0
      · simpa [e'] using n2 b e
      · simp [e']
  · by_contra c
    push Not at c
    refine hab ?_
    simp only [Matrix.add_apply, vecMulVec_apply, jf, J_vec]
    have a1 : (Pi.single b0 1 : SymplecticIndex₂ n → Fv F v) a * y b = 0 := by
      by_cases e : a = b0
      · rw [not_not.1 fun k => (y2 b k).1 (c.1 e), mul_zero]
      · simp [e]
    have a2 : y a.swap * f b = 0 := by
      by_cases e : b = b0.swap
      · rw [not_not.1 fun k => (y2 _ k).2 (c.2 e (y2 _ k).1), zero_mul]
      · simp [f, e]
    rw [a1, mul_assoc, a2]; simp
end WhittakerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.G1 AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
def Sg (g : Sp n (Fv F v)) (a b : SymplecticIndex₂ n) : Prop := ∀ b' ≠ b, g.val a b' = 0
theorem mul_val (g h : Sp n (Fv F v)) : (g * h).val = g.val * h.val := rfl
theorem Sg.row {g : Sp n (Fv F v)} {a b} (h : Sg g a b) (T : Sp n (Fv F v)) (c) :
    (g * T).val a c = g.val a b * T.val b c := by
  rw [mul_val, mul_apply, Finset.sum_eq_single b (fun x _ e => by rw [h x e, zero_mul]) (by simp)]
theorem Sg.one {g : Sp n (Fv F v)} {a b} (h : Sg g a b) : g.val a b * (g⁻¹).val b a = 1 := by
  rw [← h.row, mul_inv_cancel]; exact one_apply_eq a
theorem Sg.ne {g : Sp n (Fv F v)} {a b} (h : Sg g a b) : g.val a b ≠ 0 := left_ne_zero_of_mul_eq_one h.one
theorem Sg.inv {g : Sp n (Fv F v)} {a b} (h : Sg g a b) : Sg g⁻¹ b a := fun c e => by
  have := h.row g⁻¹ c
  rw [mul_inv_cancel, show (1 : Sp n (Fv F v)).val a c = 0 from one_apply_ne e.symm] at this
  exact (mul_eq_zero.1 this.symm).resolve_left h.ne
theorem inv_ne {g : Sp n (Fv F v)} {a b} : (g⁻¹).val a b ≠ 0 ↔ g.val b.swap a.swap ≠ 0 := by
  simp [symplectic_inv_apply, symplecticSign_ne_zero]
theorem Sg.col {g : Sp n (Fv F v)} {a b} (h : Sg g a b) {c} (hc : g.val c b.swap ≠ 0) : c = a.swap := by
  by_contra e
  exact (inv_ne (g := g) (a := b) (b := c.swap)).2 (by simpa using hc)
    (h.inv _ fun k => e (by rw [← k]; simp))
theorem Sg.mul {g T : Sp n (Fv F v)} {a b c} (h : Sg g a b) (h' : Sg T b c) : Sg (g * T) a c := fun x e => by
  rw [h.row, h' x e, mul_zero]
theorem half {ν lam : Fin n → ℤ} {g : Sp n (Fv F v)} (hg : g ∈ leviSp v ν) (a0 b0 : SymplecticIndex₂ n) (h0 : g.val a0 b0 ≠ 0)
    (hm : ∀ b, g.val a0 b ≠ 0 → wtL lam b ≤ wtL lam b0) : ∃ T ∈ leviSp v ν, T ∈ parabolicSp v lam ∧
      Sg (g * T) a0 b0 ∧ ∀ b ≠ b0, (g.val a0 b.swap ≠ 0 → b.swap = b0) → Sg T b b := by
  obtain ⟨T, a, -, -, c⟩ := clear (g.val a0) b0 h0
  have l : ∀ b, g.val a0 b ≠ 0 → wtL ν b = wtL ν a0 := fun b hb =>
    not_not.1 fun e => hb (mem_leviSp.1 hg a0 b (Ne.symm e))
  have k : ∀ x y, x ≠ y → T.val x y ≠ 0 → wtL ν x = wtL ν y ∧ wtL lam y ≤ wtL lam x := fun x y e hb => by
    rcases c x y (by rwa [one_apply_ne e]) with ⟨rfl, h⟩ | ⟨rfl, h, -⟩
    · exact ⟨(l _ h0).trans (l _ h).symm, hm _ h⟩
    · have a := l _ h; have b := l _ h0; have c := hm _ h
      simp only [doubledWeight_swap] at *; omega
  refine ⟨T, mem_leviSp.2 fun x y e => not_not.1 fun hb => e (k x y (by rintro rfl; exact e rfl) hb).1,
    mem_parabolicSp.2 fun x y e => not_not.1 fun hb => (k x y (by rintro rfl; exact e.false) hb).2.not_gt e,
    a, fun b e h y e' => not_not.1 fun hb => ?_⟩
  rcases c b y (by rwa [one_apply_ne e'.symm]) with ⟨x, -⟩ | ⟨-, x, y⟩
  exacts [e x, y (h x)]
theorem elim {ν lam lam' : Fin n → ℤ} (k : ℕ) : ∀ (R : Finset (SymplecticIndex₂ n)) (g : Sp n (Fv F v)), Rᶜ.card ≤ k →
    g ∈ leviSp v ν → (∀ a ∈ R, a.swap ∈ R) → (∀ a ∈ R, ∃ b, Sg g a b) →
    ∃ p ∈ leviSp v ν, ∃ q ∈ leviSp v ν, p ∈ parabolicSp v lam ∧ q ∈ parabolicSp v lam' ∧ ∀ a, ∃ b, Sg (p * g * q) a b := by
  induction k with
  | zero =>
    intro R g hk hg _ h
    have : R = Finset.univ := by simpa using hk
    exact ⟨1, one_mem _, 1, one_mem _, one_mem _, one_mem _, fun a => by simpa using h a (by simp [this])⟩
  | succ k ih =>
    intro R g hk hg hs h
    classical
    rcases Rᶜ.eq_empty_or_nonempty with e | ne
    · exact ih R g (by simp [e]) hg hs h
    obtain ⟨a0, m0, min⟩ := Rᶜ.exists_min_image (wtL lam) ne
    rw [Finset.mem_compl] at m0
    have col : ∀ {g : Sp n (Fv F v)}, (∀ a ∈ R, ∃ b, Sg g a b) → ∀ a ∈ R, ∀ b c, g.val a b ≠ 0 →
        g.val c b ≠ 0 → c = a := fun {g} h a ha b c h1 h2 => by
      obtain ⟨b', hb'⟩ := h _ (hs a ha)
      obtain ⟨b1, hb1⟩ := h a ha
      have e1 : b = b1 := not_not.1 fun e => h1 (hb1 b e)
      have e2 : b' = b.swap := not_not.1 fun e => by
        have := hb1.one
        rw [symplectic_inv_apply, ← e1, hb' _ (Ne.symm e)] at this; simp at this
      subst e2
      simpa using hb'.col (c := c) (by simpa using h2)
    obtain ⟨b0, h0, max⟩ := (Finset.univ.filter fun b => g.val a0 b ≠ 0).exists_max_image (wtL lam') (by
      by_contra c
      exact Sg.ne (g := g) (a := a0) (b := a0) (fun b _ => not_not.1 fun x => c ⟨b, by simpa using x⟩)
        (not_not.1 fun x => c ⟨a0, by simpa using x⟩))
    have h0 : g.val a0 b0 ≠ 0 := by simpa using h0
    obtain ⟨T, t1, t2, t3, t4⟩ := half (lam := lam') hg a0 b0 h0 fun b hb => max b (by simpa using hb)
    have h1 : ∀ a ∈ R, ∃ b, Sg (g * T) a b := fun a ha => by
      obtain ⟨b, hb⟩ := h a ha
      refine ⟨b, hb.mul (t4 b (fun e => m0 (col h a ha b a0 hb.ne (e ▸ h0) ▸ ha)) fun x => ?_)⟩
      exact (m0 (hb.col x ▸ hs a ha)).elim
    have nR : ∀ a, (g * T).val a b0 ≠ 0 → a ∉ R := fun a x ha => m0 (col h1 a ha b0 a0 x t3.ne ▸ ha)
    obtain ⟨S, s1, s2, s3, s4⟩ := half (lam := lam) (inv_mem (mul_mem hg t1)) b0.swap a0.swap
      (inv_ne.2 (by simpa using t3.ne)) fun b hb => by
        have := min b.swap (Finset.mem_compl.2 (nR _ (by simpa using inv_ne.1 hb)))
        simp only [doubledWeight_swap] at *; omega
    obtain ⟨p, p1, q, q1, p2, q2, H⟩ := ih (insert a0 (insert a0.swap R)) (S⁻¹ * (g * T)) (by
        have : (insert a0 (insert a0.swap R))ᶜ ⊂ Rᶜ := Finset.compl_ssubset_compl.2
          ((Finset.ssubset_iff_of_subset (fun x hx => by simp [hx])).2 ⟨a0, by simp, m0⟩)
        have := Finset.card_lt_card this
        omega) (mul_mem (inv_mem s1) (mul_mem hg t1)) (by
        intro a ha
        simp only [Finset.mem_insert] at ha ⊢
        rcases ha with rfl | rfl | ha
        exacts [.inr (.inl rfl), .inl (by simp), .inr (.inr (hs a ha))]) (by
        intro a ha
        simp only [Finset.mem_insert] at ha
        rcases ha with rfl | rfl | ha
        · exact ⟨_, (s4 a (swap_ne a).symm fun _ => rfl).inv.mul t3⟩
        · exact ⟨_, by simpa using s3.inv⟩
        · obtain ⟨b, hb⟩ := h1 a ha
          refine ⟨b, (s4 a (fun e => m0 (by simpa [e] using hs a ha)) fun x => ?_).inv.mul hb⟩
          exact (nR a (by simpa using inv_ne.1 x) ha).elim)
    exact ⟨p * S⁻¹, mul_mem p1 (inv_mem s1), T * q, mul_mem t1 q1, mul_mem p2 (inv_mem s2), mul_mem t2 q2,
      by simpa only [mul_assoc] using H⟩
theorem Sg_siegelLevi_diagonal (t : Fin n → (Fv F v)ˣ) (a) : Sg (mS (dg t)) a a := by
  rcases a with a | a <;> rintro (b | b) e
  · exact diagonal_apply_ne (fun i => (t i).val) fun k : a = b => e (by rw [k])
  · rfl
  · rfl
  · exact diagonal_apply_ne (fun i => ((t i)⁻¹).val) fun k : b = a => e (by rw [k])
theorem mono_dec {g : Sp n (Fv F v)} (h : ∀ a, ∃ b, Sg g a b) : ∃ t, IsSignedPermutation v (mS (dg t) * g) := by
  choose π hπ using h
  have pi : Function.Injective π := fun a b e =>
    not_not.1 fun k => (hπ a).inv.ne ((hπ b).inv a k ▸ e ▸ rfl)
  let t : Fin n → (Fv F v)ˣ := fun i => (Units.mk0 _ (hπ (.inl i)).ne)⁻¹
  have d := Sg_siegelLevi_diagonal t
  refine ⟨t, Equiv.ofBijective π pi.bijective_of_finite, fun a => ⟨?_, (d a).mul (hπ a)⟩⟩
  rw [(d a).row]
  rcases a with a | a
  · left; simp [siegelLevi_val, diagonalGL_val, t, (hπ _).ne]
  · have := (hπ (.inl a)).one
    rw [symplectic_inv_apply] at this
    have e : (π (.inl a)).swap = π (.inr a) := not_not.1 fun k => by
      rw [Sum.swap_inl, hπ (.inr a) _ k] at this; simp at this
    rw [e, Sum.swap_inl] at this
    simp only [siegelLevi_val, ← diagonalGL_inv₃, diagonalGL_val, t]
    rcases x : π (.inl a) with y | y <;> rw [x] at this <;> simp [sg, x] at this ⊢
    · exact .inl this
    · exact .inr (neg_eq_iff_eq_neg.1 this)
theorem finite_signedPermutations : {w : Sp n (Fv F v) | IsSignedPermutation v w}.Finite := by
  refine (Set.Finite.preimage Subtype.val_injective.injOn (Set.Finite.pi' fun _ => Set.Finite.pi'
    fun _ => Set.toFinite ({0, 1, -1} : Set (Fv F v)))).subset ?_
  rintro w ⟨π, h⟩ a b
  by_cases e : b = π a
  · rcases (h a).1 with x | x <;> simp [e, x]
  · simp [(h a).2 b e]
theorem exists_bruhat_decomposition_leviSp (ν lam lam' : Fin n → ℤ) (g : leviSp v ν) : ∃ w : leviSp v ν, IsSignedPermutation v w.1 ∧
    ∃ p ∈ (parabolicSp v lam).subgroupOf (leviSp v ν), ∃ q ∈ (parabolicSp v lam').subgroupOf (leviSp v ν), g = p * w * q := by
  obtain ⟨p, p1, q, q1, p2, q2, H⟩ := elim (lam := lam) (lam' := lam') _ ∅ g.1 le_rfl g.2 (by simp) (by simp)
  obtain ⟨t, ht⟩ := mono_dec H
  have tl : ∀ μ, mS (dg t) ∈ leviSp v μ := fun μ => mem_leviSp.2 fun a b e => Sg_siegelLevi_diagonal t a b fun k => e (by rw [k])
  refine ⟨⟨_, mul_mem (tl ν) (mul_mem (mul_mem p1 g.2) q1)⟩, ht, ⟨_, inv_mem (mul_mem (tl ν) p1)⟩,
    Subgroup.mem_subgroupOf.2 (inv_mem (mul_mem (leviSp_le _ (tl lam)) p2)), ⟨_, inv_mem q1⟩,
    Subgroup.mem_subgroupOf.2 (inv_mem q2), Subtype.ext ?_⟩
  change g.1 = (mS (dg t) * p)⁻¹ * (mS (dg t) * (p * g.1 * q)) * q⁻¹
  group
theorem inBru (v : Pl F) (n : ℕ) : LeviBruhatDecomposition v n := by
  intro ν lam lam'
  have : LocallyCompactSpace (leviSp v ν) := locallyCompactSpace_closed_subgroup (leviSp_closed ν)
  have fin : {w : leviSp v ν | IsSignedPermutation v w.1}.Finite :=
    Set.Finite.preimage (f := Subtype.val) Subtype.val_injective.injOn finite_signedPermutations
  obtain ⟨N, w, a, b, c, d⟩ := order_cells (P := (parabolicSp v lam).subgroupOf (leviSp v ν))
    (Q := (parabolicSp v lam').subgroupOf (leviSp v ν)) ((parabolicSp_closed lam).preimage continuous_subtype_val)
    ((parabolicSp_closed lam').preimage continuous_subtype_val) fin.toFinset ∅ isOpen_empty (by simp) fun g _ =>
      let ⟨w, a, b⟩ := exists_bruhat_decomposition_leviSp ν lam lam' g; ⟨w, fin.mem_toFinset.2 a, mem_doubleCoset_iff_exists_mul.2 b⟩
  exact ⟨N, w, fun j => fin.mem_toFinset.1 (a j).1, b, fun g => c g (by simp), fun j => by simpa using d j⟩
end WhittakerFunctionals
end
end
