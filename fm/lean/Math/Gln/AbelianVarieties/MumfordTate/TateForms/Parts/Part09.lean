import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Mink
import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part10

open Matrix
namespace MumfordTateTateForms.G

theorem parts_lemma145 : ∀ (n : ℕ) (Q : QuadraticForm ℝ (Fin n → ℝ)), Q.PosDef →
    (∀ x : Fin n → ℤ, x ≠ 0 → 1 ≤ Q fun j => (x j : ℝ)) →
    ∃ u : Matrix (Fin n) (Fin n) ℤ, Function.Injective (u.map (Int.cast : ℤ → ℚ)).mulVec ∧
      ∀ i (x : Fin n → ℝ), ((u.map (Int.cast : ℤ → ℝ)) *ᵥ x) i ^ 2 ≤ (n : ℝ) ^ 4 * Q x := by
  intro n
  induction n with
  | zero => intro Q _ _; exact ⟨0, fun a b _ => Subsingleton.elim a b, fun i => i.elim0⟩
  | succ n ih =>
    intro Q hQ hlat
    obtain ⟨u₀, hu₀, hmk⟩ := parts_lemma101 (Nat.succ_pos n) Q hQ hlat
    obtain ⟨g, h, c, hgh, hc, hrow⟩ := parts_lemma148 u₀ hu₀
    have hhg : h * g = 1 := mul_eq_one_comm.1 hgh
    set gr := g.map (Int.cast : ℤ → ℝ) with hgr
    set hr := h.map (Int.cast : ℤ → ℝ) with hhr
    have hghr : gr * hr = 1 := by rw [hgr, hhr, ← parts_lemma143, hgh, parts_lemma144]
    have hhgr : hr * gr = 1 := mul_eq_one_comm.1 hghr
    let Q' : QuadraticForm ℝ (Fin (n + 1) → ℝ) := Q.comp (Matrix.toLin' gr)
    have hQ'app : ∀ y, Q' y = Q (gr *ᵥ y) := fun y => rfl
    have hQ' : Q'.PosDef := fun y hy => by
      rw [hQ'app]; apply hQ; intro h0; apply hy
      have h1 := congrArg (hr *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, hhgr] using h1
    have hcast : ∀ z : Fin (n + 1) → ℤ, gr *ᵥ (fun j => (z j : ℝ)) = fun i => ((g *ᵥ z) i : ℝ) := by
      intro z; funext i; simp [hgr, Matrix.mulVec, dotProduct]
    have hlat' : ∀ z : Fin (n + 1) → ℤ, z ≠ 0 → 1 ≤ Q' (fun j => (z j : ℝ)) := by
      intro z hz; rw [hQ'app, hcast]; apply hlat; intro h0; apply hz
      have h1 := congrArg (h *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, hhg] using h1
    let Q'' : QuadraticForm ℝ (Fin n → ℝ) := Q'.comp (partsDef48 n)
    have hQ''app : ∀ t, Q'' t = Q' (Fin.cons 0 t) := fun t => rfl
    have hQ'' : Q''.PosDef := fun t ht => by
      rw [hQ''app]; apply hQ'; intro h0; apply ht
      funext i; simpa using congrFun h0 i.succ
    have hlat'' : ∀ x : Fin n → ℤ, x ≠ 0 → 1 ≤ Q'' (fun j => (x j : ℝ)) := by
      intro x hx
      have he : (Fin.cons 0 (fun j => (x j : ℝ)) : Fin (n + 1) → ℝ) =
          fun j => ((Fin.cons 0 x : Fin (n + 1) → ℤ) j : ℝ) := by
        funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp
      rw [hQ''app, he]
      apply hlat'
      intro h0; apply hx; funext i; simpa using congrFun h0 i.succ
    obtain ⟨v, hvinj, hvb⟩ := ih Q'' hQ'' hlat''
    obtain ⟨s, hs⟩ := parts_lemma146 Q' hQ'
    set vr := v.map (Int.cast : ℤ → ℝ) with hvr
    let r : Fin n → ℤ := fun i => ⌊(vr *ᵥ s) i⌋
    let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := Matrix.of
      (Fin.cons (Fin.cons (1 : ℤ) (0 : Fin n → ℤ) : Fin (n + 1) → ℤ)
        (fun i => (Fin.cons (r i) (v i) : Fin (n + 1) → ℤ)))
    have hU0 : ∀ {R : Type} [Ring R] (x : Fin (n + 1) → R), ((U.map (Int.cast : ℤ → R)) *ᵥ x) 0 = x 0 := by
      intro R _ x; simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have hUs : ∀ {R : Type} [Ring R] (x : Fin (n + 1) → R) (i : Fin n),
        ((U.map (Int.cast : ℤ → R)) *ᵥ x) i.succ =
          (r i : R) * x 0 + ((v.map (Int.cast : ℤ → R)) *ᵥ Fin.tail x) i := by
      intro R _ x i; simp [U, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]
    have hUinj : Function.Injective (U.map (Int.cast : ℤ → ℚ)).mulVec := by
      intro x x' hxx
      have h0 : x 0 = x' 0 := by
        have h1 := congrFun hxx 0; rwa [hU0, hU0] at h1
      have ht : Fin.tail x = Fin.tail x' := by
        apply hvinj; funext i
        have h1 := congrFun hxx i.succ
        rw [hUs, hUs, h0] at h1
        exact add_left_cancel h1
      rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail x', h0, ht]
    have hlin : ∀ y : Fin (n + 1) → ℝ, ∑ j, (u₀ j : ℝ) * (gr *ᵥ y) j = (c : ℝ) * y 0 := by
      intro y
      have hk : ∀ k, ∑ j, (u₀ j : ℝ) * gr j k = if k = 0 then (c : ℝ) else 0 := by
        intro k
        have h1 := congrArg (Int.cast : ℤ → ℝ) (hrow k)
        push_cast at h1
        split_ifs at h1 ⊢ <;> simpa [hgr] using h1
      calc ∑ j, (u₀ j : ℝ) * (gr *ᵥ y) j = ∑ k, (∑ j, (u₀ j : ℝ) * gr j k) * y k := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            simp only [mul_assoc]
        _ = (c : ℝ) * y 0 := by simp [hk]
    have hc1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by
      have h1 : (1 : ℤ) ≤ c ^ 2 := by
        rcases lt_or_gt_of_ne hc with h2 | h2 <;> nlinarith
      exact_mod_cast h1
    have hy0 : ∀ y : Fin (n + 1) → ℝ, y 0 ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * Q' y := by
      intro y
      have h1 := hmk (gr *ᵥ y)
      rw [hlin, ← hQ'app] at h1
      push_cast at h1
      nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sq_nonneg (y 0))]
    have hUb : ∀ i (y : Fin (n + 1) → ℝ),
        ((U.map (Int.cast : ℤ → ℝ)) *ᵥ y) i ^ 2 ≤ ((n : ℝ) + 1) ^ 4 * Q' y := by
      intro i y
      have hq := hQ'.nonneg y
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      refine Fin.cases ?_ (fun i => ?_) i
      · rw [hU0]
        have h1 := hy0 y
        have h1' : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
        have hp : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := by
          have h2 := mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2)
          calc ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ 2 * 1 := by ring
            _ ≤ ((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 1) ^ 2 := h2
            _ = ((n : ℝ) + 1) ^ 4 := by ring
        nlinarith [mul_le_mul_of_nonneg_right hp hq]
      · rw [hUs]
        set w := Fin.tail y + y 0 • s with hw
        have hvw : (vr *ᵥ w) i = (vr *ᵥ Fin.tail y) i + y 0 * (vr *ᵥ s) i := by
          rw [hw, Matrix.mulVec_add, Matrix.mulVec_smul]; simp
        have hfr := Int.fract_nonneg ((vr *ᵥ s) i)
        have hfr1 := Int.fract_lt_one ((vr *ᵥ s) i)
        have hsplit : (r i : ℝ) * y 0 + (vr *ᵥ Fin.tail y) i =
            (vr *ᵥ w) i - y 0 * Int.fract ((vr *ᵥ s) i) := by
          rw [hvw, ← Int.self_sub_floor]; simp only [r]; ring
        rw [← hvr, hsplit]
        have ha : (vr *ᵥ w) i ^ 2 ≤ ((n : ℝ) ^ 2) ^ 2 * Q' y := by
          have h1 := hvb i w
          have h2 : Q'' w ≤ Q' y := hs y
          have h3 : ((n : ℝ) ^ 2) ^ 2 = (n : ℝ) ^ 4 := by ring
          rw [h3]
          nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg hn 4)]
        have hb : (y 0 * Int.fract ((vr *ᵥ s) i)) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * Q' y := by
          have h1 := hy0 y
          have h2 : Int.fract ((vr *ᵥ s) i) ^ 2 ≤ 1 := by nlinarith
          rw [mul_pow]
          nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (y 0))]
        have h3 := parts_lemma147 (sq_nonneg (n : ℝ)) (by linarith) hq ha hb
        have h4 : ((n : ℝ) ^ 2 + ((n : ℝ) + 1)) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := by
          have h5 : (n : ℝ) ^ 2 + ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
          calc ((n : ℝ) ^ 2 + ((n : ℝ) + 1)) ^ 2 ≤ (((n : ℝ) + 1) ^ 2) ^ 2 :=
                pow_le_pow_left₀ (by positivity) h5 2
            _ = ((n : ℝ) + 1) ^ 4 := by ring
        nlinarith [mul_le_mul_of_nonneg_right h4 hq]
    refine ⟨U * h, ?_, ?_⟩
    · intro x x' hxx
      have hhq : (g.map (Int.cast : ℤ → ℚ)) * (h.map (Int.cast : ℤ → ℚ)) = 1 := by
        rw [← parts_lemma143, hgh, parts_lemma144]
      rw [parts_lemma143, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxx
      have h1 := congrArg ((g.map (Int.cast : ℤ → ℚ)) *ᵥ ·) (hUinj hxx)
      simpa [Matrix.mulVec_mulVec, hhq] using h1
    · intro i x
      rw [parts_lemma143, ← Matrix.mulVec_mulVec]
      have h1 := hUb i (hr *ᵥ x)
      have hx : gr *ᵥ (hr *ᵥ x) = x := by rw [Matrix.mulVec_mulVec, hghr, Matrix.one_mulVec]
      rw [hQ'app, hx] at h1
      push_cast
      exact h1

theorem parts_lemma141 {ι : Type} [Fintype ι] (Q : QuadraticForm ℝ (ι → ℝ)) (hQ : Q.PosDef) (k : ℝ)
    (h : ∀ x : ι → ℤ, x ≠ 0 → Real.exp (2 * k) ≤ Q fun j => x j) :
    ∃ u : Matrix ι ι ℤ, Function.Injective (u.map (Int.cast : ℤ → ℚ)).mulVec ∧
      ∀ x : ι → ℝ, Real.exp (2 * k) * ∑ i, (∑ j, u i j * x j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 5 * Q x := by
  classical
  set N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let Q₁ : QuadraticForm ℝ (Fin N → ℝ) := Real.exp (-(2 * k)) • Q.comp (LinearMap.funLeft ℝ ℝ e)
  have hQ₁app : ∀ y : Fin N → ℝ, Q₁ y = Real.exp (-(2 * k)) * Q (y ∘ e) := fun y => rfl
  have hQ₁ : Q₁.PosDef := by
    intro y hy
    rw [hQ₁app]
    apply mul_pos (Real.exp_pos _)
    apply hQ; intro h0; apply hy; funext i
    simpa using congrFun h0 (e.symm i)
  have hlat : ∀ x : Fin N → ℤ, x ≠ 0 → 1 ≤ Q₁ fun j => (x j : ℝ) := by
    intro x hx
    rw [hQ₁app]
    have h1 := h (x ∘ e) (fun h0 => hx (funext fun i => by simpa using congrFun h0 (e.symm i)))
    have h2 : Real.exp (-(2 * k)) * Real.exp (2 * k) = 1 := by
      rw [← Real.exp_add]; simp
    calc (1 : ℝ) = Real.exp (-(2 * k)) * Real.exp (2 * k) := h2.symm
      _ ≤ Real.exp (-(2 * k)) * Q ((fun j => (x j : ℝ)) ∘ e) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  obtain ⟨u₁, hinj, hb⟩ := parts_lemma145 N Q₁ hQ₁ hlat
  refine ⟨u₁.submatrix e e, ?_, ?_⟩
  · intro x x' hxx
    rw [← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv] at hxx
    have h1 : (x ∘ e.symm) = (x' ∘ e.symm) := by
      apply hinj; funext i; simpa using congrFun hxx (e.symm i)
    funext j; simpa using congrFun h1 (e j)
  · intro x
    have hrow : ∀ i, ∑ j, ((u₁.submatrix e e) i j : ℝ) * x j =
        ((u₁.map (Int.cast : ℤ → ℝ)) *ᵥ (x ∘ e.symm)) (e i) := by
      intro i
      have h1 := congrFun (Matrix.submatrix_mulVec_equiv (u₁.map (Int.cast : ℤ → ℝ)) x e e) i
      rw [Matrix.submatrix_map] at h1
      simpa [Matrix.mulVec, dotProduct] using h1
    simp_rw [hrow]
    rw [Equiv.sum_comp e (fun i => ((u₁.map (Int.cast : ℤ → ℝ)) *ᵥ (x ∘ e.symm)) i ^ 2)]
    have hQx : Q₁ (x ∘ e.symm) = Real.exp (-(2 * k)) * Q x := by
      rw [hQ₁app]; congr 2; funext j; simp
    have hsum : ∑ i, ((u₁.map (Int.cast : ℤ → ℝ)) *ᵥ (x ∘ e.symm)) i ^ 2 ≤
        ∑ _i : Fin N, (N : ℝ) ^ 4 * Q₁ (x ∘ e.symm) := Finset.sum_le_sum fun i _ => hb i _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hQx] at hsum
    have h2 : Real.exp (2 * k) * Real.exp (-(2 * k)) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (2 * k) * ∑ i, ((u₁.map (Int.cast : ℤ → ℝ)) *ᵥ (x ∘ e.symm)) i ^ 2
        ≤ Real.exp (2 * k) * ((N : ℝ) * ((N : ℝ) ^ 4 * (Real.exp (-(2 * k)) * Q x))) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = (N : ℝ) ^ 5 * Q x := by
          rw [show Real.exp (2 * k) * ((N : ℝ) * ((N : ℝ) ^ 4 * (Real.exp (-(2 * k)) * Q x))) =
            (Real.exp (2 * k) * Real.exp (-(2 * k))) * ((N : ℝ) ^ 5 * Q x) by ring, h2, one_mul]

theorem trf {ι : Type} [Fintype ι] (Q : QuadraticForm ℝ (ι → ℝ)) (hQ : Q.PosDef) (k : ℝ)
    (h : ∀ x : ι → ℤ, x ≠ 0 → Real.exp (2 * k) ≤ Q fun j => x j) :
    ∃ u : Matrix ι ι ℤ, Function.Injective (u.map (Int.cast : ℤ → ℚ)).mulVec ∧
      ∀ x : ι → ℝ, Real.exp (2 * k) * ∑ i, (∑ j, u i j * x j) ^ 2 ≤ (Fintype.card ι : ℝ) ^ 5 * Q x :=
  parts_lemma141 Q hQ k h
end MumfordTateTateForms.G
