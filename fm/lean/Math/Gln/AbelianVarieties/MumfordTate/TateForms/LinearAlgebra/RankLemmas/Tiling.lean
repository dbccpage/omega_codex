import Mathlib

open Matrix Fintype
namespace MumfordTateTateForms.LU

theorem exists_mul_mul_eq_one_fin_rank {k N κ : Type} [Field k] [Fintype N] [DecidableEq N] [Fintype κ]
    [DecidableEq κ] (P : Matrix N κ k) :
    ∃ (E : Matrix (Fin P.rank) N k) (F : Matrix κ (Fin P.rank) k), E * P * F = 1 := by
  let W := LinearMap.range P.mulVecLin
  let b : Module.Basis (Fin P.rank) k W :=
    Module.finBasisOfFinrankEq k W (rfl : Module.finrank k W = P.rank)
  have hz : ∀ i, ∃ z : κ → k, P *ᵥ z = (b i : N → k) := by
    intro i
    obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (b i).2
    exact ⟨z, by rw [← Matrix.mulVecLin_apply]; exact hz⟩
  choose z hz using hz
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.equivFun.toLinearMap : W →ₗ[k] (Fin P.rank → k))
  refine ⟨LinearMap.toMatrix' g, Matrix.of fun j i => z i j, ?_⟩
  apply Matrix.ext_of_mulVec_single
  intro i
  have hF : (Matrix.of fun j i => z i j) *ᵥ Pi.single i 1 = z i := by
    funext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  rw [Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hF, hz i,
    LinearMap.toMatrix'_mulVec]
  have h1 := LinearMap.congr_fun hg (b i)
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe] at h1
  rw [h1]
  ext j
  rw [b.equivFun_self, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

theorem exists_ne_zero_rank_le_rank_add_smul {k N κ : Type} [Field k] [Infinite k] [Fintype N] [DecidableEq N]
    [Fintype κ] [DecidableEq κ] (P Q : Matrix N κ k) :
    ∃ a : k, a ≠ 0 ∧ P.rank ≤ (P + a • Q).rank := by
  classical
  obtain ⟨E, F, hEF⟩ := exists_mul_mul_eq_one_fin_rank P
  set A := E * Q * F with hA
  set p : Polynomial k := ((1 : Matrix (Fin P.rank) (Fin P.rank) (Polynomial k)) +
    (Polynomial.X : Polynomial k) • A.map Polynomial.C).det with hp
  have hev : ∀ a : k, p.eval a = (1 + a • A).det := by
    intro a
    rw [hp, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Polynomial.coe_evalRingHom, smul_eq_mul]
    split_ifs <;> simp <;> ring
  have hp0 : p ≠ 0 := by
    intro h
    have h2 := hev 0
    rw [h] at h2
    simp at h2
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (insert 0 p.roots.toFinset)
  rw [Finset.mem_insert, not_or] at ha
  obtain ⟨ha0, har⟩ := ha
  refine ⟨a, ha0, ?_⟩
  have hdet : (1 + a • A).det ≠ 0 := by
    rw [← hev]
    intro h
    apply har
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
    exact h
  have hunit : IsUnit (1 + a • A) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have heq : E * (P + a • Q) * F = 1 + a • A := by
    rw [Matrix.mul_add, Matrix.add_mul, hEF, Matrix.mul_smul, Matrix.smul_mul]
  calc P.rank = Fintype.card (Fin P.rank) := (Fintype.card_fin _).symm
    _ = (1 + a • A).rank := (Matrix.rank_of_isUnit _ hunit).symm
    _ = (E * (P + a • Q) * F).rank := by rw [heq]
    _ ≤ (E * (P + a • Q)).rank := Matrix.rank_mul_le_left _ _
    _ ≤ (P + a • Q).rank := Matrix.rank_mul_le_right _ _

theorem exists_left_inverse_of_rank_eq_card {k N κ : Type} [Field k] [Fintype N] [DecidableEq N] [Fintype κ]
    [DecidableEq κ] (P : Matrix N κ k) (h : P.rank = Fintype.card κ) :
    ∃ L : Matrix κ N k, L * P = 1 := by
  obtain ⟨E, F, hEF⟩ := exists_mul_mul_eq_one_fin_rank P
  refine ⟨F * E, ?_⟩
  rw [Matrix.mul_assoc]
  exact (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFinOfCardEq h.symm).symm).1 hEF

theorem exists_left_inverse_succ_column {k N τ : Type} [Field k] [Fintype N] [DecidableEq N] [Fintype τ]
    [DecidableEq τ] (T : τ → Matrix N N k) (m : ℕ) (w : Matrix N (Fin m) k) (x : N → k)
    (L' : Matrix ((τ × Fin m) ⊕ τ) N k)
    (hL' : L' * Matrix.fromCols (Matrix.of fun y (p : τ × Fin m) => (T p.1 * w) y p.2)
      (Matrix.of fun y s => (T s *ᵥ x) y) = 1) :
    ∃ (w' : Matrix N (Fin (m + 1)) k) (L : Matrix (τ × Fin (m + 1)) N k),
      L * Matrix.of (fun y (p : τ × Fin (m + 1)) => (T p.1 * w') y p.2) = 1 := by
  let e : τ × Fin (m + 1) → (τ × Fin m) ⊕ τ := fun p =>
    Fin.lastCases (motive := fun _ => (τ × Fin m) ⊕ τ) (Sum.inr p.1) (fun j => Sum.inl (p.1, j)) p.2
  have he : Function.Injective e := by
    rintro ⟨s, i⟩ ⟨s', i'⟩ h
    cases i using Fin.lastCases <;> cases i' using Fin.lastCases <;> simp_all [e]
  let w' : Matrix N (Fin (m + 1)) k := Matrix.of fun y i =>
    Fin.lastCases (motive := fun _ => k) (x y) (fun j => w y j) i
  refine ⟨w', L'.submatrix e id, ?_⟩
  have hM : Matrix.of (fun y (p : τ × Fin (m + 1)) => (T p.1 * w') y p.2) =
      (Matrix.fromCols (Matrix.of fun y (p : τ × Fin m) => (T p.1 * w) y p.2)
        (Matrix.of fun y s => (T s *ᵥ x) y)).submatrix id e := by
    ext y ⟨s, i⟩
    cases i using Fin.lastCases <;> simp [e, w', Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hM, ← Matrix.submatrix_mul _ _ e id e Function.bijective_id, hL', Matrix.submatrix_one e he]

theorem of_mulVec_columns_mulVec_eq_sum_smul {k N τ : Type} [Field k] [Fintype N] [Fintype τ] (T : τ → Matrix N N k)
    (x : N → k) (c : τ → k) :
    (Matrix.of fun y s => (T s *ᵥ x) y) *ᵥ c = (∑ s, c s • T s) *ᵥ x := by
  ext y
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mul_of_unit_column {k N κ : Type} [Field k] [Fintype κ] (A : Matrix N κ k) (z : κ → k) :
    A * Matrix.of (fun b (_ : Unit) => z b) = Matrix.of fun b (_ : Unit) => (A *ᵥ z) b := by
  ext; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem of_unit_column_mulVec {k N : Type} [Field k] (v : N → k) (z : Unit → k) :
    (Matrix.of fun a (_ : Unit) => v a) *ᵥ z = z () • v := by
  ext; simp [Matrix.mulVec, dotProduct, mul_comm]

theorem tile {k N τ : Type} [Field k] [Infinite k] [Fintype N] [DecidableEq N] [Fintype τ] [DecidableEq τ] [Nonempty τ] (T : τ → Matrix N N k) (δ : ℕ)
    (h : ∀ c : τ → k, c ≠ 0 → card N ≤ (∑ s, c s • T s).rank + δ) :
    ∃ (m : ℕ) (w : Matrix N (Fin m) k) (L : Matrix (τ × Fin m) N k), L * (Matrix.of fun y (x : τ × Fin m) => (T x.1 * w) y x.2) = 1 ∧
      card N ≤ card τ * m + card τ + δ := by
  classical
  let Pm : ℕ → Prop := fun m => ∃ (w : Matrix N (Fin m) k) (L : Matrix (τ × Fin m) N k),
    L * (Matrix.of fun y (x : τ × Fin m) => (T x.1 * w) y x.2) = 1
  have hb : ∀ m, Pm m → card τ * m ≤ card N := by
    rintro m ⟨w, L, hL⟩
    have h1 := Matrix.rank_mul_le_right L (Matrix.of fun y (x : τ × Fin m) => (T x.1 * w) y x.2)
    rw [hL, Matrix.rank_one, Fintype.card_prod, Fintype.card_fin] at h1
    exact h1.trans (Matrix.rank_le_card_height _)
  have hP0 : Pm 0 := ⟨0, 0, by ext i j; exact i.2.elim0⟩
  set m := Nat.findGreatest Pm (card N) with hm
  have hPm : Pm m := Nat.findGreatest_spec (P := Pm) (Nat.zero_le _) hP0
  have hmax : ¬ Pm (m + 1) := by
    intro h1
    have h2 := hb _ h1
    have h3 : 0 < card τ := Fintype.card_pos
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self m) (by nlinarith) h1
  obtain ⟨w, L, hL⟩ := hPm
  let B : (N → k) → Matrix N ((τ × Fin m) ⊕ τ) k := fun x =>
    Matrix.fromCols (Matrix.of fun y (p : τ × Fin m) => (T p.1 * w) y p.2)
      (Matrix.of fun y s => (T s *ᵥ x) y)
  have hB1 : ∀ x, ¬ ∃ L' : Matrix ((τ × Fin m) ⊕ τ) N k, L' * B x = 1 := by
    rintro x ⟨L', hL'⟩
    exact hmax (exists_left_inverse_succ_column T m w x L' hL')
  have hcard : Fintype.card ((τ × Fin m) ⊕ τ) = card τ * m + card τ := by
    simp [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hlt : ∀ x, (B x).rank < card τ * m + card τ := by
    intro x
    rw [← hcard]
    rcases (Matrix.rank_le_card_width (B x)).lt_or_eq with h' | h'
    · exact h'
    · exact absurd (exists_left_inverse_of_rank_eq_card _ h') (hB1 x)
  let S : Set ℕ := Set.range fun x => (B x).rank
  have hbdd : BddAbove S := ⟨card N, by rintro _ ⟨x, rfl⟩; exact Matrix.rank_le_card_height _⟩
  obtain ⟨x₀, hx₀⟩ : sSup S ∈ S := Nat.sSup_mem ⟨_, ⟨0, rfl⟩⟩ hbdd
  have hmaxr : ∀ x, (B x).rank ≤ (B x₀).rank := by
    intro x
    have h1 : (B x).rank ≤ sSup S := le_csSup hbdd ⟨x, rfl⟩
    simp only at hx₀
    rw [hx₀]
    exact h1
  have hninj : ¬ Function.Injective (B x₀).mulVecLin := by
    intro hinj
    have h1 := LinearMap.finrank_range_of_inj hinj
    rw [Module.finrank_fintype_fun_eq_card, hcard] at h1
    exact (hlt x₀).ne h1
  simp only [Function.Injective, not_forall] at hninj
  obtain ⟨a₁, a₂, hab, hne⟩ := hninj
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply] at hab
  set v := a₁ - a₂ with hvdef
  have hv : B x₀ *ᵥ v = 0 := by rw [hvdef, Matrix.mulVec_sub, hab, sub_self]
  have hv0 : v ≠ 0 := sub_ne_zero.2 hne
  set u : τ × Fin m → k := v ∘ Sum.inl with hu
  set c : τ → k := v ∘ Sum.inr with hc
  have hvdec : (Matrix.of fun y (p : τ × Fin m) => (T p.1 * w) y p.2) *ᵥ u +
      (Matrix.of fun y s => (T s *ᵥ x₀) y) *ᵥ c = 0 := by
    rw [hu, hc, ← Matrix.fromCols_mulVec]; exact hv
  have hc0 : c ≠ 0 := by
    intro hc0
    apply hv0
    rw [hc0, Matrix.mulVec_zero, add_zero] at hvdec
    have hu0 : u = 0 := by
      rw [← Matrix.one_mulVec u, ← hL, ← Matrix.mulVec_mulVec, hvdec, Matrix.mulVec_zero]
    funext p
    rcases p with p | p
    · exact congrFun hu0 p
    · exact congrFun hc0 p
  set t := ∑ s, c s • T s with ht
  have htx : t *ᵥ x₀ = (Matrix.of fun y (p : τ × Fin m) => (T p.1 * w) y p.2) *ᵥ (-u) := by
    rw [Matrix.mulVec_neg, ht, ← of_mulVec_columns_mulVec_eq_sum_smul, eq_neg_iff_add_eq_zero, add_comm]
    exact hvdec
  have hrange : ∀ y, t *ᵥ y ∈ LinearMap.range (B x₀).mulVecLin := by
    intro y
    by_contra hy
    let P₀ := Matrix.fromCols (B x₀) (Matrix.of fun b (_ : Unit) => (t *ᵥ y) b)
    let Q := Matrix.fromCols (Matrix.fromCols (0 : Matrix N (τ × Fin m) k)
      (Matrix.of fun b s => (T s *ᵥ y) b)) (0 : Matrix N Unit k)
    have h1 : (B x₀).rank < P₀.rank := by
      apply Submodule.finrank_lt_finrank_of_lt
      rw [SetLike.lt_iff_le_and_exists]
      refine ⟨?_, t *ᵥ y, ⟨Sum.elim 0 1, ?_⟩, hy⟩
      · rintro _ ⟨z, rfl⟩
        refine ⟨Sum.elim z 0, ?_⟩
        rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim,
          Matrix.mulVec_zero, add_zero]
      · rw [Matrix.mulVecLin_apply, Matrix.fromCols_mulVec_sumElim, Matrix.mulVec_zero, zero_add,
          of_unit_column_mulVec, Pi.one_apply, one_smul]
    obtain ⟨a, ha0, ha⟩ := exists_ne_zero_rank_le_rank_add_smul P₀ Q
    have hPa : P₀ + a • Q = Matrix.fromCols (B (x₀ + a • y))
        (Matrix.of fun b (_ : Unit) => (t *ᵥ y) b) := by
      ext i j
      rcases j with (p | s) | _ <;>
        simp [P₀, Q, B, Matrix.mulVec_add, Matrix.mulVec_smul]
    have hz : B (x₀ + a • y) *ᵥ (a⁻¹ • Sum.elim u c) = t *ᵥ y := by
      rw [Matrix.mulVec_smul]
      change a⁻¹ • (Matrix.fromCols _ _ *ᵥ Sum.elim u c) = _
      rw [Matrix.fromCols_mulVec_sumElim, of_mulVec_columns_mulVec_eq_sum_smul, ← ht, Matrix.mulVec_add, Matrix.mulVec_smul,
        htx, Matrix.mulVec_neg, add_neg_cancel_left, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have hle : (P₀ + a • Q).rank ≤ (B (x₀ + a • y)).rank := by
      have hfac : Matrix.fromCols (B (x₀ + a • y)) (Matrix.of fun b (_ : Unit) => (t *ᵥ y) b) =
          B (x₀ + a • y) * Matrix.fromCols (1 : Matrix ((τ × Fin m) ⊕ τ) ((τ × Fin m) ⊕ τ) k)
            (Matrix.of fun b (_ : Unit) => (a⁻¹ • Sum.elim u c) b) := by
        rw [Matrix.mul_fromCols, Matrix.mul_one, mul_of_unit_column, hz]
      rw [hPa, hfac]
      exact Matrix.rank_mul_le_left _ _
    have := hmaxr (x₀ + a • y)
    omega
  have hsub : LinearMap.range t.mulVecLin ≤ LinearMap.range (B x₀).mulVecLin := by
    rintro _ ⟨y, rfl⟩
    exact hrange y
  have hrk : t.rank ≤ (B x₀).rank := Submodule.finrank_mono hsub
  have h1 : card N ≤ t.rank + δ := h c hc0
  have h2 := hlt x₀
  refine ⟨m, w, L, hL, ?_⟩
  omega

end MumfordTateTateForms.LU
