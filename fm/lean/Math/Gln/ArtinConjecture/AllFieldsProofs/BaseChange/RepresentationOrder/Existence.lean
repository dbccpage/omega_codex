import Mathlib
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.RepresentationOrder.Generators
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.MatrixOrderSplitting
open IsLocalRing ArtinAllFields.Gal Polynomial

variable {n : ℕ} {R Ω Γ : Type} [CommRing R] [Field Ω] [Algebra R Ω]

theorem exists_diagonalizer (Y : SquareMatrixEntries n Ω) (μ : Fin (n + 1) → Ω) (hμ : Function.Injective μ)
    (hY : Y.charpoly = ∏ i, (X - C (μ i))) :
    ∃ P : (SquareMatrixEntries n Ω)ˣ, (P : SquareMatrixEntries n Ω) * Y * ↑P⁻¹ = Matrix.diagonal μ := by
  have hev (i) : ∃ v, Module.End.HasEigenvector (Matrix.toLin' Y) (μ i) v := by
    refine Module.End.HasEigenvalue.exists_hasEigenvector ?_
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hY, IsRoot.def, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  choose v hv using hev
  have hli : LinearIndependent Ω v := Module.End.eigenvectors_linearIndependent' _ μ hμ v hv
  let Q : SquareMatrixEntries n Ω := (Matrix.of v).transpose
  have hQ : IsUnit Q := (Matrix.linearIndependent_cols_iff_isUnit).1 hli
  obtain ⟨Q', hQ'⟩ := hQ
  refine ⟨Q'⁻¹, ?_⟩
  have hYQ : Y * Q = Q * Matrix.diagonal μ := by
    ext i k
    rw [Matrix.mul_diagonal]
    have := congrFun (hv k).apply_eq_smul i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [Matrix.mul_apply, Q, Matrix.transpose_apply, Matrix.of_apply]
    rw [this, mul_comm]
  rw [inv_inv, mul_assoc, hQ', hYQ, ← hQ', ← mul_assoc, Units.inv_mul, one_mul]

variable (R) in
noncomputable def conjUnitAlgHom (P : (SquareMatrixEntries n Ω)ˣ) : SquareMatrixEntries n Ω →ₐ[R] SquareMatrixEntries n Ω where
  toFun y := (P : SquareMatrixEntries n Ω) * y * ↑P⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc]
  map_zero' := by simp
  map_add' x y := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

theorem conjUnitAlgHom_apply (P : (SquareMatrixEntries n Ω)ˣ) (y : SquareMatrixEntries n Ω) : conjUnitAlgHom R P y = (P : SquareMatrixEntries n Ω) * y * ↑P⁻¹ := rfl

variable (R) in
def vanish (p : Fin (n + 1) → Fin (n + 1) → Prop) (p0 : ∀ i, ¬ p i i) (pc : ∀ i m k, p i k → p i m ∨ p m k) :
    Subalgebra R (SquareMatrixEntries n Ω) where
  carrier := {y | ∀ i k, p i k → y i k = 0}
  mul_mem' {x y} hx hy i k hp := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    rcases pc i m k hp with h | h
    · rw [hx i m h, zero_mul]
    · rw [hy m k h, mul_zero]
  add_mem' {x y} hx hy i k hp := by simp [hx i k hp, hy i k hp]
  algebraMap_mem' r i k hp := by
    rw [Matrix.algebraMap_matrix_apply, if_neg]
    rintro rfl; exact p0 i hp

theorem mem_vanish {p : Fin (n + 1) → Fin (n + 1) → Prop} {p0 pc} {y : SquareMatrixEntries n Ω} :
    y ∈ vanish R p p0 pc ↔ ∀ i k, p i k → y i k = 0 := Iff.rfl

theorem wt_adj (t : Fin n → R) (j : Fin n) : wt t j.succ j.castSucc = t j := by
  refine (Finset.prod_eq_single j (fun b _ hb => if_neg ?_) (by simp)).trans (if_pos (by simp))
  have := Fin.val_ne_of_ne hb
  simp; omega

theorem orderMul_single (t : Fin n → R) {i m k : Fin (n + 1)} (h : i ≤ m ∧ m ≤ k ∨ k ≤ m ∧ m ≤ i) :
    triangularAlgebraMul t (Matrix.single i m (1 : R)) (Matrix.single m k 1) = Matrix.single i k 1 := by
  ext a b
  rw [orderMul_apply, Finset.sum_eq_single m (fun x _ hx => by simp [Matrix.single, hx.symm]) (by simp)]
  by_cases ha : i = a
  · subst ha
    by_cases hb : k = b
    · subst hb; simp [cst_of_btw t h]
    · simp [Matrix.single, hb]
  · simp [Matrix.single, ha]

theorem mem_of_gens (t : Fin n → R) (U : Subalgebra R (Ot t)) (hd : ∀ i, Ot.of t (Matrix.single i i 1) ∈ U)
    (hu : ∀ j : Fin n, Ot.of t (Matrix.single j.castSucc j.succ 1) ∈ U)
    (hl : ∀ j : Fin n, Ot.of t (Matrix.single j.succ j.castSucc 1) ∈ U) (y : Ot t) : y ∈ U := by
  have hs : ∀ d : ℕ, ∀ i k : Fin (n + 1), (k.1 = i.1 + d ∨ i.1 = k.1 + d) → Ot.of t (Matrix.single i k 1) ∈ U := by
    intro d
    induction d with
    | zero =>
      intro i k h
      obtain rfl : i = k := Fin.ext (by omega)
      exact hd i
    | succ d ih =>
      intro i k h
      rcases h with h | h
      · have hk : i.1 < n := by omega
        have h1 := hu ⟨i.1, hk⟩
        have h2 := ih (⟨i.1, hk⟩ : Fin n).succ k (Or.inl (by simp; omega))
        rw [show (⟨i.1, hk⟩ : Fin n).castSucc = i from Fin.ext rfl] at h1
        have h3 := mul_mem h1 h2
        rw [← Ot.of_algebraMul, orderMul_single t (Or.inl (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega))] at h3
        exact h3
      · have hk : i.1 - 1 < n := by omega
        have h1 := hl ⟨i.1 - 1, hk⟩
        have h2 := ih (⟨i.1 - 1, hk⟩ : Fin n).castSucc k (Or.inr (by simp; omega))
        rw [show (⟨i.1 - 1, hk⟩ : Fin n).succ = i from Fin.ext (by simp; omega)] at h1
        have h3 := mul_mem h1 h2
        rw [← Ot.of_algebraMul, orderMul_single t (Or.inr (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega))] at h3
        exact h3
  rw [← (Ot.of t).apply_symm_apply y, Matrix.matrix_eq_sum_single ((Ot.of t).symm y)]
  simp only [map_sum]
  refine sum_mem fun i _ => sum_mem fun k _ => ?_
  rw [show Matrix.single i k ((Ot.of t).symm y i k) = (Ot.of t).symm y i k • Matrix.single i k (1 : R) by
    simp [Matrix.smul_single], map_smul]
  refine U.smul_mem ?_ _
  rcases le_total i.1 k.1 with h | h
  · exact hs (k.1 - i.1) i k (Or.inl (by omega))
  · exact hs (i.1 - k.1) i k (Or.inr (by omega))

variable [IsLocalRing R] [Group Γ] {ρ : Γ →* SquareMatrixEntries n Ω} {T : Γ → R} {χ : Fin (n + 1) → Γ →* ResidueField R}

theorem Diag.exists_model [IsNoetherianRing R] (h : Diag ρ T χ)
    (far : ∀ i k : Fin (n + 1), i.1 + 1 < k.1 ∨ k.1 + 1 < i.1 → ∀ b, Coc ρ χ i k b →
      ∃ c, ∀ g, b g = c * (χ i g - χ k g))
    (adj : ∀ i k : Fin (n + 1), i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 → ∃ b₀ : Γ → ResidueField R, ∀ b, Coc ρ χ i k b →
      ∃ a c, ∀ g, b g = a * b₀ g + c * (χ i g - χ k g)) :
    ∃ (t : Fin n → R) (x : Γ →* Ot t) (P : (SquareMatrixEntries n Ω)ˣ), (∀ j, t j ∈ maximalIdeal R ∧ t j ≠ 0) ∧
      Submodule.span R (Set.range x) = ⊤ ∧ (∀ g i, residue R ((Ot.of t).symm (x g) i i) = χ i g) ∧
      ∀ g, (Ot.mat t (x g)).map (algebraMap R Ω) * P = P * ρ g := by
  classical
  have : IsDomain R := h.inj.isDomain (algebraMap R Ω)
  have hg (i k : Fin (n + 1)) : ∃ a, i ≠ k → a ∈ ent R ρ i k ∧ (i.1 + 1 < k.1 ∨ k.1 + 1 < i.1 → a = 0) ∧
      ent R ρ i k ≤ Submodule.span R {a} ⊔ dec R ρ i k := by
    by_cases hik : i = k
    · exact ⟨0, fun hne => absurd hik hne⟩
    · obtain ⟨a, ha⟩ := h.exists_gen hik (far i k) (adj i k)
      exact ⟨a, fun _ => ha⟩
  choose a ha using hg
  have cut (p : Fin (n + 1) → Fin (n + 1) → Prop) (p0 : ∀ i, ¬ p i i) (pc : ∀ i m k, p i k → p i m ∨ p m k)
      (hp : ∀ i k, p i k → a i k = 0) : ∀ i k, ¬ p i k := by
    intro i k hik
    obtain ⟨g, hg⟩ := h.exists_ne i k
    refine hg (mem_vanish.1 (h.le_of_arrows (vanish R p p0 pc) ?_ a ?_
      (fun i k hne => ⟨(ha i k hne).1, (ha i k hne).2.2⟩) (rho_mem_ord ρ g)) i k hik)
    · intro l; rw [mem_vanish]; intro b c hbc
      have : b ≠ c := by rintro rfl; exact p0 b hbc
      simp [Matrix.single]; rintro rfl; exact this
    · intro u w _; rw [mem_vanish]; intro b c hbc
      simp only [Matrix.single, Matrix.of_apply]
      split_ifs with e
      · obtain ⟨rfl, rfl⟩ := e; exact hp _ _ hbc
      · rfl
  have hne (j : Fin n) : j.castSucc ≠ j.succ := Fin.ne_of_val_ne (by simp)
  have hu (j : Fin n) : a j.castSucc j.succ ≠ 0 := fun h0 => by
    refine cut (fun i k => i.1 ≤ j.1 ∧ j.1 < k.1) (fun i hi => by omega) (fun i m k hi => by omega) (fun i k hi => ?_)
      j.castSucc j.succ (by simp)
    have hik : i ≠ k := Fin.ne_of_val_ne (by omega)
    by_cases hf : i.1 + 1 < k.1
    · exact (ha i k hik).2.1 (Or.inl hf)
    · rwa [show i = j.castSucc from Fin.ext (by simp; omega), show k = j.succ from Fin.ext (by simp; omega)]
  have hl (j : Fin n) : a j.succ j.castSucc ≠ 0 := fun h0 => by
    refine cut (fun i k => k.1 ≤ j.1 ∧ j.1 < i.1) (fun i hi => by omega) (fun i m k hi => by omega) (fun i k hi => ?_)
      j.succ j.castSucc (by simp)
    have hik : i ≠ k := Fin.ne_of_val_ne (by omega)
    by_cases hf : k.1 + 1 < i.1
    · exact (ha i k hik).2.1 (Or.inr hf)
    · rwa [show k = j.castSucc from Fin.ext (by simp; omega), show i = j.succ from Fin.ext (by simp; omega)]
  choose t htm ht using fun j : Fin n => h.loop_mem (hne j) (ha _ _ (hne j)).1 (ha _ _ (hne j).symm).1
  have ht0 (j : Fin n) : t j ≠ 0 := fun h0 => mul_ne_zero (hu j) (hl j) (by rw [ht j, h0, map_zero])
  let d : Fin (n + 1) → Ω := fun i => ∏ j : Fin n, if j.1 < i.1 then a j.castSucc j.succ else 1
  have hd (i) : d i ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
    split_ifs
    · exact hu j
    · exact one_ne_zero
  have hds (j : Fin n) : d j.succ = d j.castSucc * a j.castSucc j.succ := by
    simp only [d, Fin.val_succ, Fin.val_castSucc]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      if_pos (by omega), if_neg (by omega), one_mul, mul_comm]
    refine congrArg (· * _) (Finset.prod_congr rfl fun b hb => ?_)
    have := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hb)
    exact if_congr (by omega) rfl rfl
  let P : (SquareMatrixEntries n Ω)ˣ := ⟨Matrix.diagonal d, Matrix.diagonal fun i => (d i)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; exact congrArg _ (funext fun i => mul_inv_cancel₀ (hd i)),
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; exact congrArg _ (funext fun i => inv_mul_cancel₀ (hd i))⟩
  let ψ : Ot t →ₐ[R] SquareMatrixEntries n Ω := (conjUnitAlgHom R P⁻¹).comp ((Algebra.ofId R Ω).mapMatrix.comp (Ot.mat t))
  have hψ' (y : Mat n R) (i k) : ψ (Ot.of t y) i k = (d i)⁻¹ * algebraMap R Ω (wt t i k * y i k) * d k := by
    change (Matrix.diagonal (fun i => (d i)⁻¹) * (toMat t y).map (algebraMap R Ω) * Matrix.diagonal d :
      SquareMatrixEntries n Ω) i k = _
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply, toMat_apply]
  have hψs (i k : Fin (n + 1)) : ψ (Ot.of t (Matrix.single i k 1)) =
      Matrix.single i k ((d i)⁻¹ * algebraMap R Ω (wt t i k) * d k) := by
    ext b c
    rw [hψ']
    by_cases e : i = b ∧ k = c
    · obtain ⟨rfl, rfl⟩ := e; simp
    · simp [Matrix.single, e]
  have hψinj : Function.Injective ψ := fun y z hyz => by
    refine (Ot.of t).symm.injective (Matrix.ext fun i k => ?_)
    have := congrFun (congrFun hyz i) k
    rw [← (Ot.of t).apply_symm_apply y, ← (Ot.of t).apply_symm_apply z, hψ', hψ'] at this
    have hw : wt t i k ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
      split_ifs
      · exact ht0 j
      · exact one_ne_zero
    exact mul_left_cancel₀ hw (h.inj (mul_left_cancel₀ (inv_ne_zero (hd i)) (mul_right_cancel₀ (hd k) this)))
  have hu' (j : Fin n) : ψ (Ot.of t (Matrix.single j.castSucc j.succ 1)) =
      Matrix.single j.castSucc j.succ (a j.castSucc j.succ) := by
    rw [hψs, wt_of_le t (le_of_lt Fin.castSucc_lt_succ), map_one, mul_one, hds, ← mul_assoc, inv_mul_cancel₀ (hd _),
      one_mul]
  have hl' (j : Fin n) : ψ (Ot.of t (Matrix.single j.succ j.castSucc 1)) =
      Matrix.single j.succ j.castSucc (a j.succ j.castSucc) := by
    rw [hψs, wt_adj, ← ht j, hds]
    congr 1
    field_simp [hd, hu j]
  have hii (i) : ψ (Ot.of t (Matrix.single i i 1)) = Matrix.single i i 1 := by
    rw [hψs, wt_self, map_one, mul_one, inv_mul_cancel₀ (hd _)]
  have sub : ord R ρ ≤ ψ.range := by
    refine h.le_of_arrows _ (fun i => ⟨_, hii i⟩) a (fun i k hne' => ?_)
      (fun i k hne => ⟨(ha i k hne).1, (ha i k hne).2.2⟩)
    by_cases hf : i.1 + 1 < k.1 ∨ k.1 + 1 < i.1
    · rw [(ha i k hne').2.1 hf, Matrix.single_zero]; exact zero_mem _
    have := Fin.val_ne_of_ne hne'
    rcases lt_or_gt_of_ne this with hlt | hlt
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = j.castSucc := ⟨⟨i.1, by omega⟩, Fin.ext rfl⟩
      obtain rfl : k = j.succ := Fin.ext (by simp at hlt hf ⊢; omega)
      exact ⟨_, hu' _⟩
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, k = j.castSucc := ⟨⟨k.1, by omega⟩, Fin.ext rfl⟩
      obtain rfl : i = j.succ := Fin.ext (by simp at hlt hf ⊢; omega)
      exact ⟨_, hl' _⟩
  choose x hx using fun g => sub (rho_mem_ord ρ g)
  replace hx : ∀ g, ψ (x g) = ρ g := hx
  let X : Γ →* Ot t :=
    { toFun := x
      map_one' := hψinj (by simp [hx])
      map_mul' := fun g g' => hψinj (by simp [hx]) }
  have gens : ∀ y : Ot t, y ∈ (ord R ρ).comap ψ := by
    refine mem_of_gens t _ (fun i => ?_) (fun j => ?_) fun j => ?_
    · change ψ _ ∈ ord R ρ
      rw [hii]; exact h.idem_mem i
    · change ψ _ ∈ ord R ρ
      rw [hu']; exact h.single_mem (ha _ _ (hne j)).1
    · change ψ _ ∈ ord R ρ
      rw [hl']; exact h.single_mem (ha _ _ (hne j).symm).1
  refine ⟨t, X, P, fun j => ⟨htm j, ht0 j⟩, eq_top_iff.2 fun y _ => ?_, fun g i => ?_, fun g => ?_⟩
  · have hy : ψ y ∈ Submodule.span R (Set.range ρ) := by rw [← ord_eq_span]; exact gens y
    rw [show Set.range ρ = ψ.toLinearMap '' Set.range x by
      rw [← Set.range_comp]; exact congrArg Set.range (funext fun g => (hx g).symm), ← Submodule.map_span] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    exact hψinj hzy ▸ hz
  · obtain ⟨r, hr, hr'⟩ := h.diag_rho g i
    rw [← hx, ← (Ot.of t).apply_symm_apply (x g), hψ', wt_self, one_mul, mul_right_comm, inv_mul_cancel₀ (hd i),
      one_mul] at hr
    rw [← hr', ← h.inj hr]; rfl
  · rw [← hx g]
    change _ = (P : SquareMatrixEntries n Ω) * ((↑P⁻¹ : SquareMatrixEntries n Ω) * (Ot.mat t (x g)).map (algebraMap R Ω) * ↑P⁻¹⁻¹)
    rw [inv_inv, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    rfl

theorem exists_representation_in_order [IsNoetherianRing R] (inj : Function.Injective (algebraMap R Ω))
    (spans : Submodule.span Ω (Set.range ρ) = ⊤) (trace : ∀ g, (ρ g).trace = algebraMap R Ω (T g))
    (res : ∀ g, residue R (T g) = ∑ i, χ i g)
    (split : ∃ (g : Γ) (δ : Fin (n + 1) → R), (Function.Injective fun i => χ i g) ∧ (∀ i, residue R (δ i) = χ i g) ∧
      (ρ g).charpoly = ∏ i, (X - C (algebraMap R Ω (δ i))))
    (far : ∀ i k : Fin (n + 1), i.1 + 1 < k.1 ∨ k.1 + 1 < i.1 → ∀ b, Coc ρ χ i k b →
      ∃ c, ∀ g, b g = c * (χ i g - χ k g))
    (adj : ∀ i k : Fin (n + 1), i.1 + 1 = k.1 ∨ k.1 + 1 = i.1 → ∃ b₀ : Γ → ResidueField R, ∀ b, Coc ρ χ i k b →
      ∃ a c, ∀ g, b g = a * b₀ g + c * (χ i g - χ k g)) :
    ∃ (t : Fin n → R) (x : Γ →* Ot t) (P : (SquareMatrixEntries n Ω)ˣ), (∀ j, t j ∈ maximalIdeal R ∧ t j ≠ 0) ∧
      Submodule.span R (Set.range x) = ⊤ ∧ (∀ g i, residue R ((Ot.of t).symm (x g) i i) = χ i g) ∧
      ∀ g, (Ot.mat t (x g)).map (algebraMap R Ω) * P = P * ρ g := by
  obtain ⟨g₀, δ, hχ, hδ, hcp⟩ := split
  obtain ⟨Q, hQ⟩ := exists_diagonalizer (ρ g₀) (fun i => algebraMap R Ω (δ i))
    (fun i k e => hχ (by simp only [← hδ]; exact congrArg _ (inj e))) hcp
  let ρ' : Γ →* SquareMatrixEntries n Ω := (conjUnitAlgHom R Q).toMonoidHom.comp ρ
  have hρ' (g) : ρ' g = (Q : SquareMatrixEntries n Ω) * ρ g * ↑Q⁻¹ := rfl
  have hD : Diag ρ' T χ :=
    { inj := inj
      spans := eq_top_iff.2 fun y _ => by
        have hm : (↑Q⁻¹ : SquareMatrixEntries n Ω) * y * Q ∈ Submodule.span Ω (Set.range ρ) := by rw [spans]; trivial
        let L : SquareMatrixEntries n Ω →ₗ[Ω] SquareMatrixEntries n Ω :=
          (LinearMap.mulLeft Ω (Q : SquareMatrixEntries n Ω)).comp (LinearMap.mulRight Ω (↑Q⁻¹ : SquareMatrixEntries n Ω))
        have := Submodule.mem_map_of_mem (f := L) hm
        rw [Submodule.map_span, ← Set.range_comp] at this
        simpa [L, Function.comp_def, show ⇑ρ' = _ from funext hρ', mul_assoc] using this
      trace := fun g => by rw [hρ', Matrix.trace_units_conj, trace]
      res := res
      split := ⟨g₀, δ, hχ, hδ, hQ⟩ }
  have tr {i k b} (hb : Coc ρ' χ i k b) : Coc ρ χ i k b := ⟨fun z hz => hb.1 z (by
    have := congrArg (conjUnitAlgHom R Q) hz
    simpa [Finsupp.sum, map_sum, ρ'] using this), hb.2⟩
  obtain ⟨t, x, P, h1, h2, h3, h4⟩ := hD.exists_model (fun i k hik b hb => far i k hik b (tr hb))
    (fun i k hik => (adj i k hik).imp fun b₀ hb₀ b hb => hb₀ b (tr hb))
  refine ⟨t, x, P * Q, h1, h2, h3, fun g => ?_⟩
  rw [Units.val_mul, ← mul_assoc, h4 g, hρ']
  simp [mul_assoc]

end ArtinAllFieldsProofs.MatrixOrderSplitting
