import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Degree.Basic

open Matrix ValuedModule
open scoped Kronecker

namespace ExactProducts

variable {O T ρ κ ρ' κ' ε n : Type} [CommRing O] [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ']
  [Fintype ε] [Fintype n]

theorem surjective_kronecker {v : Matrix ρ κ O} {w : Matrix ρ' κ' O} (hv : v.mulVec.Surjective)
    (hw : w.mulVec.Surjective) : (v ⊗ₖ w).mulVec.Surjective := by
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  obtain ⟨u', hu'⟩ := mulVec_surjective_iff_exists_right_inverse.1 hw
  exact mulVec_surjective_iff_exists_right_inverse.2
    ⟨u ⊗ₖ u', by rw [← mul_kronecker_mul, hu, hu', one_kronecker_one]⟩

omit [Fintype ε] [Fintype n] in
theorem surjective_of_fromRows_left {k : Matrix ε κ O} {out : Matrix n κ O}
    (h : (fromRows k out).mulVec.Surjective) : k.mulVec.Surjective := by
  intro y
  obtain ⟨x, hx⟩ := h (Sum.elim y 0)
  rw [fromRows_mulVec] at hx
  exact ⟨x, funext fun i => congrFun hx (.inl i)⟩

omit [Fintype ε] [Fintype n] in
theorem surjective_of_fromRows_right {k : Matrix ε κ O} {out : Matrix n κ O}
    (h : (fromRows k out).mulVec.Surjective) : out.mulVec.Surjective := by
  intro y
  obtain ⟨x, hx⟩ := h (Sum.elim 0 y)
  rw [fromRows_mulVec] at hx
  exact ⟨x, funext fun i => congrFun hx (.inr i)⟩

theorem card_le_of_surjective [Nontrivial O] {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) :
    Fintype.card ρ ≤ Fintype.card κ := by
  exact _root_.card_le_of_surjective O v.mulVecLin hv

theorem injective_of_surjective_of_card_eq {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (card : Fintype.card ρ = Fintype.card κ) : v.mulVec.Injective := by
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have left : u * v = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq card)).1 hu
  intro x y eq
  have := congrArg u.mulVec eq
  simpa only [mulVec_mulVec, left, one_mulVec] using this

open Classical in
noncomputable def twistRows (k : Matrix ε κ O) (out : Matrix n κ O) (N : Matrix ρ' κ' O) :
    Matrix (ε × κ' ⊕ n × ρ') (κ × κ') O :=
  fromRows (k ⊗ₖ (1 : Matrix κ' κ' O)) (out ⊗ₖ N)

theorem surjective_twistRows {k : Matrix ε κ O} {out : Matrix n κ O} {N : Matrix ρ' κ' O}
    (h : (fromRows k out).mulVec.Surjective) (hN : N.mulVec.Surjective) :
    (twistRows k out N).mulVec.Surjective := by
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 h
  obtain ⟨u', hu'⟩ := mulVec_surjective_iff_exists_right_inverse.1 hN
  obtain ⟨u₁, u₂, rfl⟩ : ∃ u₁ u₂, fromCols u₁ u₂ = u := ⟨_, _, fromCols_toCols u⟩
  rw [fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_inj] at hu
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hu
  refine mulVec_surjective_iff_exists_right_inverse.2
    ⟨fromCols (u₁ ⊗ₖ (1 : Matrix κ' κ' O)) (u₂ ⊗ₖ u'), ?_⟩
  rw [twistRows, fromRows_mul_fromCols]
  simp [← mul_kronecker_mul, h₁, h₂, h₃, h₄, hu']

omit [Fintype κ] [Fintype ρ'] [Fintype κ'] [Fintype ε] [Fintype n] in
theorem twistRows_map {O' : Type} [CommRing O'] (τ : O →+* O') (k : Matrix ε κ O)
    (out : Matrix n κ O) (N : Matrix ρ' κ' O) :
    (twistRows k out N).map τ = twistRows (k.map τ) (out.map τ) (N.map τ) := by
  ext (i | i) j <;> simp [twistRows, Matrix.one_apply, apply_ite τ]

variable [Preorder T] {vol : LabelledMatrixFun O T}

omit [Fintype ρ] [Fintype ρ'] in
theorem surjective_submatrix {v : Matrix ρ κ O} (hv : v.mulVec.Surjective) (e : ρ' ≃ ρ)
    (e' : κ' ≃ κ) : (v.submatrix e e').mulVec.Surjective := fun y => by
  obtain ⟨x, hx⟩ := hv (y ∘ e.symm)
  exact ⟨x ∘ e', by simp [submatrix_mulVec_equiv, Function.comp_assoc, hx]⟩

theorem vol_reindex_le (h : IsLogVolume vol) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (e : ρ' ≃ ρ) (e' : κ' ≃ κ) (a : κ → T) : vol (v.submatrix e e') (a ∘ e') ≤ vol v a := by
  classical
  have eq : (1 : Matrix ρ ρ O).submatrix e id * v * (1 : Matrix κ κ O).submatrix id e' =
      v.submatrix e e' := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  rw [← eq]
  refine h.mul_mul_le _ _ ?_ (Fintype.card_congr e) hv (eq ▸ surjective_submatrix hv e e')
  simp +contextual [RespectsLabels, Matrix.one_apply]

theorem vol_reindex (h : IsLogVolume vol) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (e : ρ' ≃ ρ) (e' : κ' ≃ κ) (a : κ → T) : vol (v.submatrix e e') (a ∘ e') = vol v a := by
  refine (vol_reindex_le h hv e e' a).antisymm ?_
  simpa [Function.comp_assoc] using
    vol_reindex_le h (surjective_submatrix hv e e') e.symm e'.symm (a ∘ e')

theorem vol_mono (h : IsLogVolume vol) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    {a b : κ → T} (le : ∀ i, a i ≤ b i) : vol v a ≤ vol v b := by
  classical
  simpa using h.mul_mul_le 1 (v := v) 1 (a := b) (a' := a) (.one le) rfl hv (by simpa)

theorem vol_le_fromCols (h : IsLogVolume vol) (u : Matrix ρ κ' O) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (b : κ' → T) (a : κ → T) :
    vol v a ≤ vol (fromCols u v) (Sum.elim b a) := by
  classical
  have eq : fromCols u v * fromRows (0 : Matrix κ' κ O) (1 : Matrix κ κ O) = v := by
    simp [fromCols_mul_fromRows]
  refine h.vol_le_of_ker_mul_le_ker (fromRows 0 1) ?_ (by rwa [eq]) hv ?_ rfl
  · simp +contextual [RespectsLabels, Matrix.one_apply]
  · intro x hx
    rwa [mulVec_mulVec, eq] at hx

theorem vol_le_fromCols' (h : IsLogVolume vol) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (u : Matrix ρ κ' O) (a : κ → T) (b : κ' → T) :
    vol v a ≤ vol (fromCols v u) (Sum.elim a b) := by
  classical
  have eq : fromCols v u * fromRows (1 : Matrix κ κ O) (0 : Matrix κ' κ O) = v := by
    simp [fromCols_mul_fromRows]
  refine h.vol_le_of_ker_mul_le_ker (fromRows 1 0) ?_ (by rwa [eq]) hv ?_ rfl
  · simp +contextual [RespectsLabels, Matrix.one_apply]
  · intro x hx
    rwa [mulVec_mulVec, eq] at hx

def optionProd (α β : Type) : β ⊕ α × β ≃ Option α × β where
  toFun := Sum.elim (fun b => (none, b)) fun c => (some c.1, c.2)
  invFun c := c.1.elim (.inl c.2) fun a => .inr (a, c.2)
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro ⟨_ | _, _⟩ <;> rfl

theorem vol_one_kronecker_aux (h : IsLogVolume vol) {v : Matrix ρ κ O} (hv : v.mulVec.Surjective)
    (α : Type) [Fintype α] : ∀ (_ : DecidableEq α) (a : α × κ → T),
      vol ((1 : Matrix α α O) ⊗ₖ v) a = ∑ i, vol v fun j => a (i, j) := by
  have onto (α : Type) [Fintype α] [DecidableEq α] :
      ((1 : Matrix α α O) ⊗ₖ v).mulVec.Surjective :=
    surjective_kronecker (fun y => ⟨y, one_mulVec y⟩) hv
  refine Fintype.induction_empty_option (P := fun α _ => ∀ (_ : DecidableEq α) (a : α × κ → T),
    vol ((1 : Matrix α α O) ⊗ₖ v) a = ∑ i, vol v fun j => a (i, j)) ?_ ?_ ?_ α
  · intro α β _ e ih _ a
    classical
    letI : Fintype α := .ofEquiv β e.symm
    have eq : ((1 : Matrix β β O) ⊗ₖ v).submatrix (e.prodCongr (.refl ρ)) (e.prodCongr (.refl κ)) =
        (1 : Matrix α α O) ⊗ₖ v := by
      ext ⟨i, i'⟩ ⟨j, j'⟩
      simp [Matrix.one_apply]
    rw [← vol_reindex h (onto β) (e.prodCongr (.refl ρ)) (e.prodCongr (.refl κ)), eq, ih,
      ← e.sum_comp]
    rfl
  · intro _ a
    rw [h.of_isEmpty]
    simp
  · intro α _ ih _ a
    classical
    have eq : ((1 : Matrix (Option α) (Option α) O) ⊗ₖ v).submatrix (optionProd α ρ)
        (optionProd α κ) = fromBlocks v 0 0 ((1 : Matrix α α O) ⊗ₖ v) := by
      ext (i | i) (j | j) <;> simp [optionProd, Matrix.one_apply]
    rw [← vol_reindex h (onto _) (optionProd α ρ) (optionProd α κ), eq,
      ← Sum.elim_comp_inl_inr (a ∘ optionProd α κ), h.fromBlocks_eq _ _ hv (onto α), ih,
      Fintype.sum_option]
    rfl

theorem vol_kronecker_one [DecidableEq κ'] (h : IsLogVolume vol) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (a : κ × κ' → T) :
    vol (v ⊗ₖ (1 : Matrix κ' κ' O)) a = ∑ i, vol v fun j => a (j, i) := by
  have one : (1 : Matrix κ' κ' O).mulVec.Surjective := fun y => ⟨y, one_mulVec y⟩
  have eq : (v ⊗ₖ (1 : Matrix κ' κ' O)).submatrix (Equiv.prodComm κ' ρ) (Equiv.prodComm κ' κ) =
      (1 : Matrix κ' κ' O) ⊗ₖ v := by
    ext i j
    exact mul_comm _ _
  rw [← vol_reindex h (surjective_kronecker hv one) (.prodComm κ' ρ) (.prodComm κ' κ), eq,
    vol_one_kronecker_aux h hv]
  rfl

theorem vol_one_kronecker [DecidableEq κ'] (h : IsLogVolume vol) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (a : κ' × κ → T) :
    vol ((1 : Matrix κ' κ' O) ⊗ₖ v) a = ∑ i, vol v fun j => a (i, j) := by
  exact vol_one_kronecker_aux h hv κ' _ a

theorem vol_fromCols_mul_le [DecidableEq κ] (h : IsLogVolume vol) {v : Matrix ρ κ O}
    (hv : v.mulVec.Surjective) (t : Matrix κ κ' O) (b : κ' → T) (a : κ → T) :
    vol (fromCols (v * t) v) (Sum.elim b a) + vol (1 : Matrix κ κ O) a ≤
      vol v a + vol t.bordered (Sum.elim b a) := by
  classical
  have one : (1 : Matrix κ κ O).mulVec.Surjective := fun y => ⟨y, one_mulVec y⟩
  have onto : (fromCols (v * t) v).mulVec.Surjective := fun y =>
    (hv y).elim fun x hx => ⟨Sum.elim 0 x, by simp [hx]⟩
  let θ : Matrix (κ ⊕ κ' ⊕ κ) (κ ⊕ κ' ⊕ κ) O := fromBlocks 1 0 (fromRows 0 1) 1
  have act (x : κ → O) (y : κ' → O) (z : κ → O) :
      fromBlocks v 0 0 t.bordered *ᵥ θ *ᵥ Sum.elim x (Sum.elim y z) =
        Sum.elim (v *ᵥ x) (t *ᵥ y + (x + z)) := by
    simp [θ, fromBlocks_mulVec, ← Sum.elim_add_add]
  rw [add_comm, ← h.fromBlocks_eq _ _ hv t.bordered_mulVec_surjective]
  refine (h.add_le t.bordered _ _ one onto).trans (h.vol_le_of_ker_mul_le_ker θ ?_ ?_
    (mulVec_surjective_fromBlocks_zero₂₁ one onto) ?_ (by simp [add_comm]))
  · rintro (i | i | i) (j | j | j) <;> simp +contextual [θ, Matrix.one_apply]
  · intro y
    obtain ⟨x, hx⟩ := hv (y ∘ Sum.inl)
    refine ⟨Sum.elim x (Sum.elim 0 (y ∘ Sum.inr - x)), ?_⟩
    rw [← mulVec_mulVec, act]
    simp [hx]
  · intro w
    obtain ⟨x, y, z, rfl⟩ : ∃ x y z, Sum.elim x (Sum.elim y z) = w :=
      ⟨w ∘ .inl, w ∘ .inr ∘ .inl, w ∘ .inr ∘ .inr, by ext (i | i | i) <;> rfl⟩
    rw [act]
    intro hw
    have h₁ : v *ᵥ x = 0 := funext fun i => congrFun hw (.inl i)
    have h₂ : t *ᵥ y + (x + z) = 0 := funext fun i => congrFun hw (.inr i)
    have h₃ : x + (t *ᵥ y + z) = 0 := by rw [← h₂]; abel
    have h₄ : (v * t) *ᵥ y + v *ᵥ z = 0 := by
      have := congrArg v.mulVec h₃
      rwa [mulVec_add, h₁, zero_add, mulVec_add, mulVec_mulVec, mulVec_zero] at this
    rw [fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, one_mulVec, zero_mulVec, zero_add,
      fromCols_mulVec_sumElim, h₃, h₄]
    ext (i | i) <;> rfl

end ExactProducts
