import Mathlib
namespace ArtinAllFields.Tr.SimplicialKoszul
open CategoryTheory SimplexCategory
local notation "⦋" n "⦌" => SimplexCategory.mk n

variable {n n' q q' : SimplexCategory} {r : ℕ}

def Cst (a : n ⟶ q) : Prop := ∃ x, a = const n q x

theorem cst_const (x) : Cst (const n q x) := ⟨x, rfl⟩

theorem Cst.face {a : n ⟶ q} (h : Cst a) (φ : n' ⟶ n) : Cst (φ ≫ a) := by obtain ⟨x, rfl⟩ := h; exact ⟨x, rfl⟩

theorem Cst.comp {a : n ⟶ q} (h : Cst a) (φ : q ⟶ q') : Cst (a ≫ φ) := by obtain ⟨x, rfl⟩ := h; exact ⟨_, const_comp ..⟩

theorem cst_or {t : n ⟶ ⦋1⦌} (h : ¬ Cst t) (i : Fin 2) : ∃ x, (t.toOrderHom x : ℕ) = i := by
  contrapose! h
  refine ⟨i.rev, ?_⟩
  ext x
  have h₁ := h x
  have h₂ : (t.toOrderHom x : ℕ) < 2 := (t.toOrderHom x).2
  show _ = 2 - (i.1 + 1)
  omega

theorem edge_val (t : n ⟶ ⦋1⦌) (i : Fin r) (x) : ((t ≫ mkOfSucc i).toOrderHom x : ℕ) = i + t.toOrderHom x :=
  (show ∀ y : Fin 2, ((mkOfSucc i).toOrderHom y : ℕ) = i + y from fun | 0 => rfl | 1 => rfl) _

theorem diag_val (t : n ⟶ ⦋1⦌) (r x) : ((t ≫ diag r).toOrderHom x : ℕ) = 0 ∨ ((t ≫ diag r).toOrderHom x : ℕ) = r :=
  (show ∀ y : Fin 2, ((diag r).toOrderHom y : ℕ) = 0 ∨ ((diag r).toOrderHom y : ℕ) = r from fun | 0 => .inl rfl | 1 => .inr rfl) _

theorem edge_inj {t t' : n ⟶ ⦋1⦌} {i j : Fin r} (h : t ≫ mkOfSucc i = t' ≫ mkOfSucc j) (ht : ¬ Cst t) : i = j ∧ t = t' := by
  have H x : (i : ℕ) + t.toOrderHom x = j + t'.toOrderHom x := by rw [← edge_val, h, edge_val]
  obtain ⟨x, hx : _ = 0⟩ := cst_or ht 0
  obtain ⟨y, hy : _ = 1⟩ := cst_or ht 1
  have : (t'.toOrderHom y : ℕ) < 2 := (t'.toOrderHom y).2
  obtain rfl : i = j := by have := H x; have := H y; omega
  exact ⟨rfl, by ext z; exact Nat.add_left_cancel (H z)⟩

theorem Cst.exists_edge {a : n ⟶ ⦋r + 1⦌} (h : Cst a) : ∃ t i, a = t ≫ mkOfSucc i := by
  obtain ⟨x : Fin (r + 2), rfl⟩ := h
  induction x using Fin.cases with
  | zero => exact ⟨const _ _ 0, 0, rfl⟩
  | succ i => exact ⟨const _ _ 1, i, rfl⟩

def Null (a : n ⟶ ⦋r⦌) : Prop := Cst a ∨ ∃ t, a = t ≫ diag r

theorem Null.face {a : n ⟶ ⦋r⦌} (h : Null a) (φ : n' ⟶ n) : Null (φ ≫ a) :=
  h.imp (·.face φ) fun ⟨t, h⟩ => ⟨φ ≫ t, by simp [h]⟩

theorem null_edge {t : n ⟶ ⦋1⦌} {i : Fin (r + 2)} : Null (t ≫ mkOfSucc i) ↔ Cst t := by
  refine ⟨fun h => by_contra fun ht => ?_, fun h => .inl (h.comp _)⟩
  obtain ⟨x, hx : _ = 0⟩ := cst_or ht 0
  obtain ⟨y, hy : _ = 1⟩ := cst_or ht 1
  have h₁ := edge_val t i x
  have h₂ := edge_val t i y
  obtain ⟨c, h⟩ | ⟨s, h⟩ := h <;> rw [h] at h₁ h₂
  · rw [const_apply] at h₁ h₂; omega
  · have := diag_val s (r + 2) x; have := diag_val s (r + 2) y; omega

def proj (j : Fin r) : ⦋r⦌ ⟶ ⦋1⦌ := mkHom ⟨fun x => if j.1 < x.1 then 1 else 0, fun x y h => by dsimp only; split_ifs <;> first | decide | omega⟩

theorem edge_proj (j : Fin r) : mkOfSucc j ≫ proj j = 𝟙 _ :=
  Hom.ext_one_left _ _ (if_neg (lt_irrefl j.1)) (if_pos j.1.lt_succ_self)

theorem diag_proj (j : Fin r) : diag r ≫ proj j = 𝟙 _ := Hom.ext_one_left _ _ rfl (if_pos j.2)

theorem edge_proj_lt {i j : Fin r} (h : i < j) (t : n ⟶ ⦋1⦌) : t ≫ mkOfSucc i ≫ proj j = const _ _ 0 :=
  t ≫= Hom.ext_one_left (mkOfSucc i ≫ proj j) (const _ _ 0) (if_neg (show ¬ j.1 < i by omega)) (if_neg (show ¬ j.1 < i + 1 by omega))

theorem edge_proj_gt {i j : Fin r} (h : j < i) (t : n ⟶ ⦋1⦌) : t ≫ mkOfSucc i ≫ proj j = const _ _ 1 :=
  t ≫= Hom.ext_one_left (mkOfSucc i ≫ proj j) (const _ _ 1) (if_pos (show j.1 < i by omega)) (if_pos (show j.1 < i + 1 by omega))

theorem edge_proj_ne {i j : Fin r} (h : j ≠ i) (t : n ⟶ ⦋1⦌) : Cst (t ≫ mkOfSucc i ≫ proj j) :=
  h.lt_or_gt.elim (fun h => ⟨_, edge_proj_gt h t⟩) fun h => ⟨_, edge_proj_lt h t⟩

theorem telescope {N : Type} [AddCommGroup N] (w : (n ⟶ ⦋r⦌) → N) (h₀ : w (const _ _ 0) = 0) (t : n ⟶ ⦋1⦌) (i : Fin r) :
    ∑ j, (w ((t ≫ mkOfSucc i) ≫ proj j ≫ mkOfSucc j) - w (const _ _ j.castSucc)) = w (t ≫ mkOfSucc i) := by
  let g (x : Fin (r + 1)) := if x.1 ≤ i then w (const _ _ x) else w (t ≫ mkOfSucc i)
  have H j : w ((t ≫ mkOfSucc i ≫ proj j) ≫ mkOfSucc j) - w (const _ _ j.castSucc) = g j.succ - g j.castSucc := by
    simp only [g, Fin.val_succ, Fin.val_castSucc]
    obtain h | rfl | h := lt_trichotomy i j
    · rw [edge_proj_lt h, if_neg (by omega), if_neg (by omega), sub_self]; exact sub_self _
    · simp [edge_proj]
    · rw [edge_proj_gt h, if_pos (by omega), if_pos (by omega)]; rfl
  refine (Finset.sum_congr rfl fun j _ => H j).trans ?_
  have := (Fin.sum_univ_succ g).symm.trans (Fin.sum_univ_castSucc g)
  rw [show g 0 = 0 from (if_pos (Nat.zero_le _)).trans h₀, zero_add] at this
  rw [Finset.sum_sub_distrib, this, add_sub_cancel_left]
  exact if_neg i.2.not_ge

variable {M : Type} [CommGroup M]

inductive Glue (m : Fin (r + 2) → M) : (n ⟶ ⦋r + 2⦌) → M → (n ⟶ ⦋r + 2⦌) → Prop
  | refl (a) : Glue m a 1 a
  | null {a b} (μ) : Null a → Null b → Glue m a μ b
  | edge {a b} (t i j) : a = t ≫ mkOfSucc i → b = t ≫ mkOfSucc j → Glue m a (m i / m j) b

variable {m : Fin (r + 2) → M} {a b c : n ⟶ ⦋r + 2⦌} {μ ν : M}

theorem Glue.face (h : Glue m a μ b) (φ : n' ⟶ n) : Glue m (φ ≫ a) μ (φ ≫ b) := by
  obtain _ | ⟨_, h, h'⟩ | ⟨t, i, j, rfl, rfl⟩ := h
  exacts [.refl _, .null _ (h.face φ) (h'.face φ), .edge (φ ≫ t) i j rfl rfl]

theorem Glue.symm (h : Glue m a μ b) : Glue m b μ⁻¹ a := by
  obtain _ | ⟨_, h, h'⟩ | ⟨t, i, j, h, h'⟩ := h
  · rw [inv_one]; exact .refl _
  · exact .null _ h' h
  · rw [inv_div]; exact .edge t j i h' h

theorem Glue.isNull (h : Glue m a μ b) (ha : Null a) : Null b := by
  obtain _ | ⟨_, h, h'⟩ | ⟨t, i, j, rfl, rfl⟩ := h
  exacts [ha, h', null_edge.2 (null_edge.1 ha)]

theorem Glue.trans (h : Glue m a μ b) (h' : Glue m b ν c) : Glue m a (ν * μ) c := by
  by_cases hb : Null b
  · exact .null _ (h.symm.isNull hb) (h'.isNull hb)
  obtain _ | ⟨_, -, h⟩ | ⟨t, i, j, h₁, h₂⟩ := id h
  · rwa [mul_one]
  · exact (hb h).elim
  obtain _ | ⟨_, h, -⟩ | ⟨t', i', j', h₃, h₄⟩ := h'
  · rwa [one_mul]
  · exact (hb h).elim
  obtain ⟨rfl, rfl⟩ := edge_inj (h₂.symm.trans h₃) (by rwa [h₂, null_edge] at hb)
  rw [mul_comm, div_mul_div_cancel]
  exact .edge t _ _ h₁ h₄

theorem Glue.unique (h : Glue m a μ b) (h' : Glue m a ν b) (ha : ¬ Null a) : μ = ν := by
  have H := h.trans h'.symm
  rw [eq_comm, ← inv_mul_eq_one]
  generalize ν⁻¹ * μ = x at H
  obtain _ | ⟨_, h, -⟩ | ⟨t, i, j, rfl, h⟩ := H
  · rfl
  · exact (ha h).elim
  · rw [(edge_inj h (null_edge.not.1 ha)).1, div_self']

end ArtinAllFields.Tr.SimplicialKoszul
