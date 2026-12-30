import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.YSeeds
open ArtinAllFields.Gal Matrix
variable {n : ℕ} {k : Type} [Field k]

def dst (i l : Fin (n + 1)) : ℕ := (i.1 - l.1) + (l.1 - i.1)

theorem twistedMul_zero_eq_zero_of_dst_lt {M M' : ℕ} {u w : Mat n k} (hu : ∀ i l, dst i l < M → u i l = 0) (hw : ∀ i l, dst i l < M' → w i l = 0)
    {i l : Fin (n + 1)} (h : dst i l < M + M') : triangularAlgebraMul 0 u w i l = 0 := by
  rw [orderMul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [cst_zero]
  split_ifs with hb
  · by_cases a : dst i m < M
    · rw [hu _ _ a]; ring
    · rw [hw _ _ (show dst m l < M' by unfold dst at *; omega)]; ring
  · ring

theorem diag_twistedMul_zero (u w : Mat n k) (i : Fin (n + 1)) : triangularAlgebraMul 0 u w i i = u i i * w i i := by
  rw [orderMul_apply, Finset.sum_eq_single i (fun m _ h => by rw [cst_zero, if_neg (by omega)]; ring) (by simp)]
  simp

theorem eq_top_of_layers (𝒜 : Submodule k (Mat n k)) (one : 1 ∈ 𝒜) (mul : ∀ x ∈ 𝒜, ∀ y ∈ 𝒜, triangularAlgebraMul 0 x y ∈ 𝒜)
    (sep : ∀ a c, a ≠ c → ∃ y ∈ 𝒜, y a a ≠ y c c)
    (adj : ∀ a c, dst a c = 1 → ∃ y ∈ 𝒜, ∃ y' ∈ 𝒜, (y a a - y c c) * y' a c - (y' a a - y' c c) * y a c ≠ 0) : 𝒜 = ⊤ := by
  have idem (a : Fin (n + 1)) : ∀ s : Finset (Fin (n + 1)), a ∉ s → ∃ y ∈ 𝒜, y a a = 1 ∧ ∀ c ∈ s, y c c = 0 := by
    intro s
    induction s using Finset.induction with
    | empty => exact fun _ => ⟨1, one, by simp, by simp⟩
    | insert c s hc ih =>
      intro ha
      rw [Finset.mem_insert, not_or] at ha
      obtain ⟨y, hy, y1, y0⟩ := ih ha.2
      obtain ⟨z, hz, hne⟩ := sep a c ha.1
      refine ⟨triangularAlgebraMul 0 ((z a a - z c c)⁻¹ • (z - z c c • 1)) y, mul _ (Submodule.smul_mem _ _ (sub_mem hz (Submodule.smul_mem _ _ one))) _ hy,
        ?_, fun i hi => ?_⟩
      · rw [diag_twistedMul_zero, y1, mul_one]
        simp [sub_ne_zero.2 hne]
      · rw [diag_twistedMul_zero]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · simp
        · rw [y0 i hi, mul_zero]
  have low0 (u : Mat n k) : ∀ i l, dst i l < 0 → u i l = 0 := fun i l h => absurd h (Nat.not_lt_zero _)
  have first : ∀ a c, dst a c = 1 → ∃ y ∈ 𝒜, (∀ i l, dst i l < 1 → y i l = 0) ∧
      ∀ i l, dst i l = 1 → y i l = if i = a ∧ l = c then 1 else 0 := by
    intro a c h
    obtain ⟨y, hy, y', hy', hne⟩ := adj a c h
    obtain ⟨ea, hea, ea1, ea0⟩ := idem a (Finset.univ.erase a) (by simp)
    obtain ⟨ec, hec, ec1, ec0⟩ := idem c (Finset.univ.erase c) (by simp)
    let z : Mat n k := triangularAlgebraMul 0 y y' - triangularAlgebraMul 0 y' y
    have hz : ∀ i l, dst i l < 1 → z i l = 0 := by
      intro i l h'
      obtain rfl : i = l := Fin.ext (by unfold dst at h'; omega)
      simp [z, diag_twistedMul_zero, mul_comm]
    have zac : z a c = (y a a - y c c) * y' a c - (y' a a - y' c c) * y a c := by
      have two (u w : Mat n k) : triangularAlgebraMul 0 u w a c = u a a * w a c + u a c * w c c := by
        rw [orderMul_apply, Finset.sum_eq_add a c (by unfold dst at h; omega)]
        · simp
        · intro m _ hm
          rw [cst_zero, if_neg (by unfold dst at h; omega)]; ring
        · simp
        · simp
      simp only [z, Matrix.sub_apply, two]; ring
    refine ⟨(z a c)⁻¹ • triangularAlgebraMul 0 (triangularAlgebraMul 0 ea z) ec, Submodule.smul_mem _ _ (mul _ (mul _ hea _ (sub_mem (mul _ hy _ hy') (mul _ hy' _ hy))) _ hec),
      fun i l h' => ?_, fun i l h' => ?_⟩
    · rw [Matrix.smul_apply, twistedMul_zero_eq_zero_of_dst_lt (M := 1) (fun i l h => twistedMul_zero_eq_zero_of_dst_lt (low0 ea) hz (by omega)) (low0 ec) (by omega), smul_zero]
    · have l1 (i l : Fin (n + 1)) (h' : dst i l = 1) : triangularAlgebraMul 0 ea z i l = ea i i * z i l := by
        rw [orderMul_apply, Finset.sum_eq_single i]
        · simp
        · intro m _ hm
          rw [cst_zero]
          split_ifs with hb
          · rw [hz m l (by unfold dst at *; omega)]; ring
          · ring
        · simp
      have l2 : triangularAlgebraMul 0 (triangularAlgebraMul 0 ea z) ec i l = triangularAlgebraMul 0 ea z i l * ec l l := by
        rw [orderMul_apply, Finset.sum_eq_single l]
        · simp
        · intro m _ hm
          rw [cst_zero]
          split_ifs with hb
          · rw [twistedMul_zero_eq_zero_of_dst_lt (low0 ea) hz (i := i) (l := m) (by unfold dst at *; omega)]; ring
          · ring
        · simp
      rw [Matrix.smul_apply, l2, l1 i l h', smul_eq_mul]
      rcases eq_or_ne i a with rfl | ni
      · rcases eq_or_ne l c with rfl | nl
        · simp [ea1, ec1, inv_mul_cancel₀ (zac.symm ▸ hne : z i l ≠ 0)]
        · simp [ec0 l (by simp [nl]), nl]
      · simp [ea0 i (by simp [ni]), ni]
  have layer : ∀ M a c, dst a c = M → ∃ y ∈ 𝒜, (∀ i l, dst i l < M → y i l = 0) ∧
      ∀ i l, dst i l = M → y i l = if i = a ∧ l = c then 1 else 0 := by
    intro M
    induction M with
    | zero =>
      intro a c h
      obtain ⟨y, hy, y1, y0⟩ := idem a (Finset.univ.erase a) (by simp)
      obtain rfl : a = c := Fin.ext (by unfold dst at h; omega)
      refine ⟨y, hy, low0 y, fun i l h' => ?_⟩
      obtain rfl : i = l := Fin.ext (by unfold dst at h'; omega)
      rcases eq_or_ne i a with rfl | ne
      · simp [y1]
      · simp [ne, y0 i (by simp [ne])]
    | succ M ih =>
      intro a c h
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · exact first a c h
      · obtain ⟨b, hb1, hb2, hb⟩ : ∃ b, dst a b = 1 ∧ dst b c = M ∧ (a ≤ b ∧ b ≤ c ∨ c ≤ b ∧ b ≤ a) := by
          rcases le_or_gt a c with l | l
          · exact ⟨⟨a.1 + 1, by unfold dst at h; omega⟩, by unfold dst; dsimp only; omega, by unfold dst at *; dsimp only; omega,
              .inl ⟨Fin.mk_le_mk.2 (by omega), Fin.mk_le_mk.2 (by unfold dst at h; omega)⟩⟩
          · exact ⟨⟨a.1 - 1, by omega⟩, by unfold dst; dsimp only; omega, by unfold dst at *; dsimp only; omega,
              .inr ⟨Fin.mk_le_mk.2 (by unfold dst at h; omega), Fin.mk_le_mk.2 (by omega)⟩⟩
        obtain ⟨w, hw, w0, w1⟩ := ih b c hb2
        obtain ⟨u, hu, u0, u1⟩ : ∃ u ∈ 𝒜, (∀ i l, dst i l < 1 → u i l = 0) ∧
            ∀ i l, dst i l = 1 → u i l = if i = a ∧ l = b then 1 else 0 := by
          exact first a b hb1
        refine ⟨triangularAlgebraMul 0 u w, mul _ hu _ hw, fun i l h' => twistedMul_zero_eq_zero_of_dst_lt u0 w0 (by omega), fun i l h' => ?_⟩
        rw [orderMul_apply]
        split_ifs with e
        · obtain ⟨rfl, rfl⟩ := e
          rw [Finset.sum_eq_single b]
          · rw [cst_of_btw _ hb, u1 i b hb1, w1 b l hb2]; simp
          · intro m _ hm
            rw [cst_zero]
            split_ifs with hb'
            · rcases lt_trichotomy (dst i m) 1 with e | e | e
              · rw [u0 _ _ e]; ring
              · rw [u1 _ _ e]; simp [hm]
              · rw [w0 m l (by unfold dst at *; omega)]; ring
            · ring
          · simp
        · refine Finset.sum_eq_zero fun m _ => ?_
          rw [cst_zero]
          split_ifs with hb'
          · rcases lt_trichotomy (dst i m) 1 with d | d | d
            · rw [u0 _ _ d]; ring
            · rcases lt_or_ge (dst m l) M with d' | d'
              · rw [w0 _ _ d']; ring
              · rw [u1 _ _ d, w1 m l (by unfold dst at *; omega)]
                split_ifs with p q <;> first | (exfalso; exact e ⟨p.1, q.2⟩) | ring
            · rw [w0 m l (by unfold dst at *; omega)]; ring
          · ring
  rw [eq_top_iff]
  have main : ∀ D M, M + D = n + 1 → ∀ y : Mat n k, (∀ i l, dst i l < M → y i l = 0) → y ∈ 𝒜 := by
    intro D
    induction D with
    | zero =>
      intro M hM y hy
      have : y = 0 := by ext i l; exact hy i l (by unfold dst; omega)
      exact this ▸ zero_mem _
    | succ D ih =>
      intro M hM y hy
      choose f hf f0 f1 using layer M
      let P := (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter fun q => dst q.1 q.2 = M
      let g : Fin (n + 1) × Fin (n + 1) → Mat n k := fun q => if h : dst q.1 q.2 = M then y q.1 q.2 • f q.1 q.2 h else 0
      have hg : ∀ q, g q ∈ 𝒜 := fun q => by
        simp only [g]; split_ifs with h
        · exact Submodule.smul_mem _ _ (hf _ _ h)
        · exact zero_mem _
      have : y - ∑ q ∈ P, g q ∈ 𝒜 := by
        refine ih (M + 1) (by omega) _ fun i l h => ?_
        rw [Matrix.sub_apply, Matrix.sum_apply, sub_eq_zero]
        rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h | h
        · rw [hy i l h, Finset.sum_eq_zero]
          intro q hq
          simp only [g, dif_pos (Finset.mem_filter.1 hq).2, Matrix.smul_apply, f0 _ _ _ i l h, smul_zero]
        · rw [Finset.sum_eq_single (i, l)]
          · simp [g, h, f1 i l h i l h]
          · intro q hq ne
            simp only [g, dif_pos (Finset.mem_filter.1 hq).2, Matrix.smul_apply, f1 _ _ _ i l h]
            rw [if_neg fun e => ne (Prod.ext e.1.symm e.2.symm), smul_zero]
          · intro hq; exact (hq (Finset.mem_filter.2 ⟨Finset.mem_univ (i, l), h⟩)).elim
      simpa only [sub_add_cancel] using add_mem this (sum_mem (t := P) fun q _ => hg q)
  exact fun y _ => main (n + 1) 0 (zero_add _) y (low0 y)

end ArtinAllFieldsProofs.YSeeds
