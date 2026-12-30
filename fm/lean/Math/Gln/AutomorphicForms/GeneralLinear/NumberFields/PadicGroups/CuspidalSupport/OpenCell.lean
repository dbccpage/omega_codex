import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.CuspidalSupport.BaireArgument

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.Deligne
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.Pairs
open GeneralLinearForms.SymmetricFunctions (Uni sup)
open GeneralLinearForms.GodementJacquet (muM bl)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.LocalBijection hiding lower

namespace ConstantTermBounds
open BaireCategoryBalls RowStabiliser
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {m m₁ m₂ : ℕ} {g u : GLv v (m₁ + m₂)} {a a' : GLv v m₁} {b b' : GLv v m₂} {x x' : Fin m₂ → Fin m₁ → kv v}

theorem bl_eq_bt_zero (a : GLv v m₁) (b : GLv v m₂) : bl a b = bt rfl a 0 b := Units.ext rfl
theorem bar_split (h : g ∈ parabBar m₁) : ∃ a b x, g = bl a b * lower x ∧ ∀ e : Level v, g ∈ e.grp _ → a ∈ e.grp _ ∧ b ∈ e.grp _ ∧ ‖x‖ ≤ ‖e.1‖ := by
  obtain ⟨y, hy, -, i, -, j⟩ := parabBar_split h
  obtain ⟨a, b, rfl⟩ := exists_bd rfl hy
  obtain ⟨x, e⟩ : ∃ x, (bd rfl (a, b))⁻¹ * g = lower x := ⟨fun r s => ((bd rfl (a, b))⁻¹ * g).val (hi rfl r) (lo rfl s), Units.ext (Matrix.ext (by
    simpa [forall_lo_hi rfl, lower_mat, one_apply, fun i : Fin m₁ => i.2.not_ge, -Units.val_mul] using mem_lower.1 i))⟩
  exact ⟨a, b, x, bl_eq_bt_zero a b ▸ inv_mul_eq_iff_eq_mul.1 e, fun l k => ⟨(bd_mem_grp.1 (j l k)).1, (bd_mem_grp.1 (j l k)).2, lower_grp.1 (e ▸ Level.mul_mem (Level.inv_mem (j l k)) k)⟩⟩
theorem exists_cell (h : ¬Small g) : ∃ u a b x, Uni u ∧ g = u * (bl a b * lower x) :=
  have ⟨a, b, x, e, _⟩ := bar_split (clear_upper rfl (.mkOfDetNeZero _ h) rfl); ⟨_, a, b, x, uni_of_upper (blocks_one_one.1 (blocks_blockTriangular ..)), inv_mul_eq_iff_eq_mul.1 e⟩
theorem det_cell (h : Uni u) : (corner (u * (bl a b * lower x))).det = b.val.det := by
  rw [det_corner_uni h, corner_lower]; congr; ext; simp [corner, bl_eq_bt_zero, blockTriangular_val]
theorem cell_unique (h : Uni u) (e : u * (bl a b * lower x) = bl a' b' * lower x') : x = x' ∧ ∃ u₁ u₂, Uni u₁ ∧ Uni u₂ ∧ u = bl u₁ u₂ ∧ u₁ * a = a' ∧ u₂ * b = b' := by
  obtain ⟨u₁, y, u₂, h₁, h₂, rfl⟩ := exists_blockTriangular_of_unipotent h
  have := congrArg Units.val e
  simp only [Units.val_mul, bl_eq_bt_zero, blockTriangular_val, lower_mat, blockMatrix_mul₂, blockMatrix_inj, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_assoc] at this
  obtain ⟨e₁, e₂, e₃, e₄⟩ := this
  obtain rfl : y = 0 := by simpa using congrArg (· * b⁻¹.val) e₂
  exact ⟨by simpa [e₄] using congrArg (b'⁻¹.val * ·) e₃, u₁, u₂, h₁, h₂, (bl_eq_bt_zero ..).symm, Units.ext (by simpa using e₁), Units.ext e₄⟩
theorem compact_units {M : Set (Matrix (Fin m) (Fin m) (kv v))} (h : IsCompact M) (h' : M ⊆ Set.range Units.val) : IsCompact {a : GLv v m | a.val ∈ M} := by
  refine (Units.isEmbedding_val_mk' (f := (·⁻¹)) (fun x hx => (continuousAt_matrix_inv x ?_).continuousWithinAt) fun u => (coe_units_inv u).symm).isInducing.isCompact_preimage' h h'
  rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ ((isUnit_iff_isUnit_det x).1 hx).ne_zero
theorem bounds {C : Set (GLv v (m₁ + m₂))} (h : IsCompact C) (h' : ∀ g ∈ C, ¬Small g) : ∃ C₁ C₂ r, IsCompact C₁ ∧ IsCompact C₂ ∧
    ∀ u a b x, Uni u → u * (bl a b * lower x) ∈ C → (∃ w, Uni w ∧ w * a ∈ C₁) ∧ (∃ w, Uni w ∧ w * b ∈ C₂) ∧ ‖x‖ ≤ r := by
  have k {u} (a : GLv v m₁) (b : GLv v m₂) (x) (hu : Uni u) : ∃ w w', Uni w ∧ Uni w' ∧ ∀ g, g = u * (bl a b * lower x) →
      g⁻¹.val.submatrix (lo rfl) (lo rfl) = (w * a)⁻¹.val ∧ corner g = (w' * b).val ∧ of.symm ((w' * b)⁻¹.val * g.val.submatrix (hi rfl) (lo rfl)) = x := by
    obtain ⟨w, y, w', h₁, h₂, rfl⟩ := exists_blockTriangular_of_unipotent hu
    refine ⟨w, w', h₁, h₂, fun g e => ?_⟩
    rw [← mul_assoc, bl_eq_bt_zero, blockTriangular_mul, Matrix.mul_zero, zero_add] at e
    generalize w * a = a, w' * b = b, y * b.val = y at e ⊢
    have e' : g⁻¹.val = blockMatrix₂ rfl 1 0 (of (-x)) 1 * blockMatrix₂ rfl a⁻¹.val (-(a⁻¹.val * y * b⁻¹.val)) 0 b⁻¹.val := by rw [e, _root_.mul_inv_rev, ← lower_neg, Units.val_mul, lower_mat, bt, Units.inv_mk]
    have : g.val.submatrix (hi rfl) (lo rfl) = b.val * of x := by ext; simp [e, blockTriangular_val, lower_mat, blockMatrix_mul₂]
    exact ⟨by ext; simp [e', blockMatrix_mul₂, -coe_units_inv], by ext; simp [e, corner, blockTriangular_val, lower_mat, blockMatrix_mul₂], by simp [this]⟩
  have c₁ := compact_units (h.image (Units.continuous_coe_inv.matrix_submatrix (lo rfl) (lo rfl))) <| Set.forall_mem_image.2 fun g a =>
    have ⟨_, _, _, _, i, j⟩ := exists_cell (h' g a); have ⟨_, _, _, _, l⟩ := k _ _ _ i; ⟨_, (l g j).1.symm⟩
  have c₂ := compact_units (h.image continuous_corner) <| Set.forall_mem_image.2 fun g a => ⟨GeneralLinearGroup.mkOfDetNeZero _ (h' g a), rfl⟩
  obtain ⟨r, hr⟩ := ((c₂.prod h).image (f := fun p => of.symm (p.1⁻¹.val * p.2.val.submatrix (hi rfl) (lo rfl)))
    ((Units.continuous_coe_inv.comp continuous_fst).matrix_mul ((Units.continuous_val.comp continuous_snd).matrix_submatrix _ _))).isBounded.exists_norm_le
  refine ⟨_, _, r, c₁.inv, c₂, fun u a b x i j => ?_⟩
  obtain ⟨w, w', o, o', l⟩ := k a b x i
  obtain ⟨l₁, l₂, l₃⟩ := l _ rfl
  exact ⟨⟨w, o, _, j, l₁⟩, ⟨w', o', _, j, l₂⟩, hr _ ⟨(_, _), ⟨⟨_, j, l₂⟩, j⟩, l₃⟩⟩

variable {L : Place v}
theorem extend {F : GLv v m₁ → GLv v m₂ → ℂ} (h : F ∈ tensors L m₁ m₂) : ∃ φ ∈ compacts L (m₁ + m₂), ∀ a b x, φ (bl a b * lower x) = if ‖x‖ ≤ 1 then F a b else 0 := by
  obtain ⟨t, t0, C₁, C₂, c₁, c₂, h₁, h₂⟩ := mem_tensors.1 h
  have l {u₁ u₂} (i : Uni u₁) (j : Uni u₂) (a b) : F (u₁ * a) (u₂ * b) = L.ψ (sup 0 (bl u₁ u₂)) * F a b := by
    rw [(unipotent_blockDiag i j).2, (h₂ _).1 _ _ j, show F _ b = _ from (h₁ b).1 _ a i, AddChar.map_add_eq_mul]; ring
  obtain ⟨φ, z, e⟩ : ∃ φ : GLv v (m₁ + m₂) → ℂ, (∀ g, Small g → φ g = 0) ∧ ∀ u a b x, Uni u → φ (u * (bl a b * lower x)) = L.ψ (sup 0 u) * if ‖x‖ ≤ 1 then F a b else 0 := by
    choose! U A B X i j using fun g : GLv v (m₁ + m₂) => exists_cell (g := g)
    refine ⟨fun g => if Small g then 0 else L.ψ (sup 0 (U g)) * if ‖X g‖ ≤ 1 then F (A g) (B g) else 0, fun g a => ite_eq_left a, fun u a b x k => ?_⟩
    have n : ¬Small (u * (bl a b * lower x)) := fun n => (GeneralLinearGroup.det b).ne_zero ((det_cell k).symm.trans n)
    obtain ⟨e, u₁, u₂, o₁, o₂, e₀, e₁, e₂⟩ := cell_unique (uni_mul (uni_inv (i _ n)) k) ((mul_assoc ..).trans (inv_mul_eq_iff_eq_mul.2 (j _ n)))
    simp only [ite_eq_right n, ← e, ← e₁, ← e₂, l o₁ o₂, ← e₀, sup_mul (uni_inv (i _ n)) k, sup_inv (i _ n)]
    split_ifs
    · rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel_left]
    · simp
  have s g (n : φ g ≠ 0) : ∃ u a b x, Uni u ∧ a ∈ C₁ ∧ b ∈ C₂ ∧ ‖x‖ ≤ 1 ∧ g = u * (bl a b * lower x) := by
    obtain ⟨u, a, b, x, i, rfl⟩ := exists_cell (mt (z g) n)
    obtain ⟨j, k⟩ : ‖x‖ ≤ 1 ∧ F a b ≠ 0 := by simpa [e _ _ _ _ i, psi_ne] using n
    obtain ⟨u₁, o₁, p₁⟩ := (h₁ b).2.2 a k
    obtain ⟨u₂, o₂, p₂⟩ := (h₂ a).2.2 b k
    exact ⟨_, _, _, x, uni_mul i (uni_inv (unipotent_blockDiag o₁ o₂).1), p₁, p₂, j, by simp [blockDiag_mul_blockDiag₂, mul_assoc]⟩
  have cb : Continuous fun p : GLv v m₁ × GLv v m₂ => bl p.1 p.2 := by simp only [bl_eq_bt_zero]; exact continuous_bd rfl
  obtain ⟨ε, ε0, hε⟩ := Level.exists_subset (((c₁.prod c₂).image cb).eventually_forall_of_forall_eventually (x₀ := 1) (P := fun k c => ‖sup 0 (c * k * c⁻¹)‖ < ‖L.δ.val‖) fun c _ => by
    refine (isOpen_lt (.norm ?_) continuous_const).mem_nhds (by simp [sup_one, pos_iff_ne_zero])
    simp only [sup_eq_trace]
    exact (continuous_const.matrix_mul (Units.continuous_val.comp (by fun_prop))).matrix_trace)
  obtain ⟨d, hd⟩ := Level.exists_lt (v := v) (lt_min ε0 (norm_pos_iff.2 t0))
  have v k (i : k ∈ d.grp _) g (n : φ g ≠ 0) : φ (g * k) = φ g := by
    obtain ⟨u, a, b, x, j, ha, hb, hx, rfl⟩ := s g n
    obtain ⟨w, ⟨w₁, w₂⟩, w₃⟩ := grp_split m₁ (Kl_conj (elementaryBlock_mem_KO (i := m₁) (k := 0) (by omega) hx) i)
    obtain ⟨a', b', x', o, o'⟩ := bar_split w₃
    obtain ⟨o₁, o₂, o₃⟩ := o' d (Level.mul_mem (Level.inv_mem w₁) (Kl_conj (elementaryBlock_mem_KO (by omega) hx) i))
    have j' : Uni (bl a b * w * (bl a b)⁻¹) := uni_of_upper (upper_conj (bl_eq_bt_zero a b ▸ (blocks_blockTriangular ..).parab) w₂)
    rw [show u * (bl a b * lower x) * k = u * (bl a b * w * (bl a b)⁻¹) * (bl (a * a') (b * b') * lower (x + x')) by
      rw [add_comm x, lower_add, blockDiag_mul_blockDiag₂, mul_assoc _ (bl a' b'), ← mul_assoc (bl a' b'), ← o, lower]; group,
      e _ _ _ _ j, e _ _ _ _ (uni_mul j j'), sup_mul j j', AddChar.map_add_eq_mul, L.self.eq_one (hε d (lt_min_iff.1 hd).1 w₁ _ ⟨(a, b), ⟨ha, hb⟩, rfl⟩).le, mul_one,
      smoothOfLevel_iff.1 (h₂ _).2.1 _ (Kl_mono (lt_min_iff.1 hd).2.le o₂), show F _ b = _ from smoothOfLevel_iff.1 (h₁ b).2.1 _ (Kl_mono (lt_min_iff.1 hd).2.le o₁) a]
    simp only [norm_add_le_iff (o₃.trans d.2.2.le)]
  refine ⟨φ, mem_iff.2 ⟨fun u g i => ?_, ⟨d, fun k i g => by_contra fun j => j (v k i g fun o => j ?_)⟩,
    _, ((c₁.prod c₂).image cb).mul ((isCompact_ball 1).image continuous_lower), fun g i => ?_⟩, fun a b x => by simpa [sup_one] using e 1 a b x uni_one⟩
  · by_cases j : Small g
    · rw [z g j, z _ ((det_corner_uni i g).trans j), mul_zero]
    · obtain ⟨w, a, b, x, k, rfl⟩ := exists_cell j
      rw [← mul_assoc, e _ _ _ _ k, e _ _ _ _ (uni_mul i k), sup_mul i k, AddChar.map_add_eq_mul, mul_assoc]
  · rw [← v _ (Level.inv_mem i) (g * k) (o ▸ j), mul_inv_cancel_right]
  · obtain ⟨u, a, b, x, j, ha, hb, hx, rfl⟩ := s g i
    exact ⟨u⁻¹, uni_inv j, _, ⟨(a, b), ⟨ha, hb⟩, rfl⟩, _, ⟨x, hx, rfl⟩, by simp⟩
end ConstantTermBounds

end GeneralLinearForms.Deligne
