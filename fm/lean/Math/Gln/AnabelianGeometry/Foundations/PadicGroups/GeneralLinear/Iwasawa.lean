import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.ElementaryMatrices
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

def submatrixPermGL (g : GL (Fin k) K) (σ τ : Equiv.Perm (Fin k)) : GL (Fin k) K :=
  ⟨g.val.submatrix σ τ, g⁻¹.val.submatrix τ σ,
    by rw [submatrix_mul_equiv, ← Units.val_mul, mul_inv_cancel, Units.val_one, submatrix_one_equiv],
    by rw [submatrix_mul_equiv, ← Units.val_mul, inv_mul_cancel, Units.val_one, submatrix_one_equiv]⟩
theorem submatrixPermGL_val_apply (g : GL (Fin k) K) (σ τ : Equiv.Perm (Fin k)) (a b) : (submatrixPermGL g σ τ).val a b = g.val (σ a) (τ b) := rfl
theorem submatrixPermGL_mul (g h : GL (Fin k) K) (σ τ ρ : Equiv.Perm (Fin k)) : submatrixPermGL g σ τ * submatrixPermGL h τ ρ = submatrixPermGL (g * h) σ ρ :=
  Units.ext (submatrix_mul_equiv _ _ _ _ _)
theorem submatrixPermGL_one_mem_Kg (σ τ : Equiv.Perm (Fin k)) : submatrixPermGL 1 σ τ ∈ IntegralGeneralLinearSubgroup O k :=
  mem_integralGeneralLinearSubgroup_of_integral_inv (fun _ _ => one_apply_mem_valuationSubring _ _) fun _ _ => one_apply_mem_valuationSubring _ _
theorem mul_submatrixPermGL_one (g : GL (Fin k) K) (τ : Equiv.Perm (Fin k)) : g * submatrixPermGL 1 1 τ = submatrixPermGL g 1 τ := by
  exact (submatrixPermGL_mul g 1 1 1 τ).trans (by rw [mul_one])
theorem submatrixPermGL_one_mul_mul (g : GL (Fin k) K) (σ τ : Equiv.Perm (Fin k)) : submatrixPermGL 1 σ 1 * g * submatrixPermGL 1 1 τ = submatrixPermGL g σ τ := by
  rw [mul_assoc, mul_submatrixPermGL_one, submatrixPermGL_mul, one_mul]
private theorem dv {x y : K} (h : O.valuation x ≤ O.valuation y) : -x / y ∈ O ∧ x + y * (-x / y) = 0 := by
  by_cases e : y = 0
  · subst e
    have : x = 0 := by simpa using h
    simp [this]
  · refine ⟨?_, by field_simp; ring⟩
    rw [← O.valuation_le_one_iff, map_div₀, Valuation.map_neg]
    exact div_le_one_of_le₀ h zero_le
private theorem exists_integral_column_operation₂ (g : GL (Fin k) K) (r : Fin k) (h : ∀ b < r, O.valuation (g.val r b) ≤ O.valuation (g.val r r)) :
    ∃ u ∈ IntegralGeneralLinearSubgroup O k, ∀ a b, (g * u).val a b = g.val a b + g.val a r * (if b < r then -g.val r b / g.val r r else 0) := by
  refine ⟨oneAddSqZeroUnit (vecMulVec (Pi.single r 1) fun b => if b < r then -g.val r b / g.val r r else 0) (vecMulVec_mul_self_eq_zero (by simp)),
    oneAddSqZeroUnit_mem_maximalCompact _ _ fun a b => ?_, fun a b => ?_⟩
  · rw [vecMulVec_apply, Pi.single_apply]
    split_ifs with h1 h2 <;> simp
    exact (dv (h b h2)).1
  · rw [Units.val_mul, oneAddSqZeroUnit_val, mul_add, mul_one, mul_vecMulVec, Matrix.add_apply, vecMulVec_apply]; simp
private theorem exists_integral_row_operation (g : GL (Fin k) K) (r : Fin k) (h : ∀ a < r, O.valuation (g.val a r) ≤ O.valuation (g.val r r)) :
    ∃ u ∈ IntegralGeneralLinearSubgroup O k, ∀ a b, (u * g).val a b = g.val a b + g.val r b * (if a < r then -g.val a r / g.val r r else 0) := by
  refine ⟨oneAddSqZeroUnit (vecMulVec (fun a => if a < r then -g.val a r / g.val r r else 0) (Pi.single r 1)) (vecMulVec_mul_self_eq_zero (by simp)),
    oneAddSqZeroUnit_mem_maximalCompact _ _ fun a b => ?_, fun a b => ?_⟩
  · rw [vecMulVec_apply, Pi.single_apply]
    split_ifs with h1 h2 <;> simp
    exact (dv (h a h1)).1
  · rw [Units.val_mul, oneAddSqZeroUnit_val, add_mul, one_mul, vecMulVec_mul, Matrix.add_apply, vecMulVec_apply, mul_comm]; simp
private theorem swap_apply_le {c r b : Fin k} (h : c ≤ r) (h' : b ≤ r) : Equiv.swap c r b ≤ r := by
  rw [Equiv.swap_apply_def]; split_ifs <;> omega
private theorem swap_apply_of_gt {c r b : Fin k} (h : c ≤ r) (h' : r < b) : Equiv.swap c r b = b := by
  rw [Equiv.swap_apply_def]; split_ifs <;> omega
private theorem tri (r : ℕ) : ∀ g : GL (Fin k) K, (∀ a b : Fin k, r ≤ a → b < a → g.val a b = 0) →
    ∃ h ∈ IntegralGeneralLinearSubgroup O k, (g * h).val.BlockTriangular id := by
  induction r with
  | zero => exact fun g h => ⟨1, one_mem _, fun a b l => by rw [mul_one]; exact h a b (Nat.zero_le _) l⟩
  | succ r ih =>
    intro g h
    by_cases hr : r < k
    swap
    · exact ih g fun a b l => by omega
    obtain ⟨ρ, rfl⟩ : ∃ ρ : Fin k, ρ.val = r := ⟨⟨r, hr⟩, rfl⟩
    obtain ⟨c, hc, hm⟩ := Finset.exists_max_image (Finset.Iic ρ) (fun c => O.valuation (g.val ρ c)) ⟨ρ, by simp⟩
    simp only [Finset.mem_Iic] at hc hm
    set g1 := submatrixPermGL g 1 (Equiv.swap c ρ) with e1
    have h1 : ∀ b < ρ, O.valuation (g1.val ρ b) ≤ O.valuation (g1.val ρ ρ) := fun b l => by
      simpa [e1, submatrixPermGL_val_apply] using hm _ (swap_apply_le hc l.le)
    have h2 : ∀ a b, ρ < a → b < a → g1.val a b = 0 := fun a b l l' => by
      refine h a _ l ?_
      rcases le_or_gt b ρ with t | t
      · exact (swap_apply_le hc t).trans_lt l
      · rwa [swap_apply_of_gt hc t]
    obtain ⟨u, hu, e⟩ := exists_integral_column_operation₂ g1 ρ h1
    obtain ⟨w, hw, t⟩ := ih (g1 * u) fun a b l l' => by
      rw [e]
      rcases (show ρ ≤ a from l).eq_or_lt with rfl | l
      · rw [if_pos l', (dv (h1 b l')).2]
      · rw [h2 a b l l', h2 a ρ l l]; simp
    exact ⟨_, mul_mem (submatrixPermGL_one_mem_Kg 1 (Equiv.swap c ρ)) (mul_mem hu hw), by rwa [← mul_assoc, ← mul_assoc, mul_submatrixPermGL_one]⟩
private theorem exists_integral_diagonalization (r : ℕ) : ∀ g : GL (Fin k) K, (∀ a b : Fin k, r ≤ a ∨ r ≤ b → a ≠ b → g.val a b = 0) →
    ∃ h ∈ IntegralGeneralLinearSubgroup O k, ∃ h' ∈ IntegralGeneralLinearSubgroup O k, ∀ a b, a ≠ b → (h * g * h').val a b = 0 := by
  induction r with
  | zero => exact fun g h => ⟨1, one_mem _, 1, one_mem _, fun a b l => by rw [mul_one, one_mul]; exact h a b (by simp) l⟩
  | succ r ih =>
    intro g h
    by_cases hr : r < k
    swap
    · exact ih g fun a b l => by omega
    obtain ⟨ρ, rfl⟩ : ∃ ρ : Fin k, ρ.val = r := ⟨⟨r, hr⟩, rfl⟩
    obtain ⟨⟨c, d⟩, hc, hm⟩ := Finset.exists_max_image (Finset.Iic ρ ×ˢ Finset.Iic ρ)
      (fun c => O.valuation (g.val c.1 c.2)) ⟨(ρ, ρ), by simp⟩
    simp only [Finset.mem_Iic, Finset.mem_product, Prod.forall] at hc hm
    set g1 := submatrixPermGL g (Equiv.swap c ρ) (Equiv.swap d ρ) with e1
    have h1 : ∀ a ≤ ρ, ∀ b ≤ ρ, O.valuation (g1.val a b) ≤ O.valuation (g1.val ρ ρ) := fun a l b l' => by
      simpa [e1, submatrixPermGL_val_apply] using hm _ _ ⟨swap_apply_le hc.1 l, swap_apply_le hc.2 l'⟩
    have h2 : ∀ a b, ρ < a ∨ ρ < b → a ≠ b → g1.val a b = 0 := fun a b l l' => by
      have p1 := swap_apply_le (b := a) hc.1
      have p2 := swap_apply_of_gt (b := a) hc.1
      have p3 := swap_apply_le (b := b) hc.2
      have p4 := swap_apply_of_gt (b := b) hc.2
      refine h _ _ ?_ ?_ <;> omega
    obtain ⟨u, hu, e⟩ := exists_integral_column_operation₂ g1 ρ fun b l => h1 ρ le_rfl b l.le
    have e2 : ∀ a, (g1 * u).val a ρ = g1.val a ρ := fun a => by simp [e, -Units.val_mul]
    have e3 : ∀ a b, ρ ≤ a ∨ ρ < b → a ≠ b → (g1 * u).val a b = 0 := fun a b l l' => by
      rw [e]
      split_ifs with t
      · rcases (show ρ ≤ a by omega).eq_or_lt with rfl | l
        · exact (dv (h1 _ le_rfl b t.le)).2
        · rw [h2 a b (.inl l) l', h2 a ρ (.inl l) l.ne']; simp
      · rw [h2 a b (by omega) l']; simp
    obtain ⟨u', hu', e'⟩ := exists_integral_row_operation (g1 * u) ρ fun a l => by rw [e2, e2]; exact h1 a l.le ρ le_rfl
    obtain ⟨w, hw, w', hw', t⟩ := ih (u' * (g1 * u)) fun a b l l' => by
      rw [e']
      split_ifs with t
      · rcases (show ρ ≤ b by omega).eq_or_lt with rfl | l
        · rw [e2, e2]; exact (dv (h1 a t.le _ le_rfl)).2
        · rw [e3 a b (.inr l) l', e3 ρ b (.inr l) l.ne]; simp
      · rw [e3 a b (by omega) l']; simp
    refine ⟨_, mul_mem hw (mul_mem hu' (submatrixPermGL_one_mem_Kg (Equiv.swap c ρ) 1)), _,
      mul_mem (submatrixPermGL_one_mem_Kg 1 (Equiv.swap d ρ)) (mul_mem hu hw'), ?_⟩
    rw [e1, ← submatrixPermGL_one_mul_mul] at t
    simpa only [mul_assoc] using t
private theorem dg (F : Fr O π ψ) (g : GL (Fin k) K) (t : g.val.BlockTriangular id) :
    ∃ a, ∃ h ∈ IntegralGeneralLinearSubgroup O k, (pw π a * h).val = diagonal fun i => g.val i i := by
  have h0 : ∀ i, g.val i i ≠ 0 := by
    have := g.det_ne_zero
    rw [det_of_upperTriangular t] at this
    exact fun i => Finset.prod_ne_zero_iff.1 this i (Finset.mem_univ _)
  choose a ha using fun i => F.2.2.1 _ (h0 i)
  have hv : ∀ i, O.valuation (g.val i i / π ^ a i) = 1 := fun i => by
    rw [map_div₀, ha, map_zpow₀, div_self (zpow_ne_zero _ valuation_uniformizer_ne_zero₃)]
  refine ⟨a, GeneralLinearGroup.mkOfDetNeZero (diagonal fun i => g.val i i / π ^ a i) ?_, mem_Kg_of_int_of_valuation_det (fun i j => ?_) ?_, ?_⟩
  · rw [det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => by simp [h0, zpow_ne_zero]
  · change diagonal _ i j ∈ O
    rw [diagonal_apply]; split_ifs
    exacts [(O.valuation_le_one_iff _).1 (hv i).le, zero_mem _]
  · change O.valuation (det (diagonal _)) = 1
    rw [det_diagonal, map_prod]; simp only [hv, Finset.prod_const_one]
  · change diagonal _ * diagonal _ = _
    rw [diagonal_mul_diagonal]; congr 1; funext i
    exact mul_div_cancel₀ _ (zpow_ne_zero _ π.ne_zero)
theorem iwasawa_holds : IwasawaCartanDecomposition := by
  intro K _ O π Om _ ψ k F g
  constructor
  · obtain ⟨h, hh, t⟩ := tri (O := O) k g fun a b l => by omega
    obtain ⟨a, u, hu, e⟩ := dg F _ t
    have t' : (pw π a * u).val.BlockTriangular id := e ▸ blockTriangular_diagonal _
    refine ⟨g * h * (pw π a * u)⁻¹, a, u * h⁻¹, mul_mem hu (inv_mem hh), upperUnitriangular_iff_blockTriangular.2 ⟨t.mul (blockTriangular_inv_of_blockTriangular₂ t'), fun i => ?_⟩, by group⟩
    have := blockTriangular_mul_apply_diag₂ t' (blockTriangular_inv_of_blockTriangular₂ t') i
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_apply_eq, e, diagonal_apply_eq] at this
    rw [Units.val_mul, blockTriangular_mul_apply_diag₂ t (blockTriangular_inv_of_blockTriangular₂ t'), this]
  · obtain ⟨h, hh, h', hh', t⟩ := exists_integral_diagonalization (O := O) k g fun a b l => by omega
    obtain ⟨a, u, hu, e⟩ := dg F (h * g * h') fun a b l => t a b (ne_of_gt l)
    have e' : pw π a * u = h * g * h' := Units.ext (by
      rw [e]; ext i j; rw [diagonal_apply]; split_ifs with q
      exacts [q ▸ rfl, (t i j q).symm])
    let σ := Tuple.sort (-a)
    have e2 : pw π (a ∘ σ) = submatrixPermGL (pw π a) σ σ := Units.ext (submatrix_diagonal_equiv (fun i => (π : K) ^ a i) σ).symm
    refine ⟨a ∘ σ, _, mul_mem (inv_mem hh) (inv_mem (submatrixPermGL_one_mem_Kg σ 1)), _,
      mul_mem (inv_mem (submatrixPermGL_one_mem_Kg 1 σ)) (mul_mem hu (inv_mem hh')), fun i j l => ?_, ?_⟩
    · simpa using Tuple.monotone_sort (-a) l
    · rw [e2, ← submatrixPermGL_one_mul_mul (pw π a), eq_mul_inv_of_mul_eq e']; group
end PadicSections.G.FunctionFieldLanglands.Lo
