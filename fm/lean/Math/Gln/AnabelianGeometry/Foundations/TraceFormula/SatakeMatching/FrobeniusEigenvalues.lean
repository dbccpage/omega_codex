import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.GoodPoints
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands
open HE HR
theorem exists_eventually_constant_index (cl : Cls4) {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (io : F →+* ℂ) {N M N' : ℕ} (D : Fin N' → ℕ) (be : (i : Fin N') → Fin (D i) → Fˣ)
    (B : Multiset F) (κ γ : Fin M → F) (ka : Fin N → Fˣ) (om : Fin N → Fin N') (c : Fin N → ℕ) (e : ℕ) (o : ℕ → Fin N) (m : ℕ → Fin M) (t₀ : ℕ)
    (hD : ∀ i, 2 ≤ D i) (hκ : ∀ i, ‖io (κ i)‖ = 1 ∧ γ i ≠ 0)
    (hr : ∀ u : (i : Fin N') → Fin (D i) → ℤ, (∑ i, ∑ a, |u i a|) ≤ 4 → u ≠ 0 → ¬ IsOfFinOrder (∏ i, ∏ a, be i a ^ u i a))
    (hc : ∀ i, 1 ≤ c i ∧ (c i).Coprime e) (hom : ∀ i i', c i = 1 → om i = om i' → i = i')
    (H : ∀ t, t₀ ≤ t → c (o t) ∣ e * t ∧ (B.map (· ^ t)).sum = κ (m t) * γ (m t) ^ t * ∑ a, ((ka (o t) : F) * be (om (o t)) a) ^ t) :
    ∃ (i : Fin N) (s : Fin M) (t₁ : ℕ), c i = 1 ∧ IsOfFinOrder (κ s) ∧ ∀ t, t₁ ≤ t → o t = i ∧ κ (m t) * γ (m t) ^ t = (κ s * γ s) ^ t := by
  obtain ⟨i', s', t₁, -, h1⟩ := cl F io N' (M * N) D be B (fun q => κ (finProdFinEquiv.symm q).1) (fun q => γ (finProdFinEquiv.symm q).1 * ka (finProdFinEquiv.symm q).2)
    (fun t => om (o t)) (fun t => finProdFinEquiv (m t, o t)) t₀ hD (fun q => ⟨(hκ _).1, mul_ne_zero (hκ _).2 (Units.ne_zero _)⟩) hr fun t ht => by
      rw [(H t ht).2]; simp only [Equiv.symm_apply_apply, mul_pow, ← Finset.mul_sum]; ring
  have p1 : 1 ≤ ∏ i, c i := Finset.one_le_prod' fun i _ => (hc i).1
  set t' := (t₀ + t₁) * ∏ i, c i + 1 with ht'
  have c1 : c (o t') = 1 := by
    have := (hc _).2.dvd_of_dvd_mul_left (H t' (by nlinarith)).1
    exact Nat.dvd_one.1 ((Nat.dvd_add_right (Dvd.dvd.mul_left (Finset.dvd_prod_of_mem c (Finset.mem_univ (o t'))) (t₀ + t₁))).1 this)
  have h2 : ∀ t, t₁ ≤ t → o t = o t' := fun t ht => (hom _ _ c1 ((h1 t' (by nlinarith)).1.trans (h1 t ht).1.symm)).symm
  obtain ⟨i₂, s, t₂, f, h3⟩ := cl F io N' M D be B κ (fun q => γ q * ka (o t')) (fun _ => om (o t')) m (t₀ + t₁) hD
    (fun q => ⟨(hκ _).1, mul_ne_zero (hκ _).2 (Units.ne_zero _)⟩) hr fun t ht => by
      rw [(H t (by omega)).2, h2 t (by omega)]; simp only [mul_pow, ← Finset.mul_sum]; ring
  refine ⟨o t', s, t₁ + t₂, c1, f, fun t ht => ⟨h2 t (by omega), ?_⟩⟩
  have := (h3 t (by omega)).2
  simp only [mul_pow, ← mul_assoc] at this
  rw [mul_pow]
  exact mul_right_cancel₀ (pow_ne_zero _ (Units.ne_zero _)) this
variable {K : Type} [Field K] {C : CoordinateChart K} {S : ValuationSubringSet K} {l : ℕ} [Fact l.Prime]
theorem norm_det_rep_eq_one (R : Sys C l S) (g : ConstantExtensionFixingSubgroup C R.c) : ‖(R.ρ g).val.det‖ = 1 := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  have hc : IsClosed (ConstantExtensionFixingSubgroup C R.c : Set (GK K)) := by
    have : (ConstantExtensionFixingSubgroup C R.c : Set (GK K)) = ⋂ x ∈ {x | Fx C R.c x}, (MulAction.stabilizer (GK K) x : Set (GK K)) := by
      ext g; simp [ConstantExtensionFixingSubgroup, mem_fixingSubgroup_iff]
    rw [this]
    exact isClosed_biInter fun x _ => Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral x)
  have : CompactSpace (ConstantExtensionFixingSubgroup C R.c) := isCompact_iff_compactSpace.1 hc.isCompact
  have ct : Continuous fun g => ‖(R.ρ g).val.det‖ := (continuous_matrix R.cont).matrix_det.norm
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty ct.continuousOn
  have mu : ∀ a b, ‖(R.ρ (a * b)).val.det‖ = ‖(R.ρ a).val.det‖ * ‖(R.ρ b).val.det‖ := fun a b => by simp
  have on : ‖(R.ρ 1).val.det‖ = 1 := by simp
  have x1 : 1 ≤ ‖(R.ρ x).val.det‖ := on ▸ hx (Set.mem_univ 1)
  have le : ∀ a, ‖(R.ρ a).val.det‖ ≤ 1 := fun a => by
    have : ‖(R.ρ (a * x)).val.det‖ ≤ _ := hx (Set.mem_univ (a * x))
    rw [mu] at this; nlinarith
  have := mu g g⁻¹
  rw [mul_inv_cancel, on] at this
  nlinarith [le g, le g⁻¹, norm_nonneg (R.ρ g).val.det]
theorem norm_prod_charpoly_roots_eq_one (R : Sys C l S) (g : ConstantExtensionFixingSubgroup C R.c) : ‖(R.ρ g).val.charpoly.roots.prod‖ = 1 := by
  rw [← Matrix.det_eq_prod_roots_charpoly, norm_det_rep_eq_one]
theorem norm_prod_ev_eq_one (R : Sys C l S) (n z) : ‖(R.ev n z).prod‖ = 1 := by
  unfold Sys.ev; split_ifs
  · exact norm_prod_charpoly_roots_eq_one _ _
  · simp
theorem zero_not_mem_sat {ka : Type} [Field ka] [Algebra ka K] (R : Sys C l S) (V) : 0 ∉ R.sat ka V := by
  rw [← Multiset.prod_eq_zero_iff, ← norm_eq_zero]
  unfold Sys.sat; split_ifs
  · rw [norm_prod_charpoly_roots_eq_one]; simp
  · simp
end PadicSections.G.FunctionFieldLanglands
