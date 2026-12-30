import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.FibreSteps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dictionary
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.DerivativeSpan

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Rational
open Matrix MumfordTateTateForms.LG Family

variable {K₀ : IntermediateField ℚ ℂ} {n g p l : ℕ} [Fact p.Prime]

section inertia
variable {ι : ℂ ≃+* ℂ_[p]} {τ : ℂ ≃+* ℂ}

variable (ι τ) in
def transfer : ℂ_[p] ≃+* ℂ_[p] := ι.symm.trans (τ.trans ι)

theorem transfer_apply (x : ℂ_[p]) : transfer ι τ x = ι (τ (ι.symm x)) := rfl

@[simp] theorem transfer_apply_apply (x : ℂ) : transfer ι τ (ι x) = ι (τ x) := by
  simp [transfer_apply]

theorem norm_transfer (h : Count.IsLocal ι τ) (x : ℂ_[p]) : ‖transfer ι τ x‖ = ‖x‖ := by
  simpa [transfer_apply] using h (ι.symm x)

theorem continuous_transfer (h : Count.IsLocal ι τ) : Continuous (transfer ι τ) :=
  (AddMonoidHomClass.isometry_of_norm _ (norm_transfer h)).continuous

theorem transfer_algebraMap (h : Count.IsLocal ι τ) (x : ℚ_[p]) :
    transfer ι τ (algebraMap ℚ_[p] ℂ_[p] x) = algebraMap ℚ_[p] ℂ_[p] x :=
  (Padic.denseRange_ratCast p).induction_on x
    (isClosed_eq ((continuous_transfer h).comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _))
    fun q => by simp only [map_ratCast]

theorem norm_transfer_sub_lt (h : Count.IsInertial ι τ) {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) :
    ‖transfer ι τ x - x‖ < 1 := by
  simpa [transfer_apply] using h.2 (ι.symm x) (by simpa)

theorem isCompact_integers (K : IntermediateField ℚ_[p] ℂ_[p]) [h : FiniteDimensional ℚ_[p] K] :
    IsCompact (integers K : Set ℂ_[p]) := by
  let V := Subalgebra.toSubmodule K.toSubalgebra
  have : FiniteDimensional ℚ_[p] V := h
  have := FiniteDimensional.proper ℚ_[p] V
  convert (isCompact_closedBall (0 : V) 1).image continuous_subtype_val
  ext x
  exact ⟨fun hx => ⟨⟨x, hx.1⟩, mem_closedBall_zero_iff.2 hx.2, rfl⟩,
    fun ⟨v, hv, e⟩ => e ▸ ⟨v.2, mem_closedBall_zero_iff.1 hv⟩⟩

theorem exists_norm_transfer_sub_le (h : Count.IsInertial ι τ) (K : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] K] : ∃ ρ < 1, ∀ x ∈ integers K, ‖transfer ι τ x - x‖ ≤ ρ := by
  obtain ⟨x, hx, hmax⟩ := (isCompact_integers K).exists_isMaxOn ⟨0, zero_mem _⟩
    ((continuous_transfer h.1).sub continuous_id).norm.continuousOn
  exact ⟨_, norm_transfer_sub_lt h hx.2, fun _ hy => hmax hy⟩

end inertia

theorem exists_normal {J : Type} [Finite J] (x : J → ℂ_[p]) (hx : ∀ j, IsAlgebraic ℚ_[p] (x j)) :
    ∃ K : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] K ∧ Normal ℚ_[p] K ∧ ∀ j, x j ∈ K := by
  have := Fintype.ofFinite J
  choose P hP h0 using hx
  have := IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits ((∏ j, P j).map (algebraMap ℚ_[p] ℂ_[p])))
  refine ⟨.adjoin _ ((∏ j, P j).rootSet _), Polynomial.IsSplittingField.finiteDimensional _ (∏ j, P j),
    .of_isSplittingField (∏ j, P j), fun j => IntermediateField.subset_adjoin _ _ ?_⟩
  rw [Polynomial.mem_rootSet, map_prod]
  exact ⟨Finset.prod_ne_zero_iff.2 fun j _ => hP j, Finset.prod_eq_zero (Finset.mem_univ j) (h0 j)⟩

theorem isAlgebraic_of_mem {K : IntermediateField ℚ_[p] ℂ_[p]} [FiniteDimensional ℚ_[p] K]
    {x : ℂ_[p]} (hx : x ∈ K) : IsAlgebraic ℚ_[p] x :=
  (IsAlgebraic.of_finite ℚ_[p] (⟨x, hx⟩ : K)).algHom K.val

theorem exists_normal_ge (L : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] L] :
    ∃ K ≥ L, FiniteDimensional ℚ_[p] K ∧ Normal ℚ_[p] K := by
  let b := Module.finBasis ℚ_[p] L
  obtain ⟨K, hK, hN, hb⟩ := exists_normal (fun j => (b j : ℂ_[p])) fun j => isAlgebraic_of_mem (b j).2
  refine ⟨K, fun x hx => ?_, hK, hN⟩
  change L.val ⟨x, hx⟩ ∈ K
  rw [← b.sum_repr ⟨x, hx⟩, map_sum]
  exact sum_mem fun j _ => K.smul_mem (hb j)

variable {Φ : Raw K₀ n g} {Z : LevelRing.Lin n g} {y y' : Fin n → ℂ}

theorem apply_mem_of_mem_reg (hZ : LevelRing.Std Φ Z 0) (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) (S : Subfield ℂ)
    (h₀ : ∀ x : K₀, (x : ℂ) ∈ S) (hS : ∀ β β', null (Z y) β / null (Z y) β' ∈ S) {f : Fn n}
    (hf : f ∈ Φ.Reg) : f y ∈ S := by
  obtain ⟨c, hc, hcS⟩ : ∃ c : ℂ, c ≠ 0 ∧ ∀ β, null (Z y) β / c ∈ S := by
    by_cases! h : ∃ β, null (Z y) β ≠ 0
    · exact h.elim fun β hβ => ⟨_, hβ, fun _ => hS _ _⟩
    · exact ⟨1, one_ne_zero, by simp [h]⟩
  have key {e : ℕ} {P : MvPolynomial (Quarter g) K₀} (hP : P.IsHomogeneous e) :
      MvPolynomial.aeval (LevelRing.nul (Z y)) P / c ^ e ∈ S := by
    rw [thetaNull_eq_null, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.sum_div]
    refine sum_mem fun d hd => ?_
    rw [hP.degree_eq_sum_deg_support hd, ← Finset.prod_pow_eq_pow_sum, mul_div_assoc,
      ← Finset.prod_div_distrib]
    exact mul_mem (h₀ _) (prod_mem fun β _ => div_pow _ c _ ▸ pow_mem (hcS β) _)
  obtain ⟨f', hf'⟩ := reg_lift hΦ le_rfl ⟨f, hf⟩
  obtain ⟨e, P, Q, hP, hQ, h0, h⟩ := hZ.gen f' ⟨y, hy⟩
  convert div_mem (key hP) (key hQ) using 1
  rw [div_div_div_cancel_right₀ (pow_ne_zero _ hc)]
  exact (hf' ⟨y, hy⟩).symm.trans (eq_div_of_mul_eq h0 (h ⟨y, hy⟩))

theorem exists_field {ι : ℂ →+* ℂ_[p]} {r} (G : IsGoodFibre Φ ι r y Z)
    (h : ∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β'))) :
    ∃ K : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] K ∧ Normal ℚ_[p] K ∧
      (∀ x ∈ K₀, ι x ∈ K) ∧ (∀ β β', ι (null (Z y) β / null (Z y) β') ∈ K) ∧
      ∀ f ∈ Φ.Reg, ι (f y) ∈ K := by
  have := G.std.fin
  obtain ⟨l, -, hΦ⟩ := G.fam
  let b := Module.finBasis ℚ K₀
  let j : K₀ →ₐ[ℚ] ℂ_[p] := ι.toRatAlgHom.comp K₀.val
  obtain ⟨K, hK, hN, hb⟩ := exists_normal
    (Sum.elim (fun i => j (b i)) fun β : Quarter g × Quarter g => ι (null (Z y) β.1 / null (Z y) β.2))
    (Sum.forall.2 ⟨fun i => ((IsAlgebraic.of_finite ℚ (b i)).algHom j).tower_top _, fun _ => h _ _⟩)
  have h₀ (x : K₀) : j x ∈ K := by
    rw [← b.sum_repr x, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]
    exact mul_mem (SubfieldClass.ratCast_mem K _) (hb (.inl i))
  exact ⟨K, hK, hN, fun x hx => h₀ ⟨x, hx⟩, fun β β' => hb (.inr (β, β')), fun _ =>
    apply_mem_of_mem_reg G.std hΦ G.integral.mem (K.toSubfield.comap ι) h₀
      fun β β' => hb (.inr (β, β'))⟩

theorem isAlgebraic_coordinate {ι : ℂ →+* ℂ_[p]} {r} (G : IsGoodFibre Φ ι r y Z)
    (h : ∀ β β', IsAlgebraic ℚ_[p] (ι (null (Z y) β / null (Z y) β'))) (i : Fin n) :
    IsAlgebraic ℚ_[p] (ι (Φ.y y i)) := by
  obtain ⟨K, hK, -, -, -, hf⟩ := exists_field G h
  exact isAlgebraic_of_mem (hf (Φ.y · i) (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩))))

theorem exists_mulVec_eq (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) (u : Fin g → ℂ) :
    ∃ x : Fin (g + g) → ℝ, Φ.P y *ᵥ MumfordTateTateForms.rc x = u := by
  obtain ⟨Θ, -, -, hP, -⟩ := hΦ.klein y hy
  exact hP ▸ Θ.onto u

theorem exists_periods_eq (hZ : LevelRing.Std Φ Z 0) (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) :
    ∃ A B : Matrix (Fin g) (Fin g) ℂ, Φ.P y = A * periods (Z y) ∧ periods (Z y) = B * Φ.P y := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin g) (Fin g) ℂ, Φ.P y = A * periods (Z y) := (hZ.sieg y hy).2
  have : IsUnit A := mulVec_surjective_iff_isUnit.1 fun u => by
    obtain ⟨x, hx⟩ := exists_mulVec_eq hΦ hy u
    exact ⟨periods (Z y) *ᵥ MumfordTateTateForms.rc x, by rwa [mulVec_mulVec, ← hA]⟩
  obtain ⟨B, hB⟩ := this.exists_left_inv
  exact ⟨A, B, hA, by rw [hA, ← Matrix.mul_assoc, hB, Matrix.one_mul]⟩

theorem hom_iff_isHom (hZ : LevelRing.Std Φ Z 0) (hΦ : Φ.Fam l) (hy : y ∈ Φ.T) (hy' : y' ∈ Φ.T) {φ : Mx g ℤ} :
    LevelRing.Hom Φ y y' φ ↔ IsHom (Z y) (Z y') φ := by
  obtain ⟨A, B, hA, hB⟩ := exists_periods_eq hZ hΦ hy
  obtain ⟨A', B', hA', hB'⟩ := exists_periods_eq hZ hΦ hy'
  change (∃ M : Matrix (Fin g) (Fin g) ℂ, Φ.P y' * φ.map (Int.cast : ℤ → ℂ) = M * Φ.P y) ↔ _
  refine ⟨fun ⟨M, h⟩ => ⟨B' * M * A, ?_⟩, fun ⟨M, h⟩ => ⟨A' * M * B, ?_⟩⟩
  · simp only [Matrix.mul_assoc, ← hA, ← h, hB']
  · simp only [Matrix.mul_assoc, ← hB, ← h, hA']

theorem exists_theta_eq_coord (hZ : LevelRing.Std Φ Z 0) : ∃ β : Φ.ι ≃ Quarter g, ∀ y ∈ Φ.T, ∀ x,
    ∃ c : ℂ, c ≠ 0 ∧ ∀ i, Φ.θ i y (Φ.P y *ᵥ MumfordTateTateForms.rc x) = c * coord (Z y) x (β i) := by
  obtain ⟨β, h⟩ := hZ.th
  refine ⟨β, fun y hy x => ?_⟩
  obtain ⟨ν, hν, h⟩ := h y hy
  simp only [Raw.Ψ, add_zero, x0_eq_coord] at h
  exact ⟨_, mul_ne_zero (inv_ne_zero (Complex.exp_ne_zero _)) hν, fun i =>
    ((eq_inv_mul_iff_mul_eq₀ (Complex.exp_ne_zero _)).2 (h i x)).trans (mul_assoc _ _ _).symm⟩

end MainClauses.AnabelianReciprocity.ProP.Comparison.Rational
