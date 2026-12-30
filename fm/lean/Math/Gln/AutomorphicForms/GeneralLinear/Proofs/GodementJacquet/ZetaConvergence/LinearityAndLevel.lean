import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ZetaConvergence.BoundedFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RapidlyDecreasingZetaIntegrals
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem hasModerateGrowthOfOrder_zero_mul_right {e : G k n → ℂ} (h : HasModerateGrowthOfOrder 0 e) (y : G k n) : HasModerateGrowthOfOrder 0 fun g => e (g * y) :=
  ⟨h.1.comp (continuous_mul_const y), h.2.choose, fun g => by simpa using h.2.choose_spec (g * y)⟩

theorem hasModerateGrowthOfOrder_zero_zero : HasModerateGrowthOfOrder 0 (0 : G k n → ℂ) := ⟨continuous_const, 0, fun g => by simp⟩

theorem hasModerateGrowthOfOrder_zero_smul_add {e e' : G k n → ℂ} (c : ℂ) (h : HasModerateGrowthOfOrder 0 e) (h' : HasModerateGrowthOfOrder 0 e') : HasModerateGrowthOfOrder 0 (c • e + e') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨(h.1.const_smul c).add h'.1, ‖c‖ * C + C', fun g => ?_⟩
  have h1 := hC g
  have h2 := hC' g
  simp only [pow_zero, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  calc ‖c * e g + e' g‖ ≤ ‖c‖ * ‖e g‖ + ‖e' g‖ := (norm_add_le _ _).trans (by rw [norm_mul])
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2

theorem hasModerateGrowthOfOrder_zero_sum_smul {X : Type} (t : Finset X) (c : X → ℂ) (F : X → G k n → ℂ) (hF : ∀ r, HasModerateGrowthOfOrder 0 (F r)) :
    HasModerateGrowthOfOrder 0 (∑ r ∈ t, c r • F r) := by
  induction t using Finset.induction_on with
  | empty => simpa using hasModerateGrowthOfOrder_zero_zero
  | insert a t ha ih => rw [Finset.sum_insert ha]; exact hasModerateGrowthOfOrder_zero_smul_add _ (hF a) ih

theorem bounded_of_MG_zero {e : G k n → ℂ} (h : HasModerateGrowthOfOrder 0 e) : ∃ C, ∀ g, ‖e g‖ ≤ C := ⟨h.2.choose, fun g => by simpa using h.2.choose_spec g⟩

theorem infinitePart_eq_one_of_near_zero₂ {S : Set (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem levelModulus_mul₂ {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by simp [h.1, h'.1], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, one_mul]

theorem near_mono {S : Set (Pl k)} {M M' : (Ad k)ˣ} {y : G k n} (h : Near S 0 M y)
    (hM : ∀ v, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : Near S 0 M' y :=
  ⟨h.1, h.2.1, fun v => ⟨(h.2.2 v).1, fun a b => ((h.2.2 v).2 a b).trans (hM v)⟩⟩

theorem transposeInv_one₄ {R : Type} [CommRing R] (hwl : InverseTransposeLongWeylRules) : transposeInverse₃ (1 : GL (Fin n) R) = 1 := by
  have := ((hwl R n).1 1 1).1
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem orbit_finite (hcos : St_cos) {v : Pl k} {i : ℕ} (hi : i ≤ n) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) :
    (MulAction.orbit (KO v n) ((blockScalarDiagonal i ϖ : GL (Fin n) (v.adicCompletion k)) : _ ⧸ KO v n)).Finite := by
  obtain ⟨U, _, hU2⟩ := hcos k v n i ϖ hϖ hi
  rw [← hU2.image_eq]
  apply Set.Finite.image
  apply Set.Finite.subset ((Set.finite_univ (α := Finset (Fin n))).prod
      (Set.finite_iUnion (fun I : Finset (Fin n) => (U I).finite_toSet)))
  rintro ⟨I, u⟩ ⟨_, hu⟩
  exact ⟨Set.mem_univ _, Set.mem_iUnion.2 ⟨I, hu⟩⟩
end

section
variable {k : Type} [Field k] [NumberField k] {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
  {μ : Measure K} {Kp : ∀ n, Subgroup (GL (Fin n) K)} {Ts : ∀ n, Set (Mx n K → ℂ)} {ι : K →ₙ+* Ad k} {π : Ad k →+* K}
  {S : Finset (Pl k)} {n : ℕ}

def ZetaLinearInForm (μ : Measure K) (j : GL (Fin n) K →* G k n) (Ψ : Mx n K → ℂ) (s : ℂ) : Prop := ∀ Φ, HasModerateGrowthOfOrder 0 Φ → ∀ (c : ℂ) Φ', HasModerateGrowthOfOrder 0 Φ' →
  LocalGodementJacquetZeta μ j Ψ (c • Φ + Φ') s = c • LocalGodementJacquetZeta μ j Ψ Φ s + LocalGodementJacquetZeta μ j Ψ Φ' s

theorem lin_sum {j : GL (Fin n) K →* G k n} {Ψ : Mx n K → ℂ} {s : ℂ} (h : ZetaLinearInForm μ j Ψ s) {X : Type} (t : Finset X) (c : X → ℂ)
    (F : X → G k n → ℂ) (hF : ∀ r, HasModerateGrowthOfOrder 0 (F r)) : LocalGodementJacquetZeta μ j Ψ (∑ r ∈ t, c r • F r) s = ∑ r ∈ t, c r • LocalGodementJacquetZeta μ j Ψ (F r) s := by
  induction t using Finset.induction_on with
  | empty => simpa using localGodementJacquetZeta_zero₂ j Ψ s
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h _ (hF a) _ _ (hasModerateGrowthOfOrder_zero_sum_smul t c F hF), ih]

theorem localGodementJacquetZeta_mul_left_of_eigen (j : GL (Fin n) K →* G k n) (Ψ : Mx n K → ℂ) (Φ : G k n → ℂ) (s : ℂ) (a : G k n) (c : ℂ)
    (h : ∀ g, Φ (a * g) = c * Φ g) (g : G k n) : LocalGodementJacquetZeta μ j Ψ Φ s (a * g) = c * LocalGodementJacquetZeta μ j Ψ Φ s g := by
  unfold LocalGodementJacquetZeta
  rw [← integral_const_mul]
  congr 1
  funext x
  by_cases hx : IsUnit (of x)
  · simp only [dif_pos hx]
    rw [mul_assoc a, h]
    ring
  · simp only [dif_neg hx]
    ring

theorem comm (hG : Gl Kp Ts ι π S) (y : G k n) (hy : GeneralLinearGroup.map π y = 1) (x : GL (Fin n) K) :
    y * emb ι x = emb ι x * y := (hG.pr.2 n x).2.2.2 y hy

theorem tr (hlin : St_lin) (hL : Lc μ Kp Ts) (hG : Gl Kp Ts ι π S) (κ : GL (Fin n) K) (hκ : κ ∈ Kp n) (y : G k n)
    (hy : GeneralLinearGroup.map π y = 1) (Ψ : Mx n K → ℂ) (Φ : G k n → ℂ) (s : ℂ) (g : G k n) :
    LocalGodementJacquetZeta μ (emb ι) Ψ Φ s (g * (emb ι κ * y)) = LocalGodementJacquetZeta μ (emb ι) (lt κ⁻¹ Ψ) (fun h => Φ (h * y)) s g := by
  have h1 := ((hL.cpt n).2 κ hκ).2.1
  rw [← mul_assoc, ← ZetaRelationTranslation.localGodementJacquetZeta_mul_right_of_commute μ _ _ _ _ _ _ (comm hG y hy), ← ZetaRelationTranslation.localGodementJacquetZeta_lt_inv μ _ _ _ _ _ κ h1 (map_one_of hlin hL κ h1)]

theorem lev_Z (hwl : InverseTransposeLongWeylRules) (hlin : St_lin) (hL : Lc μ Kp Ts) (hG : Gl Kp Ts ι π S) (e : G k n → ℂ)
    (he : ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M e) (Ψ : Mx n K → ℂ) (hΨ : Ψ ∈ Ts n) (s : ℂ) :
    ∃ M, IsModulus₂ Set.univ M ∧ Lev Set.univ M (LocalGodementJacquetZeta μ (emb ι) Ψ e s) := by
  obtain ⟨M₁, hM₁, he⟩ := he
  obtain ⟨M₂, hM₂, hfix⟩ := (hG.lev n).1 Ψ hΨ
  refine ⟨M₁ * M₂, levelModulus_mul₂ hM₁ hM₂, fun y g hy => ?_⟩
  have hy' := (hG.lev n).2 _ y hy
  have hK : InAdelicMaximalCompact y := ⟨by rw [infinitePart_eq_one_of_near_zero₂ hy, transposeInv_one₄ hwl], fun v => (hy.2.2 v).1⟩
  have hκ := (hG.kk n).2 y hK
  have h1 : GeneralLinearGroup.map π ((emb ι (GeneralLinearGroup.map π y))⁻¹ * y) = 1 := by
    rw [map_mul, map_inv, (hG.pr.2 n _).1, inv_mul_cancel]
  have e1 : y = emb ι (GeneralLinearGroup.map π y) * ((emb ι (GeneralLinearGroup.map π y))⁻¹ * y) := by rw [mul_inv_cancel_left]
  have n1 : Near Set.univ 0 M₁ ((emb ι (GeneralLinearGroup.map π y))⁻¹ * y) := near_mono hy' fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hM₂.2.1 v)
  have n2 : Near Set.univ 0 M₂ y := near_mono hy fun v => by
    rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hM₁.2.1 v)
  conv_lhs => rw [e1]
  rw [tr hlin hL hG _ hκ _ h1, hfix y n2]
  congr 1
  funext h
  exact he _ h n1
end

end GeneralLinearForms.GodementJacquet.RapidlyDecreasingZetaIntegrals
