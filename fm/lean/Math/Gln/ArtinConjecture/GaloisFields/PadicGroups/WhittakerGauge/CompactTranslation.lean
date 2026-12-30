import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertMean
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaugeRightTranslation
open SymplecticTransfer AdelicSymplecticBasics

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem maximalCompact_eq_integralGL₅ (m : ℕ) : RamanujanSelberg.KO x.v m = IntegralGLSubgroup x.v (Fin m) := by
  ext g
  rw [mem_integralGLSubgroup]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨fun i j => (mem_int_iff _).1 (h.val i j).2, fun i j => ?_⟩
    rw [← map_inv]
    exact (mem_int_iff _).1 ((h⁻¹).val i j).2
  · rintro ⟨a, b⟩
    let A : Matrix (Fin m) (Fin m) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨g.val i j, (mem_int_iff _).2 (a i j)⟩
    let B : Matrix (Fin m) (Fin m) (x.v.adicCompletionIntegers x.F) :=
      of fun i j => ⟨(g⁻¹).val i j, (mem_int_iff _).2 (b i j)⟩
    have hA : A.map (x.v.adicCompletionIntegers x.F).subtype = g.val := rfl
    have hB : B.map (x.v.adicCompletionIntegers x.F).subtype = (g⁻¹).val := rfl
    have inj : Function.Injective fun M : Matrix (Fin m) (Fin m) (x.v.adicCompletionIntegers x.F) =>
        M.map (x.v.adicCompletionIntegers x.F).subtype := Matrix.map_injective Subtype.val_injective
    refine ⟨⟨A, B, inj ?_, inj ?_⟩, Units.ext rfl⟩
    · show (A * B).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    · show (B * A).map _ = (1 : Matrix _ _ _).map _
      rw [Matrix.map_mul, hA, hB, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)]

theorem ev_val (W : x.G n → ℂ) (g : x.G n) : LocalCorrespondence.ev W g.val = W g := by
  have d : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  rw [LocalCorrespondence.ev, dif_pos d]; congr 1; exact Units.ext rfl

theorem norm_pi (D : LocalCorrespondence.Ms x) : ‖D.ϖ.val‖ = (qv x.v)⁻¹ := by
  have := norm_of_val x.v D.unif
  simpa using this

theorem exists_unit_diagonal_uniformiser_eq (D : LocalCorrespondence.Ms x) (a : Fin n → ℤ) : ∃ u : Fin n → (Fv x.F x.v)ˣ, (∀ i, ‖(u i).val‖ = 1) ∧
    (diagonal fun i => (D.ϖ ^ a i).val) = (tμ n x.v a * dg u).val := by
  refine ⟨fun i => (unif x.v ^ a i)⁻¹ * D.ϖ ^ a i, fun i => ?_, ?_⟩
  · rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, norm_unif_zpow,
      Units.val_zpow_eq_zpow_val, norm_zpow, norm_pi, _root_.inv_zpow']
    exact inv_mul_cancel₀ (zpow_pos (residueCard_pos₃ x.v) _).ne'
  · rw [tμ, ← diagonalGL_mul₂]
    show _ = diagonal _
    congr 1; funext i
    simp

def DiagonalUniformiserPower (D : LocalCorrespondence.Ms x) (μ : Fin n → ℤ) : x.G n := dg fun i => D.ϖ ^ μ i

theorem diagonalUniformiserPower_val (D : LocalCorrespondence.Ms x) (μ : Fin n → ℤ) :
    (DiagonalUniformiserPower D μ).val = diagonal fun i => (D.ϖ ^ μ i).val := rfl

theorem diagonalUniformiserPower_add (D : LocalCorrespondence.Ms x) (μ μ' : Fin n → ℤ) : DiagonalUniformiserPower D (μ + μ') = DiagonalUniformiserPower D μ * DiagonalUniformiserPower D μ' := by
  rw [DiagonalUniformiserPower, DiagonalUniformiserPower, DiagonalUniformiserPower, ← diagonalGL_mul₂]; congr 1; funext i; exact zpow_add _ _ _

theorem exists_iwasawa_decomposition_diagonal (D : LocalCorrespondence.Ms x) (g : x.G n) : ∃ (u : x.G n) (μ : Fin n → ℤ), ∃ k ∈ IntegralGLSubgroup x.v (Fin n),
    UniT u ∧ g = u * DiagonalUniformiserPower D μ * k := by
  obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
  obtain ⟨w, hw, e⟩ := exists_unit_diagonal_uniformiser_eq D μ
  have e2 : DiagonalUniformiserPower D μ = tμ n x.v μ * dg w := Units.ext e
  refine ⟨u, μ, (dg w)⁻¹ * k, mul_mem (inv_mem (diagonal_mem_integralGL_iff.2 hw)) hk, hu, ?_⟩
  rw [e2]; group

theorem mul_le_bound {A M : Matrix (Fin n) (Fin n) x.K} {B : ℝ} (h0 : 0 ≤ B)
    (hA : ∀ i j, ‖A i j‖ ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ 1) (i j : Fin n) :
    ‖(A * M) i j‖ ≤ B ∧ ‖(M * A) i j‖ ≤ B := by
  constructor
  · rw [Matrix.mul_apply]
    refine norm_sum_le_of_le_local _ _ h0 fun a _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hA i a) (hM a j) (norm_nonneg _) h0).trans_eq (mul_one _)
  · rw [Matrix.mul_apply]
    refine norm_sum_le_of_le_local _ _ h0 fun a _ => ?_
    rw [norm_mul]
    exact (mul_le_mul (hM i a) (hA a j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem exp_bound (D : LocalCorrespondence.Ms x) (B : ℝ) (hB : 0 ≤ B) : ∃ N : ℕ, ∀ (u k : x.G n) (μ : Fin n → ℤ), UniT u → k ∈ IntegralGLSubgroup x.v (Fin n) →
    (∀ i j, ‖(u * DiagonalUniformiserPower D μ * k).val i j‖ ≤ B) → (∀ i j, ‖((u * DiagonalUniformiserPower D μ * k)⁻¹).val i j‖ ≤ B) → ∀ i, (μ i).natAbs ≤ N := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B (one_lt_residueCard₇ x.v)
  refine ⟨N, fun u k μ hu hk h1 h2 i => ?_⟩
  have hk' := mem_integralGLSubgroup.1 hk
  have e1 : (u * DiagonalUniformiserPower D μ).val = (u * DiagonalUniformiserPower D μ * k).val * (k⁻¹).val := by
    rw [← Units.val_mul, mul_inv_cancel_right]
  have e2 : ((DiagonalUniformiserPower D μ)⁻¹ * u⁻¹).val = k.val * ((u * DiagonalUniformiserPower D μ * k)⁻¹).val := by
    rw [← Units.val_mul]; congr 1; group
  have a1 := (mul_le_bound hB h1 hk'.2 i i).1
  have a2 := (mul_le_bound hB h2 hk'.1 i i).2
  rw [← e1, Units.val_mul, diagonalUniformiserPower_val, Matrix.mul_diagonal, hu i i le_rfl, Matrix.one_apply_eq, one_mul] at a1
  have hinv : (DiagonalUniformiserPower D μ)⁻¹ = DiagonalUniformiserPower D (-μ) := by
    rw [DiagonalUniformiserPower, DiagonalUniformiserPower, ← diagonalGL_inv₃]; congr 1; funext j; simp
  rw [← e2, hinv, Units.val_mul, diagonalUniformiserPower_val, Matrix.diagonal_mul, hu.inv i i le_rfl, Matrix.one_apply_eq, mul_one] at a2
  have hn : ∀ z : ℤ, ‖(D.ϖ ^ z).val‖ = ((qv x.v : ℝ))⁻¹ ^ z := by
    intro z; rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_pi]
  rw [hn] at a1 a2
  simp only [Pi.neg_apply, _root_.inv_zpow', neg_neg] at a1 a2
  by_contra! h
  have key : (qv x.v : ℝ) ^ ((N : ℤ)) ≤ B := by
    rcases Int.natAbs_eq (μ i) with e | e
    · exact (zpow_le_zpow_right₀ (one_lt_residueCard₇ x.v).le (by omega)).trans a2
    · exact (zpow_le_zpow_right₀ (one_lt_residueCard₇ x.v).le (by omega)).trans a1
  rw [zpow_natCast] at key
  linarith

theorem bound_of_cpt {S : Set (Matrix (Fin n) (Fin n) x.K)} (h : IsCompact S) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ M ∈ S, ∀ i j, ‖M i j‖ ≤ B := by
  obtain ⟨B, hB⟩ := h.exists_bound_of_continuousOn
    (f := fun M : Matrix (Fin n) (Fin n) x.K => ∑ i, ∑ j, ‖M i j‖) (by fun_prop)
  refine ⟨max B 0, le_max_right _ _, fun M hM i j => le_trans ?_ (le_max_left _ _)⟩
  refine le_trans ?_ ((Real.le_norm_self _).trans (hB M hM))
  refine le_trans ?_ (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg (M a b)) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun b => ‖M i b‖) (fun b _ => norm_nonneg _) (Finset.mem_univ j)

end ArtinGaloisProofs.GaugeRightTranslation

open ArtinGaloisProofs.GaugeRightTranslation SymplecticTransfer AdelicSymplecticBasics in
theorem ArtinGalois.EllipticWhittakerLocal.uniformGaugeTranslateClaim_holds : ArtinGalois.EllipticWhittakerLocal.UniformGaugeTranslateClaim := by
  unfold ArtinGalois.EllipticWhittakerLocal.UniformGaugeTranslateClaim
  intro x D n Ω W hW hψ H hH hH'
  obtain ⟨c, C, A, hA, hW⟩ := hW
  obtain ⟨B₁, hB₁0, hB₁⟩ := bound_of_cpt hH
  obtain ⟨B₂, hB₂0, hB₂⟩ := bound_of_cpt hH'
  obtain ⟨N, hN⟩ := exp_bound (n := n) D (max B₁ B₂) (le_max_of_le_left hB₁0)
  refine ⟨c + 2 * N, max C 0 * A ^ (n * N), A, hA, ?_⟩
  rintro ⟨o, h, hh⟩ μ ⟨k, hk⟩
  rw [maximalCompact_eq_integralGL₅] at hk
  have hk' := mem_integralGLSubgroup.1 hk
  obtain ⟨u, μ', k', hk'', hu, e⟩ := exists_iwasawa_decomposition_diagonal D (k * h)
  have hμ' : ∀ i, (μ' i).natAbs ≤ N := by
    refine hN u k' μ' hu hk'' (fun i j => ?_) (fun i j => ?_) <;> rw [← e]
    · rw [Units.val_mul]
      exact (mul_le_bound hB₁0 (hB₁ _ ⟨h, hh, rfl⟩) hk'.1 i j).2.trans (le_max_left _ _)
    · rw [_root_.mul_inv_rev, Units.val_mul]
      exact (mul_le_bound hB₂0 (hB₂ _ ⟨h, hh, rfl⟩) hk'.2 i j).1.trans (le_max_right _ _)
  have e3 : LocalCorrespondence.ev (fun g => W o (g * h)) (diagonal (fun i => (D.ϖ ^ μ i).val) * k.val) = W o (DiagonalUniformiserPower D μ * k * h) := by
    rw [← diagonalUniformiserPower_val D, ← Units.val_mul, ev_val]
  have e4 : DiagonalUniformiserPower D μ * k * h = (DiagonalUniformiserPower D μ * u * (DiagonalUniformiserPower D μ)⁻¹) * (DiagonalUniformiserPower D (μ + μ') * k') := by
    rw [mul_assoc (DiagonalUniformiserPower D μ) k h, e, diagonalUniformiserPower_add]; group
  have hu2 : UniT (DiagonalUniformiserPower D μ * u * (DiagonalUniformiserPower D μ)⁻¹) := hu.conj_diagonalGL _
  have e5 : ‖W o (DiagonalUniformiserPower D μ * k * h)‖ = ‖W o (DiagonalUniformiserPower D (μ + μ') * k')‖ := by
    rw [e4, hψ o _ _ (fun i j (hij : j < i) => ?_) (fun i => ?_), norm_mul, Circle.norm_coe, one_mul]
    · rw [hu2 i j hij.le, Matrix.one_apply_ne hij.ne']
    · rw [hu2 i i le_rfl, Matrix.one_apply_eq]
  have hw := hW o (μ + μ') ⟨k', by rw [maximalCompact_eq_integralGL₅]; exact hk''⟩
  dsimp only at hw ⊢
  rw [← diagonalUniformiserPower_val D, ← Units.val_mul, ev_val] at hw
  refine ⟨fun hne i j hij => ?_, ?_⟩
  · rw [e3, ← norm_ne_zero_iff, e5, norm_ne_zero_iff] at hne
    have := hw.1 hne i j hij
    have := hμ' i
    have := hμ' j
    simp only [Pi.add_apply] at *
    push_cast
    omega
  · rw [e3, e5]
    refine hw.2.trans ?_
    rw [mul_assoc, ← pow_add]
    refine mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hA ?_) (pow_nonneg (zero_le_one.trans hA) _) (le_max_right _ _)
    calc ∑ i, ((μ + μ') i).natAbs ≤ ∑ i, (N + (μ i).natAbs) :=
          Finset.sum_le_sum fun i _ => by have := hμ' i; simp only [Pi.add_apply]; omega
      _ = n * N + ∑ i, (μ i).natAbs := by simp [Finset.sum_add_distrib]
