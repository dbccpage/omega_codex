import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.IwahoriVectors.Factorisation
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.TorusTerm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaIwahoriVectors
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.IwahoriForms GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.Proofs₂.EigenfunctionalExtension GeneralLinearForms.Proofs₂.TorusLaurentExpansion

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem exists_iwahori_fixed_sum_translates (hT : EigenvectorFromZeros.CongruenceCosetRepresentativeSet) (hg1 : IwahoriForms.St_g1) (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hm : MatApi (v.adicCompletion k) n) (M : (Ad k)ˣ) (hM : ‖pv v M.val‖ < 1)
    {w : G k n → ℂ} (hw : HasLevelAlong v (finitePlaceEmbedding v) (pv v M.val) w) :
    ∃ T' : Finset (GL (Fin n) (v.adicCompletion k)), (∀ κ ∈ T', κ ∈ IwahoriSet₃ v n) ∧ T'.Nonempty ∧ IsIwahoriFixed v (fun g => ∑ κ ∈ T', w (g * finitePlaceEmbedding v κ)) := by
  obtain ⟨T, T1, ⟨κ₀, k1, k2⟩, T3⟩ := hT k n v M hM.le
  refine ⟨T.filter (· ∈ IwahoriSet₃ v n), fun κ hκ => (Finset.mem_filter.1 hκ).2, ⟨κ₀, Finset.mem_filter.2 ⟨k1, mem_iwahori_of_mem_congruence Bs hM ⟨T1 _ k1, k2⟩⟩⟩, fun x x1 x2 y => ?_⟩
  have hx : x ∈ IwahoriSet₃ v n := ⟨x1, x2⟩
  have := (T3 (fun κ => if κ ∈ IwahoriSet₃ v n then w (y * finitePlaceEmbedding v κ) else 0) (fun κ _ z z1 z2 => by
    have hz : z ∈ PrincipalCongruenceSubgroup₉ v n (pv v M.val) := ⟨z1, z2⟩
    simp only [mul_mem_iwahori_iff_right hg1 Bs C hm (mem_iwahori_of_mem_congruence Bs hM hz), map_mul, ← mul_assoc, hw z hz]) x x1).1
  simp only [mul_mem_iwahori_iff_left hg1 Bs C hm hx] at this
  simp only [Finset.sum_filter]
  rw [← this]
  simp only [map_mul, mul_assoc]

theorem exists_idele_eq_at_place (C : AdelicGLComponentProperties k 1) (ϖ : (v.adicCompletion k)ˣ) : ∃ M : (Ad k)ˣ, pv v M.val = ϖ.val := by
  refine ⟨GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1), ?_⟩
  have h : gv v (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1) = blockScalarDiagonal 1 ϖ := (C.jF v _).2.1
  have e : pv v (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1).val.det = (gv v (finitePlaceEmbedding v (blockScalarDiagonal 1 ϖ) : G k 1)).val.det := RingHom.map_det _ _
  rw [h] at e
  refine e.trans ?_
  simp [blockScalarDiagonal]

theorem lj_mul_of_norm_le_one {t s : v.adicCompletion k} (hs : ‖s‖ ≤ 1) {w : G k n → ℂ} (hw : HasLevelAlong v (finitePlaceEmbedding v) t w) : HasLevelAlong v (finitePlaceEmbedding v) (t * s) w := fun κ hκ g =>
  hw κ ⟨hκ.1, fun a b => (hκ.2 a b).trans (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) hs)⟩ g

variable [TrivialFieldCondition k] [AdeleTopologyProperties k]

theorem vec (hT : EigenvectorFromZeros.CongruenceCosetRepresentativeSet) (hg1 : IwahoriForms.St_g1) (hX : ClassAdmissibility.ClassRightTranslate) (Bs : AdeleComponentProperties k) (hcm : St_cmp) (hm : St_mat) {f : Form k} {φ : G k f.n → ℂ} (hφ : InCuspidalClass f φ)
    {ϖ : (v.adicCompletion k)ˣ} (hϖ : ‖ϖ.val‖ < 1) {F : GL (Fin f.n) (v.adicCompletion k) → ℂ} (ell : (G k f.n → ℂ) →ₗ[ℂ] ℂ) (hl : ∀ x, ell (LocalRightTranslation₃ v x φ) = F x)
    (hU : ∀ y g, Uni y → F (y * g) = F g) (hd : ∀ (d : Fin f.n → (v.adicCompletion k)ˣ) g, (∀ i, ‖(d i : v.adicCompletion k)‖ = 1) → F (dg d * g) = F g)
    (g₀ : GL (Fin f.n) (v.adicCompletion k)) (hne : ∀ s : Fin f.n → (v.adicCompletion k)ˣ, F (dg s * g₀) ≠ 0) :
    ∃ ψ ∈ Submodule.span ℂ (Set.range fun x => LocalRightTranslation₃ v x φ), IsIwahoriFixed v ψ ∧ ell ψ ≠ 0 := by
  have C := hcm k f.n
  have hmv := hm (v.adicCompletion k) f.n
  obtain ⟨-, -, M₁, -, l1⟩ := hX k f φ (finitePlaceEmbedding v g₀) hφ
  obtain ⟨t0, lj0⟩ := level (v := v) C l1
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 t0) hϖ
  set s : Fin f.n → (v.adicCompletion k)ˣ := be f.n ϖ ^ J with hs
  have r0 : (0 : ℝ) ≤ ‖ϖ.val‖ ^ J := by positivity
  have r1 : ‖ϖ.val‖ ^ J ≤ 1 := pow_le_one₀ (norm_nonneg _) hϖ.le
  have hrt : ∀ a b : Fin f.n, b < a → rtH a b s ≤ ‖ϖ.val‖ ^ J := fun a b hab => by
    rw [hs, map_pow]
    exact pow_le_pow_left₀ (by rw [rootNormHom_apply]; exact norm_nonneg _) (rootNormHom_dominant_le_norm hϖ.le hab) J
  obtain ⟨-, -, M₂, md, l2⟩ := hX k f φ (finitePlaceEmbedding v (dg s * g₀)) hφ
  obtain ⟨-, lj2⟩ := level (v := v) C l2
  obtain ⟨Mϖ, hMϖ⟩ := exists_idele_eq_at_place (hcm k 1) ϖ
  have pM : pv v (M₂ * Mϖ).val = pv v M₂.val * ϖ.val := by rw [Units.val_mul, map_mul, hMϖ]
  have hM : ‖pv v (M₂ * Mϖ).val‖ < 1 := by
    rw [pM, norm_mul]
    have := md.2.1 v
    nlinarith [norm_nonneg (pv v M₂.val), norm_nonneg ϖ.val]
  obtain ⟨T', T1, T2, T3⟩ := exists_iwahori_fixed_sum_translates hT hg1 Bs C hmv (M₂ * Mϖ) hM (pM ▸ lj_mul_of_norm_le_one hϖ.le lj2)
  have low : ∀ l ∈ KO v f.n, Uni (transposeInverse₃ l) → ∀ g, φ (g * finitePlaceEmbedding v l * finitePlaceEmbedding v (dg s * g₀)) = φ (g * finitePlaceEmbedding v (dg s * g₀)) := fun l h1 h2 g => by
    have := lj0 _ (diagonal_conj_lowerUnipotent_mem_congruenceSubgroup C hmv s r1 hrt h1 h2 hJ.le r0) (g * finitePlaceEmbedding v (dg s))
    simp only [← map_mul, mul_assoc] at this ⊢
    rw [← this]
    congr 3
    group
  have val : ∀ κ ∈ T', F (κ * (dg s * g₀)) = F (dg s * g₀) := fun κ hκ => by
    obtain ⟨t, y, d, l, -, -, y2, d1, l1, l2, -, rfl⟩ := iwahori_factorisation hg1 Bs (T1 κ hκ)
    have e : LocalRightTranslation₃ v (y * dg d * l * (dg s * g₀)) φ = LocalRightTranslation₃ v (y * dg d * (dg s * g₀)) φ := funext fun g => by
      have := low l l1 l2 (g * finitePlaceEmbedding v (y * dg d))
      simpa only [RL_apply_eq_mul_jFin, map_mul, mul_assoc] using this
    rw [← hl, e, hl, mul_assoc, hU _ _ y2, hd _ _ d1]
  refine ⟨∑ κ ∈ T', LocalRightTranslation₃ v (κ * (dg s * g₀)) φ, Submodule.sum_mem _ fun κ _ => Submodule.subset_span ⟨_, rfl⟩, ?_, ?_⟩
  · convert T3 using 1
    funext g
    simp only [Finset.sum_apply, RL_apply_eq_mul_jFin, map_mul, mul_assoc]
  · rw [map_sum, Finset.sum_congr rfl fun κ hκ => (hl _).trans (val κ hκ), Finset.sum_const, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 T2)) (hne s)

end GeneralLinearForms.Proofs₂.GammaIwahoriVectors
