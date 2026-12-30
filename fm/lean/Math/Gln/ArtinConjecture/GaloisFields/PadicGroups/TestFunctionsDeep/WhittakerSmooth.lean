import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.SystemExistencePieces
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.BlockUnipotent
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedTestFunctions.SphericalIndicator
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.DeepLocalTestFunctions
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx

theorem two_le_q (x : LocalCorrespondence.LF) : (2 : ℝ) ≤ (x.q : ℝ) := by
  have : 1 < x.q := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  exact_mod_cast this

theorem le_pow_ceil {q : ℝ} (hq : 2 ≤ q) (C : ℝ) : C ≤ q ^ (⌈C⌉₊ : ℕ) := by
  have h1 : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil C
  have h2 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ (2 : ℝ) ^ (⌈C⌉₊ : ℕ) := by
    exact_mod_cast (Nat.lt_two_pow_self).le
  have h3 : (2 : ℝ) ^ (⌈C⌉₊ : ℕ) ≤ q ^ (⌈C⌉₊ : ℕ) := pow_le_pow_left₀ (by norm_num) hq _
  linarith

theorem rpow_le_inv_mul_rpow_of_add_le {q C α β : ℝ} (hq : 1 ≤ q) (hC : 0 < C) {K : ℕ} (hK : C ≤ q ^ K) (h : α + K ≤ β) :
    q ^ α ≤ C⁻¹ * q ^ β := by
  have q0 : 0 < q := by linarith
  have e1 : q ^ α * q ^ (K : ℝ) ≤ q ^ β := by
    rw [← Real.rpow_add q0]; exact Real.rpow_le_rpow_of_exponent_le hq h
  rw [Real.rpow_natCast] at e1
  have e2 : q ^ α * C ≤ q ^ β := le_trans (mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg q0.le _)) e1
  rw [le_inv_mul_iff₀ hC]; linarith

theorem inv_two {K : Type} [Field K] {n : ℕ} (Φ : Matrix (Fin n) (Fin n) K → ℂ) (P : Matrix (Fin n) (Fin n) K → Prop)
    (h : ∀ x s, P x → Φ (x * s) = Φ s ∧ Φ (s * x) = Φ s) (x₁ x₂ s : Matrix (Fin n) (Fin n) K)
    (h1 : P x₁) (h2 : P x₂) (hu : IsUnit x₁.det) : Φ (x₁⁻¹ * s * x₂) = Φ s := by
  have e : x₁ * (x₁⁻¹ * s * x₂) = s * x₂ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.one_mul]
  rw [← (h x₁ _ h1).1, e, (h x₂ s h2).2]

theorem det_unit_of_cong {x : LocalCorrespondence.LF} {n a : ℕ} {g : Matrix (Fin n) (Fin n) x.K} (hg : IsPrincipalCongruent g a) : IsUnit g.det := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  have := hg.2.1; rw [h0, norm_zero] at this; exact zero_ne_one this

theorem cong_small {x : LocalCorrespondence.LF} {m e : ℕ} {C : ℝ} (hC : 0 < C) {K : ℕ} (hK : C ≤ (x.q : ℝ) ^ K)
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K} (hg : IsPrincipalCongruent g ((m + 1) * e + K)) (a b : Fin (m + 1)) :
    ‖(g - 1) a b‖ ≤ C⁻¹ * (x.q : ℝ) ^ (-(e : ℝ)) * (x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val)) := by
  have hq := two_le_q x
  have q0 : (0 : ℝ) < x.q := by linarith
  refine (hg.2.2 a b).trans ?_
  rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add q0]
  apply rpow_le_inv_mul_rpow_of_add_le (by linarith) hC hK
  have ha : (a.val : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp a.isLt
  have hb : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  push_cast
  nlinarith [mul_nonneg he (sub_nonneg.2 ha), mul_nonneg he hb]

theorem corner_small {x : LocalCorrespondence.LF} {m e r : ℕ} {C : ℝ} (hC : 0 < C) {K : ℕ} (hK : C ≤ (x.q : ℝ) ^ K)
    {u : Matrix (Fin r) (Fin r) x.K} (hu : IsPrincipalCongruent u (r * e + K)) (a b : Fin (m + 1)) :
    ‖(upperLeftBlockEmbed (m + 1) u - 1) a b‖ ≤ C⁻¹ * (x.q : ℝ) ^ (-(e : ℝ)) * (x.q : ℝ) ^ ((e : ℝ) * ((b.val : ℝ) - a.val)) := by
  have hq := two_le_q x
  have q0 : (0 : ℝ) < x.q := by linarith
  simp only [Matrix.sub_apply, Matrix.one_apply, upperLeftBlockEmbed, Matrix.of_apply]
  by_cases h : a.val < r ∧ b.val < r
  · rw [dif_pos h]
    have e1 : (if a = b then (1 : x.K) else 0) = (1 : Matrix (Fin r) (Fin r) x.K) ⟨a, h.1⟩ ⟨b, h.2⟩ := by
      rw [Matrix.one_apply]; congr 1; simp [Fin.ext_iff]
    rw [e1, ← Matrix.sub_apply]
    refine (hu.2.2 _ _).trans ?_
    rw [← Real.rpow_intCast, mul_assoc, ← Real.rpow_add q0]
    apply rpow_le_inv_mul_rpow_of_add_le (by linarith) hC hK
    have ha : (a.val : ℝ) + 1 ≤ r := by exact_mod_cast h.1
    have hb : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
    have he : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    push_cast
    nlinarith [mul_nonneg he (sub_nonneg.2 ha), mul_nonneg he hb]
  · rw [dif_neg h, sub_self, norm_zero]; positivity

theorem sup_bound {x : LocalCorrespondence.LF} {n : ℕ} (hn : 0 < n) (ϖ : x.Kˣ) (hϖ : ‖(ϖ : x.K)‖ = (x.q : ℝ) ^ (-1 : ℤ))
    (Φ : Matrix (Fin n) (Fin n) x.K → ℂ) (ω : x.Kˣ →* ℂˣ) (hω : ∀ z, ‖(ω z : ℂ)‖ = 1)
    (hT : ∀ (z : x.Kˣ) s, Φ ((z : x.K) • s) = (ω z : ℂ) * Φ s) (hU : ∀ s, Φ s ≠ 0 → IsUnit s.det) {B : ℝ}
    (hB : ∀ s, (x.q : ℝ) ^ (-(n : ℝ)) < ‖s.det‖ → ‖s.det‖ ≤ 1 → ‖Φ s‖ ≤ B) (hB0 : 0 ≤ B) : ∀ s, ‖Φ s‖ ≤ B := by
  intro s
  by_cases h0 : Φ s = 0
  · rw [h0, norm_zero]; exact hB0
  have hd : s.det ≠ 0 := (hU s h0).ne_zero
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.SplitUnramifiedVector.exists_norm_eq_zpow₂ hd
  have hq := two_le_q x
  have q0 : (0 : ℝ) < x.q := by linarith
  have hfr : (n : ℤ) * ((-j) / n) + (-j) % n = -j := Int.mul_ediv_add_emod _ _
  have hr0 : 0 ≤ (-j) % (n : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have hrn : (-j) % (n : ℤ) < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  have hz : ‖((ϖ ^ (-((-j) / (n : ℤ))) : x.Kˣ) : x.K)‖ = (x.q : ℝ) ^ ((-j) / (n : ℤ)) := by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, hϖ, ← _root_.zpow_mul]; congr 1; ring
  have hdet : ‖((((ϖ ^ (-((-j) / (n : ℤ))) : x.Kˣ) : x.K)) • s).det‖ = (x.q : ℝ) ^ (-((-j) % (n : ℤ))) := by
    rw [Matrix.det_smul, norm_mul, norm_pow, hz, hj, Fintype.card_fin, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ q0.ne']
    congr 1; linear_combination hfr
  have key := hB ((((ϖ ^ (-((-j) / (n : ℤ))) : x.Kˣ) : x.K)) • s) ?_ ?_
  · rw [hT, norm_mul, hω, one_mul] at key; exact key
  · rw [hdet, ← Real.rpow_intCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by linarith)
    have : (((-j) % (n : ℤ) : ℤ) : ℝ) < n := by exact_mod_cast hrn
    push_cast; linarith
  · rw [hdet]; exact zpow_le_one_of_nonpos₀ (by linarith) (by linarith)

theorem smooth_of_mem_whittakerModel {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (ψ : AddChar x.K Circle) {W : x.G n → ℂ}
    (hW : W ∈ σ.Wh ψ) : SmoothW W := by
  obtain ⟨Λ, a, -, rfl⟩ := hW
  have hS : IsOpen {g : x.G n | σ.π g a = a} := σ.smooth a
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 hS
  have h1 : ((1 : Matrix (Fin n) (Fin n) x.K), MulOpposite.op (1 : Matrix (Fin n) (Fin n) x.K)) ∈ O := by
    have : (1 : x.G n) ∈ (Units.embedProduct (Matrix (Fin n) (Fin n) x.K)) ⁻¹' O := by rw [hOS]; simp
    simpa using this
  have hc : ContinuousAt (fun M : Matrix (Fin n) (Fin n) x.K => (M, MulOpposite.op M⁻¹)) 1 := by
    refine continuousAt_id.prodMk (MulOpposite.continuous_op.continuousAt.comp ?_)
    have hd : ContinuousAt (fun M : Matrix (Fin n) (Fin n) x.K => (M.det)⁻¹) 1 :=
      (continuousAt_inv₀ (by simp)).comp (continuous_id.matrix_det).continuousAt
    have : ContinuousAt (fun M : Matrix (Fin n) (Fin n) x.K => (M.det)⁻¹ • M.adjugate) 1 :=
      hd.smul (continuous_id.matrix_adjugate).continuousAt
    refine this.congr (Filter.Eventually.of_forall fun M => ?_)
    simp [Matrix.inv_def, Ring.inverse_eq_inv']
  refine ⟨_, hc.preimage_mem_nhds (hO.mem_nhds (by simpa using h1)), fun g h hh => ?_⟩
  have hm : h ∈ (Units.embedProduct (Matrix (Fin n) (Fin n) x.K)) ⁻¹' O := by
    simp only [Set.mem_preimage, Units.embedProduct_apply, Matrix.coe_units_inv]; exact hh
  rw [hOS] at hm
  show Λ (σ.π (g * h) a) = Λ (σ.π g a)
  simp only [Set.mem_ofPred_eq] at hm
  rw [map_mul]; show Λ (σ.π g (σ.π h a)) = _; rw [hm]

end ArtinGaloisProofs.DeepLocalTestFunctions
