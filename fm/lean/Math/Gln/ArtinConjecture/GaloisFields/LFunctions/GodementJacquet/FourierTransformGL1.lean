import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquet.ZetaIntegralGL1
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetCases
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem intN_const_mul₄ (D : Ms x) (r : ℂ) (f : x.G m → ℂ) : iwasawaIntegral₂ D (fun g => r * f g) = r * iwasawaIntegral₂ D f := by
  unfold iwasawaIntegral₂
  rw [← tsum_mul_left]
  refine tsum_congr fun a => ?_
  have e : ∀ M, ev (fun g : x.G m => r * f g) M = r * ev f M := fun M => by unfold ev; split_ifs <;> simp
  simp only [e, integral_const_mul]
  ring

theorem good (σ : Irr x n) : (⟨σ.V, σ.π⟩ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) x.v)).Good := ⟨σ.smooth, by
  have h := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra c
    rw [not_nontrivial_iff_subsingleton] at c
    have : Subsingleton σ.V := c
    exact (h.toNontrivial.exists_pair_ne).elim fun a ⟨b, e⟩ => e (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with e | e
    · exact .inl (congrArg Subrepresentation.toSubmodule e)
    · exact .inr (congrArg Subrepresentation.toSubmodule e)⟩

theorem scalar1 (g : x.G 1) : GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det g) = g :=
  Units.ext (Matrix.ext fun i j => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [GeneralLinearGroup.scalar, det_fin_one])

theorem diagonal_det_eq_self_GL1 (g : x.G 1) : RamanujanSelberg.blockScalarDiagonal 1 (GeneralLinearGroup.det g) = g :=
  Units.ext (Matrix.ext fun i j => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp [RamanujanSelberg.blockScalarDiagonal, det_fin_one])

theorem continuous_scalar_one : Continuous (GeneralLinearGroup.scalar (Fin 1) : x.Kˣ → x.G 1) :=
  Continuous.units_map _ (continuous_matrix fun i j => by
    obtain rfl : i = j := Subsingleton.elim _ _
    simpa using continuous_id')

theorem cc1 (σ : Irr x 1) : ∃ ω : x.Kˣ →* ℂˣ, Continuous ω ∧ ∀ g a, σ.π g a = (ω (GeneralLinearGroup.det g) : ℂ) • a := by
  have g := good σ
  choose a ha using AutomorphicRepresentationsGL.Ld.ex_cc g
  have : Nontrivial σ.V := g.2.1
  obtain ⟨y, y0⟩ := exists_ne (0 : σ.V)
  have inj := smul_left_injective ℂ y0
  have ha' : ∀ z b, σ.π (GeneralLinearGroup.scalar (Fin 1) z) b = a z • b := fun z b => LinearMap.congr_fun (ha z) b
  let χ : x.Kˣ →* ℂ := ⟨⟨a, inj (by simpa using (ha' 1 y).symm)⟩, fun p q => inj (by
    have := ha' (p * q) y
    rw [map_mul, map_mul, Module.End.mul_apply, ha', ha', smul_smul] at this
    exact this.symm)⟩
  refine ⟨χ.toHomUnits, continuous_of_continuousAt_one _ ((continuousAt_const (y := 1)).congr ?_), fun h b => ?_⟩
  · filter_upwards [((σ.smooth y).preimage continuous_scalar_one).mem_nhds (show (1 : x.Kˣ) ∈ _ by simp)] with z hz
    refine Units.ext (inj ?_)
    simpa [χ, ha'] using Eq.symm hz
  · conv_lhs => rw [← scalar1 h, ha']
    rfl

theorem tilde1 (W : x.G 1 → ℂ) (g : x.G 1) : tilde W g = W g⁻¹ := by
  have e : (g⁻¹).valᵀ.submatrix Fin.rev id = (g⁻¹).val := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simp
  rw [tilde, e, ev_val]

theorem const_mul_character_mem_whittaker (σ : Irr x 1) (ω : x.Kˣ →* ℂˣ) (hω : ∀ g a, σ.π g a = (ω (GeneralLinearGroup.det g) : ℂ) • a)
    (ψ : AddChar x.K Circle) (c : ℂ) : (fun g => c * (ω (GeneralLinearGroup.det g) : ℂ)) ∈ σ.Wh ψ := by
  have : Nontrivial σ.V := (good σ).2.1
  obtain ⟨y, y0⟩ := exists_ne (0 : σ.V)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : σ.V →ₗ[ℂ] ℂ, Λ y ≠ 0 := by
    by_contra c'
    exact y0 ((Module.forall_dual_apply_eq_zero_iff ℂ y).1 fun f => by_contra fun e => c' ⟨f, e⟩)
  refine ⟨(c / Λ y) • Λ, y, fun u _ q b => ?_, funext fun g => ?_⟩
  · have u1 : u = 1 := Units.ext (Matrix.ext fun i j => by rw [Subsingleton.elim j i, q]; simp)
    subst u1
    simp
  · simp only [hω, LinearMap.smul_apply, map_smul, smul_eq_mul]
    field_simp

theorem exists_eq_const_mul_of_mem_whittaker (σ : Irr x 1) (ω : x.Kˣ →* ℂˣ) (hω : ∀ g a, σ.π g a = (ω (GeneralLinearGroup.det g) : ℂ) • a)
    (ψ : AddChar x.K Circle) {W : x.G 1 → ℂ} (h : W ∈ σ.Wh ψ) :
    ∃ c : ℂ, W = fun g => c * (ω (GeneralLinearGroup.det g) : ℂ) := by
  obtain ⟨Λ, a, -, rfl⟩ := h
  exact ⟨Λ a, funext fun g => by simp [hω, mul_comm]⟩

theorem generic1 (σ : Irr x 1) : σ.Generic := by
  intro ψ _ _
  obtain ⟨ω, -, hω⟩ := cc1 σ
  refine ⟨_, const_mul_character_mem_whittaker σ ω hω ψ 1, fun e => ?_⟩
  simpa using congrFun e 1

def trivIrr (x : LocalCorrespondence.LF) : Irr x 1 where
  V := ℂ
  π := Representation.trivial ℂ (x.G 1) ℂ
  smooth a := by simp [Representation.trivial]
  irr := by
    refine { exists_pair_ne := ⟨⊥, ⊤, fun e => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
    · exact bot_ne_top (congrArg Subrepresentation.toSubmodule e : (⊥ : Submodule ℂ ℂ) = ⊤)
    · rcases eq_bot_or_eq_top W.toSubmodule with e | e
      · exact .inl (Subrepresentation.toSubmodule_injective e)
      · exact .inr (Subrepresentation.toSubmodule_injective e)

theorem trivIrr_π (g : x.G 1) (a : (trivIrr x).V) :
    (trivIrr x).π g a = (((1 : x.Kˣ →* ℂˣ) (GeneralLinearGroup.det g) : ℂˣ) : ℂ) • a := by
  show a = _
  simp

theorem trivIrr_cc : (trivIrr x).IsCentralCharacter 1 := fun z a => by
  show a = _
  simp

theorem exists_const_ball (φ : (Fin 1 → x.K) → ℂ) (h1 : IsLocallyConstant φ) (h2 : HasCompactSupport φ) :
    ∃ δ > 0, ∀ l a : Fin 1 → x.K, ‖a‖ < δ → φ (l + a) = φ l := by
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric h2.isCompact (fun c : ℂ => h1.isOpen_fiber c)
    (fun l _ => Set.mem_iUnion.2 ⟨φ l, rfl⟩)
  have k : ∀ l ∈ tsupport φ, ∀ a : Fin 1 → x.K, ‖a‖ < δ → φ (l + a) = φ l := by
    intro l hl a ha
    obtain ⟨c, hc⟩ := hδ l hl
    have e1 : φ l = c := hc (Metric.mem_ball_self δ0)
    have e2 : φ (l + a) = c := hc (by simpa [Metric.mem_ball, dist_eq_norm] using ha)
    rw [e1, e2]
  refine ⟨δ, δ0, fun l a ha => ?_⟩
  by_cases hl : l ∈ tsupport φ
  · exact k l hl a ha
  by_cases hla : l + a ∈ tsupport φ
  · simpa using (k (l + a) hla (-a) (by simpa using ha)).symm
  rw [image_eq_zero_of_notMem_tsupport hl, image_eq_zero_of_notMem_tsupport hla]

theorem nice_of_isLocallyConstant_of_hasCompactSupport (φ : Matrix (Fin 1) (Fin 1) x.K → ℂ) (h1 : IsLocallyConstant φ) (h2 : HasCompactSupport φ) : Nice φ := by
  refine ⟨h1.continuous, h1.continuous.bounded_above_of_compact_support h2, ?_⟩
  obtain ⟨R, hR⟩ := h2.isCompact.exists_bound_of_continuousOn (continuous_id.matrix_det).continuousOn
  exact ⟨R, fun l hl => hR l (subset_tsupport φ hl)⟩

theorem nice_hat (D : Ms x) (φ : (Fin 1 → x.K) → ℂ) (h1 : IsLocallyConstant φ) (h2 : HasCompactSupport φ) :
    Nice fun l : Matrix (Fin 1) (Fin 1) x.K => hat D φ (l 0) := by
  have := D.haar
  have : SecondCountableTopology x.K := inferInstanceAs (SecondCountableTopology (AdelicSymplecticBasics.Fv x.F x.v))
  have : BorelSpace x.K := ⟨rfl⟩
  have hφ : Continuous φ := h1.continuous
  have hi : Integrable φ (Measure.pi fun _ : Fin 1 => D.dx) := hφ.integrable_of_hasCompactSupport h2
  have hn : ∀ a b : Fin 1 → x.K, ‖φ a * (D.ψ (a ⬝ᵥ b) : ℂ)‖ = ‖φ a‖ := fun a b => by
    rw [norm_mul, Circle.norm_coe, mul_one]
  have hcont : ∀ b : Fin 1 → x.K, Continuous fun a => φ a * (D.ψ (a ⬝ᵥ b) : ℂ) := fun b =>
    hφ.mul (continuous_subtype_val.comp (D.cont.comp (continuous_id.dotProduct continuous_const)))
  refine ⟨?_, ⟨_, fun l => (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun a => hn a _))⟩, ?_⟩
  · refine (continuous_of_dominated (bound := fun a => ‖φ a‖) (fun b => (hcont b).aestronglyMeasurable)
      (fun b => .of_forall fun a => (hn a b).le) hi.norm (.of_forall fun a => ?_)).comp (continuous_apply 0)
    exact continuous_const.mul (continuous_subtype_val.comp (D.cont.comp (continuous_const.dotProduct continuous_id)))
  · obtain ⟨δ, δ0, hδ⟩ := exists_const_ball φ h1 h2
    obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 D.ne
    refine ⟨‖c‖ / δ, fun l hl => le_of_not_gt fun norms_le_uniformBound => hl ?_⟩
    rw [det_fin_one] at norms_le_uniformBound
    have h00 : l 0 0 ≠ 0 := norm_pos_iff.1 (lt_of_le_of_lt (by positivity) norms_le_uniformBound)
    let a : Fin 1 → x.K := fun _ => c / l 0 0
    have ha : ‖a‖ < δ := by
      refine (pi_norm_lt_iff δ0).2 fun _ => ?_
      rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 h00), mul_comm]
      exact (div_lt_iff₀ δ0).1 norms_le_uniformBound
    have hd : a ⬝ᵥ l 0 = c := by simp [dotProduct, a, div_mul_cancel₀ _ h00]
    have e : hat D φ (l 0) = (D.ψ c : ℂ) * hat D φ (l 0) := by
      unfold hat
      conv_lhs => rw [← integral_add_right_eq_self _ a]
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun b => ?_)
      simp only [hδ b a ha, add_dotProduct, hd, AddChar.map_add_eq_mul, Circle.coe_mul]
      ring
    by_contra h0
    exact hc (Circle.ext (by simpa using mul_right_cancel₀ h0 ((one_mul _).trans e).symm))

theorem godementJacquetFourier_eq (D : Ms x) (φ : Matrix (Fin 1) (Fin 1) x.K → ℂ) (u : Matrix (Fin 1) (Fin 1) x.K) :
    godementJacquetFourier D φ u = hat D (fun b => φ (Matrix.of fun _ => b)) (u 0) := by
  have := D.haar
  have : SecondCountableTopology x.K := inferInstanceAs (SecondCountableTopology (AdelicSymplecticBasics.Fv x.F x.v))
  have : BorelSpace x.K := ⟨rfl⟩
  have mp := measurePreserving_funUnique (Measure.pi fun _ : Fin 1 => D.dx) (Fin 1)
  rw [hat, ← mp.integral_comp']
  refine integral_congr_ae (.of_forall fun l => ?_)
  have e : (Matrix.of fun _ => MeasurableEquiv.funUnique (Fin 1) (Fin 1 → x.K) l) = Matrix.of l := by
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  simp only [e]
  congr 3
  simp [Matrix.trace, Matrix.mul_apply, dotProduct]
  exact mul_comm _ _

end ArtinGaloisProofs.GodementJacquetCases
