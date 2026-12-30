import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.GenericityKirillov
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.WhittakerTransport
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.DeepPlaceData
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_l5s
variable {x : LocalCorrespondence.LF} {m : ℕ}

def HasConductorZero (ψ : AddChar x.K Circle) : Prop :=
  (∀ a : x.K, ‖a‖ ≤ 1 → ψ a = 1) ∧ ∃ a : x.K, ‖a‖ ≤ x.q ∧ ψ a ≠ 1

theorem unr_shift (ψ : AddChar x.K Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∃ c : x.Kˣ, HasConductorZero (AddChar.mulShift ψ c.val) := by
  obtain ⟨k, hk, b, hb, hb'⟩ := SymplecticTransfer.exists_conductor (F := x.F) (v := x.v) ψ hc h1
  have q0 : (0 : ℝ) < SymplecticTransfer.qv x.v := lt_trans one_pos (SymplecticTransfer.one_lt_residueCard₇ x.v)
  let c : x.Kˣ := SymplecticTransfer.unif x.v ^ (-k)
  have hn : ‖c.val‖ = SymplecticTransfer.qv x.v ^ k := by rw [SymplecticTransfer.norm_unif_zpow, neg_neg]
  refine ⟨c, fun a ha => ?_, b / c.val, ?_, ?_⟩
  · rw [AddChar.mulShift_apply]
    refine hk _ ?_
    rw [norm_mul, hn]
    exact mul_le_of_le_one_right (zpow_pos q0 k).le ha
  · rw [norm_div, hn, div_le_iff₀ (zpow_pos q0 k), ← residueCard_place_eq_q, mul_comm, ← zpow_add_one₀ q0.ne']
    exact hb
  · rwa [AddChar.mulShift_apply, mul_div_cancel₀ _ c.ne_zero]

theorem shift_cont (ψ : AddChar x.K Circle) (hc : Continuous ψ) (c : x.K) : Continuous (AddChar.mulShift ψ c) :=
  hc.comp (continuous_const_mul c)

theorem unr_ne {ψ : AddChar x.K Circle} (h : HasConductorZero ψ) : ψ ≠ 1 := by
  obtain ⟨a, -, ha⟩ := h.2
  rintro rfl
  exact ha rfl

theorem exists_measureData_normalized (hS : LocalCorrespondence.LocalDataNonempty) (ψ : AddChar x.K Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∃ D : LocalCorrespondence.Ms x, D.ψ = ψ ∧ IsCompactMeasureNormalized D := by
  obtain ⟨D₀, hψ⟩ := (hS.1 x).2.1 ψ hc h1
  have hA0 : D₀.dx {a | ‖a‖ ≤ 1} ≠ 0 := fun h => by
    have e := D₀.self
    rw [h, zero_mul] at e
    exact zero_ne_one e
  have hAt : D₀.dx {a | ‖a‖ ≤ 1} ≠ ⊤ := fun h => by
    have e := D₀.self
    rw [h] at e
    rcases eq_or_ne (D₀.dx {b | ∀ a, ‖a‖ ≤ 1 → D₀.ψ (a * b) = 1}) 0 with h0 | h0
    · rw [h0, mul_zero] at e
      exact zero_ne_one e
    · rw [ENNReal.top_mul h0] at e
      exact ENNReal.top_ne_one e
  let r : ℕ → ℝ := fun j => (D₀.dx {a | ‖a‖ ≤ 1}).toReal ^ (j * (j + 1) / 2) *
    ∏ i ∈ Finset.range j, (1 - (x.q : ℝ) ^ (-((i : ℤ) + 1)))
  have hr : ∀ j, 0 < r j := fun j => mul_pos (pow_pos (ENNReal.toReal_pos hA0 hAt) _)
    (Finset.prod_pos fun i _ => sub_pos.2 (zpow_lt_one_of_neg₀ (one_lt_q x) (by omega)))
  have hk : ∀ j, D₀.dk j Set.univ ≠ 0 ∧ D₀.dk j Set.univ ≠ ⊤ := fun j => by
    have := D₀.haarK j
    have : CompactSpace (RamanujanSelberg.KO x.v j) := (LocalFunctionalEquation.integralGLContinuousMulEquiv x j).symm.toHomeomorph.compactSpace
    exact ⟨(isOpen_univ.measure_pos (D₀.dk j) Set.univ_nonempty).ne', (isCompact_univ.measure_lt_top).ne⟩
  let s : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal (r j) / D₀.dk j Set.univ
  refine ⟨{ D₀ with
    haar := D₀.haar
    dk := fun j => s j • D₀.dk j
    haarK := fun j => by
      have := D₀.haarK j
      have : BorelSpace (RamanujanSelberg.KO x.v j) := ⟨rfl⟩
      exact MeasureTheory.Measure.IsHaarMeasure.smul _ (ENNReal.div_pos
        (by simpa using hr j) (hk j).2).ne' (ENNReal.div_ne_top ENNReal.ofReal_ne_top (hk j).1) }, hψ, fun j => ?_⟩
  show (s j • D₀.dk j) Set.univ = _
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.div_mul_cancel (hk j).1 (hk j).2]

theorem exists_neg (D : LocalCorrespondence.Ms x) : ∃ D' : LocalCorrespondence.Ms x, D'.ψ = D.ψ⁻¹ ∧ D'.dx = D.dx := by
  refine ⟨{ D with
    haar := D.haar
    ψ := D.ψ⁻¹
    cont := ?_
    ne := inv_ne_one.2 D.ne
    self := ?_ }, rfl, rfl⟩
  · exact D.cont.comp continuous_neg
  · have e : {b : x.K | ∀ a, ‖a‖ ≤ 1 → D.ψ⁻¹ (a * b) = 1} = {b | ∀ a, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
      ext b
      simp [AddChar.inv_apply, AddChar.map_neg_eq_inv]
    rw [e]
    exact D.self

def AA (c : x.Kˣ) : x.G (m + 1) := diagonalUnit (tA c)

theorem conductorShiftDiagonal_inv (c : x.Kˣ) : (AA c : x.G (m + 1))⁻¹ = AA c⁻¹ := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  simp [AA, diagonalUnit_val, tA, Matrix.diagonal_mul_diagonal, inv_pow, ← Matrix.diagonal_one]

theorem leftTranslate_mem_whittakerModel_shift (σ : LocalCorrespondence.Irr x (m + 1)) (ψ χ : AddChar x.K Circle) (c : x.Kˣ)
    (h : ∀ a, χ a = ψ (c.val * a)) {W : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ) :
    (fun g => W (AA c * g)) ∈ σ.Wh χ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨Λ.comp (σ.π (AA c)), a, fun u hu h1 (b : σ.V) => ?_, ?_⟩
  · have hv : ∀ i j, (AA c * u * (AA c)⁻¹).val i j = (tA c i).val * u.val i j * (((tA c j)⁻¹ : x.Kˣ) : x.K) := by
      intro i j
      rw [conductorShiftDiagonal_inv]
      simp [AA, diagonalUnit_val, Matrix.diagonal_mul, Matrix.mul_diagonal, tA, inv_pow]
    show Λ (σ.π (AA c) (σ.π u b)) = _ * Λ (σ.π (AA c) b)
    rw [← Module.End.mul_apply, ← map_mul, ← inv_mul_cancel_right (AA c * u) (AA c), map_mul, Module.End.mul_apply, hΛ]
    · congr 2
      rw [h, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hij
      · rw [hv, tA_eq_mul_tA_succ c hij]
        have := (tA c j).ne_zero
        push_cast
        field_simp
      · simp
    · intro i j hij
      rw [hv, hu hij]
      simp
    · intro i
      rw [hv, h1 i]
      simp
  · funext g
    show Λ (σ.π (AA c * g) a) = Λ (σ.π (AA c) (σ.π g a))
    rw [map_mul, Module.End.mul_apply]

theorem comp_mul_right_mem_whittakerModel (σ : LocalCorrespondence.Irr x (m + 1)) (ψ : AddChar x.K Circle) {W : x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ)
    (h : x.G (m + 1)) : (fun g => W (g * h)) ∈ σ.Wh ψ := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  refine ⟨Λ, σ.π h a, hΛ, funext fun g => ?_⟩
  show Λ (σ.π (g * h) a) = _
  rw [map_mul, Module.End.mul_apply]

end ArtinGaloisProofs.DeepPlaceData
