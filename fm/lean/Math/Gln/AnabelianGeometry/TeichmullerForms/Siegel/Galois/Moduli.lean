import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Existence
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Automorphisms
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Uniqueness

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
open Matrix Filter Topology

open AbelianUniformBounds (ProfiniteIntegerRing)

variable {p : ℕ} [hp : Fact p.Prime] {n : Type} [Fintype n] [DecidableEq n]

theorem hasBasis_congr {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℤ_[p]) :
    (𝓝 A).HasBasis (fun _ : ℕ => True) fun N => {B | Congr (p ^ N) B A} := by
  have h1 : (1 : ℝ) < p := Nat.one_lt_cast.2 hp.out.one_lt
  have h0 : 0 < (p : ℝ)⁻¹ := by positivity
  refine (Metric.nhds_basis_closedBall_pow (x := of.symm A) h0 (inv_lt_one_of_one_lt₀ h1)).congr
    (fun _ => .rfl) fun N _ => Set.ext fun B => ?_
  simp only [Metric.mem_closedBall, dist_pi_le_iff (pow_pos h0 N).le]
  refine forall₂_congr fun i j => ?_
  rw [Nat.cast_pow, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  simp [dist_eq_norm]

theorem Congr.isUnit {ρ : Matrix n n ℤ_[p]} (h : Congr p ρ 1) : IsUnit ρ := by
  have : (IsLocalRing.residue ℤ_[p]).mapMatrix ρ = (IsLocalRing.residue ℤ_[p]).mapMatrix 1 :=
    Matrix.ext fun i j => Ideal.Quotient.eq.2 <| by
      rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
      exact h i j
  rw [isUnit_iff_isUnit_det, ← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, this]
  simp

variable {ψ : ℚ_[p] → ℂ} {ϑ : (n ⊕ n → ℚ_[p]) → ℂ} {τ τ' : Matrix n n ℂ}
  {w w' ρ ρ' : Matrix (n ⊕ n) (n ⊕ n) ℤ_[p]} {σ : ℂ ≃+* ℂ} {u : Matrix (n ⊕ n) (n ⊕ n) ProfiniteIntegerRing}

theorem act_identity (y : n ⊕ n → ℚ_[p]) : act 1 y = y :=
  (congrArg (· *ᵥ y) (PadicInt.Coe.ringHom.mapMatrix).map_one).trans (one_mulVec y)

theorem exists_moebius (hτ : τ ∈ upperHalfSpace n) (hτ' : τ' ∈ upperHalfSpace n) (hw : IsUnit w) (hw' : IsUnit w')
    {κ : ℂ} (h : ∀ y, theta τ' (act w' y) = κ * theta τ (act w y)) :
    ∃ γ, IsSimilitude 1 γ ∧ ofInt ℤ_[p] γ = w' * w⁻¹ ∧ τ' = moebius γ τ := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := uniqueness p n τ hτ τ' hτ' (PadicInt.Coe.ringHom.mapMatrix (w' * w⁻¹)) κ
    ((isUnit_iff_isUnit_det _).1 ((hw'.mul (isUnit_nonsing_inv_iff.2 hw)).map _)).ne_zero fun y => by
      change theta τ' (act (w' * w⁻¹) y) = _
      rw [Theta.act_mul, h, ← Theta.act_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hw), act_identity]
  exact ⟨γ, h₁, Matrix.ext fun i j => Subtype.ext (congrFun₂ h₂ i j).symm, h₃⟩

theorem isUnit_of_hasPeriod (H : HasPeriod ψ ϑ τ w) : IsUnit w := H.marking.choose_spec.1.isUnit

omit [DecidableEq n] in
theorem exists_factor (H : HasPeriod ψ ϑ τ w) (h0 : ϑ ≠ 0) : ∃ c : ℂ, c ≠ 0 ∧ ∀ y, ϑ y = c * theta τ (act w y) :=
  H.eq.imp fun c h => ⟨fun hc => h0 (funext fun y => by simp [h, hc]), h⟩

theorem eq_of_act (h : IsThetaNull ψ ϑ) (h0 : ϑ ≠ 0) (hρ : Congr (p ^ 2) ρ 1) (hρ' : Congr (p ^ 2) ρ' 1) {c : ℂ}
    (hc : ∀ y, ϑ (act ρ' y) = c * ϑ (act ρ y)) : ρ' = ρ := by
  obtain ⟨τ, w, H⟩ := h
  obtain ⟨κ, hκ, k⟩ := exists_factor H h0
  have hw := isUnit_of_hasPeriod H
  have hu {ρ} (h : Congr (p ^ 2) ρ 1) : IsUnit (w * ρ) := hw.mul (h.of_dvd (dvd_pow_self p two_ne_zero)).isUnit
  obtain ⟨γ, h₁, h₂, h₃⟩ := exists_moebius H.mem H.mem (hu hρ) (hu hρ') (κ := c) fun y =>
    mul_left_cancel₀ hκ (by rw [Theta.act_mul, Theta.act_mul, mul_left_comm, ← k, ← k, hc])
  have hd := (isUnit_iff_isUnit_det _).1 (hu hρ)
  have : Congr (p ^ 2) (ofInt ℤ_[p] γ) (ofInt ℤ_[p] 1) := by
    rw [h₂, ofInt_one, ← mul_nonsing_inv _ hd]
    exact ((Congr.refl w).mul (hρ'.trans hρ.symm)).mul (.refl _)
  obtain rfl := eq_one_of_moebius_eq H.mem h₁.pairing_eq h₃.symm (q := p ^ 2) (by nlinarith [hp.out.two_le])
    fun i j => by
      rw [Nat.cast_pow, ← PadicInt.pow_p_dvd_int_iff, Int.cast_sub, ← Nat.cast_pow]
      exact this i j
  exact hw.mul_left_cancel (by rw [← nonsing_inv_mul_cancel_right _ (w * ρ') hd, ← h₂, ofInt_one, one_mul])

theorem IsConjugate.act_eq (h : IsConjugate σ τ τ u) (H : HasPeriod ψ ϑ τ w) (h0 : ϑ ≠ 0) :
    ∃ c : ℂ, ∀ y, σ (ϑ y) = c * ϑ (act (w⁻¹ * u.map (toPadic p) * w) y) := by
  obtain ⟨κ, hκ, k⟩ := exists_factor H h0
  obtain ⟨κ', k'⟩ := (h.hasPeriod H).eq
  refine ⟨κ' / κ, fun y => (k' y).trans ?_⟩
  rw [k, ← Theta.act_mul, mul_assoc w⁻¹,
    mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (isUnit_of_hasPeriod H))]
  field_simp

theorem Congr.conj {q : ℕ} (h : Congr q u 1) (hw : IsUnit w) : Congr q (w⁻¹ * u.map (toPadic p) * w) 1 := by
  simpa [nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 hw)] using
    ((Congr.refl w⁻¹).mul (h.map (toPadic p))).mul (.refl w)

theorem IsModulus.isAlgebraic {t : ℂ} (ht : IsModulus τ t) (H : HasPeriod ψ ϑ τ w) (h0 : ϑ ≠ 0) {K : Subfield ℂ}
    (hK : Countable K) (hϑ : ∀ y, ϑ y ∈ K) : IsAlgebraic K t := by
  obtain ht | ⟨y, z, rfl⟩ := ht
  · exact (isAlgebraic_of_isOfFinOrder ht).tower_top K
  refine (SiegelZilberPink.F.complexAutOfAlgIndependent_of SiegelZilberPink.F.complexAutExtension_holds K hK).2.1 _ ((Set.countable_range
    fun x : (n ⊕ n → n ⊕ n → ℤ) × _ × _ =>
      ratTheta (moebius (of x.1) τ) x.2.1 / ratTheta (moebius (of x.1) τ) x.2.2).mono ?_)
  rintro _ ⟨σ, hσ, rfl⟩
  obtain ⟨τ', u, h⟩ := exists_isConjugate σ H.mem
  have H' := h.hasPeriod H
  rw [show σ ∘ ϑ = ϑ from funext fun y => hσ _ (hϑ y)] at H'
  obtain ⟨c, k⟩ := H.eq
  obtain ⟨c', hc', k'⟩ := exists_factor H' h0
  obtain ⟨γ, -, -, rfl⟩ := exists_moebius H.mem H'.mem (isUnit_of_hasPeriod H) (isUnit_of_hasPeriod H')
    (κ := c'⁻¹ * c) fun y => by rw [mul_assoc, ← k, k', inv_mul_cancel_left₀ hc']
  obtain ⟨κ, hκ, hv⟩ := h.eq
  obtain ⟨y', hy⟩ := adelicTheta_mem_range (moebius γ τ) y u
  obtain ⟨z', hz⟩ := adelicTheta_mem_range (moebius γ τ) z u
  rw [map_div₀, hv, hv, mul_div_mul_left _ _ hκ, ← hy, ← hz]
  exact ⟨(of.symm γ, y', z'), rfl⟩

omit [DecidableEq n]

theorem isLocallyConstant_of_hasPeriod (H : HasPeriod ψ ϑ τ w) : IsLocallyConstant ϑ := by
  obtain ⟨c, k⟩ := H.eq
  rw [funext k]
  exact ((isLocallyConstant_theta τ).comp_continuous (continuous_const.matrix_mulVec continuous_id)).comp (c * ·)

theorem countable_range_of_hasPeriod (H : HasPeriod ψ ϑ τ w) : (Set.range ϑ).Countable := by
  refine (Set.countable_range fun r : n ⊕ n → ℚ => ϑ fun i => r i).mono (Set.range_subset_iff.2 fun y => ?_)
  exact (DenseRange.piMap fun _ : n ⊕ n => Padic.denseRange_ratCast p).mem_nhds
    ((isLocallyConstant_of_hasPeriod H).eventually_eq y)

theorem isAlgebraic_character (H : HasPeriod ψ ϑ τ w) (t : ℚ_[p]) : IsAlgebraic ℚ (ψ t) := by
  obtain ⟨ν, -, h⟩ := H.marking
  rw [h]
  exact isAlgebraic_of_isOfFinOrder ((Complex.isPrimitiveRoot_exp_rat _).isOfFinOrder (Rat.den_ne_zero _))

theorem map_character (H : HasPeriod ψ ϑ τ w) (σ : ℂ ≃+* ℂ) (t : ℚ_[p]) :
    σ (ψ t) = ψ ((padicCyclotomic p σ : ℤ_[p]) * t) := by
  obtain ⟨ν, -, h⟩ := H.marking
  rw [h, h, map_stdChar, mul_left_comm]

end MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
