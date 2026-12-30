import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.PlacesAboveP
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter NumberField Function IsLocalRing Topology
namespace ArtinAllFieldsProofs.BoxDecompositionLift
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Op
open Ch ArtinAllFields.Cx
open ArtinSoluble.L.Loc (Curve Model Z2)
open ArtinSoluble.L.Op (Quad Periods Idx Good)
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} {F : ∀ v, Model 𝔈 (𝒦 v)}

theorem iso_symm_integral (X : ArtinSoluble.L.Op.Frame Q K 𝒦) (v : P) {x : 𝒦 v} (hx : ‖x‖ ≤ 1) :
    (X.iso v).symm x ∈ IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K (X.pl v) := by
  rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, ← Valued.toNormedField.norm_le_one_iff]
  by_contra h
  rw [not_le] at h
  set z := (X.iso v).symm x with hz
  have hz0 : z ≠ 0 := fun e => by rw [e, norm_zero] at h; exact absurd h (by norm_num)
  have h1 : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
  have t1 : Tendsto (fun n : ℕ => z⁻¹ ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.2 h1
  have t2 : Tendsto (fun n : ℕ => X.iso v (z⁻¹ ^ n)) atTop (𝓝 0) := by
    have := ((X.homeo v).continuous.tendsto 0).comp t1
    simpa [Function.comp_def] using this
  have e : ∀ n : ℕ, X.iso v (z⁻¹ ^ n) = x⁻¹ ^ n := fun n => by
    rw [map_pow, map_inv₀, hz, RingEquiv.apply_symm_apply]
  simp only [e] at t2
  have h2 : ‖x⁻¹‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 t2
  have hx0 : x ≠ 0 := fun e => hz0 (by rw [hz, e, map_zero])
  rw [norm_inv] at h2
  have : 1 < ‖x‖ := by
    have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    by_contra hle; rw [not_lt] at hle
    have : 1 ≤ ‖x‖⁻¹ := one_le_inv₀ hpos |>.2 hle
    linarith
  linarith

end ArtinAllFieldsProofs.BoxDecompositionLift
