import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.WithoutConnectedness
import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.PushedVertices
import Gln.ArtinConjecture.GaloisFields.Topology.Subdivision.WeakApproximation
import Gln.ArtinConjecture.GaloisFields.Lattices.MahlerCriterion.InfinitePlaceTuples
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.v6_sc
open ArtinGalois.Z ArtinGaloisProofs.RelativeWhitneyForms
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem nr_flip {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1) {a b : X.H} (h : ArtinGalois.LoewnerFineOrderedFan.Near X δ a b) :
    LoewnerBetweenMultiples X (1 + δ)⁻¹ (1 - δ)⁻¹ b a := by
  obtain ⟨s, hs, hh⟩ := h
  have hp : 0 < (1 + δ) * s := mul_pos (by linarith) hs
  have hm' : 0 < (1 - δ) * s := mul_pos (by linarith) hs
  refine ⟨s⁻¹, inv_pos.2 hs, fun σ => ⟨?_, ?_⟩⟩
  · have e : hm (a σ) - (((1 + δ)⁻¹ * s⁻¹ : ℝ) : ℂ) • hm (b σ) =
        ((((1 + δ) * s)⁻¹ : ℝ) : ℂ) • ((((1 + δ) * s : ℝ) : ℂ) • hm (a σ) - hm (b σ)) := by
      rw [← mul_inv, smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hp.ne', Complex.ofReal_one,
        one_smul]
    rw [e]; exact (hh σ).2.smul (by exact_mod_cast (inv_pos.2 hp).le)
  · have e : (((1 - δ)⁻¹ * s⁻¹ : ℝ) : ℂ) • hm (b σ) - hm (a σ) =
        ((((1 - δ) * s)⁻¹ : ℝ) : ℂ) • (hm (b σ) - (((1 - δ) * s : ℝ) : ℂ) • hm (a σ)) := by
      rw [← mul_inv, smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hm'.ne', Complex.ofReal_one,
        one_smul]
    rw [e]; exact (hh σ).1.smul (by exact_mod_cast (inv_pos.2 hm').le)

theorem nr_mono {lo hi lo' hi' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') {x y : X.H} (hx : x ∈ X.cone)
    (h : LoewnerBetweenMultiples X lo hi x y) : LoewnerBetweenMultiples X lo' hi' x y := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨s, hs, fun σ => ⟨?_, ?_⟩⟩
  · have e : hm (y σ) - ((lo' * s : ℝ) : ℂ) • hm (x σ) =
        (hm (y σ) - ((lo * s : ℝ) : ℂ) • hm (x σ)) + (((lo - lo') * s : ℝ) : ℂ) • hm (x σ) := by
      rw [sub_mul, Complex.ofReal_sub, sub_smul]; abel
    rw [e]
    exact (h σ).1.add ((hx σ).posSemidef.smul (by exact_mod_cast mul_nonneg (sub_nonneg.2 hl) hs.le))
  · have e : ((hi' * s : ℝ) : ℂ) • hm (x σ) - hm (y σ) =
        (((hi * s : ℝ) : ℂ) • hm (x σ) - hm (y σ)) + (((hi' - hi) * s : ℝ) : ℂ) • hm (x σ) := by
      rw [sub_mul, Complex.ofReal_sub, sub_smul]; abel
    rw [e]
    exact (h σ).2.add ((hx σ).posSemidef.smul (by exact_mod_cast mul_nonneg (sub_nonneg.2 hh) hs.le))

theorem near_smul_right {ε r : ℝ} (hr : 0 < r) {x y : X.H} (h : ArtinGalois.LoewnerFineOrderedFan.Near X ε x y) :
    ArtinGalois.LoewnerFineOrderedFan.Near X ε x (r • y) := by
  obtain ⟨s, hs, h⟩ := h
  refine ⟨r * s, mul_pos hr hs, fun σ => ⟨?_, ?_⟩⟩
  · have e : hm ((r • y) σ) - (((1 - ε) * (r * s) : ℝ) : ℂ) • hm (x σ) =
        (r : ℂ) • (hm (y σ) - (((1 - ε) * s : ℝ) : ℂ) • hm (x σ)) := by
      rw [show (1 - ε) * (r * s) = r * ((1 - ε) * s) by ring, Pi.smul_apply, ArtinGaloisProofs.CapProductCycle.hermitianOfCoords_smul, smul_sub,
        smul_smul, ← Complex.ofReal_mul]
    rw [e]; exact (h σ).1.smul (by exact_mod_cast hr.le)
  · have e : (((1 + ε) * (r * s) : ℝ) : ℂ) • hm (x σ) - hm ((r • y) σ) =
        (r : ℂ) • ((((1 + ε) * s : ℝ) : ℂ) • hm (x σ) - hm (y σ)) := by
      rw [show (1 + ε) * (r * s) = r * ((1 + ε) * s) by ring, Pi.smul_apply, ArtinGaloisProofs.CapProductCycle.hermitianOfCoords_smul, smul_sub,
        smul_smul, ← Complex.ofReal_mul]
    rw [e]; exact (h σ).2.smul (by exact_mod_cast hr.le)

theorem zero_not_cone : (0 : X.H) ∉ X.cone := fun h => by
  obtain ⟨σ⟩ := Fintype.card_pos_iff.1 (ArtinGaloisProofs.z4trunc.card_pos X)
  have h1 := (h σ).det_pos
  have e : hm ((0 : X.H) σ) = 0 := by
    show hm (0 : Fin N → Fin N → ℝ) = 0
    simpa using ArtinGaloisProofs.CapProductCycle.hermitianOfCoords_smul 0 (0 : Fin N → Fin N → ℝ)
  have : Nonempty (Fin N) := ⟨⟨0, X.pos⟩⟩
  rw [e, Matrix.det_zero] at h1
  exact lt_irrefl _ h1

theorem near_nhds {δ : ℝ} (hδ : 0 < δ) {x : X.H} (hx : x ∈ X.cone) :
    {y | y ∈ X.cone ∧ ArtinGalois.LoewnerFineOrderedFan.Near X δ x y} ∈ 𝓝 x := by
  have hc : ∀ σ : X.Φ, Continuous fun y : X.H => hm (y σ) := fun σ =>
    ArtinGaloisProofs.StabilizerFiniteness.hm_continuous₂.comp (continuous_apply σ)
  have hh : ∀ (σ : X.Φ) (r : ℝ) (y : X.H), ((r : ℂ) • hm (y σ)).IsHermitian := fun σ r y => by
    rw [← ArtinGaloisProofs.CapProductCycle.hermitianOfCoords_smul]; exact ArtinGaloisProofs.StabilizerFiniteness.hm_isHermitian _
  have h1 : ∀ σ : X.Φ, ∀ᶠ y in 𝓝 x, (hm (y σ) - ((1 - δ : ℝ) : ℂ) • hm (x σ)).PosDef := fun σ => by
    refine (ArtinGaloisProofs.StabilizerFiniteness.isOpen_setOf_posDef_of_isHermitian (fun y : X.H => hm (y σ) - ((1 - δ : ℝ) : ℂ) • hm (x σ))
      ((hc σ).sub continuous_const) fun y => (ArtinGaloisProofs.StabilizerFiniteness.hm_isHermitian _).sub (hh σ _ x)).mem_nhds ?_
    show (hm (x σ) - _).PosDef
    rw [show hm (x σ) - ((1 - δ : ℝ) : ℂ) • hm (x σ) = (δ : ℂ) • hm (x σ) by
      rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul, sub_sub_cancel]]
    exact (hx σ).smul (by exact_mod_cast hδ)
  have h2 : ∀ σ : X.Φ, ∀ᶠ y in 𝓝 x, (((1 + δ : ℝ) : ℂ) • hm (x σ) - hm (y σ)).PosDef := fun σ => by
    refine (ArtinGaloisProofs.StabilizerFiniteness.isOpen_setOf_posDef_of_isHermitian (fun y : X.H => ((1 + δ : ℝ) : ℂ) • hm (x σ) - hm (y σ))
      (continuous_const.sub (hc σ)) fun y => (hh σ _ x).sub (ArtinGaloisProofs.StabilizerFiniteness.hm_isHermitian _)).mem_nhds ?_
    show (_ - hm (x σ)).PosDef
    rw [show ((1 + δ : ℝ) : ℂ) • hm (x σ) - hm (x σ) = (δ : ℂ) • hm (x σ) by
      rw [Complex.ofReal_add, add_smul, Complex.ofReal_one, one_smul, add_sub_cancel_left]]
    exact (hx σ).smul (by exact_mod_cast hδ)
  filter_upwards [(ArtinGaloisProofs.StabilizerFiniteness.cone_open X).mem_nhds hx, Filter.eventually_all.2 h1, Filter.eventually_all.2 h2]
    with y hy a1 a2
  show y ∈ X.cone ∧ ArtinGalois.LoewnerFineOrderedFan.Near X δ x y
  refine ⟨hy, 1, one_pos, fun σ => ?_⟩
  rw [mul_one, mul_one]
  exact ⟨(a1 σ).posSemidef, (a2 σ).posSemidef⟩

end ArtinGaloisProofs.v6_sc
