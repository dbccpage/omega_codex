import Gln.ArtinConjecture.GaloisFields.Topology.ConeFan.OpenCone
set_option autoImplicit false
open NumberField Matrix
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.OrderedFanCone
open ArtinGalois.Z ArtinGalois.LoewnerFineOrderedFan ArtinGalois.OpenConeFanExistence

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

def Q : Set X.H := {z | ∀ σ, (hm (z σ)).PosSemidef}

theorem cone_sub_Q {z : X.H} (h : z ∈ X.cone) : z ∈ Q X := fun σ => (h σ).posSemidef

theorem Q_add {z w : X.H} (hz : z ∈ Q X) (hw : w ∈ Q X) : z + w ∈ Q X := fun σ => by
  show (hm (z σ + w σ)).PosSemidef
  rw [hermitianMatrix_add_distrib]; exact (hz σ).add (hw σ)

theorem Q_smul {z : X.H} (hz : z ∈ Q X) {c : ℝ} (hc : 0 ≤ c) : c • z ∈ Q X := fun σ => by
  show (hm (c • z σ)).PosSemidef
  rw [hermitianMatrix_smul_ofReal]; exact (hz σ).smul (Complex.zero_le_real.mpr hc)

theorem cone_add {z w : X.H} (hz : z ∈ X.cone) (hw : w ∈ X.cone) : z + w ∈ X.cone := fun σ => by
  show (hm (z σ + w σ)).PosDef
  rw [hermitianMatrix_add_distrib]; exact (hz σ).add (hw σ)

theorem hm_sub_smul_hm (y x : X.H) (c : ℝ) (σ : X.Φ) :
    hm (y σ) - (c : ℂ) • hm (x σ) = hm ((y - c • x) σ) := by
  rw [Pi.sub_apply, Pi.smul_apply, sub_eq_add_neg (y σ) _, hermitianMatrix_add_distrib, hm_neg, hermitianMatrix_smul_ofReal, sub_eq_add_neg]

theorem smul_hm_sub_hm (y x : X.H) (c : ℝ) (σ : X.Φ) :
    (c : ℂ) • hm (x σ) - hm (y σ) = hm ((c • x - y) σ) := by
  rw [Pi.sub_apply, Pi.smul_apply, sub_eq_add_neg (c • x σ) _, hermitianMatrix_add_distrib, hm_neg, hermitianMatrix_smul_ofReal, sub_eq_add_neg]

def box (δ : ℝ) (x : X.H) : Set X.H :=
  {y | ∃ s : ℝ, 0 < s ∧ y - ((1 - δ) * s) • x ∈ X.cone ∧ ((1 + δ) * s) • x - y ∈ X.cone}

def cov (δ : ℝ) : Set (Set X.H) := {V | ∃ x ∈ X.cone, V = box X δ x}

theorem near_of_box {ε δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : δ = ε / 4) {x y₁ y₂ : X.H} (hx : x ∈ X.cone)
    (h1 : y₁ ∈ box X δ x) (h2 : y₂ ∈ box X δ x) : Near X ε y₁ y₂ := by
  obtain ⟨s₁, hs₁, a1, b1⟩ := h1
  obtain ⟨s₂, hs₂, a2, b2⟩ := h2
  refine ⟨s₂ / s₁, div_pos hs₂ hs₁, fun σ => ⟨?_, ?_⟩⟩
  · rw [hm_sub_smul_hm]
    have c1 : 0 ≤ (1 - ε) * (s₂ / s₁) := mul_nonneg (by linarith) (div_pos hs₂ hs₁).le
    have c2 : 0 ≤ (1 - δ) * s₂ - (1 - ε) * (s₂ / s₁) * ((1 + δ) * s₁) := by
      have : (1 - δ) * s₂ - (1 - ε) * (s₂ / s₁) * ((1 + δ) * s₁) = s₂ * ((1 - δ) - (1 - ε) * (1 + δ)) := by
        field_simp
      rw [this]; apply mul_nonneg hs₂.le; rw [hδ]; nlinarith
    have e : y₂ - ((1 - ε) * (s₂ / s₁)) • y₁ = (y₂ - ((1 - δ) * s₂) • x) +
        ((1 - ε) * (s₂ / s₁)) • (((1 + δ) * s₁) • x - y₁) +
        ((1 - δ) * s₂ - (1 - ε) * (s₂ / s₁) * ((1 + δ) * s₁)) • x := by module
    rw [e]
    exact Q_add X (Q_add X (cone_sub_Q X a2) (Q_smul X (cone_sub_Q X b1) c1)) (Q_smul X (cone_sub_Q X hx) c2) σ
  · rw [smul_hm_sub_hm]
    have c1 : 0 ≤ (1 + ε) * (s₂ / s₁) := mul_nonneg (by linarith) (div_pos hs₂ hs₁).le
    have c2 : 0 ≤ (1 + ε) * (s₂ / s₁) * ((1 - δ) * s₁) - (1 + δ) * s₂ := by
      have : (1 + ε) * (s₂ / s₁) * ((1 - δ) * s₁) - (1 + δ) * s₂ = s₂ * ((1 + ε) * (1 - δ) - (1 + δ)) := by
        field_simp
      rw [this]; apply mul_nonneg hs₂.le; rw [hδ]; nlinarith
    have e : ((1 + ε) * (s₂ / s₁)) • y₁ - y₂ = ((1 + ε) * (s₂ / s₁)) • (y₁ - ((1 - δ) * s₁) • x) +
        ((1 + ε) * (s₂ / s₁) * ((1 - δ) * s₁) - (1 + δ) * s₂) • x + (((1 + δ) * s₂) • x - y₂) := by module
    rw [e]
    exact Q_add X (Q_add X (Q_smul X (cone_sub_Q X a1) c1) (Q_smul X (cone_sub_Q X hx) c2)) (cone_sub_Q X b2) σ

theorem near_mono {ε ε' : ℝ} (h : ε' ≤ ε) {y₁ y₂ : X.H} (hy : y₁ ∈ X.cone) (hn : Near X ε' y₁ y₂) :
    Near X ε y₁ y₂ := by
  obtain ⟨s, hs, hh⟩ := hn
  have hc : 0 ≤ (ε - ε') * s := mul_nonneg (by linarith) hs.le
  have q1 : y₂ - ((1 - ε') * s) • y₁ ∈ Q X := fun σ => by rw [← hm_sub_smul_hm]; exact (hh σ).1
  have q2 : ((1 + ε') * s) • y₁ - y₂ ∈ Q X := fun σ => by rw [← smul_hm_sub_hm]; exact (hh σ).2
  refine ⟨s, hs, fun σ => ⟨?_, ?_⟩⟩
  · rw [hm_sub_smul_hm]
    have e : y₂ - ((1 - ε) * s) • y₁ = (y₂ - ((1 - ε') * s) • y₁) + ((ε - ε') * s) • y₁ := by module
    rw [e]; exact Q_add X q1 (Q_smul X (cone_sub_Q X hy) hc) σ
  · rw [smul_hm_sub_hm]
    have e : ((1 + ε) * s) • y₁ - y₂ = (((1 + ε') * s) • y₁ - y₂) + ((ε - ε') * s) • y₁ := by module
    rw [e]; exact Q_add X q2 (Q_smul X (cone_sub_Q X hy) hc) σ

end ArtinGaloisProofs.OrderedFanCone
