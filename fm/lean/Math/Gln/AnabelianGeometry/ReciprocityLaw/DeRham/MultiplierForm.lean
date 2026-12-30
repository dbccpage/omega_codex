import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GlobalStatements
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Multiplier
open NumberField Filter Topology Matrix

variable {p N : ℕ} [Fact p.Prime] {L : Type} [Field L] {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]}

variable (ρ) in
structure Duality where
  J : Matrix (Fin N) (Fin N) ℚ_[p]
  μ : GaloisGroup L →* ℚ_[p]
  det_ne_zero : J.det ≠ 0
  similitude : ∀ σ, (ρ σ).valᵀ * J * (ρ σ).val = μ σ • J
  continuous : Continuous μ
  eq_one : ∀ σ, ρ σ = 1 → μ σ = 1

theorem nonempty_duality [NeZero N] (h : IsSelfDual ρ) : Nonempty (Duality ρ) := by
  obtain ⟨J, hJ, h⟩ := h
  choose μ hμ using h
  have hJ₀ : J ≠ 0 := fun h => hJ (by simp [h])
  have hone (σ) (hσ : ρ σ = 1) : μ σ = 1 :=
    smul_left_injective ℚ_[p] hJ₀ (by simp [← hμ, hσ])
  have hmul (σ τ) : μ (σ * τ) = μ σ * μ τ := smul_left_injective ℚ_[p] hJ₀ <| calc
    μ (σ * τ) • J = (ρ τ).valᵀ * ((ρ σ).valᵀ * J * (ρ σ).val) * (ρ τ).val := by
      simp [← hμ, mul_assoc]
    _ = (μ σ * μ τ) • J := by rw [hμ, Matrix.mul_smul, Matrix.smul_mul, hμ, mul_smul]
  have hρ : Continuous fun σ => (ρ σ).val := Units.continuous_val.comp (map_continuous ρ)
  exact ⟨J, ⟨⟨μ, hone 1 (map_one ρ)⟩, hmul⟩, hJ, hμ,
    (isClosedEmbedding_smul_left (𝕜 := ℚ_[p]) hJ₀).continuous_iff.2
      (((hρ.matrix_transpose.matrix_mul continuous_const).matrix_mul hρ).congr hμ), hone⟩

def HasWeight (η : GaloisGroup L → ℚ_[p]) (e : AlgebraicClosure L →+* PadicAlgCl p) (w : ℕ) : Prop :=
  ∃ z : ℂ_[p], z ≠ 0 ∧ ∀ᶠ g : LocalGroup p in 𝓝 1, ∀ σ : GaloisGroup L, (∀ x, e (σ x) = g (e x)) →
    η σ • act g z = cyclotomic g ^ w • z

theorem HasWeight.unique [NumberField L] (tate : AxSenTate p) {η : GaloisGroup L → ℚ_[p]}
    {e : AlgebraicClosure L →+* PadicAlgCl p} {a b : ℕ} (ha : HasWeight η e a)
    (hb : HasWeight η e b) : a = b := by
  obtain ⟨x, hx, ha⟩ := ha
  obtain ⟨y, hy, hb⟩ := hb
  obtain ⟨D, res, hres, -⟩ := exists_decomposition e
  obtain ⟨G, hG⟩ := eventually_nhds_one_iff.1 ((ha.and hb).and D.mem_nhds_one)
  by_contra hab
  refine div_ne_zero hx hy (tate.twisted G (b - a) _ (by omega) fun g hg => ?_)
  obtain ⟨⟨ha, hb⟩, hD⟩ := hG g hg
  replace ha := ha _ (hres ⟨g, hD⟩)
  replace hb := hb _ (hres ⟨g, hD⟩)
  rw [zpow_sub₀ (cyclotomic_ne_zero g), zpow_natCast, zpow_natCast]
  simp only [Algebra.smul_def, map_div₀] at ha hb ⊢
  rw [div_mul_div_comm, div_eq_div_iff (by simp [hy]) hy]
  linear_combination act g y * ha - act g x * hb

namespace Duality
variable (D : Duality ρ) (k : Type) [Field k] [Algebra ℚ_[p] k]

def form : LinearMap.BilinForm k (Fin N → k) := (D.J.map (algebraMap _ k)).toBilin'

theorem nondegenerate_form : (D.form k).Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 <| by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_ne_zero]
    exact D.det_ne_zero

variable {k}

theorem form_mulVec (σ : GaloisGroup L) (x y : Fin N → k) :
    D.form k (matrixOver ρ k σ *ᵥ x) (matrixOver ρ k σ *ᵥ y) = D.μ σ • D.form k x y := by
  have h : (matrixOver ρ k σ)ᵀ * D.J.map (algebraMap _ k) * matrixOver ρ k σ =
      D.μ σ • D.J.map (algebraMap _ k) := by
    rw [matrixOver, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, D.similitude]
    ext i j
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul]
    rw [map_mul, Algebra.smul_def]
  rw [form, toBilin'_apply', toBilin'_apply', ← dotProduct_smul, ← smul_mulVec, ← h,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]

theorem stable_orthogonal {W : Submodule k (Fin N → k)}
    (hW : ∀ σ, ∀ x ∈ W, matrixOver ρ k σ *ᵥ x ∈ W) (σ : GaloisGroup L) :
    ∀ y ∈ (D.form k).orthogonal W, matrixOver ρ k σ *ᵥ y ∈ (D.form k).orthogonal W := by
  simp only [LinearMap.BilinForm.mem_orthogonal_iff]
  intro y hy x hx
  have h := D.form_mulVec σ (matrixOver ρ k σ⁻¹ *ᵥ x) y
  rw [hy _ (hW _ x hx)] at h
  simpa [matrixOver, ← Matrix.map_mul] using h

variable [NumberField L]

theorem hasFiniteConstituent {W W' : Submodule (PadicAlgCl p) (Fin N → PadicAlgCl p)}
    (U : Subgroup (GaloisGroup L)) [hU : U.FiniteIndex] (hlt : W < W')
    (hW : ∀ σ, ∀ x ∈ W, matrixOver ρ _ σ *ᵥ x ∈ W) (hW' : ∀ σ, ∀ x ∈ W', matrixOver ρ _ σ *ᵥ x ∈ W')
    (h : ∀ σ ∈ U, ∀ x ∈ W', matrixOver ρ _ σ *ᵥ x - D.μ σ • x ∈ W) : HasFiniteConstituent ρ := by
  refine ⟨_, _, U, ?_, hU, D.stable_orthogonal hW', D.stable_orthogonal hW, fun σ hσ y hy =>
    LinearMap.BilinForm.mem_orthogonal_iff.2 fun x hx => ?_⟩
  · refine Submodule.lt_of_le_of_finrank_lt_finrank (LinearMap.BilinForm.orthogonal_le hlt.le) ?_
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := W'.finrank_le
    simp only [LinearMap.BilinForm.finrank_orthogonal (D.nondegenerate_form (PadicAlgCl p))]
    omega
  · have := LinearMap.BilinForm.mem_orthogonal_iff.1 (D.stable_orthogonal hW σ y hy) _ (h σ hσ x hx)
    rw [map_sub, LinearMap.sub_apply, form_mulVec, LinearMap.map_smul_of_tower,
      LinearMap.smul_apply, sub_eq_zero, ((Group.isUnit σ).map D.μ).smul_left_cancel] at this
    rw [map_sub, this, sub_self]

variable {e : AlgebraicClosure L →+* PadicAlgCl p}

omit [NumberField L] in
theorem exists_hasWeight (h : IsHodgeTate (localRep ρ e)) {a : ℕ}
    (ha : weightPart (localRep ρ e) a ≠ ⊥) : ∃ b ≤ 1, HasWeight D.μ e (a + b) := by
  rw [weightPart, Ne, Submodule.span_eq_bot] at ha
  push Not at ha
  obtain ⟨x, hx, hx₀⟩ := ha
  contrapose! hx₀
  suffices key : ∀ b ≤ 1, weightPart (localRep ρ e) b ≤ LinearMap.ker (D.form _ x) from
    (D.nondegenerate_form _).1 x fun y =>
      sup_le (key 0 zero_le_one) (key 1 le_rfl) (Submodule.eq_top_iff'.1 h y)
  refine fun b hb => Submodule.span_le.2 fun y hy => by_contra fun hxy => hx₀ b hb ⟨_, hxy, ?_⟩
  filter_upwards [hx, hy] with g hx hy σ hσ
  have haction (z) : matrixOver ρ ℂ_[p] σ *ᵥ (act g ∘ z) = action (localRep ρ e) g z :=
    funext fun i => by
      simp [action, localRep_eq ρ hσ, matrixOver, mulVec, dotProduct, Algebra.smul_def]
  have hform : act g (D.form _ x y) = D.form _ (act g ∘ x) (act g ∘ y) := by
    simp [form, toBilin'_apply]
  rw [hform, ← form_mulVec, haction, haction, hx, hy, LinearMap.map_smul_of_tower,
    LinearMap.map_smul_of_tower, LinearMap.smul_apply, smul_smul, ← pow_add, add_comm]

theorem hasWeight_one (tate : AxSenTate p) (h : IsHodgeTate (localRep ρ e))
    (hw : ∀ w ≤ 1, weightPart (localRep ρ e) w ≠ ⊥) : HasWeight D.μ e 1 := by
  obtain ⟨a, ha, h₀⟩ := D.exists_hasWeight h (hw 0 zero_le_one)
  obtain ⟨b, -, h₁⟩ := D.exists_hasWeight h (hw 1 le_rfl)
  have := h₀.unique tate h₁
  rwa [show 0 + a = 1 by omega] at h₀

end Duality
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham.Multiplier
