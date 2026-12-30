import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Twist
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Cohomology
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Kummer

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square.IsTwist
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {S : Square X} {z η : ValuationSubring X.Ω}
  {Z₀ : X.Cover} {θ : S.Galois → ZMod p} {V : ValuationSubring S.Ω} (hθ : S.IsTwist z Z₀ θ)
include hθ

theorem apply_eq {d x : S.Galois} (hx : x ∈ S.diagonalInertia) (h : d⁻¹ * x ∈ S.fibreKernel) :
    θ d = θ x := by
  have hk := inv_mem h
  rw [← add_zero (θ x), ← hθ.fibreKernel _ hk, ← hθ.isCharacterOn.map_mul
    (by rw [Subgroup.mem_comap, snd_of_mem_diagonalInertia hx]; exact one_mem _)
    (le_iff_fixingSubgroup_le.1 hθ.isEtale.le (snd_of_mem_fibreKernel hk))]
  simp

theorem restrict_conj (hV : S.IsGauss η V) {γ σ : X.Galois} (hγ : γ ∈ Z₀.fixingSubgroup)
    (hη : γ • η ∈ X.fibre X.geometric η) (hσ : σ ∈ (Z₀ ⊔ X.geometric).fixingSubgroup) :
    γ⁻¹ * σ * γ ∈ (Z₀ ⊔ X.geometric).fixingSubgroup ∧
      hV.restrict θ (γ⁻¹ * σ * γ) = hV.restrict θ σ := by
  rw [mem_fixingSubgroup_sup] at hσ ⊢
  refine ⟨⟨mul_mem (mul_mem (inv_mem hγ) hσ.1) hγ,
    (normal_fixingSubgroup X.geometric).conj_mem' _ hσ.2 γ⟩, ?_⟩
  obtain ⟨τ, hτ, hτη⟩ := mem_fibre_iff_smul.1 hη
  obtain ⟨g, hg, -, rfl⟩ := hV.exists_lift (δ := τ⁻¹ * γ) (γ := γ)
    (by rw [mul_smul, ← hτη, inv_smul_smul]) fun a ha =>
      (mem_fixingSubgroup_geometric.1 (inv_mem hτ) _ ((isAlgebraic_apply_iff γ).2 ha)).symm
  obtain ⟨d, hd, h₁, rfl⟩ := hV.exists_snd_eq hσ.2
  rw [hV.restrict_conj _ hg hd h₁, hV.restrict_snd _ hd h₁,
    ← hθ.isCharacterOn.map_conj (b := d) (inv_mem (Subgroup.mem_comap.2 hγ)) hσ.1, inv_inv]

variable [CurveTheory]

theorem restrict_unramified (hV : S.IsGauss η V) (w : ValuationSubring X.Ω) (σ : X.Galois)
    (hw : IsPlace X.k w) (hη : w ∉ X.fibre X.geometric η) (hσ : Inertial w σ) : hV.restrict θ σ = 0 := by
  obtain ⟨d, hd, h₁, rfl⟩ := hV.exists_snd_eq ((Curve.inertial_iff hw).1 hσ).2
  rw [hV.restrict_snd _ hd h₁]
  exact hθ.fibreKernel d ((hV.mem_fibreKernel_iff hd h₁).2 (mem_puncturedKernel hw hη hσ))

theorem restrict_ramified (hV : S.IsGauss η V) : ∃ w ∈ X.fibre X.geometric η, ∃ σ : X.Galois,
    Inertial w σ ∧ hV.restrict θ σ ≠ 0 ∧
      ∀ τ ∈ X.geometric.fixingSubgroup, hV.restrict θ (τ * σ * τ⁻¹) = hV.restrict θ σ := by
  obtain ⟨x, hx, hθx⟩ := hθ.diagonal
  obtain ⟨w, hw, d, hd, h₁, h₂, hdx⟩ := hV.exists_inertial hx
  refine ⟨w, hw, _, h₂, ?_⟩
  rw [hV.restrict_snd _ hd h₁, hθ.apply_eq hx hdx]
  refine ⟨hθx, fun τ hτ => ?_⟩
  obtain ⟨g, hg, -, rfl⟩ := hV.exists_snd_eq hτ
  have := hV.restrict_conj θ (inv_smul_eq_iff.2 hg.symm) hd h₁
  rw [map_inv, inv_inv, inv_inv] at this
  rw [this, ← hθ.conj x hx g]
  refine hθ.apply_eq (conj_mem_diagonalInertia hx g) ?_
  simpa [mul_assoc] using S.normal_fibreKernel.conj_mem _ hdx g

theorem exists_generatesFibre (hζ : ∃ ζ : X.k, IsPrimitiveRoot ζ p) (hV : S.IsGauss η V) :
    ∃ y, S.GeneratesFibre Z₀ θ V y ∧ y ^ p ∈ Z₀ ⊔ X.geometric ∧
      X.HasDivisorMod p (y ^ p) (X.fibre X.geometric η) ∧
      ∀ γ ∈ Z₀.fixingSubgroup, γ • η ∈ X.fibre X.geometric η → γ y / y ∈ Z₀ ⊔ X.geometric := by
  obtain ⟨ζ₀, hζ₀⟩ := hζ
  obtain ⟨y, ζ, hζ, hyp, hdiv, hy⟩ := exists_kummer_generator hV.isPlace le_sup_right
    (sup_le hθ.isEtale.le X.geometric_le_universalCover)
    (hV.isCharacterOn_restrict hθ.isCharacterOn le_sup_right
      fun _ _ _ h => (mem_fixingSubgroup_sup.1 h).1)
    (hθ.restrict_unramified hV) (hθ.restrict_ramified hV)
  have hy0 : y ≠ 0 := ne_zero_pow (NeZero.ne p) hdiv.ne_zero
  refine ⟨y, fun d hd h₁ h₂ => ?_, hyp, hdiv, fun γ hγ hη => mem_iff_forall_fixed.2 fun σ hσ => ?_⟩
  · rw [hy _ (mem_fixingSubgroup_sup.2 ⟨h₂, S.snd_mem_geometric h₁⟩), hV.restrict_snd _ hd h₁,
      mul_eq_right₀ hy0, hζ.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]
  · have hγζ : γ ζ = ζ := by
      obtain ⟨i, -, rfl⟩ :=
        (hζ₀.map_of_injective (algebraMap X.k X.Ω).injective).eq_pow_of_pow_eq_one hζ.pow_eq_one
      rw [map_pow, apply_algebraMap]
    obtain ⟨hm, he⟩ := hθ.restrict_conj hV hγ hη hσ
    have : σ (γ y) = γ ((γ⁻¹ * σ * γ) y) := (γ.apply_symm_apply _).symm
    rw [map_div₀, this, hy _ hm, he, hy σ hσ, map_mul, map_pow, hγζ,
      mul_div_mul_left _ _ (pow_ne_zero _ (hζ.ne_zero (NeZero.ne p)))]

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square.IsTwist
