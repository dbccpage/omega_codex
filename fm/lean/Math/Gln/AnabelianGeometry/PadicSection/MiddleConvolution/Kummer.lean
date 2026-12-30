import Gln.AnabelianGeometry.PadicSection.Basic.Order
import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.Characters

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {W : X.Cover} {χ : X.Galois → ZMod p}

theorem exists_eigenvector (hg : X.geometric ≤ W) (hχ : IsCharacterOn W.fixingSubgroup χ)
    {τ : X.Galois} (hτ : τ ∈ W.fixingSubgroup) (h0 : χ τ ≠ 0) {ζ : X.Ω} (hζ : ζ ^ p = 1) :
    ∃ y ≠ 0, y ^ p ∈ W ∧ ∀ σ ∈ W.fixingSubgroup, σ y = ζ ^ (χ σ).val * y := by
  have onto (i : ZMod p) : ∃ σ ∈ W.fixingSubgroup, χ σ = i :=
    ⟨τ ^ (i / χ τ).val, pow_mem hτ _, by simp [hχ.map_pow hτ, h0]⟩
  choose s hs hsχ using onto
  let E : X.Cover := .fixedField hχ.ker
  have hE : E.fixingSubgroup = hχ.ker := InfiniteGalois.fixingSubgroup_fixedField
    ⟨hχ.ker, hχ.isClosed_ker (InfiniteGalois.fixingSubgroup_isClosed W)⟩
  have key {σ} (hσ : σ ∈ W.fixingSubgroup) (i) : (∀ x ∈ E, σ x = s i x) ↔ χ σ = i := by
    have := SetLike.ext_iff.1 hE ((s i)⁻¹ * σ)
    rw [hχ.mem_ker, and_iff_right (mul_mem (inv_mem (hs i)) hσ), hχ.map_mul (inv_mem (hs i)) hσ,
      hχ.map_inv (hs i), hsχ, neg_add_eq_sub, sub_eq_zero] at this
    simpa [AlgEquiv.symm_apply_eq] using this
  let ψ := AddChar.zmodChar p hζ
  obtain ⟨x, hx⟩ : ∃ x : E, ∑ i, ψ (-i) * s i x ≠ 0 := by
    have li := (linearIndependent_monoidHom E X.Ω).comp
      (fun i => ((s i).toAlgHom.comp E.val).toRingHom.toMonoidHom) fun i j h =>
        (hsχ i).symm.trans ((key (hs i) j).1 fun x hx => DFunLike.congr_fun h ⟨x, hx⟩)
    by_contra! h
    simpa using Fintype.linearIndependent_iff.1 li (fun i => ψ (-i))
      (funext fun x => by simpa using h x) 0
  have act (σ) (hσ : σ ∈ W.fixingSubgroup) :
      σ (∑ i, ψ (-i) * s i x) = ζ ^ (χ σ).val * ∑ i, ψ (-i) * s i x := by
    have hσζ : σ ζ = ζ :=
      hσ ⟨ζ, hg (mem_geometric_of_isAlgebraic (isAlgebraic_of_pow_eq_one (NeZero.ne p) hζ))⟩
    rw [map_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (.addLeft (χ σ)) _ _ fun i => ?_
    change σ (ζ ^ (-i).val * _) = ψ (χ σ) * (ψ (-(χ σ + i)) * s (χ σ + i) x)
    rw [← (key (mul_mem hσ (hs i)) (χ σ + i)).2 (by rw [hχ.map_mul hσ (hs i), hsχ]) x x.2,
      ← mul_assoc, ← ψ.map_add_eq_mul, neg_add, add_neg_cancel_left, map_mul, map_pow, hσζ]
    rfl
  refine ⟨_, hx, mem_iff_forall_fixed.2 fun σ hσ => ?_, act⟩
  rw [map_pow, act σ hσ, mul_pow, pow_right_comm, hζ, one_pow, one_mul]

theorem exists_kummer_generator {η : ValuationSubring X.Ω} (hη : IsPlace X.k η) (hg : X.geometric ≤ W)
    (hu : W ≤ X.universalCover) (hχ : IsCharacterOn W.fixingSubgroup χ)
    (hoff : ∀ (w : ValuationSubring X.Ω) (σ : X.Galois), IsPlace X.k w → w ∉ X.fibre X.geometric η →
      Inertial w σ → χ σ = 0)
    (hram : ∃ w ∈ X.fibre X.geometric η, ∃ σ : X.Galois, Inertial w σ ∧ χ σ ≠ 0 ∧
      ∀ τ ∈ X.geometric.fixingSubgroup, χ (τ * σ * τ⁻¹) = χ σ) :
    ∃ y ζ : X.Ω, IsPrimitiveRoot ζ p ∧ y ^ p ∈ W ∧ X.HasDivisorMod p (y ^ p) (X.fibre X.geometric η) ∧
      ∀ σ ∈ W.fixingSubgroup, σ y = ζ ^ (χ σ).val * y := by
  obtain ⟨w, hwη, σ, hσ, h0, hconj⟩ := hram
  have hp := NeZero.ne p
  have hw := isPlace_of_mem_fibre hη hwη
  have hW := le_universalCover_iff.1 hu
  have hσW := hW w σ hw hσ
  have fixes {f} (hf : f ∈ X.universalCover) : σ f = f := mem_universalCover_iff.1 hf w σ hw hσ
  obtain ⟨π, hπF, hπ⟩ := exists_uniformizer hw
  obtain ⟨ρ, rfl⟩ := IsAlgClosed.exists_pow_nat_eq π (NeZero.pos p)
  have hσρ := fixes ((bot_le : ⊥ ≤ X.universalCover) hπF)
  have tame {y : X.Ω} (hy0 : y ≠ 0) (hy : y ^ p ∈ X.universalCover) :
      ∃ m, X.HasOrder w (y ^ p) m ∧ σ y / y = (σ ρ / ρ) ^ m :=
    (exists_hasOrder hw hy (pow_ne_zero _ hy0)).imp fun m hm =>
      ⟨hm, apply_div_eq_zpow hw hσ hp hπ hm hσρ (fixes hy)⟩
  have hξ : IsPrimitiveRoot (σ ρ / ρ) p := by
    refine IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime ?_ fun h => h0 ?_)
    · rw [div_pow, ← map_pow, hσρ, div_self (hπ.ne_zero hw)]
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω p
    obtain ⟨y, hy0, hy, act⟩ := exists_eigenvector hg hχ hσW h0 hζ.1
    obtain ⟨m, -, e⟩ := tame hy0 (hu hy)
    rwa [act σ hσW, mul_div_cancel_right₀ _ hy0, h, one_zpow, hζ.pow_eq_one_iff_dvd,
      ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at e
  generalize σ ρ / ρ = ξ at hξ tame
  have hζ : IsPrimitiveRoot (ξ ^ (χ σ)⁻¹.val) p :=
    hξ.pow_of_coprime _ (ZMod.val_coe_unit_coprime (.mk0 _ (inv_ne_zero h0)))
  have hζξ : (ξ ^ (χ σ)⁻¹.val) ^ (χ σ).val = ξ := by
    rw [← pow_mul, pow_eq_pow_mod _ hξ.1, ← ZMod.val_mul, inv_mul_cancel₀ h0, ZMod.val_one, pow_one]
  obtain ⟨y, hy0, hy, act⟩ := exists_eigenvector hg hχ hσW h0 hζ.1
  refine ⟨y, _, hζ, hy, fun v hv => ?_, act⟩
  by_cases hvη : v ∈ X.fibre X.geometric η
  · obtain ⟨τ, hτ, rfl⟩ := mem_fibre_iff_smul.1 ((fibre_eq_of_mem hwη).symm.subset hvη)
    obtain ⟨x, rfl⟩ := τ.surjective y
    have hx0 : x ≠ 0 := by simpa using hy0
    obtain ⟨m, hm, e⟩ := tame hx0 (by simpa using apply_mem_of_normal τ.symm (hu hy))
    have hx : σ x = ξ * x := τ.injective <| by
      simpa [hconj τ hτ, hζξ, mem_fixingSubgroup_geometric.1 hτ ξ (isAlgebraic_of_pow_eq_one hp hξ.1)]
        using act _ (hW _ _ hv (inertial_conj hσ τ))
    refine ⟨m, by rwa [← map_pow, hasOrder_smul_iff], fun _ => ?_, absurd hvη⟩
    rw [← hξ.zpow_eq_one_iff_dvd, zpow_sub_one₀ (hξ.ne_zero hp), ← e, hx, mul_div_cancel_right₀ _ hx0,
      mul_inv_cancel₀ (hξ.ne_zero hp)]
  · obtain ⟨m, hm⟩ := exists_hasOrder_of_inertial hv hy0 fun τ hτ => by
      simpa [hoff v τ hv hvη hτ] using act τ (hW v τ hv hτ)
    exact ⟨_, hm.pow p, fun h => absurd h hvη, fun _ => dvd_mul_right _ _⟩

end MainClauses.AnabelianReciprocity.PadicSection.Convolution
