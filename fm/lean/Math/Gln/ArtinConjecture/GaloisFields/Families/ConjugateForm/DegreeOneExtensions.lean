import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsExistence.TensorDualSum
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.DegreeOneExtensions
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open LocalCorrespondence LocalCorrespondence.LF
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.ConjugateFormLevel
open ArtinGaloisProofs.LocalParameterResInd

variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem im_all (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) :
    (∀ w : x.W, ∃ w', e.Im w' w ∧ deg w' = deg w) ∧ ∀ w' : y.W, ∃ w, e.Im w' w ∧ deg w = deg w' := by
  obtain ⟨f, -, -, h2, -⟩ := (WeilDeligneTheory.weil.sub (chosenModel x).pt (up e).pt (up_le e)).2
  have hle : (chosenModel x).pt.W ≤ (up e).pt.W := Subgroup.relIndex_eq_one.1 ((up_deg e).symm.trans hd)
  have key : ∀ w : x.W, ∃ w', e.Im w' w ∧ deg w = f * deg w' := by
    intro w
    refine ⟨(up e).θ.symm ⟨_, hle ((chosenModel x).θ w).2⟩, (up_im e _ _).2 (by simp), ?_⟩
    rw [← (chosenModel x).deg, ← (up e).deg, MulEquiv.apply_symm_apply]
    exact h2 _ (hle ((chosenModel x).θ w).2)
  have hf : f = 1 := by
    obtain ⟨w', -, hw⟩ := key (WeilDeligneDictionary.WeilDeligneLFactor.modelFrobenius (chosenModel x))
    rw [WeilDeligneDictionary.WeilDeligneLFactor.deg_modelFrobenius] at hw
    have h := congrArg Int.natAbs hw
    simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_mul, Int.natAbs_natCast] at h
    exact Nat.eq_one_of_mul_eq_one_right h.symm
  refine ⟨fun w => ?_, fun w' => ?_⟩
  · obtain ⟨w', hi, h⟩ := key w
    exact ⟨w', hi, by rw [h, hf, Nat.cast_one, one_mul]⟩
  · have hm : ((up e).θ w' : CharactersWithLocalConditions.G) ∈ (chosenModel x).pt.W := ((WeilDeligneTheory.weil.sub _ _ (up_le e)).1.le ((up e).θ w').2).1
    refine ⟨(chosenModel x).θ.symm ⟨_, hm⟩, (up_im e _ _).2 (by simp), ?_⟩
    rw [← (chosenModel x).deg, ← (up e).deg, MulEquiv.apply_symm_apply]
    exact (h2 _ ((up e).θ w').2).trans (by rw [hf, Nat.cast_one, one_mul])

theorem par_iff (e : LocalCorrespondence.Ext x y) (hd : e.deg = 1) {V : WD x n} {R : WD y n} (hr : WD.IsRes e V R)
    (a : Multiset ℂ) :
    (V.Unr ∧ ∀ Φ, deg Φ = -1 → (V.ρ Φ).charpoly.roots = a) ↔
      R.Unr ∧ ∀ Φ, deg Φ = -1 → (R.ρ Φ).charpoly.roots = a := by
  obtain ⟨hxy, hyx⟩ := im_all e hd
  obtain ⟨X, hN, hρ⟩ := id hr
  have hc : ∀ w' w, e.Im w' w → (R.ρ w').charpoly = (V.ρ w).charpoly := fun w' w h => by
    have h1 : R.ρ w' = X.val * V.ρ w * X⁻¹.val := by
      rw [← hρ w' w h, mul_assoc, Units.mul_inv, mul_one]
    rw [h1, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  refine ⟨fun ⟨hu, ha⟩ => ⟨unr_res hr hu, fun Φ hΦ => ?_⟩, fun ⟨hu, ha⟩ => ⟨?_, fun Φ hΦ => ?_⟩⟩
  · obtain ⟨w, hi, h⟩ := hyx Φ
    rw [hc _ _ hi]; exact ha w (h.trans hΦ)
  · rw [unr_iff] at hu ⊢
    refine ⟨?_, fun w hw => ?_⟩
    · rw [hu.1, zero_mul] at hN
      exact X.isUnit.mul_right_eq_zero.1 hN.symm
    · obtain ⟨w', hi, h⟩ := hxy w
      have h1 := hρ w' w hi
      rw [hu.2 w' (h.trans hw), one_mul] at h1
      exact X.isUnit.mul_eq_left.1 h1.symm
  · obtain ⟨w', hi, h⟩ := hxy Φ
    rw [← hc _ _ hi]; exact ha w' (h.trans hΦ)

variable {F F' : Type} [Field F] [NumberField F] [Field F'] [NumberField F'] {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl F'}

theorem val_le (e : LocalCorrespondence.Ext (lf v) (lf w)) {a b : (lf v).K} (h : Valued.v (e.f a) ≤ Valued.v (e.f b)) :
    Valued.v a ≤ Valued.v b := by
  by_contra hc
  rw [not_le] at hc
  have ha : a ≠ 0 := fun h0 => by simp [h0] at hc
  have hpos : ∀ {z : (lf w).K}, z ≠ 0 → 0 < Valued.v z := fun {z} hz =>
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)
  have h1 : Valued.v (b / a) < 1 := by
    rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ha))).2 hc
  have h2 : Tendsto (fun k : ℕ => (b / a) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.2 (Valued.toNormedField.norm_lt_one_iff.2 h1)
  have h3 := ((e.cont.tendsto 0).comp h2)
  simp only [Function.comp_def, map_pow, map_zero] at h3
  have h4 := Valued.toNormedField.norm_lt_one_iff.1 (tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 h3)
  rw [map_div₀, map_div₀, div_lt_one₀ (hpos ((map_ne_zero e.f).2 ha))] at h4
  exact absurd h (not_le.2 h4)

end ArtinGaloisProofs.ConjugateFormLevel
