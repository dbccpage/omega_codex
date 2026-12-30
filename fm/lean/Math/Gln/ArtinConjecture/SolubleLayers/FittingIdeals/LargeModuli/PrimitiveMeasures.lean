import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.MainRepresentation.UniversalTwist
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.MeasureHypotheses
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinSoluble.R
open IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {S : Set (Place p)} {k : Type} [Field k]

variable (k) in
theorem Setting.IsLarge.not_isNilpotent (hS : D.IsLarge S) [CharP k p] (t b : Bool) :
    ¬ IsNilpotent ((D.univ (D.PermutationModuleBar k) b S).SelmerDeterminant (Iwasawa k (Cl D.K.toSubgroup S)) (D.side t) S) := by
  let f := ZMod.castHom (dvd_refl p) k
  have h := Main.selDet_univ_map D (ρ := D.PermutationModuleBar (ZMod p)) (D.V_isRep 1 (by simp) (by simp) hS.pPlaces_subset)
    (.xi (Main.side_le D t) hS.toIsLevel) f b
  rw [Main.permutationModuleBar_map, show D.univ (D.PermutationModuleBar (ZMod p)) b S = D.VbarUniversalTwist (ZMod p) S b.toNat by
    ext g i j
    by_cases e : i = D.act g j <;> cases b <;> simp [MatRep.twistBy_apply, VbarUniversalTwist, PermutationModuleBar, V_apply, e]] at h
  rintro ⟨n, e⟩
  exact hS.L2 S hS.1 le_rfl (D.side t) (by cases t <;> simp) b.toNat
    ((IsNilpotent.map_iff (mapCoeff_injective f.injective)).1 ⟨n, h.pow_pow.eq_zero_iff.1 e⟩)

variable (X) in
theorem Moduli.axis_sub_one (x : D.W) : X.axis₀ (D.θ₀ x) - 1 ∈ maximalIdeal X.Λbar := by
  have := X.axis_finite.to_isIntegral.isLocalHom X.axis_injective
  rw [← map_one X.axis₀, ← map_sub]
  refine map_nonunit X.axis _ fun h => ?_
  simpa [D.constantCoeff_θ₀] using h.map MvPowerSeries.constantCoeff

variable (X) in
theorem Moduli.isRep_V (hS : pPlaces p ⊆ S) : X.V.IsRep X.Λbar S := by
  rw [Slice.V, D.V_map]; exact D.V_isRep _ (by simp) (axis_sub_one X) hS

theorem Moduli.truth_residual (hX : X.Laws) (f : X.Λ →+* k) [IsLocalHom f] (t b : Bool) (hS : D.IsModulus S) :
    Associated (mapCoeff _ f (X.Θ t b S)) ((D.univ (D.PermutationModuleBar k) b S).SelmerDeterminant (Iwasawa k (Cl D.K.toSubgroup S)) (D.side t) S) := by
  have : CA.IsCNL X.Λbar := CA.isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective
  let g : X.Λbar →+* k := Ideal.Quotient.lift _ f fun a ha => by_contra fun e =>
    X.𝔓_le ha (IsUnit.of_map f a (isUnit_iff_ne_zero.2 e))
  have : IsLocalHom g := ⟨Ideal.Quotient.mk_surjective.forall.2 fun a h => (IsUnit.of_map f a h).map _⟩
  have h := Main.selDet_univ_map D (isRep_V X hS.pPlaces_subset) (.xi (Main.side_le D t) hS.toIsLevel) g b
  have e : X.V.map g = D.PermutationModuleBar k := by
    rw [Slice.V, D.V_map, D.V_map]
    refine congrArg D.V (MonoidHom.ext fun x => Units.ext (by_contra fun e => axis_sub_one X x (IsUnit.of_map g _ ?_)))
    rw [map_sub, map_one]; exact (sub_ne_zero.2 e).isUnit
  have h' := (hX.truth t b S hS).map (mapCoeff _ g)
  rw [mapCoeff_mapCoeff] at h'
  rw [e] at h
  exact h'.trans h.symm

theorem Setting.IsLarge.isPrimitive_Θ (hS : D.IsLarge S) (hX : X.Laws) (t b : Bool) : IsPrimitive (X.Θ t b S) := by
  have : CharP (ResidueField X.Λ) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    simpa using (residue_eq_zero_iff _).2 X.p_mem_maximalIdeal)
  exact fun ⟨n, e⟩ => hS.not_isNilpotent (ResidueField X.Λ) t b
    ⟨n, (Moduli.truth_residual hX (residue X.Λ) t b hS.toIsModulus).pow_pow.eq_zero_iff.1 e⟩

end ArtinSoluble.R
