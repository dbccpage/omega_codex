import Gln.ArtinConjecture.GaloisFields.Statements.Families.SimplePoints
import Gln.ArtinConjecture.GaloisFields.Families.Bases.CoefficientRingNorms
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
set_option autoImplicit false
open Filter Topology
noncomputable section
namespace ArtinGaloisProofs.f6_64
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} (c : Coef B)

theorem O_coe (a : ℤ_[B.p]) : algebraMap ℚ_[B.p] (Ql B.p) (a : ℚ_[B.p]) ∈ Oof B c.Ep := by
  refine (Oof_mem c).2 ⟨c.Ep.algebraMap_mem _, ?_⟩
  rw [PadicAlgCl.norm_extends]; exact a.2

@[reducible] def O_alg : Algebra ℤ_[B.p] c.O :=
  (((algebraMap ℚ_[B.p] (Ql B.p)).comp PadicInt.Coe.ringHom).codRestrict (Oof B c.Ep) (O_coe c)).toAlgebra

instance O_loc : IsLocalRing c.O := by
  have : Nontrivial c.O := inferInstanceAs (Nontrivial (Oof B c.Ep))
  have hu : ∀ x : c.O, ‖(x : Ql B.p)‖ = 1 → IsUnit x := fun x hx => by
    have h0 : (x : Ql B.p) ≠ 0 := fun h => by simp [h] at hx
    have hi : (x : Ql B.p)⁻¹ ∈ Oof B c.Ep := (Oof_mem c).2 ⟨inv_mem ((Oof_mem c).1 x.2).1, by simp [hx]⟩
    exact .of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0))
  refine .of_isUnit_or_isUnit_one_sub_self fun x => ?_
  rcases eq_or_lt_of_le ((Oof_mem c).1 x.2).2 with h | h
  · exact .inl (hu x h)
  · refine .inr (hu _ ?_)
    rw [AddSubgroupClass.coe_sub, OneMemClass.coe_one, sub_eq_add_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by simp; exact h.ne'), norm_neg, norm_one, max_eq_left h.le]

instance O_dom : IsDomain c.O := inferInstanceAs (IsDomain (Oof B c.Ep))

theorem bdd_coords {p : ℕ} [Fact p.Prime] (E : Type) [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [FiniteDimensional ℚ_[p] E] :
    ∃ (n : ℕ) (φ : E →ₗ[ℚ_[p]] (Fin n → ℚ_[p])), Function.Injective φ ∧ ∀ x : E, ‖x‖ ≤ 1 → ∀ j, ‖φ x j‖ ≤ 1 := by
  classical
  let b := Module.finBasis ℚ_[p] E
  let φ := LinearMap.toContinuousLinearMap b.equivFun.toLinearMap
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (‖φ‖ + 1) by positivity) (Padic.norm_p_lt_one (p := p))
  have h0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨_, ((p : ℚ_[p]) ^ k) • b.equivFun.toLinearMap, fun x y h => b.equivFun.injective (smul_right_injective _ h0 h), fun x hx j => ?_⟩
  show ‖(p : ℚ_[p]) ^ k * φ x j‖ ≤ 1
  rw [norm_mul, norm_pow]
  have h1 : ‖φ x j‖ ≤ ‖φ‖ + 1 :=
    ((norm_le_pi_norm _ j).trans ((φ.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx))).trans (by linarith)
  refine (mul_le_mul hk.le h1 (norm_nonneg _) (by positivity)).trans_eq ?_
  have := norm_nonneg φ
  field_simp

theorem O_smul (a : ℤ_[B.p]) (x : c.O) : letI := O_alg c
    ((a • x : c.O) : Ql B.p) = (a : ℚ_[B.p]) • (x : Ql B.p) := by
  let := O_alg c
  simp only [Algebra.smul_def, MulMemClass.coe_mul]
  rfl

instance coefficientRing_isNoetherianRing : IsNoetherianRing c.O := by
  let := O_alg c
  have := c.fin
  let W : Submodule ℚ_[B.p] (Ql B.p) := Subalgebra.toSubmodule c.Ep.toSubalgebra
  have : FiniteDimensional ℚ_[B.p] W := c.fin
  obtain ⟨n, φ, hi, hb⟩ := bdd_coords (p := B.p) W
  let g : c.O → W := fun x => ⟨x.1, ((Oof_mem c).1 x.2).1⟩
  have hadd : ∀ x y, φ (g (x + y)) = φ (g x) + φ (g y) := fun x y => by rw [← map_add]; rfl
  have hsm : ∀ (a : ℤ_[B.p]) x, φ (g (a • x)) = (a : ℚ_[B.p]) • φ (g x) := fun a x => by
    rw [← map_smul]; exact congrArg φ (Subtype.ext (O_smul c a x))
  let ψ : c.O →ₗ[ℤ_[B.p]] (Fin n → ℤ_[B.p]) :=
    { toFun := fun x j => ⟨φ (g x) j, hb (g x) ((Oof_mem c).1 x.2).2 j⟩
      map_add' := fun x y => funext fun j => Subtype.ext (congrFun (hadd x y) j)
      map_smul' := fun a x => funext fun j => Subtype.ext (congrFun (hsm a x) j) }
  have hψ : Function.Injective ψ := fun x y h => by
    have : g x = g y := hi (funext fun j => congrArg Subtype.val (congrFun h j))
    exact Subtype.ext (congrArg (fun z : W => (z : Ql B.p)) this)
  have : Module.Finite ℤ_[B.p] c.O := Module.Finite.of_injective ψ hψ
  exact isNoetherian_of_tower ℤ_[B.p] (inferInstanceAs (IsNoetherian ℤ_[B.p] c.O))

instance isAdicComplete_coefficientRing : IsAdicComplete (IsLocalRing.maximalIdeal c.O) c.O := by
  haveI : IsAdicComplete (Ideal.span {(B.p : c.O)}) c.O := ArtinSoluble.PComplete.out
  refine ArtinSoluble.Iwasawa.Adic.isAdicComplete_of_le_radical (I := Ideal.span {(B.p : c.O)}) (fun x hx => ?_) (Ideal.fg_of_isNoetherianRing _)
  have h1 : ‖(x : Ql B.p)‖ < 1 := by
    rcases eq_or_lt_of_le ((Oof_mem c).1 x.2).2 with h | h
    · refine absurd ?_ hx
      have h0 : (x : Ql B.p) ≠ 0 := fun e => by simp [e] at h
      have hi : (x : Ql B.p)⁻¹ ∈ Oof B c.Ep := (Oof_mem c).2 ⟨inv_mem ((Oof_mem c).1 x.2).1, by simp [h]⟩
      exact (IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ h0)))
    · exact h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ‖(B.p : Ql B.p)‖ from norm_pos_iff.2 (Nat.cast_ne_zero.2 B.fp.out.ne_zero)) h1
  refine ⟨n, ?_⟩
  rw [← pow_one (Ideal.span _), O_dvd]
  simpa using hn.le

instance CoefficientRing_isIntegrallyClosed : IsIntegrallyClosed c.O := by
  have : ValuationRing c.O := ValuationRing.iff_dvd_total.2 ⟨fun x y => by
    have key : ∀ x y : c.O, ‖(x : Ql B.p)‖ ≤ ‖(y : Ql B.p)‖ → y ∣ x := fun x y h => by
      by_cases h0 : (y : Ql B.p) = 0
      · refine ⟨0, Subtype.ext ?_⟩
        rw [mul_zero]; simpa [h0] using h
      · have hi : (x : Ql B.p) / y ∈ Oof B c.Ep :=
          (Oof_mem c).2 ⟨div_mem ((Oof_mem c).1 x.2).1 ((Oof_mem c).1 y.2).1,
            by rw [norm_div, div_le_one (norm_pos_iff.2 h0)]; exact h⟩
        exact ⟨⟨_, hi⟩, Subtype.ext (mul_div_cancel₀ _ h0).symm⟩
    exact (le_total ‖(x : Ql B.p)‖ ‖(y : Ql B.p)‖).symm.imp (key y x) (key x y)⟩
  infer_instance

variable (D : Datum B)

instance isMulTorsionFree_weightGroup : IsMulTorsionFree (WeightGroup D) := QuotientGroup.instIsMulTorsionFree _

theorem iwasawa_isNormalCompleteNoetherianLocal (G : Type) [CommGroup G] [TopologicalSpace G] [ArtinSoluble.IsFiniteZpModule B.p G] [IsMulTorsionFree G] :
    ArtinSoluble.CA.IsNormalCompleteNoetherianLocal (ArtinSoluble.Iwasawa c.O G) :=
  { }

theorem isNormalCompleteNoetherianLocal_of_ringEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) [ArtinSoluble.CA.IsNormalCompleteNoetherianLocal R] : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal S :=
  have : IsDomain S := e.symm.injective.isDomain
  have : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv e
  have : ArtinSoluble.CA.IsCNL S := ArtinSoluble.CA.isCNL_of_surjective_of_nontrivial e.toRingHom e.surjective
  { }

theorem weightAlgebra_isNormalCompleteNoetherianLocal : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal (WeightIwasawaAlgebra D c) := iwasawa_isNormalCompleteNoetherianLocal c (WeightGroup D)

theorem sr_good : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal (WeightDiamondIwasawaAlgebra D c) := iwasawa_isNormalCompleteNoetherianLocal c (WeightGroup D × Dg D)

theorem familyBase_isNormalCompleteNoetherianLocal {D : Datum B} {c : Coef B} (b : Bse D c) : ArtinSoluble.CA.IsNormalCompleteNoetherianLocal b.A := by
  rcases b.kind with ⟨e, _⟩ | ⟨bd, e, _⟩
  · have := sr_good c D
    exact isNormalCompleteNoetherianLocal_of_ringEquiv e.symm
  · have := weightAlgebra_isNormalCompleteNoetherianLocal bd.c' D
    exact isNormalCompleteNoetherianLocal_of_ringEquiv e.symm

end ArtinGaloisProofs.f6_64
