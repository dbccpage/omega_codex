import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.FourierTransformVanishing

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem smul_conductorRepartition_sub_residueLiftIdele_mem {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K)) {a : K}
    (hex : ∀ V ∈ f, V.1.valuation (a * (pi V : K) ^ ((D + fD f) V)) = 1)
    (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) :
    a • conductorRepartition pi K0 D f u -
        onF f (piE pi (-K0 - fD f) * residueLiftIdele f (hkZ pi (D + fD f) f a * u)) ∈ PadicSections.K.RrA K0 := by
  intro V t ht
  rw [valuation_le_unif_zpow_iff ht (hpi V)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, conductorRepartition_apply, onF]
  by_cases hV : V ∈ f
  · rw [dif_pos hV, if_pos hV]
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, piE_apply₃,
      Units.val_zpow_eq_zpow_val, uId_val, dif_pos hV]
    have hv0 : V.1.valuation (pi V : K) ≠ 0 := B.Voc_unif_ne_zero V (hpi V)
    have hp0 : (pi V : K) ≠ 0 := Units.ne_zero _
    set n := (D + fD f) V with hn
    have he1 : (D - K0) V = n + (-(K0 V) - 1) := by
      simp only [hn, Finsupp.coe_sub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        indicatorDivisor_apply, if_pos hV]; ring
    have he2 : (-K0 - fD f) V = -(K0 V) - 1 := by
      simp only [Finsupp.coe_sub, Finsupp.coe_neg, Pi.sub_apply, Pi.neg_apply,
        indicatorDivisor_apply, if_pos hV]
    set L := resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V))
    set Lz := resLift V ((hkZ pi (D + fD f) f a ⟨V, hV⟩ : PlaceResidueField ka K V))
    set Lzu := resLift V ((hkZ pi (D + fD f) f a ⟨V, hV⟩ : PlaceResidueField ka K V) * (u ⟨V, hV⟩ : PlaceResidueField ka K V))
    have hx : a * ((pi V : K) ^ ((D - K0) V) * L) - (pi V : K) ^ ((-K0 - fD f) V) * Lzu =
        (pi V : K) ^ (-(K0 V) - 1) * ((a * (pi V : K) ^ n - Lz) * L + (Lz * L - Lzu)) := by
      rw [he1, he2, zpow_add₀ hp0]; ring
    have h1 : V.1.valuation (a * (pi V : K) ^ n - Lz) < 1 := close_resU V (hex V hV)
    have h2 : V.1.valuation (Lz * L - Lzu) < 1 := by
      have := valuation_resLift_mul_sub_lt_one₂ V (hkZ pi (D + fD f) f a ⟨V, hV⟩) (u ⟨V, hV⟩)
      rw [Units.val_mul] at this
      exact this
    have h3 : V.1.valuation ((a * (pi V : K) ^ n - Lz) * L + (Lz * L - Lzu)) < 1 := by
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h2)
      rw [map_mul, valuation_resLift_unit₂, mul_one]; exact h1
    rw [hx, map_mul, map_zpow₀]
    calc V.1.valuation (pi V : K) ^ (-(K0 V) - 1) *
          V.1.valuation ((a * (pi V : K) ^ n - Lz) * L + (Lz * L - Lzu))
        ≤ V.1.valuation (pi V : K) ^ (-(K0 V) - 1) * V.1.valuation (pi V : K) := by
          gcongr; exact (valuation_le_unif_iff_lt_one (hpi V) _).2 h3
      _ = V.1.valuation (pi V : K) ^ (-(K0 V)) := by
          rw [← zpow_add_one₀ hv0]; congr 1; ring
  · rw [dif_neg hV, if_neg hV, mul_zero, sub_self, map_zero]; exact zero_le

theorem heckeFourierTransform_eq_gaussSum {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om) (ψ : AddChar ka (PadicAlgCl l))
    {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* (PadicAlgCl l)ˣ} (hch : IsHecke M ch)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) (D : B.HDiv ka K) {a : K}
    (ha0 : a ≠ 0)
    (hex : ∀ V ∈ HeckeConductorPlaces M ch, V.1.valuation (a * (pi V : K) ^ ((D + fD (HeckeConductorPlaces M ch)) V)) = 1) :
    heckeFourierTransform ψ om pi K0 D (HeckeConductorPlaces M ch) ch a =
      (((ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ : (PadicAlgCl l)ˣ) : PadicAlgCl l) *
        (ch (piE pi (-K0 - fD (HeckeConductorPlaces M ch))) : PadicAlgCl l) *
          HeckeGaussSum₂ ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch) := by
  set f := HeckeConductorPlaces M ch with hf
  set z := hkZ pi (D + fD f) f a with hz
  set P := piE pi (-K0 - fD f) with hP
  have hterm : ∀ u, om (a • conductorRepartition pi K0 D f u) = om (onF f (P * residueLiftIdele f (z * u))) := by
    intro u
    rw [← sub_eq_zero, ← map_sub]
    exact linearForm_eq_zero_of_mem_RrA hW (smul_conductorRepartition_sub_residueLiftIdele_mem hpi K0 D f hex u)
  have hzE : (ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ = ch (residueLiftIdele f z) := by
    have hE := isDivOf_chosenDivisor hd ha0
    have h1 := inv_hecke_piE_eq_residues_of_isDivOf hch hpi hu (a := Units.mk0 a ha0) hE
    rw [h1]
    congr 2
    funext w
    rw [hz]
    unfold ideleResidues hkZ
    rw [unitPartIdele_apply hE hu]
    congr 1
    have he := divisor_apply_eq_neg_of_valuation_eq_one hpi hE (hex w.1 w.2)
    simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
    rw [he, zpow_neg, inv_inv]
  set Φ : (∀ w : f, (PlaceResidueField ka K w.1)ˣ) → PadicAlgCl l := fun i =>
    (((ch (residueLiftIdele f i))⁻¹ : (PadicAlgCl l)ˣ) : PadicAlgCl l) * ψ (om (onF f (P * residueLiftIdele f i))) with hΦ
  have hG : HeckeGaussSum₂ ψ om pi K0 ch⁻¹ f = (((ch P)⁻¹ : (PadicAlgCl l)ˣ) : PadicAlgCl l) * ∑ᶠ i, Φ i := by
    unfold HeckeGaussSum₂
    rw [mul_finsum]
    refine finsum_congr fun i => ?_
    simp only [hΦ, hP, MonoidHom.inv_apply, map_mul, Units.val_mul, mul_assoc]
  have hF : heckeFourierTransform ψ om pi K0 D f ch a = (ch (residueLiftIdele f z) : PadicAlgCl l) * ∑ᶠ i, Φ i := by
    unfold heckeFourierTransform
    rw [mul_finsum]
    simp only [hterm]
    rw [← finsum_comp_equiv (Equiv.mulLeft z⁻¹)]
    refine finsum_congr fun i => ?_
    simp only [Equiv.coe_mulLeft, mul_inv_cancel_left, hΦ]
    rw [hecke_residueLiftIdele_mul hch, hecke_residueLiftIdele_inv hch, mul_inv, inv_inv, Units.val_mul, mul_assoc]
  rw [hF, hG, ← hzE]
  simp only [Units.val_inv_eq_inv_val]
  have h0 : (ch P : PadicAlgCl l) ≠ 0 := Units.ne_zero _
  field_simp

theorem heckeFourierTransform_zero_of_conductor_empty {R : Type} [CommRing R] (ψ : AddChar ka R) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (pi : B.HPlace ka K → Kˣ) (K0 D : B.HDiv ka K) {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (hf : HeckeConductorPlaces M ch = ∅) :
    heckeFourierTransform ψ om pi K0 D (HeckeConductorPlaces M ch) ch 0 = 1 := by
  unfold heckeFourierTransform
  simp only [zero_smul, map_zero, AddChar.map_zero_eq_one, mul_one]
  have : IsEmpty (HeckeConductorPlaces M ch) := Finset.isEmpty_coe_sort.2 hf
  rw [finsum_unique]
  have key : ∀ u : (∀ w : HeckeConductorPlaces M ch, (PlaceResidueField ka K w.1)ˣ), ch (residueLiftIdele (HeckeConductorPlaces M ch) u) = 1 := fun u => by
    rw [Subsingleton.elim u 1]; exact hecke_residueLiftIdele_one hch
  simp only [key, inv_one, Units.val_one]

end FunctionFieldLFunctionRoots
end G
end PadicSections
