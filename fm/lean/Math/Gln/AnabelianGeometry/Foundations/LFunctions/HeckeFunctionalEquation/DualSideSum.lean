import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PoissonOneRepartition

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem uId_empty (u : ∀ w : (∅ : Finset (B.HPlace ka K)), (PlaceResidueField ka K w.1)ˣ) :
    residueLiftIdele (∅ : Finset (B.HPlace ka K)) u = 1 := by
  apply Subtype.ext; funext w
  apply Units.ext
  rw [uId_val, dif_neg (Finset.notMem_empty w)]
  rfl

def hkZ (pi : B.HPlace ka K → Kˣ) (E : B.HDiv ka K) (f : Finset (B.HPlace ka K)) (b : K) :
    ∀ w : f, (PlaceResidueField ka K w.1)ˣ :=
  fun w => residueUnit₂ w.1 (b * (pi w.1 : K) ^ (E w.1))

theorem conductorRepartition_sub_principal_mem_iff_eq {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K)) {b : K} (hb : B.InL (K0 - D) b)
    (hex : ∀ V ∈ f, V.1.valuation (b * (pi V : K) ^ ((K0 - D) V)) = 1)
    (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) :
    conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - fD f) ↔ u = hkZ pi (K0 - D) f b := by
  rw [conductorRepartition_sub_principal_mem_iff hpi]
  constructor
  · rintro ⟨-, h⟩
    funext w
    exact (resU_of_close w.1 (u w) (h w.1 w.2)).symm
  · rintro rfl
    exact ⟨hb, fun V hV => close_resU V (hex V hV)⟩

theorem conductorRepartition_sub_principal_not_mem {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K)) {b : K}
    (hex : ¬ ∀ V ∈ f, V.1.valuation (b * (pi V : K) ^ ((K0 - D) V)) = 1) (hb : B.InL (K0 - D) b)
    (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) :
    ¬ conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - fD f) := by
  rw [conductorRepartition_sub_principal_mem_iff hpi]
  rintro ⟨-, h⟩
  push Not at hex
  obtain ⟨V, hV, hne⟩ := hex
  have hle : V.1.valuation (b * (pi V : K) ^ ((K0 - D) V)) ≤ 1 := by
    have h1 := hb V _ (hpi V)
    have hv0 : V.1.valuation (pi V : K) ≠ 0 := B.Voc_unif_ne_zero V (hpi V)
    rw [map_mul, map_zpow₀]
    calc V.1.valuation b * V.1.valuation (pi V : K) ^ ((K0 - D) V)
        ≤ V.1.valuation (pi V : K) ^ (-((K0 - D) V)) * V.1.valuation (pi V : K) ^ ((K0 - D) V) :=
          mul_le_mul_left h1 _
      _ = 1 := by rw [← zpow_add₀ hv0, neg_add_cancel, zpow_zero]
  exact not_close V (lt_of_le_of_ne hle hne) (u ⟨V, hV⟩) (h V hV)

theorem divisor_apply_eq_neg_of_valuation_eq_one {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) {b : K}
    {E : B.HDiv ka K} (hE : B.IsDivOf ka K b E) {V : B.HPlace ka K} {n : ℤ}
    (h : V.1.valuation (b * (pi V : K) ^ n) = 1) : E V = -n := by
  have hv0 : V.1.valuation (pi V : K) ≠ 0 := B.Voc_unif_ne_zero V (hpi V)
  rw [map_mul, map_zpow₀, hE V _ (hpi V), ← zpow_add₀ hv0, ← zpow_zero (V.1.valuation (pi V : K)),
    valuation_unif_zpow_inj₃ (hpi V)] at h
  omega

theorem inv_hecke_piE_eq_residues_of_isDivOf {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    {a : Kˣ} {E : B.HDiv ka K} (hE : B.IsDivOf ka K (a : K) E) :
    (ch (piE pi E))⁻¹ = ch (residueLiftIdele (HeckeConductorPlaces M ch) (ideleResidues (HeckeConductorPlaces M ch) (unitPartIdele pi a E))) := by
  rw [← hecke_unitIdele_eq_residueLiftIdele hch _ (valuation_unitPartIdele hpi hE hu)]
  unfold unitPartIdele
  rw [map_mul, hecke_constantIdele_eq_one hch, one_mul, map_inv]

theorem sum_inv_hecke_residue_dual_side_eq {R : Type} [Field R]
    {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D)
    (K0 D : B.HDiv ka K) {b : K} (hb0 : b ≠ 0) (hb : B.InL (K0 - D) b) :
    ∑ᶠ u : (∀ w : HeckeConductorPlaces M ch, (PlaceResidueField ka K w.1)ˣ),
        (if conductorRepartition pi K0 D (HeckeConductorPlaces M ch) u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - fD (HeckeConductorPlaces M ch))
          then (((ch (residueLiftIdele (HeckeConductorPlaces M ch) u))⁻¹ : Rˣ) : R) else 0) =
      if ∀ V ∈ HeckeConductorPlaces M ch, V.1.valuation (b * (pi V : K) ^ ((K0 - D) V)) = 1
      then ((ch (piE pi (chosenDivisor (ka := ka) b)) : Rˣ) : R) else 0 := by
  split_ifs with hex
  · rw [finsum_eq_single _ (hkZ pi (K0 - D) (HeckeConductorPlaces M ch) b) (fun u hu' => by
      rw [if_neg (fun h => hu' ((conductorRepartition_sub_principal_mem_iff_eq hpi K0 D _ hb hex u).1 h))])]
    rw [if_pos ((conductorRepartition_sub_principal_mem_iff_eq hpi K0 D _ hb hex _).2 rfl)]
    have hE := isDivOf_chosenDivisor hd hb0
    have h1 := inv_hecke_piE_eq_residues_of_isDivOf hch hpi hu (a := Units.mk0 b hb0) hE
    have h2 : ideleResidues (HeckeConductorPlaces M ch) (unitPartIdele pi (Units.mk0 b hb0) (chosenDivisor (ka := ka) b)) =
        hkZ pi (K0 - D) (HeckeConductorPlaces M ch) b := by
      funext w
      unfold ideleResidues hkZ
      rw [unitPartIdele_apply hE hu]
      congr 1
      have he := divisor_apply_eq_neg_of_valuation_eq_one hpi hE (hex w.1 w.2)
      simp only [Units.val_mul, Units.val_mk0, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val]
      rw [he, zpow_neg, inv_inv]
    rw [h2] at h1
    rw [← h1, inv_inv]
  · refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
    rw [if_neg (conductorRepartition_sub_principal_not_mem hpi K0 D _ hex hb u)]

end FunctionFieldLFunctionRoots
end G
end PadicSections
