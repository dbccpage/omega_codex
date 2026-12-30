import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.ResidueIdeles

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem piE_map_add (pi : B.HPlace ka K → Kˣ) (E E' : B.HDiv ka K) :
    piE pi (E + E') = piE pi E * piE pi E' := by
  apply Subtype.ext; funext v
  simp only [piE, Subgroup.coe_mul, Pi.mul_apply, Finsupp.add_apply, zpow_add]

theorem piE_map_zero (pi : B.HPlace ka K → Kˣ) : piE pi (0 : B.HDiv ka K) = 1 := by
  apply Subtype.ext; funext v
  simp [piE]

theorem piE_neg (pi : B.HPlace ka K → Kˣ) (E : B.HDiv ka K) :
    piE pi (-E) = (piE pi E)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← piE_map_add, neg_add_cancel, piE_map_zero]

theorem piE_sub (pi : B.HPlace ka K → Kˣ) (E E' : B.HDiv ka K) :
    piE pi (E - E') = piE pi E * (piE pi E')⁻¹ := by
  rw [sub_eq_add_neg, piE_map_add, piE_neg]

theorem piE_apply₃ (pi : B.HPlace ka K → Kˣ) (E : B.HDiv ka K) (v : B.HPlace ka K) :
    ((piE pi E : Ide ka K) : B.HPlace ka K → Kˣ) v = pi v ^ E v := rfl

def constantIdele (a : Kˣ) : Ide ka K :=
  if h : {v : B.HPlace ka K | v.1.valuation (a : K) ≠ 1}.Finite then ⟨fun _ => a, h⟩ else 1

theorem constantIdele_apply {a : Kˣ} {E : B.HDiv ka K} (hE : B.IsDivOf ka K (a : K) E)
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) (v : B.HPlace ka K) :
    ((constantIdele a : Ide ka K) : B.HPlace ka K → Kˣ) v = a := by
  have h : {v : B.HPlace ka K | v.1.valuation (a : K) ≠ 1}.Finite := by
    refine E.finite_support.subset fun w hw => ?_
    obtain ⟨t, ht⟩ := hu w
    simp only [Set.mem_ofPred_eq, hE w t ht] at hw
    simp only [Function.mem_support]
    intro h0; exact hw (by rw [h0, zpow_zero])

  unfold constantIdele; rw [dif_pos h]

theorem hecke_constantIdele_eq_one {R : Type} [CommMonoid R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (a : Kˣ) : ch (constantIdele a) = 1 := by
  unfold constantIdele
  split_ifs with h
  · exact hch.2.1 _ ⟨a, fun _ => rfl⟩
  · exact map_one ch

def unitPartIdele (pi : B.HPlace ka K → Kˣ) (a : Kˣ) (E : B.HDiv ka K) : Ide ka K :=
  constantIdele a * (piE pi E)⁻¹

theorem unitPartIdele_apply {pi : B.HPlace ka K → Kˣ} {a : Kˣ} {E : B.HDiv ka K}
    (hE : B.IsDivOf ka K (a : K) E) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (v : B.HPlace ka K) :
    ((unitPartIdele pi a E : Ide ka K) : B.HPlace ka K → Kˣ) v = a * (pi v ^ E v)⁻¹ := by
  unfold unitPartIdele
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, Pi.mul_apply, Pi.inv_apply,
    constantIdele_apply hE hu, piE_apply₃]

theorem valuation_unitPartIdele {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) {a : Kˣ}
    {E : B.HDiv ka K} (hE : B.IsDivOf ka K (a : K) E)
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t) (v : B.HPlace ka K) :
    v.1.valuation (((unitPartIdele pi a E : Ide ka K) : B.HPlace ka K → Kˣ) v : K) = 1 := by
  rw [unitPartIdele_apply hE hu]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_mul,
    map_inv₀, map_zpow₀, hE v _ (hpi v)]
  exact mul_inv_cancel₀ (zpow_ne_zero _ (B.Voc_unif_ne_zero v (hpi v)))

theorem hecke_piE_eq_inv_unitPartIdele {R : Type} [CommGroup R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) (pi : B.HPlace ka K → Kˣ) (a : Kˣ)
    (E : B.HDiv ka K) : ch (piE pi E) = (ch (unitPartIdele pi a E))⁻¹ := by
  unfold unitPartIdele
  rw [map_mul, hecke_constantIdele_eq_one hch, one_mul, map_inv, inv_inv]

theorem hecke_piE_div_inv_eq_residues {R : Type} [CommGroup R] {M : Finset (B.HPlace ka K)}
    {ch : Ide ka K →* Rˣ} (hch : IsHecke M ch) {pi : B.HPlace ka K → Kˣ}
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    {a : Kˣ} {E : B.HDiv ka K} (hE : B.IsDivOf ka K (a : K) E) :
    (ch (piE pi E))⁻¹ = ch (residueLiftIdele (HeckeConductorPlaces M ch) (ideleResidues (HeckeConductorPlaces M ch) (unitPartIdele pi a E))) := by
  rw [hecke_piE_eq_inv_unitPartIdele hch pi a E, inv_inv]
  exact hecke_unitIdele_eq_residueLiftIdele hch _ (valuation_unitPartIdele hpi hE hu)

end FunctionFieldLFunctionRoots
end G
end PadicSections
