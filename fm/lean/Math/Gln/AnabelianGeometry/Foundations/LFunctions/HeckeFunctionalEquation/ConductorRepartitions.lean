import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PrincipalDivisorValues

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem indicatorDivisor_apply (f : Finset (B.HPlace ka K)) (V : B.HPlace ka K) :
    fD f V = if V ∈ f then 1 else 0 := by
  unfold fD
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem valuation_le_unif_zpow_iff {V : B.HPlace ka K} {t s : K} (ht : B.IsUnif V t) (hs : B.IsUnif V s)
    (x : K) (m : ℤ) :
    V.1.valuation x ≤ V.1.valuation t ^ m ↔ V.1.valuation x ≤ V.1.valuation s ^ m := by
  rw [valuation_eq_of_isUnif₁₇ ht hs]

def conductorRepartition (pi : B.HPlace ka K → Kˣ) (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K))
    (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) : B.HPlace ka K → K :=
  onF f (piE pi (D - K0) * residueLiftIdele f u)

theorem conductorRepartition_apply (pi : B.HPlace ka K → Kˣ) (K0 D : B.HDiv ka K)
    (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) (V : B.HPlace ka K) :
    conductorRepartition pi K0 D f u V = if h : V ∈ f then
      ((pi V : K) ^ ((D - K0) V)) * resLift V ((u ⟨V, h⟩ : PlaceResidueField ka K V)) else 0 := by
  unfold conductorRepartition onF
  by_cases h : V ∈ f
  · rw [if_pos h, dif_pos h]
    simp only [Subgroup.coe_mul, Pi.mul_apply, Units.val_mul, piE_apply₃,
      Units.val_zpow_eq_zpow_val, uId_val, dif_pos h]
  · rw [if_neg h, dif_neg h]

theorem val_pi_mul (V : B.HPlace ka K) (pi : K) (n : ℤ) (x : K) :
    V.1.valuation (pi ^ n * x) = V.1.valuation pi ^ n * V.1.valuation x := by
  rw [map_mul, map_zpow₀]

theorem conductorRepartition_mem_bounded {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) :
    conductorRepartition pi K0 D f u ∈ PadicSections.K.RrA (K0 - D) := by
  intro V t ht
  rw [conductorRepartition_apply]
  split_ifs with h
  · rw [valuation_le_unif_zpow_iff ht (hpi V), val_pi_mul V, valuation_resLift_unit₂, mul_one]
    apply le_of_eq; congr 1; simp only [Finsupp.coe_sub, Pi.sub_apply]; ring
  · rw [map_zero]; exact zero_le

theorem conductorRepartition_mem_repartitions {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) :
    conductorRepartition pi K0 D f u ∈ PadicSections.K.RepartitionSpace ka K :=
  Submodule.subset_span (Set.mem_iUnion.2 ⟨K0 - D, conductorRepartition_mem_bounded hpi K0 D f u⟩)

theorem valuation_le_unif_iff_lt_one {V : B.HPlace ka K} {t : K} (ht : B.IsUnif V t) (x : K) :
    V.1.valuation x ≤ V.1.valuation t ↔ V.1.valuation x < 1 :=
  ⟨fun h => h.trans_lt ht.1, ht.2 x⟩

theorem close_in {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ)
    {V : B.HPlace ka K} (hV : V ∈ f) (F : K) :
    V.1.valuation (conductorRepartition pi K0 D f u V - F) ≤
        V.1.valuation (pi V : K) ^ (-((K0 - D - fD f) V)) ↔
      V.1.valuation (F * (pi V : K) ^ ((K0 - D) V) - resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V))) < 1 := by
  have hp0 : (pi V : K) ≠ 0 := Units.ne_zero _
  have hv0 : V.1.valuation (pi V : K) ≠ 0 := B.Voc_unif_ne_zero V (hpi V)
  rw [conductorRepartition_apply, dif_pos hV]
  have he : -((K0 - D - fD f) V) = (D - K0) V + 1 := by
    simp only [Finsupp.coe_sub, Pi.sub_apply, indicatorDivisor_apply, if_pos hV]; ring
  have hx : (pi V : K) ^ ((D - K0) V) * resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V)) - F =
      (pi V : K) ^ ((D - K0) V) * -(F * (pi V : K) ^ ((K0 - D) V) -
        resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V))) := by
    have : (K0 - D) V = -((D - K0) V) := by simp only [Finsupp.coe_sub, Pi.sub_apply]; ring
    rw [this, zpow_neg]
    field_simp
    ring
  rw [he, hx, val_pi_mul, Valuation.map_neg, zpow_add₀ hv0, zpow_one,
    mul_le_mul_iff_right₀ (zpow_pos (zero_lt_iff.2 hv0) _), valuation_le_unif_iff_lt_one (hpi V)]

theorem close_out {pi : B.HPlace ka K → Kˣ} (K0 D : B.HDiv ka K)
    (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) {V : B.HPlace ka K}
    (hV : V ∉ f) (F : K) (t : K) :
    V.1.valuation (conductorRepartition pi K0 D f u V - F) ≤ V.1.valuation t ^ (-((K0 - D - fD f) V)) ↔
      V.1.valuation F ≤ V.1.valuation t ^ (-((K0 - D) V)) := by
  rw [conductorRepartition_apply, dif_neg hV, zero_sub, Valuation.map_neg]
  have : (K0 - D - fD f) V = (K0 - D) V := by
    simp only [Finsupp.coe_sub, Pi.sub_apply, indicatorDivisor_apply, if_neg hV, sub_zero]
  rw [this]

theorem conductorRepartition_sub_principal_mem_iff {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (K0 D : B.HDiv ka K) (f : Finset (B.HPlace ka K)) (u : ∀ w : f, (PlaceResidueField ka K w.1)ˣ) (F : K) :
    conductorRepartition pi K0 D f u - PadicSections.K.PrincipalRepartition ka F ∈ PadicSections.K.RrA (K0 - D - fD f) ↔
      B.InL (K0 - D) F ∧ ∀ (V : B.HPlace ka K) (hV : V ∈ f),
        V.1.valuation (F * (pi V : K) ^ ((K0 - D) V) - resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V))) < 1 := by
  constructor
  · intro h
    have hin : ∀ (V : B.HPlace ka K) (hV : V ∈ f),
        V.1.valuation (F * (pi V : K) ^ ((K0 - D) V) - resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V))) < 1 :=
      fun V hV => (close_in hpi K0 D f u hV F).1 (h V _ (hpi V))
    refine ⟨fun V t ht => ?_, hin⟩
    rw [valuation_le_unif_zpow_iff ht (hpi V)]
    by_cases hV : V ∈ f
    · have h1 := hin V hV
      have hl := valuation_resLift_unit₂ V (u ⟨V, hV⟩)
      have h2 : V.1.valuation (F * (pi V : K) ^ ((K0 - D) V)) ≤ 1 := by
        have : F * (pi V : K) ^ ((K0 - D) V) = (F * (pi V : K) ^ ((K0 - D) V) -
            resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V))) + resLift V ((u ⟨V, hV⟩ : PlaceResidueField ka K V)) := by ring
        rw [this]
        exact (Valuation.map_add _ _ _).trans (max_le h1.le hl.le)
      have hv0 : V.1.valuation (pi V : K) ≠ 0 := B.Voc_unif_ne_zero V (hpi V)
      rw [map_mul, map_zpow₀] at h2
      have hp : 0 < V.1.valuation (pi V : K) ^ ((K0 - D) V) := zpow_pos (zero_lt_iff.2 hv0) _
      have := (le_div_iff₀ hp).2 (by simpa using h2)
      rw [one_div, ← zpow_neg] at this
      exact this
    · exact (close_out K0 D f u hV F (pi V : K)).1 (h V _ (hpi V))
  · rintro ⟨hL, hin⟩ V t ht
    change V.1.valuation (conductorRepartition pi K0 D f u V - F) ≤ _
    rw [valuation_le_unif_zpow_iff ht (hpi V)]
    by_cases hV : V ∈ f
    · exact (close_in hpi K0 D f u hV F).2 (hin V hV)
    · exact (close_out K0 D f u hV F (pi V : K)).2 (hL V _ (hpi V))

end FunctionFieldLFunctionRoots
end G
end PadicSections
