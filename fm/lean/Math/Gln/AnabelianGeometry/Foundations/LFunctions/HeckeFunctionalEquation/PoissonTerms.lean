import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.PoissonOneDivisor

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem valuation_mul_unif_zpow_eq_one_iff {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K)) {b : K}
    {E : B.HDiv ka K} (hE : B.IsDivOf ka K b E) (V : B.HPlace ka K) (n : ℤ) :
    V.1.valuation (b * (pi V : K) ^ n) = 1 ↔ E V = -n := by
  refine ⟨divisor_apply_eq_neg_of_valuation_eq_one hpi hE, fun h => ?_⟩
  have hv0 : V.1.valuation (pi V : K) ≠ 0 := B.Voc_unif_ne_zero V (hpi V)
  rw [map_mul, map_zpow₀, hE V _ (hpi V), h, ← zpow_add₀ hv0, neg_add_cancel, zpow_zero]

theorem zero_mem_riemannRochFinset [Finite ka] (hfd : ∀ D : B.HDiv ka K, FiniteDimensional ka (B.LSp D))
    (D : B.HDiv ka K) : (0 : K) ∈ riemannRochFinset D :=
  (mem_riemannRochFinset (hfd D) 0).2 (B.LSp D).zero_mem

theorem heckeFourierTransform_eq_ite {l : ℕ} [Fact l.Prime] {g : ℤ} {K0 : B.HDiv ka K}
    {om : (B.HPlace ka K → K) →ₗ[ka] ka} (hW : WeilDifferentialData ka K g K0 om) (ψ : AddChar ka (PadicAlgCl l))
    {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* (PadicAlgCl l)ˣ} (hch : IsHecke M ch)
    {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) (D : B.HDiv ka K) {a : K}
    (ha : B.InL (D + fD (HeckeConductorPlaces M ch)) a) :
    heckeFourierTransform ψ om pi K0 D (HeckeConductorPlaces M ch) ch a =
      (if a ≠ 0 ∧ ∀ V ∈ HeckeConductorPlaces M ch, chosenDivisor (ka := ka) a V = -((D + fD (HeckeConductorPlaces M ch)) V) then
        (((ch (piE pi (chosenDivisor (ka := ka) a)))⁻¹ : (PadicAlgCl l)ˣ) : PadicAlgCl l) *
          (ch (piE pi (-K0 - fD (HeckeConductorPlaces M ch))) : PadicAlgCl l) * HeckeGaussSum₂ ψ om pi K0 ch⁻¹ (HeckeConductorPlaces M ch)
        else 0) + (if a = 0 ∧ HeckeConductorPlaces M ch = ∅ then 1 else 0) := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [if_neg (fun h => h.1 rfl), zero_add]
    by_cases hf : HeckeConductorPlaces M ch = ∅
    · rw [if_pos ⟨rfl, hf⟩, heckeFourierTransform_zero_of_conductor_empty ψ om pi K0 D hch hf]
    · rw [if_neg (fun h => hf h.2)]
      obtain ⟨V0, hV0⟩ := Finset.nonempty_iff_ne_empty.2 hf
      exact heckeFourierTransform_eq_zero hW ψ hch hpi D ha hV0 (by simp)
  · rw [if_neg (show ¬ (a = 0 ∧ HeckeConductorPlaces M ch = ∅) from fun h => ha0 h.1), add_zero]
    have hE := isDivOf_chosenDivisor hd ha0
    by_cases hex : ∀ V ∈ HeckeConductorPlaces M ch, chosenDivisor (ka := ka) a V = -((D + fD (HeckeConductorPlaces M ch)) V)
    · rw [if_pos ⟨ha0, hex⟩]
      exact heckeFourierTransform_eq_gaussSum hW ψ hch hpi hu hd D ha0 fun V hV => (valuation_mul_unif_zpow_eq_one_iff hpi hE V _).2 (hex V hV)
    · rw [if_neg (fun h => hex h.2)]
      push Not at hex
      obtain ⟨V0, hV0, hne⟩ := hex
      exact heckeFourierTransform_eq_zero hW ψ hch hpi D ha hV0 fun h => hne ((valuation_mul_unif_zpow_eq_one_iff hpi hE V0 _).1 h)

theorem poisson_dual_term_eq_ite {R : Type} [Field R] {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* Rˣ}
    (hch : IsHecke M ch) {pi : B.HPlace ka K → Kˣ} (hpi : ∀ V, B.IsUnif V (pi V : K))
    (hu : ∀ V : B.HPlace ka K, ∃ t : K, B.IsUnif V t)
    (hd : ∀ a : K, a ≠ 0 → ∃ D : B.HDiv ka K, B.IsDivOf ka K a D) (K0 D : B.HDiv ka K) {b : K}
    (hb : B.InL (K0 - D) b) :
    ∑ᶠ u : (∀ w : HeckeConductorPlaces M ch, (PlaceResidueField ka K w.1)ˣ),
        (if conductorRepartition pi K0 D (HeckeConductorPlaces M ch) u - PadicSections.K.PrincipalRepartition ka b ∈ PadicSections.K.RrA (K0 - D - fD (HeckeConductorPlaces M ch))
          then (((ch (residueLiftIdele (HeckeConductorPlaces M ch) u))⁻¹ : Rˣ) : R) else 0) =
      (if b ≠ 0 ∧ ∀ V ∈ HeckeConductorPlaces M ch, chosenDivisor (ka := ka) b V = -((K0 - D) V) then
        ((ch (piE pi (chosenDivisor (ka := ka) b)) : Rˣ) : R) else 0) +
        (if b = 0 ∧ HeckeConductorPlaces M ch = ∅ then 1 else 0) := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [if_neg (fun h => h.1 rfl), zero_add]
    by_cases hf : HeckeConductorPlaces M ch = ∅
    · rw [if_pos ⟨rfl, hf⟩]
      have : IsEmpty (HeckeConductorPlaces M ch) := Finset.isEmpty_coe_sort.2 hf
      rw [finsum_unique]
      have key : ∀ u : (∀ w : HeckeConductorPlaces M ch, (PlaceResidueField ka K w.1)ˣ), ch (residueLiftIdele (HeckeConductorPlaces M ch) u) = 1 :=
        fun u => by rw [Subsingleton.elim u 1]; exact hecke_residueLiftIdele_one hch
      have hmem : ∀ u : (∀ w : HeckeConductorPlaces M ch, (PlaceResidueField ka K w.1)ˣ),
          conductorRepartition pi K0 D (HeckeConductorPlaces M ch) u - PadicSections.K.PrincipalRepartition ka (0 : K) ∈
            PadicSections.K.RrA (K0 - D - fD (HeckeConductorPlaces M ch)) := fun u => by
        rw [conductorRepartition_sub_principal_mem_iff hpi]
        refine ⟨fun V t _ => by simp, fun V hV => ?_⟩
        rw [hf] at hV; exact absurd hV (Finset.notMem_empty V)
      simp only [hmem, if_true, key, inv_one, Units.val_one]
    · rw [if_neg (fun h => hf h.2)]
      obtain ⟨V0, hV0⟩ := Finset.nonempty_iff_ne_empty.2 hf
      refine finsum_eq_zero_of_forall_eq_zero fun u => ?_
      rw [if_neg (conductorRepartition_sub_principal_not_mem hpi K0 D _ (fun h => by simpa using h V0 hV0) hb u)]
  · rw [if_neg (show ¬ (b = 0 ∧ HeckeConductorPlaces M ch = ∅) from fun h => hb0 h.1), add_zero, sum_inv_hecke_residue_dual_side_eq hch hpi hu hd K0 D hb0 hb]
    have hE := isDivOf_chosenDivisor hd hb0
    by_cases hex : ∀ V ∈ HeckeConductorPlaces M ch, chosenDivisor (ka := ka) b V = -((K0 - D) V)
    · rw [if_pos (show b ≠ 0 ∧ ∀ V ∈ HeckeConductorPlaces M ch, chosenDivisor (ka := ka) b V = -((K0 - D) V) from ⟨hb0, hex⟩),
        if_pos (show ∀ V ∈ HeckeConductorPlaces M ch, V.1.valuation (b * (pi V : K) ^ ((K0 - D) V)) = 1 from
          fun V hV => (valuation_mul_unif_zpow_eq_one_iff hpi hE V _).2 (hex V hV))]
    · rw [if_neg (show ¬ (b ≠ 0 ∧ ∀ V ∈ HeckeConductorPlaces M ch, chosenDivisor (ka := ka) b V = -((K0 - D) V)) from
        fun h => hex h.2), if_neg (show ¬ ∀ V ∈ HeckeConductorPlaces M ch,
          V.1.valuation (b * (pi V : K) ^ ((K0 - D) V)) = 1 from
        fun h => hex fun V hV => (valuation_mul_unif_zpow_eq_one_iff hpi hE V _).1 (h V hV))]

end FunctionFieldLFunctionRoots
end G
end PadicSections
