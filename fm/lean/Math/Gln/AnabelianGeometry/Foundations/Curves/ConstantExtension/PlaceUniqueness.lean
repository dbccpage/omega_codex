import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.LocalData
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FiniteFrobeniusOrbits
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.TensorMapGaloisAction
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.FrobeniusCongruence
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.ValuesAtPlaces
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.SmallDegreePoints

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial KummerReductionSourceData

theorem hplace_valuation_eq_one_of_mem_of_inv_mem {kb F : Type} [Field kb] [Field F] [Algebra kb F] (V : B.HPlace kb F)
    (u : F) (hu0 : u ≠ 0) (hu : u ∈ V.1) (hu' : u⁻¹ ∈ V.1) : V.1.valuation u = 1 := by
  have h := (V.1.valuation_le_one_iff u).2 hu
  have h' := (V.1.valuation_le_one_iff u⁻¹).2 hu'
  have hm : V.1.valuation u * V.1.valuation u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine le_antisymm h ?_
  by_contra hlt
  rw [not_le] at hlt
  have := mul_lt_one_of_lt_of_le hlt h'
  rw [hm] at this
  exact lt_irrefl _ this

theorem archimedean_exists_not_valuation_le_valuation_pow {kb F : Type} [Field kb] [Field F] [Algebra kb F] (hF : B.IsFunField kb F)
    (V : B.HPlace kb F) (y : F) (hy : V.1.valuation y < 1) (x : F) (hx : x ≠ 0) :
    ∃ N : ℕ, ¬ V.1.valuation x ≤ V.1.valuation y ^ N := by
  by_cases hxV : x ∈ V.1
  · obtain ⟨T, hT⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
    obtain ⟨m, u, hu, hu', rfl⟩ := exists_unit_mul_unif_pow hF V hT x hxV hx
    have hu0 : u ≠ 0 := left_ne_zero_of_mul hx
    refine ⟨m + 1, fun hle => ?_⟩
    have hyT : V.1.valuation y ≤ V.1.valuation T := hT.2 y hy
    have hT0 : V.1.valuation T ≠ 0 := B.Voc_unif_ne_zero V hT
    rw [map_mul, hplace_valuation_eq_one_of_mem_of_inv_mem V u hu0 hu hu', one_mul, map_pow] at hle
    have h2 : V.1.valuation y ^ (m + 1) ≤ V.1.valuation T ^ (m + 1) := pow_le_pow_left₀ zero_le hyT _
    have h3 : V.1.valuation T ^ (m + 1) < V.1.valuation T ^ m :=
      pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 hT0) hT.1 (Nat.lt_succ_self m)
    exact lt_irrefl _ (lt_of_le_of_lt (hle.trans h2) h3)
  · refine ⟨0, fun hle => hxV ?_⟩
    rw [pow_zero] at hle
    exact (V.1.valuation_le_one_iff x).1 hle


theorem exists_local_data_at_place (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    (hK : B.IsFunField k K) (v : ValuationSubring K) (hv : v ∈ PlacesOverSubfield (K := K) k) :
    ∃ (t θ : K) (P : Polynomial k), PlaceResidueGeneratorData k v t θ P := by
  classical
  let V0 : B.HPlace k K := ⟨v, hv.2, hv.1⟩
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK V0
  letI : Algebra k v := (RingHom.codRestrict (algebraMap k K) v (fun c => hv.2 c)).toAlgebra
  let ρ : v →+* IsLocalRing.ResidueField v := IsLocalRing.residue v
  letI : Algebra k (IsLocalRing.ResidueField v) := (ρ.comp (algebraMap k v)).toAlgebra
  let ρ' : v →ₐ[k] IsLocalRing.ResidueField v := { ρ with commutes' := fun _ => rfl }
  let val' : v →ₐ[k] K := { v.subtype with commutes' := fun _ => rfl }
  have hres0 : ∀ x : v, ρ x = 0 → v.valuation (x : K) < 1 := fun x hx =>
    (ValuationSubring.valuation_lt_one_iff v x).1 ((IsLocalRing.residue_eq_zero_iff x).1 hx)
  obtain ⟨D, hD, hDres⟩ := exists_valuation_frobenius_sub_lt_one₂ k K hK V0
  have hq : 2 ≤ Nat.card k := Finite.one_lt_card_iff_nontrivial.2 inferInstance
  have hN : 1 < Nat.card k ^ D := Nat.one_lt_pow (by omega) (by omega)
  have hfin : Finite (IsLocalRing.ResidueField v) := by
    refine ChebotarevSmallDegreeRoots.fin_of_pow hN (fun y => ?_)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
    have h := hDres a.1 a.2
    have hm : a ^ (Nat.card k ^ D) - a ∈ IsLocalRing.maximalIdeal v :=
      (ValuationSubring.valuation_lt_one_iff v _).2 (by simpa using h)
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, sub_eq_zero] at hm
    exact hm
  haveI := Fintype.ofFinite (IsLocalRing.ResidueField v)
  obtain ⟨α, hα⟩ := IsCyclic.exists_generator (α := (IsLocalRing.ResidueField v)ˣ)
  obtain ⟨θ', hθ'⟩ := IsLocalRing.residue_surjective (α : IsLocalRing.ResidueField v)
  haveI : Module.Finite k (IsLocalRing.ResidueField v) := Module.Finite.of_finite
  have hint : IsIntegral k (α : IsLocalRing.ResidueField v) := Algebra.IsIntegral.isIntegral _
  have hev : ∀ G : Polynomial k, (aeval (θ' : K) G) = ((aeval θ' G : v) : K) := fun G =>
    Polynomial.aeval_algHom_apply val' θ' G
  have hevr : ∀ G : Polynomial k, ρ (aeval θ' G) = aeval (α : IsLocalRing.ResidueField v) G := by
    intro G; rw [← hθ']; exact Polynomial.aeval_algHom_apply ρ' θ' G |>.symm
  refine ⟨t, θ', minpoly k (α : IsLocalRing.ResidueField v), ?_⟩
  refine ⟨unif_mem_valuationSubring V0 ht, ht.1, fun h0 => B.Voc_unif_ne_zero V0 ht (by rw [h0, map_zero]),
    fun y hy => exists_eq_unif_mul_of_valuation_lt_one V0 ht y hy, fun x => exists_unif_pow_mul_mem hK V0 ht x, θ'.2, ?_,
    minpoly.monic hint, PerfectField.separable_of_irreducible (minpoly.irreducible hint), ?_⟩
  · intro c hc
    by_cases hc0 : ρ ⟨c, hc⟩ = 0
    · exact ⟨0, by simpa using hres0 _ hc0⟩
    · obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers).2 (hα (Units.mk0 _ hc0))
      refine ⟨(X : Polynomial k) ^ i, ?_⟩
      have e : ρ (⟨c, hc⟩ - aeval θ' ((X : Polynomial k) ^ i)) = 0 := by
        rw [map_sub, hevr, aeval_X_pow, sub_eq_zero]
        have := congrArg Units.val hi
        simpa using this.symm
      have := hres0 _ e
      simpa [hev] using this
  · have e : ρ (aeval θ' (minpoly k (α : IsLocalRing.ResidueField v))) = 0 := by
      rw [hevr, minpoly.aeval]
    have := hres0 _ e
    rwa [← hev] at this


theorem exists_valuation_eq_of_isConstantBaseChange (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) (V : B.HPlace (AlgebraicClosure k) F)
    (f : F) (hf : f ≠ 0) : ∃ b : K, V.1.valuation f = V.1.valuation (ι b) := by
  have hF := isFunField_of_isConstantBaseChange k K Q F ι s hK h
  obtain ⟨t, θ, P, hL⟩ := exists_local_data_at_place k K hK _ (comap_mem_of_isConstantBaseChange k K Q F ι s h V)
  have hθV : ι θ ∈ V.1 := hL.hθv
  have hr := fontaineMazurCompatibleSystem₂_value hF hθV
  exact exists_valuation_eq_valuation_map₂ k ι h.1 (V.1.comap ι) t θ P V hL rfl h.2.1
    (fun x hx => archimedean_exists_not_valuation_le_valuation_pow hF V (ι t) ((valuation_map_lt_one_iff_of_comap_eq₄ k ι _ V rfl t).2 hL.ht) x hx) _ hr f hf


theorem place_eq_of_comap_eq_of_valuation_sub_lt_one (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K] (Q : ℕ) (F : Type)
    [Field F] [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (hK : B.IsFunField k K) (h : IsConstantBaseChange k K Q F ι s) (v : ValuationSubring K) (t θ : K)
    (P : Polynomial k) (hL : PlaceResidueGeneratorData k v t θ P) (V W : B.HPlace (AlgebraicClosure k) F)
    (hV : V.1.comap ι = v) (hW : W.1.comap ι = v) (r : AlgebraicClosure k)
    (hrV : V.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1)
    (hrW : W.1.valuation (ι θ - algebraMap (AlgebraicClosure k) F r) < 1) : V = W := by
  have hF := isFunField_of_isConstantBaseChange k K Q F ι s hK h
  have aV := fun x hx => archimedean_exists_not_valuation_le_valuation_pow hF V (ι t) ((valuation_map_lt_one_iff_of_comap_eq₄ k ι v V hV t).2 hL.ht) x hx
  have aW := fun x hx => archimedean_exists_not_valuation_le_valuation_pow hF W (ι t) ((valuation_map_lt_one_iff_of_comap_eq₄ k ι v W hW t).2 hL.ht) x hx
  exact Subtype.ext (le_antisymm
    (place_le_of_valuation_sub_lt_one k ι h.1 v t θ P V hL W hV hW h.2.1 aV r hrV hrW)
    (place_le_of_valuation_sub_lt_one k ι h.1 v t θ P W hL V hW hV h.2.1 aW r hrW hrV))

end ConstantBaseChange
end G
end PadicSections
