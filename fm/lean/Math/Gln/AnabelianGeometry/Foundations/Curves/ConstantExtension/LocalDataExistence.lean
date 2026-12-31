import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceUniqueness
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.ResidueFieldEmbeddings
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.ClosedConstants

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial KummerReductionSourceData

theorem exists_local_data_of_isFunField (k K : Type) [Field k] [Finite k] [Field K] [Algebra k K]
    (hK : B.IsFunField k K) (v : ValuationSubring K) (hv : v ∈ PlacesOverSubfield (K := K) k) :
    ∃ (t θ : K) (P : Polynomial k), PlaceResidueGeneratorData k v t θ P ∧ Irreducible P ∧
      P.natDegree = B.HPlace.deg (⟨v, hv.2, hv.1⟩ : B.HPlace k K) := by
  classical
  let V0 : B.HPlace k K := ⟨v, hv.2, hv.1⟩
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hK V0
  letI : Algebra k v := (RingHom.codRestrict (algebraMap k K) v (fun c => hv.2 c)).toAlgebra
  let ρ : v →+* IsLocalRing.ResidueField v := IsLocalRing.residue v
  letI : Algebra k (IsLocalRing.ResidueField v) := PlaceResidueAlgebra V0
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
  have hgen : ∀ z : IsLocalRing.ResidueField v, ∃ G : Polynomial k,
      z = aeval (α : IsLocalRing.ResidueField v) G := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, by simp [hz]⟩
    · obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers).2 (hα (Units.mk0 _ hz))
      refine ⟨(X : Polynomial k) ^ i, ?_⟩
      rw [aeval_X_pow]
      have := congrArg Units.val hi
      simpa using this.symm
  refine ⟨t, θ', minpoly k (α : IsLocalRing.ResidueField v), ⟨unif_mem_valuationSubring V0 ht, ht.1,
    fun h0 => B.Voc_unif_ne_zero V0 ht (by rw [h0, map_zero]),
    fun y hy => exists_eq_unif_mul_of_valuation_lt_one V0 ht y hy, fun x => exists_unif_pow_mul_mem hK V0 ht x, θ'.2, ?_,
    minpoly.monic hint, PerfectField.separable_of_irreducible (minpoly.irreducible hint), ?_⟩,
    minpoly.irreducible hint, ?_⟩
  · intro c hc
    obtain ⟨G, hG⟩ := hgen (ρ ⟨c, hc⟩)
    refine ⟨G, ?_⟩
    have e : ρ (⟨c, hc⟩ - aeval θ' G) = 0 := by rw [map_sub, hevr, hG, sub_self]
    have := hres0 _ e
    simpa [hev] using this
  · have e : ρ (aeval θ' (minpoly k (α : IsLocalRing.ResidueField v))) = 0 := by
      rw [hevr, minpoly.aeval]
    have := hres0 _ e
    rwa [← hev] at this
  · have htop : IntermediateField.adjoin k {(α : IsLocalRing.ResidueField v)} = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨G, rfl⟩ := hgen z
      exact IntermediateField.algebra_adjoin_le_adjoin k _ (Polynomial.aeval_mem_adjoin_singleton k _)
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top',
      finrank_place_residueField_eq_deg V0]

end ConstantBaseChange
end G
end PadicSections
