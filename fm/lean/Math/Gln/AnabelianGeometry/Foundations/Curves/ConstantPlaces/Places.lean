import Mathlib
import Gln.AnabelianGeometry.Foundations.TraceFormula.PicardTorsion.KummerPairingStatements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.UniquePlace
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.GraphPlaceUnique
import Gln.AnabelianGeometry.Foundations.Curves.ReductionLifting.PlaceBelow

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover PadicSections.G.FrobeniusTraceConstantExtension

section
variable {Om F : Type} [Field Om] [Field F] [Algebra Om F]

theorem push_valuation_lt_one_iff_of_fixed {s : ConstantPreservingAut₃ Om F} (W : HPlace Om F) {x : F} (hx : s.σ x = x) :
    (HPlace.push s W).1.valuation x < 1 ↔ W.1.valuation x < 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  rw [valuation_lt_one_iff_inv_notMem₄ _ _ h0, valuation_lt_one_iff_inv_notMem₄ _ _ h0]
  have hx' : s.σ.symm x⁻¹ = x⁻¹ := by
    rw [map_inv₀, (RingEquiv.symm_apply_eq _).2 hx.symm]
  show ¬ (x⁻¹ ∈ W.1.comap s.σ.symm.toRingHom) ↔ _
  rw [ValuationSubring.mem_comap]
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hx']

theorem push_comap_algebraMap_eq (K : Type) [Field K] [Algebra K F] (s : ConstantPreservingAut₃ Om F)
    (hs : ∀ a : K, s.σ (algebraMap K F a) = algebraMap K F a) (W : HPlace Om F) :
    (HPlace.push s W).1.comap (algebraMap K F) = W.1.comap (algebraMap K F) := by
  ext a
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  show algebraMap K F a ∈ W.1.comap s.σ.symm.toRingHom ↔ _
  rw [ValuationSubring.mem_comap]
  have h : s.σ.symm (algebraMap K F a) = algebraMap K F a := (RingEquiv.symm_apply_eq _).2 (hs a).symm
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h]

theorem embedding_eq_of_valuation_sub_lt_one {K : Type} [Field K] [Algebra K F] (W : HPlace Om F) (ξ ξ' : K → Om)
    (hW : ∀ a : K, W.1.valuation (algebraMap K F a - algebraMap Om F (ξ a)) < 1)
    (hW' : ∀ a : K, W.1.valuation (algebraMap K F a - algebraMap Om F (ξ' a)) < 1) (a : K) :
    ξ a = ξ' a := by
  by_contra hne
  have hc : ξ' a - ξ a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hv : W.1.valuation (algebraMap Om F (ξ' a - ξ a)) < 1 := by
    have e : algebraMap Om F (ξ' a - ξ a) = (algebraMap K F a - algebraMap Om F (ξ a)) -
        (algebraMap K F a - algebraMap Om F (ξ' a)) := by rw [map_sub]; ring
    rw [e]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hW a) (hW' a))
  have h0 : algebraMap Om F (ξ' a - ξ a) ≠ 0 := (map_ne_zero _).2 hc
  rw [valuation_lt_one_iff_inv_notMem₄ _ _ h0] at hv
  apply hv
  rw [← map_inv₀]; exact W.2.1 _

theorem comap_ne_place_of_valuation_sub_lt_one {K k : Type} [Field K] [Algebra K F] [Field k] [Algebra k K]
    (W : HPlace Om F) (ξ : K → Om)
    (hW : ∀ a : K, W.1.valuation (algebraMap K F a - algebraMap Om F (ξ a)) < 1)
    (P : HPlace k K) : W.1.comap (algebraMap K F) ≠ P.1 := by
  intro h
  apply P.2.2
  rw [← h, eq_top_iff]
  intro a _
  rw [ValuationSubring.mem_comap]
  have h1 : algebraMap K F a - algebraMap Om F (ξ a) ∈ W.1 :=
    (W.1.valuation_le_one_iff _).1 (hW a).le
  have h2 := W.1.add_mem _ _ h1 (W.2.1 (ξ a))
  simpa using h2
end

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]

theorem isFunField_of_isBaseChangeFunctionField (hB : IsBaseChangeFunctionField k K Om F) : IsFunField Om F := by
  have : IsAlgClosed Om := hB.2.2.1
  obtain ⟨-, -, hF, -⟩ := constantExtension_isFunField_finrank_eq hB.2.2.2.2.1 hB.2.2.2.2.2.1 hB.2.2.2.2.2.2 hB.2.1
  exact hF

theorem constantPlace_injective (cP : HPlace k K → HPlace Om F)
    (hcP : ∀ P, (cP P).1.comap (algebraMap K F) = P.1) : Function.Injective cP :=
  fun P P' h => Subtype.ext (by rw [← hcP P, ← hcP P', h])

theorem push_constantPlace (hB : IsBaseChangeFunctionField k K Om F) (s : ConstantPreservingAut₃ Om F)
    (hs : ∀ a : K, s.σ (algebraMap K F a) = algebraMap K F a) (cP : HPlace k K → HPlace Om F)
    (hcP : ∀ P, (cP P).1.comap (algebraMap K F) = P.1) (P : HPlace k K) :
    HPlace.push s (cP P) = cP P :=
  funField_place_over_unique k K Om F hB (isFunField_of_isBaseChangeFunctionField hB) P _ _
    (by rw [push_comap_algebraMap_eq K s hs, hcP]) (hcP P)

theorem place_unique_of_valuation_sub_embedding_lt_one (hB : IsBaseChangeFunctionField k K Om F) (ξ : K →+* Om) (W W' : HPlace Om F)
    (hW : ∀ a : K, W.1.valuation (algebraMap K F a - algebraMap Om F (ξ a)) < 1)
    (hW' : ∀ a : K, W'.1.valuation (algebraMap K F a - algebraMap Om F (ξ a)) < 1) : W = W' :=
  Subtype.ext (by
    ext f
    exact places_eq_of_congruent_ringHom (AA := AlgebraicClosure F) hB inferInstance ξ W.1 W'.1 W.2.1 W'.2.1 hW hW' f)

theorem push_act_eq_of_valuation_sub_lt_one (hB : IsBaseChangeFunctionField k K Om F) (act : (Om ≃ₐ[K] Om) → ConstantPreservingAut₃ Om F)
    (hK : ∀ σ (a : K), (act σ).σ (algebraMap K F a) = algebraMap K F a)
    (hOm : ∀ σ (x : Om), (act σ).σ (algebraMap Om F x) = algebraMap Om F (σ x))
    (ξ : K →+* Om) (hξ : ∀ (σ : Om ≃ₐ[K] Om) (a : K), σ (ξ a) = ξ a) (W : HPlace Om F)
    (hW : ∀ a : K, W.1.valuation (algebraMap K F a - algebraMap Om F (ξ a)) < 1)
    (σ : Om ≃ₐ[K] Om) : HPlace.push (act σ) W = W :=
  place_unique_of_valuation_sub_embedding_lt_one hB ξ _ _ (fun a => (push_valuation_lt_one_iff_of_fixed W (by rw [map_sub, hK, hOm, hξ])).2 (hW a)) hW

theorem ringChar_ne_zero_of_frobeniusSemilinear {Q : ℕ} {s : ConstantPreservingAut₃ k K} (hT : IsFrobeniusSemilinearFiniteOrbits Q s) : ringChar k ≠ 0 := by
  obtain ⟨⟨d, hd, hQ⟩, hsk, -⟩ := hT
  intro h0
  have h := hsk 0
  rw [hQ, h0, zero_pow (by omega), pow_zero, map_zero, map_zero] at h
  exact zero_ne_one h

theorem exists_ringHom_eq_algebraMap_symm_pow {Q : ℕ} {s : ConstantPreservingAut₃ k K} (hT : IsFrobeniusSemilinearFiniteOrbits Q s) :
    ∃ ξ : K →+* Om, ∀ a, ξ a = algebraMap K Om (s.σ.symm a ^ Q) := by
  have hp0 := ringChar_ne_zero_of_frobeniusSemilinear hT
  obtain ⟨⟨d, hd, hQ⟩, -, -⟩ := hT
  have hp : (ringChar k).Prime := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right hp0
  have : CharP K (ringChar k) := charP_of_injective_algebraMap (algebraMap k K).injective _
  have : ExpChar K (ringChar k) := ExpChar.prime hp
  refine ⟨(algebraMap K Om).comp ((iterateFrobenius K (ringChar k) d).comp s.σ.symm.toRingHom),
    fun a => ?_⟩
  simp [iterateFrobenius_def, hQ]

theorem frobenius_exists_symm_pow_ne_self (hK : IsFunField k K) {Q : ℕ} {s : ConstantPreservingAut₃ k K} (hT : IsFrobeniusSemilinearFiniteOrbits Q s) :
    ∃ a : K, s.σ.symm a ^ Q ≠ a := by
  have hp0 := ringChar_ne_zero_of_frobeniusSemilinear hT
  obtain ⟨⟨d, hd, hQ⟩, -, hfin⟩ := hT
  by_contra hall
  push Not at hall
  have hs : ∀ y, s.σ y = y ^ Q := fun y => by
    have h := hall (s.σ y)
    rw [RingEquiv.symm_apply_apply] at h
    exact h.symm
  have hQ2 : 1 < Q := by
    have hp1 : ringChar k ≠ 1 := CharP.ringChar_ne_one
    rw [hQ]
    calc 1 < ringChar k := by omega
      _ = ringChar k ^ 1 := (pow_one _).symm
      _ ≤ ringChar k ^ d := Nat.pow_le_pow_right (by omega) hd
  obtain ⟨x, hxT, -⟩ := hK.2.1
  have hit : ∀ m : ℕ, (⇑s.σ)^[m] x = x ^ (Q ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', ih, hs, ← pow_mul, pow_succ]
  obtain ⟨i, j, hij, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (t := {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}) (f := fun m : ℕ => (⇑s.σ)^[m] x)
    (fun m => ⟨m, rfl⟩) (hfin x)
  simp only [hit] at he
  apply hxT
  refine ⟨Polynomial.X ^ (Q ^ j) - Polynomial.X ^ (Q ^ i), ?_, ?_⟩
  · apply Polynomial.Monic.ne_zero
    apply Polynomial.monic_X_pow_sub
    rw [Polynomial.degree_X_pow]
    exact_mod_cast Nat.pow_lt_pow_right hQ2 hij
  · simp [he]
end

end G
end PadicSections
