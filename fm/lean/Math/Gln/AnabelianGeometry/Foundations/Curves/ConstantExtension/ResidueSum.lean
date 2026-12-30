import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.FrobeniusOnValues
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.PlaceExistence

noncomputable section

namespace PadicSections
namespace G
namespace ConstantBaseChange

open Polynomial KummerReductionSourceData

theorem resid_add {K : Type} [Field K] (v : ValuationSubring K) (x y : K) (hx : x ∈ v)
    (hy : y ∈ v) : resid v (x + y) = resid v x + resid v y := by
  unfold resid
  rw [dif_pos (v.add_mem _ _ hx hy), dif_pos hx, dif_pos hy, ← map_add]; rfl

theorem resid_mul {K : Type} [Field K] (v : ValuationSubring K) (x y : K) (hx : x ∈ v)
    (hy : y ∈ v) : resid v (x * y) = resid v x * resid v y := by
  unfold resid
  rw [dif_pos (v.mul_mem _ _ hx hy), dif_pos hx, dif_pos hy, ← map_mul]; rfl

theorem resid_pow_of_mem {K : Type} [Field K] (v : ValuationSubring K) (x : K) (hx : x ∈ v)
    (n : ℕ) : resid v (x ^ n) = resid v x ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    unfold resid; rw [dif_pos v.one_mem]; exact map_one _
  | succ n ih =>
    rw [pow_succ, resid_mul v _ _ (v.pow_mem hx n) hx, ih, pow_succ]

theorem resid_eq_of_valuation_sub_lt_one {K : Type} [Field K] (v : ValuationSubring K) (x y : K) (hx : x ∈ v)
    (hy : y ∈ v) (h : v.valuation (x - y) < 1) : resid v x = resid v y := by
  unfold resid
  rw [dif_pos hx, dif_pos hy, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  exact h

theorem aeval_mem_and_map_resid_aeval {k K kb : Type} [Field k] [Field K] [Algebra k K] [Field kb] [Algebra k kb]
    (v : ValuationSubring K) (hv : ∀ a : k, algebraMap k K a ∈ v) (θ : K) (hθv : θ ∈ v)
    (χ : IsLocalRing.ResidueField v →+* kb)
    (hχ : ∀ a : k, χ (resid v (algebraMap k K a)) = algebraMap k kb a) (G : Polynomial k) :
    aeval θ G ∈ v ∧ χ (resid v (aeval θ G)) = aeval (χ (resid v θ)) G := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add]
    refine ⟨v.add_mem _ _ hp.1 hq.1, ?_⟩
    rw [resid_add v _ _ hp.1 hq.1, map_add, hp.2, hq.2]
  | monomial n a =>
    rw [aeval_monomial, aeval_monomial]
    refine ⟨v.mul_mem _ _ (hv a) (v.pow_mem hθv n), ?_⟩
    rw [resid_mul v _ _ (hv a) (v.pow_mem hθv n), resid_pow_of_mem v θ hθv n,
      map_mul, map_pow, hχ]

theorem residueField_hom_ext_of_resid_eq {k K kb : Type} [Field k] [Field K] [Algebra k K] [Field kb] [Algebra k kb]
    (v : ValuationSubring K) (hv : ∀ a : k, algebraMap k K a ∈ v) (θ : K) (hθv : θ ∈ v)
    (hθ : ∀ c ∈ v, ∃ G : Polynomial k, v.valuation (c - aeval θ G) < 1)
    (χ χ' : IsLocalRing.ResidueField v →+* kb)
    (hχ : ∀ a : k, χ (resid v (algebraMap k K a)) = algebraMap k kb a)
    (hχ' : ∀ a : k, χ' (resid v (algebraMap k K a)) = algebraMap k kb a)
    (he : χ (resid v θ) = χ' (resid v θ)) : χ = χ' := by
  ext z
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
  obtain ⟨G, hG⟩ := hθ y y.2
  have h1 := aeval_mem_and_map_resid_aeval v hv θ hθv χ hχ G
  have h2 := aeval_mem_and_map_resid_aeval v hv θ hθv χ' hχ' G
  have e : IsLocalRing.residue v y = resid v (aeval θ G) := by
    rw [← resid_eq_of_valuation_sub_lt_one v y (aeval θ G) y.2 h1.1 hG]
    unfold resid; rw [dif_pos y.2]
  rw [e, h1.2, h2.2, he]

theorem residueValue_eq_placeValue {kb F : Type} [Field kb] [IsAlgClosed kb] [Field F] [Algebra kb F]
    (hF : B.IsFunField kb F) (V : B.HPlace kb F) (f : F) (hf : f ∈ V.1) : residueValue V f = PlaceValue V f := by
  have hh : ∃ a : kb, V.1.valuation (f - algebraMap kb F a) < 1 := ⟨_, fontaineMazurCompatibleSystem₂_value hF hf⟩
  unfold residueValue
  rw [dif_pos hh]
  exact (placeValue_eq (Classical.choose_spec hh)).symm


theorem teichmuller_residue_sum_constant_extension (p : ℕ) [Fact p.Prime] (k K : Type) [Field k] [Finite k] [CharP k p] [Field K]
    [Algebra k K] (hK : B.IsFunField k K) (S : Set (ValuationSubring K)) (n : ℕ) (F : Type) [Field F]
    [Algebra (AlgebraicClosure k) F] (ι : K →+* F) (s : B.ConstantPreservingAut₃ (AlgebraicClosure k) F)
    (h : IsConstantBaseChange k K (Nat.card k ^ n) F ι s) (om : TeichmullerMapData k p) (m : ℕ) (b : K)
    (hbS : ∀ v ∈ PlacesOverSubfield (K := K) k, v ∉ S → v.valuation b = 1) :
    sm (K := K) k om S (Nat.card k ^ n) m b =
      ∑ᶠ (V : B.HPlace (AlgebraicClosure k) F)
        (_ : (B.HPlace.push s)^[m] V = V ∧ V.1.comap ι ∉ S),
        om.om (residueValue V (ι b) ^ ((Nat.card k ^ (n * m) - 1) / (Nat.card k ^ n - 1))) := by
  classical
  have hF := isFunField_of_isConstantBaseChange k K _ F ι s hK h
  have hiter := fun V m => iterate_push_comap_and_placeValue ι s (Nat.card k ^ n) h.2.2.1 h.2.2.2 hF V m
  have hbV : ∀ V : B.HPlace (AlgebraicClosure k) F, V.1.comap ι ∉ S → ι b ∈ V.1 := fun V hV => by
    have h1 := hbS _ (comap_mem_of_isConstantBaseChange k K _ F ι s h V) hV
    have : b ∈ V.1.comap ι := (ValuationSubring.valuation_le_one_iff _ _).1 (le_of_eq h1)
    exact this
  have hcompat : ∀ (V : B.HPlace (AlgebraicClosure k) F) (a : k),
      ResidueFieldEmbeddingOfPlace ι hF V (resid (V.1.comap ι) (algebraMap k K a)) =
        algebraMap k (AlgebraicClosure k) a := fun V a => by
    rw [residueFieldEmbeddingOfPlace_resid ι hF V _ (by rw [h.1 a]; exact V.2.1 _), h.1 a]
    exact placeValue_eq (by simp)
  unfold sm
  rw [pow_mul]
  symm
  refine finsum_mem_eq_of_bijOn (s := {V : B.HPlace (AlgebraicClosure k) F |
      (B.HPlace.push s)^[m] V = V ∧ V.1.comap ι ∉ S})
    (fun V => (⟨V.1.comap ι, ResidueFieldEmbeddingOfPlace ι hF V⟩ :
      Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k)) ⟨?_, ?_, ?_⟩ ?_
  · rintro V ⟨hfix, hS⟩
    refine ⟨comap_mem_of_isConstantBaseChange k K _ F ι s h V, hS, hcompat V, fun y => ?_⟩
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
    change PlaceValue V (ι z) ^ (Nat.card k ^ n) ^ m = PlaceValue V (ι z)
    have := (hiter V m).2 z z.2
    rw [hfix] at this
    exact this.symm
  · rintro V ⟨-, hVS⟩ W ⟨-, hWS⟩ hVW
    have hc : V.1.comap ι = W.1.comap ι := congrArg Sigma.fst hVW
    obtain ⟨t, θ, P, hL⟩ := exists_local_data_at_place k K hK _ (comap_mem_of_isConstantBaseChange k K _ F ι s h V)
    have hθV : ι θ ∈ V.1 := hL.hθv
    have hθW : ι θ ∈ W.1 := by
      have : θ ∈ W.1.comap ι := hc ▸ hL.hθv
      exact this
    have hG := congrArg (fun x : Σ v : ValuationSubring K, IsLocalRing.ResidueField v →+* AlgebraicClosure k =>
      x.2 (resid x.1 θ)) hVW
    simp only at hG
    rw [residueFieldEmbeddingOfPlace_resid ι hF V θ hθV, residueFieldEmbeddingOfPlace_resid ι hF W θ hθW] at hG
    have hrW := fontaineMazurCompatibleSystem₂_value hF hθW
    rw [← hG] at hrW
    exact place_eq_of_comap_eq_of_valuation_sub_lt_one k K _ F ι s hK h _ t θ P hL V W rfl hc.symm _ (fontaineMazurCompatibleSystem₂_value hF hθV) hrW
  · rintro ⟨v, φ⟩ ⟨hv, hvS, hφc, hφp⟩
    obtain ⟨t, θ, P, hL, hPi, -⟩ := exists_local_data_of_isFunField k K hK v hv
    set r := φ (resid v θ)
    have hroot : r ∈ (P.map (algebraMap k (AlgebraicClosure k))).roots := by
      rw [mem_roots (hL.hPm.map _).ne_zero, IsRoot, eval_map, ← aeval_def]
      have h2 := aeval_mem_and_map_resid_aeval v hv.2 θ hL.hθv φ hφc P
      rw [← h2.2]
      have h3 : resid v (aeval θ P) = resid v 0 :=
        resid_eq_of_valuation_sub_lt_one v _ 0 h2.1 v.zero_mem (by simpa using hL.hP)
      rw [h3]
      unfold resid; rw [dif_pos v.zero_mem]
      exact (congrArg φ (map_zero (IsLocalRing.residue v))).trans (map_zero φ)
    obtain ⟨V, hV, hrV⟩ := exists_place_over_of_root k K _ F ι s hK h v hv t θ P hL hPi r hroot
    subst hV
    have hθV : ι θ ∈ V.1 := hL.hθv
    have hphi : ResidueFieldEmbeddingOfPlace ι hF V = φ := by
      refine residueField_hom_ext_of_resid_eq _ hv.2 θ hL.hθv hL.hθ _ φ (hcompat V) hφc ?_
      rw [residueFieldEmbeddingOfPlace_resid ι hF V θ hθV]
      exact placeValue_eq hrV
    refine ⟨V, ⟨?_, hvS⟩, by beta_reduce; rw [hphi]⟩
    have hW := hiter V m
    have hθW : ι θ ∈ ((B.HPlace.push s)^[m] V).1 := by
      have : θ ∈ ((B.HPlace.push s)^[m] V).1.comap ι := by rw [hW.1]; exact hL.hθv
      exact this
    have hrW := fontaineMazurCompatibleSystem₂_value hF hθW
    rw [hW.2 θ hθV, placeValue_eq hrV] at hrW
    have hr' : r ^ (Nat.card k ^ n) ^ m = r := hφp _
    rw [hr'] at hrW
    exact place_eq_of_comap_eq_of_valuation_sub_lt_one k K _ F ι s hK h _ t θ P hL _ V hW.1 rfl r hrW hrV
  · rintro V ⟨-, hVS⟩
    simp only
    rw [residueValue_eq_placeValue hF V _ (hbV V hVS), residueFieldEmbeddingOfPlace_resid ι hF V b (hbV V hVS)]

end ConstantBaseChange
end G
end PadicSections
