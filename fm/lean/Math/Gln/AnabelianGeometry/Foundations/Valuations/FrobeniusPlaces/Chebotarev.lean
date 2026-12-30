import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusPlaces.DecompositionResidue
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusPlaces.UniquenessAtGoodPlaces

noncomputable section

namespace PadicSections
namespace G
namespace ChebotarevFrobeniusPlace

open HE FiniteConstantFieldAction FrobeniusIteration DecompositionResidueMap NonintegralCoefficientPlaces Polynomial

variable {K : Type} [Field K]

theorem restrict_coe (F : GK K) (T : IntermediateField K (Cl K)) [Normal K T] (y : T) :
    ((F.restrictNormal T y : T) : Cl K) = F y :=
  AlgEquiv.restrictNormal_commutes F T y

theorem exists_place_frobenius_agreeing_of_chebotarev (p : ℕ) (hp : p.Prime) {ka : Type} [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    (hK : B.IsFunField ka K) (T : IntermediateField K (Cl K)) [FiniteDimensional K T]
    [IsGalois K T] (g : GK K) (S : Set (ValuationSubring K)) (hS : S.Finite) :
    ∃ u : ValuationSubring (Cl K), u ≠ ⊤ ∧ below u ∉ S ∧ ∃ (ph : GK K) (n : ℕ), DegIs p u n ∧
      Fr p ph u n ∧ (∀ y ∈ T, ph y = g y) ∧
      ∀ d : GK K, (∀ a, d a ∈ u ↔ a ∈ u) → ∃ a : ℕ, ∀ y ∈ T, d y = (ph ^ a) y := by
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have hx : ∀ τ : T ≃ₐ[K] T, ∃ x : T, τ ≠ 1 → τ x ≠ x := by
    intro τ
    by_cases h1 : τ = 1
    · exact ⟨0, fun h => absurd h1 h⟩
    · obtain ⟨x, hx⟩ : ∃ x, τ x ≠ x := by
        by_contra hne
        push Not at hne
        exact h1 (AlgEquiv.ext hne)
      exact ⟨x, fun _ => hx⟩
  choose x hx using hx
  have hB : (S ∪ bad T x).Finite := hS.union (bad_fin T hK x)
  set σ : T ≃ₐ[K] T := g.restrictNormal T with hσdef
  have hC := FunctionFieldChebotarev.weak_chebotarev_holds ka K T hK inferInstance inferInstance σ
  obtain ⟨v, ⟨hvt, w, hw, hk, hf⟩, hvB⟩ := (hC.sdiff hB).nonempty
  obtain ⟨W, hWw⟩ := exists_valuationSubring_comap_eq₆ (algebraMap T (Cl K)) w
  have hbel : below W = v := by
    rw [← hw, ← hWw, comap_w]
  subst hbel
  subst hWw
  have hWt : W ≠ ⊤ := by
    rintro rfl
    apply hvt
    ext f
    simp [below]
  have hnotS : below W ∉ S := fun h => hvB (Or.inl h)
  have hgood : below W ∉ bad T x := fun h => hvB (Or.inr h)
  haveI hfin := finite_residueField_below hK W hWt
  obtain ⟨F, hFk, hFf⟩ := exists_frobenius_algClosure_pow_card W 1
  simp only [pow_one] at hFf
  let φ0 : ka →+* below W := (algebraMap ka K).codRestrict (below W)
    (fun c => algebraMap_finite_mem_below W c)
  let φ : ka →+* IsLocalRing.ResidueField (below W) := (IsLocalRing.residue (below W)).comp φ0
  haveI : CharP (IsLocalRing.ResidueField (below W)) p := charP_of_injective_ringHom φ.injective p
  letI : Fintype (IsLocalRing.ResidueField (below W)) := Fintype.ofFinite _
  obtain ⟨n, _, hcard⟩ := FiniteField.card (IsLocalRing.ResidueField (below W)) p
  set q := Nat.card (IsLocalRing.ResidueField (below W)) with hqdef
  have hq : q = p ^ (n : ℕ) := by rw [hqdef, Nat.card_eq_fintype_card, hcard]
  have hFf' : ∀ a ∈ W, W.valuation (F a - a ^ q) < 1 := hFf
  have hFr : Fr p F W n := ⟨n.pos, hFk, fun a ha => by rw [← hq]; exact hFf' a ha⟩
  have hdeg : DegIs p W n := hq
  have hY : ∀ ρ τ : T ≃ₐ[K] T, ((ρ (x τ) : T) : Cl K) ∈ W := fun ρ τ => (good_mem T x W hgood ρ τ).1
  refine ⟨W, hWt, hnotS, F, n, hdeg, hFr, ?_, ?_⟩
  · have hFσ : F.restrictNormal T = σ := by
      refine uniq T x hx W hgood _ _ fun ρ τ => ?_
      set y : T := ρ (x τ)
      have hyW : (y : Cl K) ∈ W := hY ρ τ
      have e1 := hFf' _ hyW
      have e2 : W.valuation (((σ y : T) : Cl K) - (y : Cl K) ^ q) < 1 := by
        have := hf y hyW
        rw [comap_valuation_lt_one_iff_map] at this
        simpa using this
      rw [restrict_coe]
      have : (F y - ((σ y : T) : Cl K)) = (F y - (y : Cl K) ^ q) - (((σ y : T) : Cl K) - (y : Cl K) ^ q) := by
        ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt e1 e2)
    intro y hy
    have h1 := restrict_coe F T ⟨y, hy⟩
    rw [hFσ] at h1
    rw [← h1, hσdef, restrict_coe]
  · intro d hd
    set m := Nat.card (T ≃ₐ[K] T) with hmdef
    have hm : 1 ≤ m := Nat.card_pos
    let Y : Set (Cl K) := Set.range (fun st : (T ≃ₐ[K] T) × (T ≃ₐ[K] T) => ((st.1 (x st.2) : T) : Cl K))
    have hYu : ∀ y ∈ Y, y ∈ W := by
      rintro _ ⟨st, rfl⟩; exact hY st.1 st.2
    have hpowm : (F ^ m).restrictNormal T = 1 := by
      have : (AlgEquiv.restrictNormalHom T) (F ^ m) = 1 := by
        rw [map_pow]; exact pow_card_eq_one'
      exact this
    have hYq : ∀ y ∈ Y, W.valuation (y ^ ((p ^ (n : ℕ)) ^ m) - y) < 1 := by
      rintro _ ⟨st, rfl⟩
      have h1 := fr_iter W F q hFk hFf' m _ (hY st.1 st.2)
      have h2 : (F ^ m) (((st.1 (x st.2) : T) : Cl K)) = ((st.1 (x st.2) : T) : Cl K) := by
        rw [← restrict_coe, hpowm]; rfl
      rw [h2, Valuation.map_sub_swap] at h1
      rw [← hq]
      exact h1
    obtain ⟨a, ha⟩ := decomp_res p hp W n hdeg F hFr d hd m hm Y hYu hYq
    have hda : d.restrictNormal T = (F ^ a).restrictNormal T := by
      refine uniq T x hx W hgood _ _ fun ρ τ => ?_
      rw [restrict_coe, restrict_coe]
      exact ha _ ⟨(ρ, τ), rfl⟩
    refine ⟨a, fun y hy => ?_⟩
    have h1 := restrict_coe d T ⟨y, hy⟩
    rw [hda, restrict_coe] at h1
    exact h1.symm

end ChebotarevFrobeniusPlace
end G
end PadicSections
