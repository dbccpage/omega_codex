import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

abbrev layerPlaces (K : Subgroup (towerGaloisGroup₂ k L A l S)) : Type := @HPlace k (towerLayerField K) _ _ (layerConstantAlgebra K)

def ptAvgEq (K : Subgroup (towerGaloisGroup₂ k L A l S)) (e : twT k L A l S ≃+* twT k L A l S)
    (he : ptStab K e) : towerLayerField K ≃+* towerLayerField K where
  toFun x := ⟨e x, (he x).1 x.2⟩
  invFun x := ⟨e.symm x, (he _).2 (by rw [e.apply_symm_apply]; exact x.2)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply _)
  right_inv x := Subtype.ext (e.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul e _ _)
  map_add' x y := Subtype.ext (map_add e _ _)

def ptAvgKOnto (e : twT k L A l S ≃+* twT k L A l S) : Prop :=
  ∀ c : k, ∃ c' : k, e (algebraMap L _ (algebraMap k L c')) = algebraMap L _ (algebraMap k L c)

def ptAvgPush (K : Subgroup (towerGaloisGroup₂ k L A l S)) (e : twT k L A l S ≃+* twT k L A l S)
    (he : ptStab K e) (hk : ptAvgKOnto e) (V : layerPlaces K) : layerPlaces K :=
  ⟨V.1.comap (ptAvgEq K e he).symm.toRingHom, fun c => by
    obtain ⟨c', hc'⟩ := hk c
    rw [ValuationSubring.mem_comap]
    have : (ptAvgEq K e he).symm (@algebraMap k _ _ _ (layerConstantAlgebra K) c) =
        @algebraMap k _ _ _ (layerConstantAlgebra K) c' := by
      apply Subtype.ext
      show e.symm (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c')
      rw [← hc', e.symm_apply_apply]
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this]
    exact V.2.1 c', fun h => V.2.2 (by
      ext x
      simp only [ValuationSubring.mem_top, iff_true]
      have : (ptAvgEq K e he) x ∈ V.1.comap (ptAvgEq K e he).symm.toRingHom := by
        rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this)⟩

theorem ptAvgPush_mem (K : Subgroup (towerGaloisGroup₂ k L A l S)) (e : twT k L A l S ≃+* twT k L A l S)
    (he : ptStab K e) (hk : ptAvgKOnto e) (V : layerPlaces K) (x : towerLayerField K) :
    x ∈ (ptAvgPush K e he hk V).1 ↔ (ptAvgEq K e he).symm x ∈ V.1 := Iff.rfl

theorem layerPlaces_ext {K : Subgroup (towerGaloisGroup₂ k L A l S)} {V W : layerPlaces K}
    (h : ∀ x : towerLayerField K, x ∈ V.1 ↔ x ∈ W.1) : V = W :=
  Subtype.ext (by ext x; exact h x)

theorem ptAvgPush_push (K : Subgroup (towerGaloisGroup₂ k L A l S)) (e₁ e₂ : twT k L A l S ≃+* twT k L A l S)
    (h₁ : ptStab K e₁) (k₁ : ptAvgKOnto e₁) (h₂ : ptStab K e₂) (k₂ : ptAvgKOnto e₂)
    (h₁₂ : ptStab K (e₂.trans e₁)) (k₁₂ : ptAvgKOnto (e₂.trans e₁)) (V : layerPlaces K) :
    ptAvgPush K e₁ h₁ k₁ (ptAvgPush K e₂ h₂ k₂ V) = ptAvgPush K (e₂.trans e₁) h₁₂ k₁₂ V := by
  apply layerPlaces_ext
  intro x
  rw [ptAvgPush_mem, ptAvgPush_mem, ptAvgPush_mem]
  have : (ptAvgEq K e₂ h₂).symm ((ptAvgEq K e₁ h₁).symm x) = (ptAvgEq K (e₂.trans e₁) h₁₂).symm x :=
    Subtype.ext rfl
  rw [this]

theorem ptAvgPush_fix (K : Subgroup (towerGaloisGroup₂ k L A l S)) (e : twT k L A l S ≃+* twT k L A l S)
    (he : ptStab K e) (hk : ptAvgKOnto e) (V : layerPlaces K) :
    ptAvgPush K e he hk V = V ↔ V ∈ towerLayerFixedPlaces K e := by
  constructor
  · intro hV x y hxy
    have hy : (ptAvgEq K e he).symm y = x := Subtype.ext (by
      show e.symm y = x
      rw [← hxy, e.symm_apply_apply])
    have h1 : y ∈ (ptAvgPush K e he hk V).1 ↔ x ∈ V.1 := by rw [ptAvgPush_mem, hy]
    rw [hV] at h1
    exact h1.symm
  · intro hV
    apply layerPlaces_ext
    intro x
    rw [ptAvgPush_mem]
    exact hV _ _ (e.apply_symm_apply (x : twT k L A l S))

theorem ptAvgPush_triv (K : Subgroup (towerGaloisGroup₂ k L A l S)) (e : twT k L A l S ≃+* twT k L A l S)
    (he : ptStab K e) (hk : ptAvgKOnto e) (h : ∀ x : towerLayerField K, e x = x) (V : layerPlaces K) :
    ptAvgPush K e he hk V = V := by
  apply layerPlaces_ext
  intro x
  rw [ptAvgPush_mem]
  have : (ptAvgEq K e he).symm x = x := Subtype.ext (by
    show e.symm x = x
    rw [e.symm_apply_eq, h x])
  rw [this]

theorem ptAvgStabG (K : Subgroup (towerGaloisGroup₂ k L A l S)) (hK : K.Normal) (g : towerGaloisGroup₂ k L A l S) :
    ptStab K g.toRingEquiv := by
  have key : ∀ (g : towerGaloisGroup₂ k L A l S) (y : twT k L A l S), y ∈ IntermediateField.fixedField K →
      g y ∈ IntermediateField.fixedField K := by
    intro g y hy
    rw [IntermediateField.mem_fixedField_iff] at hy ⊢
    intro n hn
    have h1 : g⁻¹ * n * g ∈ K := by
      simpa [mul_assoc] using hK.conj_mem n hn g⁻¹
    have h2 := hy _ h1
    have h3 : (g⁻¹ * n * g) y = g⁻¹ (n (g y)) := rfl
    rw [h3] at h2
    have := congrArg g h2
    simpa using this
  intro y
  constructor
  · exact key g y
  · intro h
    have := key g⁻¹ _ h
    simpa using this

theorem ptAvgKOntoG (g : towerGaloisGroup₂ k L A l S) : ptAvgKOnto (S := S) g.toRingEquiv :=
  fun c => ⟨c, by
    show g (algebraMap L _ (algebraMap k L c)) = _
    rw [AlgEquiv.commutes]⟩

theorem ptAvgKOntoFrob (Q : ℕ) (σ : twT k L A l S ≃+* twT k L A l S) (hk : IsAlgClosed k)
    (hσ : twFrob Q σ) : ptAvgKOnto σ := by
  intro c
  have hQ : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h | h
    · exfalso
      have h0 := hσ.2.2.2.1 0
      rw [h, pow_zero, map_zero, map_zero, map_zero] at h0
      exact zero_ne_one h0
    · exact h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c hQ
  refine ⟨z, ?_⟩
  rw [hσ.2.2.2.1 z, ← map_pow, ← map_pow, hz]

end G
end PadicSections
