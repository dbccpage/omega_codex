import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.ProPGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
def ThreeCuspExponentNegOneExample : Prop := ∀ (p : ℕ) [Fact p.Prime], ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : Pf F) (S : ProPSurfaceGroup p 0 3 F) (σ : F ≃ₜ* F) (q : F),
  2 < 2 * 0 + 3 ∧ S.HasCuspExponent σ ((-1 : ℤ_[p]ˣ) : ℤ_[p]) ∧ q ≠ 1 ∧ σ q = q
theorem relator_genus_zero_three_cusps {D : Type} [Group D] (u v : Fin 0 → D) (w : Fin 3 → D) : rel u v w = w 0 * w 1 * w 2 := by
  simp [rel, List.ofFn_succ, mul_assoc]
theorem threeCuspExponentNegOneExample_of_everyTypeOccurs : SurfaceGroupBasicProperties → EveryTypeOccurs → ThreeCuspExponentNegOneExample := by
  rintro ⟨-, hU, -⟩ hE p _
  obtain ⟨F, _, _, _, ⟨S⟩⟩ := hE p 0 3
  obtain ⟨x, hx⟩ : ∃ x, S.c 0 (ofAdd 1) = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, S.c 1 (ofAdd 1) = y := ⟨_, rfl⟩
  have hz : S.c 2 (ofAdd 1) = (x * y)⁻¹ := by
    have := S.one
    rw [relator_genus_zero_three_cusps, hx, hy] at this
    exact eq_inv_of_mul_eq_one_right this
  obtain ⟨s, ⟨-, -, hs⟩, -⟩ := hU p 0 3 F S F S.pro ![] ![] ![y⁻¹, y * x⁻¹ * y⁻¹, y * x] (by rw [relator_genus_zero_three_cusps]; simp [mul_assoc])
  obtain ⟨t, ⟨-, -, ht⟩, -⟩ := hU p 0 3 F S F S.pro ![] ![] ![x * y⁻¹ * x⁻¹, x⁻¹, x * x * y * x⁻¹] (by rw [relator_genus_zero_three_cusps]; simp [mul_assoc])
  have s0 : s x = y⁻¹ := hx ▸ hs 0
  have s1 : s y = y * x⁻¹ * y⁻¹ := by have := hs 1; rwa [hy] at this
  have t0 : t x = x * y⁻¹ * x⁻¹ := by have := ht 0; rwa [hx] at this
  have t1 : t y = x⁻¹ := hy ▸ ht 1
  have key (f : F →ₜ* F) (h0 : f x = x) (h1 : f y = y) (z : F) : f z = z := by
    have := (hU p 0 3 F S F S.pro S.a S.b _ S.one).unique (y₁ := f) (y₂ := .id F)
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => by fin_cases i <;> simp [hx, hy, hz, h0, h1]⟩ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    rw [this]; rfl
  let σ : F ≃ₜ* F :=
    { toFun := s, invFun := t, map_mul' := map_mul s, continuous_toFun := s.continuous_toFun, continuous_invFun := t.continuous_toFun
      left_inv := key (t.comp s) (by change t (s x) = x; simp [s0, t1]) (by change t (s y) = y; simp [s1, t0, t1, mul_assoc])
      right_inv := key (s.comp t) (by change s (t x) = x; simp [t0, s0, s1, mul_assoc]) (by change s (t y) = y; simp [t1, s0]) }
  have inv (i) : S.c i (ofAdd ((-1 : ℤ_[p]ˣ) : ℤ_[p])) = (S.c i (ofAdd 1))⁻¹ := by rw [← map_inv]; rfl
  refine ⟨F, _, _, inferInstance, S, σ, x * y⁻¹, by norm_num, ⟨fun i => ?_, fun l m _ _ => by simp [ProPSurfaceGroup.om]⟩, fun h => ?_, ?_⟩
  · change ∃ i', IsConj _ (s _)
    simp only [inv, hs, isConj_iff]
    fin_cases i
    · exact ⟨1, 1, by simp [hy]⟩
    · exact ⟨0, y, by simp [hx]⟩
    · exact ⟨2, y, by simp [hz, mul_assoc]⟩
  · obtain ⟨l, ⟨-, -, -, hl⟩, -⟩ := S.univ (Multiplicative (ZMod p)) (IsPGroup.of_card (n := 1) (by simp)) ![] ![] ![ofAdd 1, 1, ofAdd (-1)]
      (by rw [relator_genus_zero_three_cusps]; simp [← ofAdd_add])
    have l0 : l x = ofAdd 1 := hx ▸ hl 0
    have l1 : l y = 1 := hy ▸ hl 1
    have := congrArg l h
    simp [l0, l1] at this
  · change s _ = _
    simp [s0, s1, mul_assoc]
end ProPGrothendieck.CuspidalExtension
