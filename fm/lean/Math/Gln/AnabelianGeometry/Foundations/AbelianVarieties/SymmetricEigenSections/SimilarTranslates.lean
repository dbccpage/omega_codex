import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.Lemmas
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.SymmetricEigenSections.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

namespace PadicSections.G.SimilarTranslates

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Lemmas₅

theorem weilPairing_eq_one_swap {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (hS2 : S2) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {n : ℕ} (hn : ¬ p ∣ n) {t B : T.M} (ht : t ∈ T.TorsionPreimageSubgroup n)
    (hB : B ∈ T.TorsionPreimageSubgroup n) (h1 : T.ee n B t = 1) : T.ee n t B = 1 := by
  obtain ⟨hbil, -, -, hdiag, -⟩ := hS2 p K k Ω hp hU h T hT n hn
  have htB : t + B ∈ T.TorsionPreimageSubgroup n := (T.TorsionPreimageSubgroup n).add_mem ht hB
  have e0 := hdiag _ htB
  rw [(hbil t B (t + B) ht hB htB).1, (hbil t B t ht hB ht).2, (hbil t B B ht hB hB).2,
    hdiag t ht, hdiag B hB, h1] at e0
  simpa using e0

theorem c1_of (hS1 : S1) (hS2 : S2) : PadicSections.G.Statements₈.C1 := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l m W β f hl hlp hm hSy hMi t
  obtain ⟨hβ, -, hf, hf0, heig, -⟩ := hSy
  have hν : ¬ p ∣ l ^ (2 * m) := not_dvd_pow hp hl hlp _
  have hν2 : 2 ≤ l ^ (2 * m) := two_le_pow hl hm
  have hL : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  constructor
  · rintro ⟨a, η, hη0⟩
    have hη : ∀ X, f (X + t) = (a : Ω) * ((Additive.toMul (η X) : Ωˣ) : Ω) * f X := hη0
    obtain ⟨ht, hηχ⟩ := hS1 p K k Ω hp hU h T hT (k0 K k Ω) hL (l ^ (2 * m)) _ f hν2
      (galoisFixed_nsmul₂ _ hβ _) hf hf0 t η a hη
    have htn : t ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)) := ht
    refine (hMi.1 t).2 ⟨htn, fun B hBW => ?_⟩
    have hBn : B ∈ T.TorsionPreimageSubgroup (l ^ (2 * m)) := ((hMi.1 B).1 hBW).1
    obtain ⟨b, hb⟩ := heig B hBW
    have hb0 : b ≠ 0 := eig_ne hf0 hb
    have hta : T.Tr (l ^ (2 * m)) t f = (a : Ω) • f := by
      funext X
      simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul]
      rw [hη X, hηχ X]
      field_simp [chix_ne_zero₂ (T := T) (l ^ (2 * m) • t) X]
    obtain ⟨-, -, -, -, -, -, -, ε, hε⟩ := hS2 p K k Ω hp hU h T hT _ hν
    have hc := hε t B f htn hBn
    rw [hb, tr_smul, hta, tr_smul, hb] at hc
    simp only [smul_smul] at hc
    obtain ⟨X, hX⟩ : ∃ X, f X ≠ 0 := by
      by_contra hne
      push_neg at hne
      exact hf0 (funext hne)
    have hX' := congrFun hc X
    simp only [Pi.smul_apply, smul_eq_mul] at hX'
    have hab : b * (a : Ω) ≠ 0 := mul_ne_zero hb0 a.ne_zero
    have he : T.ee (l ^ (2 * m)) B t ^ (ε : ℤ) = 1 := by
      have h0 : (T.ee (l ^ (2 * m)) B t ^ (ε : ℤ) - 1) * (b * (a : Ω) * f X) = 0 := by
        linear_combination (-1 : Ω) * hX'
      rcases mul_eq_zero.1 h0 with h0 | h0
      · exact sub_eq_zero.1 h0
      · exact absurd h0 (mul_ne_zero hab hX)
    have he1 : T.ee (l ^ (2 * m)) B t = 1 := by
      rcases Int.units_eq_one_or ε with hε1 | hε1
      · rw [hε1] at he; simpa using he
      · rw [hε1] at he; simpa using he
    exact weilPairing_eq_one_swap hS2 hp hU hT hν htn hBn he1
  · intro htW
    obtain ⟨a, ha⟩ := heig t htW
    have ha0 : a ≠ 0 := eig_ne hf0 ha
    have htn : l ^ (2 * m) • t ∈ T.Λ := ((hMi.1 t).1 htW).1
    refine ⟨Units.mk0 a ha0, T.χ ⟨l ^ (2 * m) • t, htn⟩, fun X => ?_⟩
    have hX := congrFun ha X
    simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul] at hX
    have hχ : ((Additive.toMul (T.χ ⟨l ^ (2 * m) • t, htn⟩ X) : Ωˣ) : Ω) =
        T.χx (l ^ (2 * m) • t) X := by
      simp [ThetaVarietyData.χx, ThetaVarietyData.χv, htn]
    show f (X + t) = _
    rw [hχ, Units.val_mk0]
    have hne := chix_ne_zero₂ (T := T) (l ^ (2 * m) • t) X
    rw [div_eq_iff hne] at hX
    rw [hX]; ring

end PadicSections.G.SimilarTranslates
