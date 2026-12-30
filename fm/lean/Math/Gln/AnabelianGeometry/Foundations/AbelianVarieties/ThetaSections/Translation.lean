import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSections.Part02

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaVarietyData

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω)

theorem isRationalPeriodicFunction_translate {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] {h : ℕ} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L)
    (hfix : ∀ a : Ω, (∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) → a ∈ L)
    {B : T.M} (hB : T.IsFixedOverSubfield L B) {d g : T.M → Ω} (hR : T.IsRationalPeriodicFunction L d g) :
    T.IsRationalPeriodicFunction L (fun X => d (X + B)) (fun X => g (X + B)) := by
  have hflB : T.fl B ≤ L := by
    intro a ha
    apply hfix
    intro σ hσ
    refine hT.o5f B σ ?_ a ha
    rw [hB σ hσ, sub_self]; exact T.Λ.zero_mem
  have hfl : ∀ X, L ⊔ T.fl (X + B) ≤ L ⊔ T.fl X := by
    intro X
    have h1 : T.fl (X + B) ≤ T.fl X ⊔ T.fl (-B) := by
      have := hT.o5d X (-B); rwa [sub_neg_eq_add] at this
    have h2 : T.fl (-B) ≤ T.fl B := by
      have := hT.o5d 0 B
      rw [zero_sub, hT.o5c 0 T.Λ.zero_mem, bot_sup_eq] at this
      exact this
    refine sup_le le_sup_left (h1.trans (sup_le le_sup_right ?_))
    exact (h2.trans hflB).trans le_sup_left
  refine ⟨fun X hX => ?_, fun s X hs hX => ?_⟩
  · obtain ⟨a1, b1, c1⟩ := hR.1 (X + B) hX
    refine ⟨hfl X a1, fun y hy => ?_, fun σ hσ => ?_⟩
    · show g (X + y + B) = g (X + B)
      rw [add_right_comm]; exact b1 y hy
    · have : σ • X + B = σ • (X + B) := by rw [smul_add, hB σ hσ]
      show g (σ • X + B) = σ (g (X + B))
      rw [this]; exact c1 σ hσ
  · have e : T.red s (X + B) = T.red s X + B := by
      rw [map_add, (hT.o6a L hL B hB).2 s hs]
    have := hR.2 s (X + B) hs (by rw [e]; exact hX)
    rw [e] at this
    exact this

theorem isRationalPeriodicFunction_comp_neg {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω]
    [IsScalarTower K k Ω] {h : ℕ} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω}
    {d g : T.M → Ω} (hR : T.IsRationalPeriodicFunction L d g) :
    T.IsRationalPeriodicFunction L (fun X => d (-X)) (fun X => g (-X)) := by
  have hfl : ∀ X, T.fl (-X) ≤ T.fl X := by
    intro X
    have := hT.o5d 0 X
    rw [zero_sub, hT.o5c 0 T.Λ.zero_mem, bot_sup_eq] at this
    exact this
  refine ⟨fun X hX => ?_, fun s X hs hX => ?_⟩
  · obtain ⟨a1, b1, c1⟩ := hR.1 (-X) hX
    refine ⟨(sup_le_sup_left (hfl X) L) a1, fun y hy => ?_, fun σ hσ => ?_⟩
    · show g (-(X + y)) = g (-X)
      rw [neg_add]; exact b1 (-y) (T.Λ.neg_mem hy)
    · show g (-(σ • X)) = σ (g (-X))
      rw [← smul_neg]; exact c1 σ hσ
  · have e : T.red s (-X) = -T.red s X := map_neg _ _
    have := hR.2 s (-X) hs (by rw [e]; exact hX)
    rw [e] at this
    exact this

end ThetaVarietyData

theorem thetaProd_update_mul_theta {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (T : ThetaVarietyData K Ω) {n : ℕ}
    (C : Fin n → T.M) (i0 : Fin n) (v : T.M) (X : T.M) :
    T.ThetaTranslateProduct (Function.update C i0 v) X * T.ϑ (X + C i0) = T.ϑ (X + v) * T.ThetaTranslateProduct C X := by
  unfold ThetaVarietyData.ThetaTranslateProduct
  have e1 : (∏ i, T.ϑ (X + Function.update C i0 v i)) =
      T.ϑ (X + v) * ∏ i ∈ Finset.univ.erase i0, T.ϑ (X + C i) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have e2 : (∏ i, T.ϑ (X + C i)) = T.ϑ (X + C i0) * ∏ i ∈ Finset.univ.erase i0, T.ϑ (X + C i) :=
    (Finset.mul_prod_erase Finset.univ (fun i => T.ϑ (X + C i)) (Finset.mem_univ i0)).symm
  rw [e1, e2]; ring

theorem sum_update_add₂ {M : Type} [AddCommGroup M] {n : ℕ} (C : Fin n → M) (i0 : Fin n) (y : M) :
    ∑ i, Function.update C i0 (C i0 + y) i = ∑ i, C i + y := by
  have : Function.update C i0 (C i0 + y) = fun i => C i + (Pi.single i0 y : Fin n → M) i := by
    funext i
    by_cases hi : i = i0
    · subst hi; simp
    · simp [hi]
  rw [this, Finset.sum_add_distrib]
  simp

end PadicSections.G.ThetaVarieties
