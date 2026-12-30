import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.BracketWeightStatements
import Gln.ForMathlib.Compatibility.MemLp

namespace PadicSections
namespace B

theorem memFil {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) (f : WordCombination₃ E) :
    f ∈ Fil p wt n ↔ ∀ l, (p : ℤ) ^ (n - wordWeight wt l) ∣ f l := Iff.rfl

theorem weightOfMultiple_holds : PrimePowSmulWeightShift := by
  intro p _ E wt n k f
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [memFil, memFil]
  constructor
  · intro h l
    have h1 := h l
    rw [Finsupp.smul_apply, smul_eq_mul] at h1
    by_cases hw : wordWeight wt l ≤ n
    · rw [show n + k - wordWeight wt l = k + (n - wordWeight wt l) by omega, pow_add] at h1
      exact (mul_dvd_mul_iff_left (pow_ne_zero k hp)).1 h1
    · rw [show n - wordWeight wt l = 0 by omega, pow_zero]; exact one_dvd _
  · intro h l
    rw [Finsupp.smul_apply, smul_eq_mul]
    by_cases hw : wordWeight wt l ≤ n
    · rw [show n + k - wordWeight wt l = k + (n - wordWeight wt l) by omega, pow_add]
      exact mul_dvd_mul_left _ (h l)
    · exact (pow_dvd_pow _ (by omega)).trans (dvd_mul_right _ _)

theorem wordWeight_cons {E : Type} (wt : E → ℕ) (e : E) (l : List E) :
    wordWeight wt (e :: l) = wordWeight wt l + wt e := by
  simp [wordWeight, Nat.add_comm]

theorem wordWeight_append_singleton {E : Type} (wt : E → ℕ) (e : E) (l : List E) :
    wordWeight wt (l ++ [e]) = wordWeight wt l + wt e := by
  simp [wordWeight]

theorem mapDomain_mem_fil_add {E : Type} (p : ℕ) (wt : E → ℕ) (g : List E → List E)
    (hg : Function.Injective g) (w n : ℕ) (hw : ∀ l, wordWeight wt (g l) = wordWeight wt l + w)
    (f : WordCombination₃ E) (hf : f ∈ Fil p wt n) : f.mapDomain g ∈ Fil p wt (n + w) := by
  rw [memFil] at hf ⊢
  intro l'
  by_cases h : l' ∈ Set.range g
  · obtain ⟨l, rfl⟩ := h
    rw [Finsupp.mapDomain_apply_of_injective hg, hw, show n + w - (wordWeight wt l + w) = n - wordWeight wt l by omega]
    exact hf l
  · rw [Finsupp.mapDomain_of_notMem_range _ _ h]; exact dvd_zero _

theorem zsmul_mem_fil {E : Type} (p : ℕ) (wt : E → ℕ) (n : ℕ) (c : ℤ) (f : WordCombination₃ E)
    (hf : f ∈ Fil p wt n) : c • f ∈ Fil p wt n := by
  rw [memFil] at hf ⊢
  intro l
  rw [Finsupp.smul_apply, smul_eq_mul]
  exact dvd_mul_of_dvd_right (hf l) _

theorem weightOfBracket_holds : BracketRaisesWeight := by
  intro p _ w₁ Λ u n f hf
  unfold wordBracket₂
  refine AddSubgroup.sum_mem _ (fun k _ => ?_)
  refine zsmul_mem_fil p Λ.wt _ (u k) _ (AddSubgroup.sub_mem _ ?_ ?_)
  · exact mapDomain_mem_fil_add p Λ.wt _ List.cons_injective w₁ n
      (fun l => by rw [wordWeight_cons, Λ.x_wt]) f hf
  · exact mapDomain_mem_fil_add p Λ.wt _ (List.append_left_injective [Λ.x k]) w₁ n
      (fun l => by rw [wordWeight_append_singleton, Λ.x_wt]) f hf

theorem cocycleSymbolAdditive_holds : CG_hom := by
  intro p _ w₁ r v j Λ F _ Φ δ G _ α s hrv c hc N hN hS g h
  have hdS : dev α g (c h) ∈ Φ.S (N + v) := (s.act g N hN (c h) (hS h)).1
  have hdN : dev α g (c h) ∈ Φ.S N := Φ.anti (Nat.le_add_right N v) hdS
  have hdr : dev α g (c h) ∈ Φ.S (N + r) := Φ.anti (by omega) hdS
  have hy : α g (c h) = c h * dev α g (c h) := by simp [dev]
  have hyS : α g (c h) ∈ Φ.S N := by rw [hy]; exact Subgroup.mul_mem _ (hS h) hdN
  have e1 := Φ.symbolMul N hN (c g) (hS g) (α g (c h)) hyS
  have e2 := Φ.symbolMul N hN (c h) (hS h) (dev α g (c h)) hdN
  have e3 : Φ.sg N (dev α g (c h)) ∈ Fil p Λ.wt (N + r) :=
    (Φ.auxiliary_compat N (N + r) hN (by omega) le_rfl _ hdN).2 hdr
  rw [← hy] at e2
  rw [hc g h]
  have := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ e1 e2) e3
  convert this using 1
  abel

end B
end PadicSections
