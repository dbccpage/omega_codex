import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.RankThreeCocycle.LeadingPartStrictness

namespace PadicSections
namespace B
namespace DigitInduction

open BracketStrictness
open scoped commutatorElement

section Grp
variable {p w₁ r : ℕ} {Λ : WeightedWordData p w₁} {F : Type} [Group F] (Φ : WordSymbolFiltration Λ r F)

theorem symbol_one_mem_fil_of_le (m : ℕ) (hm : w₁ ≤ m) : Φ.sg m 1 ∈ Fil p Λ.wt (m + r) := by
  have h1 : (1 : F) ∈ Φ.S m := Subgroup.one_mem _
  have := Φ.symbolMul m hm 1 h1 1 h1
  rw [mul_one] at this
  have h2 := AddSubgroup.neg_mem _ this
  convert h2 using 1
  abel

theorem symbol_inv_add_symbol_mem_fil (m : ℕ) (hm : w₁ ≤ m) (f : F) (hf : f ∈ Φ.S m) :
    Φ.sg m f⁻¹ + Φ.sg m f ∈ Fil p Λ.wt (m + r) := by
  have h := Φ.symbolMul m hm f⁻¹ (Subgroup.inv_mem _ hf) f hf
  rw [inv_mul_cancel] at h
  have := AddSubgroup.sub_mem _ (symbol_one_mem_fil_of_le Φ m hm) h
  convert this using 1
  abel

theorem sg_sub_sg_add_mem_Fil_of_le (m : ℕ) (hm : w₁ ≤ m) : ∀ t, ∀ f ∈ Φ.S (m + t),
    Φ.sg m f - Φ.sg (m + t) f ∈ Fil p Λ.wt (m + r) := by
  intro t
  induction t with
  | zero => intro f _; simp
  | succ t ih =>
    intro f hf
    have hf' : f ∈ Φ.S (m + t) := Φ.anti (by omega) hf
    have h1 := ih f hf'
    have h2 := Φ.succ_relation (m + t) (by omega) f (by rw [← Nat.add_assoc] at hf; exact hf)
    have h2' : Φ.sg (m + t) f - Φ.sg (m + t + 1) f ∈ Fil p Λ.wt (m + r) :=
      fil_anti (by omega) h2
    have := AddSubgroup.add_mem _ h1 h2'
    rw [show m + (t + 1) = m + t + 1 by omega]
    convert this using 1
    abel

theorem D_sub {δ : WordDerivationPair Λ r} (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (f g : WordCombination₃ Λ.E) :
    δ.D v j u a (f - g) = δ.D v j u a f - δ.D v j u a g := by
  unfold WordDerivationPair.D
  rw [map_sub, map_sub, adWord_sub]
  simp only [smul_sub, smul_add]
  abel

theorem D_add {δ : WordDerivationPair Λ r} (v j : ℕ) (u : Fin 3 → ℤ) (a : Fin 2 → ℤ) (f g : WordCombination₃ Λ.E) :
    δ.D v j u a (f + g) = δ.D v j u a f + δ.D v j u a g := by
  unfold WordDerivationPair.D
  rw [map_add, map_add, adWord_add]
  simp only [smul_add]
  abel

variable {δ : WordDerivationPair Λ r} {v j : ℕ} {G : Type} [Group G] {α : G →* MulAut F}

theorem conj (s : PencilAction Φ δ v j G α) (c : G → F) (g : G) (m N : ℕ) (hNm : m + v = N)
    (hm : w₁ ≤ m) (f : F) (hf : f ∈ Φ.S m) (hc : c g ∈ Φ.S N) :
    tw α c f g ∈ Φ.S N ∧ Φ.sg N (tw α c f g) -
      (Φ.sg N (c g) + δ.D v j (s.u g) (s.a g) (Φ.sg m f)) ∈ Fil p Λ.wt (N + r) := by
  subst hNm
  have hN : w₁ ≤ m + v := by omega
  set x := c g with hx
  have hz : ⁅x⁻¹, f⁻¹⁆ ∈ Φ.S (m + v + r) := by
    have h0 := Φ.comm (m + v) (Subgroup.commutator_mem_commutator (Subgroup.mem_top f⁻¹)
      (Subgroup.inv_mem _ hc))
    rw [← commutatorElement_inv]
    exact Subgroup.inv_mem _ h0
  have hzN : ⁅x⁻¹, f⁻¹⁆ ∈ Φ.S (m + v) := Φ.anti (by omega) hz
  obtain ⟨hd, hdD⟩ := s.act g m hm f hf
  have htw : tw α c f g = x * ⁅x⁻¹, f⁻¹⁆ * dev α g f := by
    simp only [tw, dev, commutatorElement_def, hx]; group
  have hxz : x * ⁅x⁻¹, f⁻¹⁆ ∈ Φ.S (m + v) := Subgroup.mul_mem _ hc hzN
  refine ⟨by rw [htw]; exact Subgroup.mul_mem _ hxz hd, ?_⟩
  rw [htw]
  have e1 := Φ.symbolMul (m + v) hN _ hxz _ hd
  have e2 := Φ.symbolMul (m + v) hN _ hc _ hzN
  have e3 := (Φ.auxiliary_compat (m + v) (m + v + r) hN (by omega) le_rfl _ hzN).2 hz
  have := AddSubgroup.add_mem _ (AddSubgroup.add_mem _ (AddSubgroup.add_mem _ e1 e2) e3) hdD
  convert this using 1
  abel

end Grp

end DigitInduction
end B
end PadicSections
