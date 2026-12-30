import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.ReductionOfInverse
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ResiduesIntegral
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section RDbK2e
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem exists_approximation_one_at_bad_places (h2b : SectionWithPrescribedZeros) (M : GaussModel b F) (hfin : {w : M.SpecialFibrePlace | ¬ M.Gd w}.Finite) (u : F)
    (hbad : ∀ w : M.SpecialFibrePlace, ¬ M.Gd w → M.red w.1 u ∈ w.2.1) (hpole : ∀ i, ∃ P : HPlace κ (M.Fb i), M.red i u ∉ P.1)
    (n : ℕ) (h : ∀ i, M.Fb i) (hh0 : ∀ i, h i ≠ 0)
    (hh1 : ∀ i (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ → ∀ π, IsUnif W π →
      W.1.valuation (h i - 1) ≤ W.1.valuation π ^ (n + 1)) (i : Fin M.n) :
    ∃ ψ : M.Fb i, ψ ≠ 0 ∧ (∀ W : HPlace κ (M.Fb i), M.red i u ∈ W.1 → ψ ∈ W.1 ∧ h i * ψ ∈ W.1) ∧
      ∀ W : HPlace κ (M.Fb i), ¬ M.Gd ⟨i, W⟩ → ∀ π, IsUnif W π →
        W.1.valuation (ψ - 1) ≤ W.1.valuation π ^ (n + 1) ∧ W.1.valuation (h i * ψ - 1) ≤ W.1.valuation π ^ (n + 1) := by
  have : IsAlgClosed κ := b.ok.1.2.1
  have : CharP κ l := residueDatum_charP b
  have : CharP (M.Fb i) l := charP_of_injective_algebraMap (algebraMap κ (M.Fb i)).injective l
  have hbase := PadicSections.V.CBaseT_base κ (M.Fb i) (M.rd i).1
  obtain ⟨E', hE'⟩ := hbase.2.2.1 (h i) (hh0 i)
  have hhv : ∀ W : HPlace κ (M.Fb i), ¬ M.Gd ⟨i, W⟩ → W.1.valuation (h i - 1) < 1 := by
    intro W hW
    obtain ⟨π, hπ⟩ := hbase.2.1 W
    exact lt_of_le_of_lt (hh1 i W hW π hπ) (pow_lt_one' hπ.1 (Nat.succ_ne_zero n))
  have hE0 : ∀ W : HPlace κ (M.Fb i), ¬ M.Gd ⟨i, W⟩ → E' W = 0 := by
    intro W hW
    obtain ⟨π, hπ⟩ := hbase.2.1 W
    have hv : Val W (h i) 1 := by
      show W.1.valuation (h i - algebraMap κ _ 1) < 1
      rw [map_one]; exact hhv W hW
    have h1 := valuation_eq_one_of_val_ne_zero W one_ne_zero hv
    rw [hE' W π hπ] at h1
    exact eq_zero_of_valuation_unif_zpow_eq_one hπ h1
  let Z : HDiv κ (M.Fb i) := Finsupp.mapRange (fun k : ℤ => max (-k) 0) (by simp) E'
  have hZ : ∀ W, Z W = max (-(E' W)) 0 := fun W => rfl
  have hBf : {W : HPlace κ (M.Fb i) | ¬ M.Gd ⟨i, W⟩}.Finite := hfin.preimage sigma_mk_injective.injOn
  obtain ⟨P, hP⟩ := hpole i
  have hPB : P ∉ hBf.toFinset := by
    intro hm; rw [Set.Finite.mem_toFinset] at hm; exact hP (hbad ⟨i, P⟩ hm)
  have hZ0 : 0 ≤ Z := Finsupp.le_def.2 fun W => by rw [hZ]; exact le_max_right _ _
  have hZB : ∀ W ∈ hBf.toFinset, Z W = 0 := by
    intro W hW; rw [Set.Finite.mem_toFinset] at hW; rw [hZ, hE0 W hW]; simp
  obtain ⟨φ, hφ0, hφZ, hφB⟩ := h2b κ (M.Fb i) (M.rd i).1 Z hBf.toFinset P hZ0 hPB hZB
  have hlc : 0 < l ^ (n + 1) := pow_pos (Fact.out : l.Prime).pos _
  have hnl : n + 1 ≤ l ^ (n + 1) := (Nat.lt_pow_self (Fact.out : l.Prime).one_lt).le
  have hreg : ∀ W : HPlace κ (M.Fb i), W ≠ P →
      W.1.valuation φ ≤ 1 ∧ W.1.valuation (h i * φ ^ (l ^ (n + 1))) ≤ 1 := by
    intro W hW
    obtain ⟨π, hπ⟩ := hbase.2.1 W
    have hz := hφZ W hW π hπ
    have hpk : W.1.valuation π ^ (Z W) ≤ 1 := by
      have := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ (Z W) 0).2 (by rw [hZ]; exact le_max_right _ _)
      rwa [zpow_zero] at this
    have hφ1 : W.1.valuation φ ≤ 1 := hz.trans hpk
    refine ⟨hφ1, ?_⟩
    have hpow : W.1.valuation φ ^ (l ^ (n + 1)) ≤ W.1.valuation φ := by
      obtain ⟨j, hj⟩ : ∃ j, l ^ (n + 1) = j + 1 := ⟨l ^ (n + 1) - 1, by omega⟩
      rw [hj, pow_succ]; exact mul_le_of_le_one_left' (pow_le_one' hφ1 j)
    rw [map_mul, map_pow, hE' W π hπ]
    calc W.1.valuation π ^ (E' W) * W.1.valuation φ ^ (l ^ (n + 1))
        ≤ W.1.valuation π ^ (E' W) * W.1.valuation π ^ (Z W) := mul_le_mul' le_rfl (hpow.trans hz)
      _ = W.1.valuation π ^ (E' W + Z W) := (zpow_add₀ (valuation_ne_zero_of_isUnif₄ hπ) _ _).symm
      _ ≤ 1 := by
          have := (valuation_zpow_le_zpow_iff_of_isUnif₂ hπ (E' W + Z W) 0).2 (by
            rw [hZ]; have := le_max_left (-(E' W)) 0; linarith)
          rwa [zpow_zero] at this
  refine ⟨φ ^ (l ^ (n + 1)), pow_ne_zero _ hφ0, ?_, ?_⟩
  · intro W hW
    have hWP : W ≠ P := fun e => hP (e ▸ hW)
    obtain ⟨h1, h2⟩ := hreg W hWP
    refine ⟨(W.1.valuation_le_one_iff _).1 ?_, (W.1.valuation_le_one_iff _).1 h2⟩
    rw [map_pow]; exact pow_le_one' h1 _
  · intro W hW π hπ
    have hWB : W ∈ hBf.toFinset := (Set.Finite.mem_toFinset _).2 hW
    have hWP : W ≠ P := fun e => hPB (e ▸ hWB)
    have hv : W.1.valuation (φ - 1) < 1 := by
      have := hφB W hWB
      have e : (1 : M.Fb i) = algebraMap κ _ 1 := (map_one _).symm
      rw [e]; exact this
    have hA : W.1.valuation (φ ^ (l ^ (n + 1)) - 1) ≤ W.1.valuation π ^ (n + 1) :=
      (valuation_pow_char_pow_sub_one_le W.1 φ π (hπ.2 _ hv) (n + 1)).trans (pow_le_pow_right_of_le_one' hπ.1.le hnl)
    refine ⟨hA, ?_⟩
    have e : h i * φ ^ (l ^ (n + 1)) - 1 = (h i - 1) * φ ^ (l ^ (n + 1)) + (φ ^ (l ^ (n + 1)) - 1) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ hA)
    rw [map_mul]
    have hψ1 : W.1.valuation (φ ^ (l ^ (n + 1))) ≤ 1 := by rw [map_pow]; exact pow_le_one' (hreg W hWP).1 _
    exact (mul_le_of_le_one_right' hψ1).trans (hh1 i W hW π hπ)
end RDbK2e
end PadicSections.G.LocalCurveModels
