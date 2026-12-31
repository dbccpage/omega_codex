import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.LocalPadding
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.ShiftedData
open NumberField
namespace BaseChangeAndInduction
open Cv
theorem classConverseTheorem_of_padding (Cv : AutomorphicTensorProduct.Conv) (Gl : Glob) (Ex : LocalExponentBounds) (PN : PadNice) (EF : EpsFin) : ConverseTheoremClassForm := by
  intro k _ _ m n T b x₀ hU h1 hnm hp
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hnm
  set L : ℝ := ((n + p : ℕ) : ℝ) / 2 + 2
  have L2 : 2 ≤ L := by have : (0 : ℝ) ≤ ((n + p : ℕ) : ℝ) / 2 := by positivity
                        simp only [L]; linarith
  set c : ℝ := |b| + L + 1
  have c0 : L < c := by have := abs_nonneg b; simp only [c]; linarith
  let A : ℕ → ℝ := fun j => c * (j + 1)
  have Ac : ∀ j, c ≤ A j := fun j => le_mul_of_one_le_right (by linarith) (by have := Nat.cast_nonneg (α := ℝ) j; linarith)
  have A0 : ∀ j, 0 ≤ A j := fun j => by have := Ac j; linarith
  set X : ℝ := ∑ j ∈ Finset.range p, (A j + 2)
  have X0 : 0 ≤ X := Finset.sum_nonneg fun j _ => by linarith [A0 j]
  have hb := abs_nonneg b
  have hx := abs_nonneg x₀
  obtain ⟨κ0, hκ⟩ := Cv k (n + p) T (|b| + |x₀| + X) hU (by omega) hp (by linarith)
  refine ⟨κ0, fun l hl φ bd nice => ?_⟩
  have bd' : (paddedConverseDatum φ A p).Bd (|b| + |x₀| + X) := paddedConverseDatum_exponent_bound bd A p (by linarith [le_abs_self b]) fun j hj => by
    have : A j + 2 ≤ X := Finset.single_le_sum (f := fun j => A j + 2) (fun j _ => by linarith [A0 j]) (Finset.mem_range.2 hj)
    rw [abs_of_nonneg (A0 j)]; linarith
  refine concl_of Gl Ex h1 bd L2 (by simp only [L]; linarith) (fun j _ => ?_) (fun j _ j' _ ne => ?_) (abs_segmentCentre_le bd')
    (hκ l hl _ (nice_of Gl _ (by linarith) _ (nice_paddedConverseDatum EF PN hU (by omega) hp nice A A0 p)))
  · have := Ac j; have := le_abs_self b; simp only [c] at *; linarith
  · have e : A j - A j' = c * ((j - j' : ℤ) : ℝ) := by simp only [A]; push_cast; ring
    have : (1 : ℝ) ≤ |((j - j' : ℤ) : ℝ)| := by
      have h : (1 : ℤ) ≤ |(j : ℤ) - j'| := Int.one_le_abs (by omega)
      rw [← Int.cast_abs]; exact_mod_cast h
    rw [e, abs_mul, abs_of_pos (by linarith)]
    exact c0.trans_le (le_mul_of_one_le_right (by linarith) this)
theorem classConverseTheorem_of_rankinSelberg (Cv : AutomorphicTensorProduct.Conv) (hS : RankinSelbergTheory.Sha) (hP : RankinSelbergTheory.Part) (hE : RankinSelbergTheory.Ent) (hN : RankinSelbergTheory.LocalFactorsHaveNoPoles₂) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) (Gl : Glob)
    (Ex : LocalExponentBounds) (hT : TwistComponentsAgree) : ConverseTheoremClassForm := classConverseTheorem_of_padding Cv Gl Ex (padNice Gl hS hP hE hN hF hT) (epsFin Gl hS)
end BaseChangeAndInduction
