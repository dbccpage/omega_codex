import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.CanonicalDivisorReduction
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.AlgebraicDependence
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.ChainRule
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.KillsAlgebraicElements

noncomputable section

open Classical MvPolynomial

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem derivation_mem_functionsOver_of_mem_base {p : ℕ} (hp : p.Prime) {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω)
    (hM : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (L : IntermediateField K Ω) (g : C.F) (hg : g ∈ C.F₀) :
    Δ.dr g ∈ C.FunctionSubfieldOver L := by
  haveI := hU.1
  haveI := hU.2.2.1
  have hlin := hM.2.2.2.2.2.1
  have hF0S : ∀ x ∈ C.F₀, x ∈ C.FunctionSubfieldOver L := fun x hx => Subfield.subset_closure (Or.inl hx)
  have hv : ∀ j, ![Δ.t₀, g] j ∈ C.F₀ := fun j => by fin_cases j <;> simp [Δ.h₀, hg]
  have hvS : ∀ j, ![Δ.t₀, g] j ∈ C.FunctionSubfieldOver L := fun j => hF0S _ (hv j)
  have hvT : ∀ j, ![Δ.t₀, g] j ∈ (⊤ : Subfield C.F) := fun j => Subfield.mem_top _
  have hdrD : DerOn (⊤ : Subfield C.F) Δ.dr := fun a _ b _ =>
    ⟨Subfield.mem_top _, map_add Δ.dr a b, by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]⟩
  have hdrK : ∀ c : K, algebraMap K C.F c ∈ (⊤ : Subfield C.F) ∧ Δ.dr (algebraMap K C.F c) = 0 :=
    fun c => ⟨Subfield.mem_top _, by rw [IsScalarTower.algebraMap_apply K Ω C.F, Derivation.map_algebraMap]⟩
  have hzD : DerOn (C.FunctionSubfieldOver L) (fun _ => (0 : C.F)) := fun a _ b _ =>
    ⟨(C.FunctionSubfieldOver L).zero_mem, by simp, by simp⟩
  have hzK : ∀ c : K, algebraMap K C.F c ∈ C.FunctionSubfieldOver L ∧ (fun _ => (0 : C.F)) (algebraMap K C.F c) = 0 :=
    fun c => ⟨hF0S _ (hM.2.2.2.1 c), rfl⟩
  have hmem : ∀ Q : MvPolynomial (Fin 2) K, aeval ![Δ.t₀, g] Q ∈ C.FunctionSubfieldOver L := fun Q =>
    (derOn_aeval_chain_rule (C.FunctionSubfieldOver L) _ hzD hzK _ hvS Q).1
  obtain ⟨Q, hQ, hQv⟩ := exists_mvPolynomial_aeval_pair_eq_zero hM.1 Δ.t₀ g
  obtain ⟨P₀, hP₀, -, hP₀v⟩ := exists_relation_descent_of_linearDisjoint C.F₀ hlin ![Δ.t₀, g] hv Q hQ hQv
  suffices H : ∀ n : ℕ, ∀ P : MvPolynomial (Fin 2) K, P.totalDegree ≤ n → P ≠ 0 →
      aeval ![Δ.t₀, g] P = 0 → Δ.dr g ∈ C.FunctionSubfieldOver L from H _ P₀ le_rfl hP₀ hP₀v
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P hPn hP hPv
  have h2 := (derOn_aeval_chain_rule ⊤ Δ.dr hdrD hdrK ![Δ.t₀, g] hvT P).2
  rw [hPv, map_zero, Fin.sum_univ_two] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Δ.h₁, mul_one] at h2
  by_cases hA : aeval ![Δ.t₀, g] (pderiv 1 P) = 0
  · rw [hA, zero_mul, add_zero] at h2
    by_cases hB : pderiv 1 P = 0
    · by_cases hC : pderiv 0 P = 0
      · obtain ⟨P', h0', hv', hlt⟩ := exists_relation_totalDegree_lt p hp C.F₀ hlin ![Δ.t₀, g] hv P hP hPv
          (fun j => by fin_cases j <;> simp [hB, hC])
        exact ih _ (lt_of_lt_of_le hlt hPn) P' le_rfl h0' hv'
      · exact ih _ (lt_of_lt_of_le (totalDegree_pderiv_lt₃ P 0 hC) hPn) _ le_rfl hC h2.symm
    · exact ih _ (lt_of_lt_of_le (totalDegree_pderiv_lt₃ P 1 hB) hPn) _ le_rfl hB hA
  · have hdg : Δ.dr g = -(aeval ![Δ.t₀, g] (pderiv 0 P)) / aeval ![Δ.t₀, g] (pderiv 1 P) := by
      rw [eq_div_iff hA]
      linear_combination -h2
    rw [hdg]
    exact (C.FunctionSubfieldOver L).div_mem ((C.FunctionSubfieldOver L).neg_mem (hmem _)) (hmem _)

theorem derivationPreservesFunctionsOver_holds : DerivationPreservesFunctionsOver := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hM Δ L f hf
  induction hf using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, -, rfl⟩
    · exact derivation_mem_functionsOver_of_mem_base hp hU C hM Δ L x hx
    · rw [Derivation.map_algebraMap]; exact (C.FunctionSubfieldOver L).zero_mem
  | one => rw [Derivation.map_one_eq_zero]; exact (C.FunctionSubfieldOver L).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (C.FunctionSubfieldOver L).add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact (C.FunctionSubfieldOver L).neg_mem hx
  | inv x hx0 hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact (C.FunctionSubfieldOver L).mul_mem ((C.FunctionSubfieldOver L).neg_mem ((C.FunctionSubfieldOver L).pow_mem ((C.FunctionSubfieldOver L).inv_mem hx0) 2)) hx
  | mul x y hx0 hy0 hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (C.FunctionSubfieldOver L).add_mem ((C.FunctionSubfieldOver L).mul_mem hx0 hy) ((C.FunctionSubfieldOver L).mul_mem hy0 hx)

end PadicSections.G
