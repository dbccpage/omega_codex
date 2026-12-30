import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.SimplePoles

namespace PadicSections
namespace G

open PadicSections.B

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem exists_simple_poles_no_double_value (hF : IsFunField k F) (g : ℕ) (hg : IsGenus k F g)
    (S T : Finset (HPlace k F)) (hS : 2 * g + 1 ≤ S.card) :
    ∃ h : F, InL (ReducedDivisorOfSupport S) h ∧ (∀ P ∈ S, ¬ InL (ReducedDivisorOfSupport S - Finsupp.single P 1) h) ∧
      ∀ x ∈ T, ∀ c : k, ¬ InL (ReducedDivisorOfSupport S - Finsupp.single x 2) (h - algebraMap k F c) := by
  classical
  obtain ⟨-, -, -, hL0, -, -, -⟩ := V.CBaseT_base k F hF
  obtain ⟨K, hK⟩ := PadicSections.K.riemannRoch_algClosed k F hF g hg
  have hK0 := hK 0
  have hKK := hK K
  rw [sub_self] at hKK
  rw [sub_zero, hL0] at hK0
  have hdeg0 : (0 : HDiv k F).deg = 0 := (degHom k F).map_zero
  rw [hdeg0] at hK0
  have hdK : K.deg = 2 * (g : ℤ) - 2 := by rw [hL0] at hKK; omega
  set E := ReducedDivisorOfSupport S
  have hdE : E.deg = S.card := deg_reducedDivisorOfSupport hF S
  have hlE : (Module.finrank k (LSp E) : ℤ) = S.card + 1 - g := by
    have := hK E
    rw [Y.riemannRochSpace_eq_bot_of_deg_neg₃ hF (K - E) (by rw [Y.divisor_deg_sub₁₆]; omega)] at this
    simp at this; omega
  have hlP : ∀ P ∈ S, (Module.finrank k (LSp (E - Finsupp.single P 1)) : ℤ) = S.card - g := by
    intro P _
    have := hK (E - Finsupp.single P 1)
    rw [Y.riemannRochSpace_eq_bot_of_deg_neg₃ hF (K - (E - Finsupp.single P 1)) (by
      rw [Y.divisor_deg_sub₁₆, Y.divisor_deg_sub₁₆, deg_single_of_isFunField hF]; omega)] at this
    rw [Y.divisor_deg_sub₁₆, deg_single_of_isFunField hF] at this
    simp at this; omega
  have hlx : ∀ x : HPlace k F,
      (Module.finrank k (LSp (E - Finsupp.single x 2)) : ℤ) = S.card - 1 - g := by
    intro x
    have := hK (E - Finsupp.single x 2)
    rw [Y.riemannRochSpace_eq_bot_of_deg_neg₃ hF (K - (E - Finsupp.single x 2)) (by
      rw [Y.divisor_deg_sub₁₆, Y.divisor_deg_sub₁₆, deg_single_of_isFunField hF]; omega)] at this
    rw [Y.divisor_deg_sub₁₆, deg_single_of_isFunField hF] at this
    simp at this; omega
  let q : T → Submodule k F := fun x =>
    Submodule.span k {(1 : F)} ⊔ LSp (E - Finsupp.single x.1 2)
  let p : S ⊕ T → Submodule k (LSp E) := fun i => match i with
    | Sum.inl P => (LSp (E - Finsupp.single P.1 1)).comap (LSp E).subtype
    | Sum.inr x => (q x).comap (LSp E).subtype
  have hp : ∀ i, p i ≠ ⊤ := by
    rintro (P | x) htop
    · have hle : LSp E ≤ LSp (E - Finsupp.single P.1 1) := by
        intro f hf
        have : (⟨f, hf⟩ : LSp E) ∈ p (Sum.inl P) := htop ▸ Submodule.mem_top
        exact this
      have hge : LSp (E - Finsupp.single P.1 1) ≤ LSp E :=
        Y.riemannRochSpace_mono₁₀ (by
          intro V
          have : 0 ≤ (Finsupp.single P.1 (1 : ℤ)) V := by
            rw [Finsupp.single_apply]; split_ifs <;> omega
          simp only [Finsupp.sub_apply]; omega)
      have := le_antisymm hle hge
      have h1 := hlE
      rw [this, hlP P.1 P.2] at h1
      omega
    · have hle : LSp E ≤ q x := by
        intro f hf
        have : (⟨f, hf⟩ : LSp E) ∈ p (Sum.inr x) := htop ▸ Submodule.mem_top
        exact this
      have : FiniteDimensional k (LSp (E - Finsupp.single x.1 2)) := (hg.1 _).1
      have : FiniteDimensional k (q x) := by
        simp only [q]; infer_instance
      have h1 := Submodule.finrank_mono hle
      have h2 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span k {(1 : F)})
        (LSp (E - Finsupp.single x.1 2))
      have h3 : Module.finrank k (Submodule.span k {(1 : F)}) = 1 := finrank_span_singleton one_ne_zero
      have h4 := hlx x.1
      have h5 : (Module.finrank k (LSp E) : ℤ) ≤ Module.finrank k (q x) := by exact_mod_cast h1
      have h6 : (Module.finrank k (q x) : ℤ) ≤ 1 + Module.finrank k (LSp (E - Finsupp.single x.1 2)) := by
        rw [h3] at h2; exact_mod_cast h2
      omega
  obtain ⟨z, hz⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  refine ⟨z.1, (V.CPMove_mem _ _).1 z.2, fun P hP hin => hz (Sum.inl ⟨P, hP⟩) ?_, ?_⟩
  · exact (V.CPMove_mem _ _).2 hin
  · intro x hx c hin
    apply hz (Sum.inr ⟨x, hx⟩)
    show z.1 ∈ q ⟨x, hx⟩
    have e : z.1 = c • (1 : F) + (z.1 - algebraMap k F c) := by
      rw [Algebra.smul_def, mul_one]; ring
    rw [e]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.subset_span rfl))
      ((V.CPMove_mem _ _).2 hin)

end G
end PadicSections
