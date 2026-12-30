import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.Dimension

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.K

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem weilDifferentialDimFormula_of_hypotheses {g : ℤ} (hH : WeilDifferentialHypotheses k F g) : WeilDifferentialDimFormula k F g := by
  obtain ⟨hunif, hdiv, -, hdeg1, -, hg⟩ := hH
  intro D
  have hle : ∀ (X : HDiv k F) (V : HPlace k F), X ≤ X + Finsupp.single V 1 := by
    classical
    intro X V
    refine Finsupp.le_def.2 fun x => ?_
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hgen : ∀ X : HDiv k F, HDiv.deg X + 1 - g ≤ (Module.finrank k (LSp X) : ℤ) :=
    fun X => (hg.1 X).2
  have hfd : ∀ X : HDiv k F, FiniteDimensional k (LSp X) := fun X => (hg.1 X).1
  obtain ⟨D₀, hD₀⟩ := hg.2
  have hup : ∀ E : HDiv k F, 0 ≤ E → WeilDifferentialsOfDivisor (D₀ + E) = WeilDifferentialsOfDivisor D₀ ∧
      (Module.finrank k (LSp (D₀ + E)) : ℤ) = HDiv.deg (D₀ + E) + 1 - g := by
    refine divisor_induction_add_single (fun X => WeilDifferentialsOfDivisor X = WeilDifferentialsOfDivisor D₀ ∧
      (Module.finrank k (LSp X) : ℤ) = HDiv.deg X + 1 - g) D₀ ⟨rfl, hD₀.symm⟩ ?_
    rintro X V - ⟨hX1, hX2⟩
    obtain ⟨t, ht⟩ := hunif V
    obtain ⟨-, hb, hom⟩ := finrank_riemannRochSpace_add_single_le₂ X V t ht (hdeg1 V) (hfd X)
    have hg' := hgen (X + Finsupp.single V 1)
    rw [divisor_deg_add_single_one] at hg' ⊢
    have hb' : (Module.finrank k (LSp (X + Finsupp.single V 1)) : ℤ) ≤
        Module.finrank k (LSp X) + V.deg := by exact_mod_cast hb
    have hlz : (Module.finrank k (LSp (X + Finsupp.single V 1)) : ℤ) =
        Module.finrank k (LSp X) + V.deg := by omega
    have hl : Module.finrank k (LSp (X + Finsupp.single V 1)) =
        Module.finrank k (LSp X) + V.deg := by exact_mod_cast hlz
    exact ⟨(hom hl).trans hX1, by rw [hlz]; omega⟩
  have hzero : WeilDifferentialsOfDivisor D₀ = ⊥ := by
    rw [eq_bot_iff]
    intro ω hω
    rw [Submodule.mem_bot]
    ext a
    obtain ⟨D', hD'⟩ := exists_mem_repartitionSpace hdiv a a.2
    have hE : 0 ≤ D' ⊔ D₀ - D₀ := Finsupp.le_def.2 fun x => by
      have := Finsupp.le_def.1 (le_sup_right : D₀ ≤ D' ⊔ D₀) x
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
      omega
    have e1 := (hup _ hE).1
    have e : D₀ + (D' ⊔ D₀ - D₀) = D' ⊔ D₀ := by abel
    rw [e] at e1
    have hω' : ω ∈ WeilDifferentialsOfDivisor (D' ⊔ D₀) := e1 ▸ hω
    have hA := repartitionSpace_le_of_sup repartitionSpace_sup (le_sup_left : D' ≤ D' ⊔ D₀) hD'
    exact hω' a (Or.inl hA)
  have hQup : ∀ X : HDiv k F, D₀ ≤ X → FiniteDimensional k (WeilDifferentialsOfDivisor X) ∧
      (Module.finrank k (WeilDifferentialsOfDivisor X) : ℤ) = Module.finrank k (LSp X) - HDiv.deg X + g - 1 := by
    intro X hX
    have hE : 0 ≤ X - D₀ := Finsupp.le_def.2 fun x => by
      have := Finsupp.le_def.1 hX x
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
      omega
    obtain ⟨e1, e2⟩ := hup _ hE
    have e : D₀ + (X - D₀) = X := by abel
    rw [e] at e1 e2
    rw [e1, hzero]
    refine ⟨inferInstance, ?_⟩
    rw [finrank_bot, e2]; push_cast; ring
  have hstep : ∀ (X : HDiv k F) (V : HPlace k F),
      (FiniteDimensional k (WeilDifferentialsOfDivisor (X + Finsupp.single V 1)) ∧
        (Module.finrank k (WeilDifferentialsOfDivisor (X + Finsupp.single V 1)) : ℤ) =
          Module.finrank k (LSp (X + Finsupp.single V 1)) - HDiv.deg (X + Finsupp.single V 1)
            + g - 1) →
      (FiniteDimensional k (WeilDifferentialsOfDivisor X) ∧
        (Module.finrank k (WeilDifferentialsOfDivisor X) : ℤ) = Module.finrank k (LSp X) - HDiv.deg X + g - 1) := by
    rintro X V ⟨hfin, hr⟩
    obtain ⟨t, ht⟩ := hunif V
    obtain ⟨hiff, hrel⟩ := finrank_weilDifferential_add_place X V t ht (hdeg1 V) (hfd _)
    refine ⟨hiff.2 hfin, ?_⟩
    have h1 := congrArg (Nat.cast : ℕ → ℤ) (hrel hfin)
    push_cast at h1
    rw [divisor_deg_add_single_one] at hr
    omega
  have hE : 0 ≤ D ⊔ D₀ - D := Finsupp.le_def.2 fun x => by
    have := Finsupp.le_def.1 (le_sup_left : D ≤ D ⊔ D₀) x
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have key := divisor_induction_add_single (fun Y => (FiniteDimensional k (WeilDifferentialsOfDivisor Y) ∧
      (Module.finrank k (WeilDifferentialsOfDivisor Y) : ℤ) = Module.finrank k (LSp Y) - HDiv.deg Y + g - 1) →
      (FiniteDimensional k (WeilDifferentialsOfDivisor D) ∧
        (Module.finrank k (WeilDifferentialsOfDivisor D) : ℤ) = Module.finrank k (LSp D) - HDiv.deg D + g - 1))
    D id (fun Y V _ hY hYV => hY (hstep Y V hYV)) _ hE
  have e : D + (D ⊔ D₀ - D) = D ⊔ D₀ := by abel
  rw [e] at key
  exact key (hQup _ le_sup_right)

end G
end PadicSections
