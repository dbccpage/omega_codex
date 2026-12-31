import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Statements

universe u

namespace PadicSections
namespace K

open B

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem divisor_induction_add_single (P : HDiv k F → Prop) (D₀ : HDiv k F) (h0 : P D₀)
    (hs : ∀ (X : HDiv k F) (V : HPlace k F), D₀ ≤ X → P X → P (X + Finsupp.single V 1)) :
    ∀ E : HDiv k F, 0 ≤ E → P (D₀ + E) := by
  classical
  intro E
  refine Finsupp.induction (motive := fun E => 0 ≤ E → P (D₀ + E)) E ?_ ?_
  · intro _; simpa using h0
  · intro a b f haf _ ih hE
    have hfa : f a = 0 := Finsupp.notMem_support_iff.1 haf
    have hf : 0 ≤ f := Finsupp.le_def.2 fun x => by
      have hx := Finsupp.le_def.1 hE x
      by_cases h : x = a
      · subst h; simp [hfa]
      · simpa [Finsupp.single_apply, Ne.symm h] using hx
    have hb0 : 0 ≤ b := by
      have hx := Finsupp.le_def.1 hE a
      simpa [hfa] using hx
    have key : ∀ n : ℕ, P (D₀ + f + Finsupp.single a (n : ℤ)) := by
      intro n
      induction n with
      | zero => simpa using ih hf
      | succ n ihn =>
        have hle : D₀ ≤ D₀ + f + Finsupp.single a (n : ℤ) := Finsupp.le_def.2 fun x => by
          have h1 := Finsupp.le_def.1 hf x
          have h2 : (0 : ℤ) ≤ Finsupp.single a (n : ℤ) x := by
            rw [Finsupp.single_apply]; split_ifs <;> omega
          simp only [Finsupp.coe_add, Pi.add_apply]
          simp only [Finsupp.coe_zero, Pi.zero_apply] at h1
          omega
        have := hs _ a hle ihn
        rwa [add_assoc (D₀ + f), ← Finsupp.single_add, ← Nat.cast_succ] at this
    have hn : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb0
    have := key b.toNat
    rw [hn, add_assoc, add_comm f] at this
    exact this

theorem divisor_deg_add_single (D : HDiv k F) (V : HPlace k F) (hV : V.deg = 1) :
    HDiv.deg (D + Finsupp.single V 1) = HDiv.deg D + 1 := by
  unfold HDiv.deg
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), hV]
  simp

theorem repartitionSpace_le_of_sup (h1s : RepartitionSpaceSup.{u}) {D D' : HDiv k F} (h : D ≤ D') : RrA D ≤ RrA D' := by
  have e := h1s k F D D'
  rw [sup_eq_right.2 h] at e
  intro a ha
  rw [e]
  exact Submodule.mem_sup_left ha

theorem weilDifferential_le_of_sup (h1s : RepartitionSpaceSup.{u}) {D D' : HDiv k F} (h : D ≤ D') :
    WeilDifferentialsOfDivisor D' ≤ WeilDifferentialsOfDivisor D := by
  intro ω hω a ha
  apply hω a
  rcases ha with ha | ha
  · exact Or.inl (repartitionSpace_le_of_sup h1s h ha)
  · exact Or.inr ha

end

theorem weilDifferential_dimension (h0 : RepartitionMemSomeBound.{u}) (h1s : RepartitionSpaceSup.{u}) (h2 : WeilDifferentialStepDichotomy.{u}) :
    WeilDifferentialDimension.{u} := by
  intro k F _ _ _ hB g hg D
  have hdeg : ∀ (X : HDiv k F) (V : HPlace k F),
      HDiv.deg (X + Finsupp.single V 1) = HDiv.deg X + 1 :=
    fun X V => divisor_deg_add_single X V (hB.2.2.2.2 V)
  have hle : ∀ (X : HDiv k F) (V : HPlace k F), X ≤ X + Finsupp.single V 1 := by
    classical
    intro X V
    refine Finsupp.le_def.2 fun x => ?_
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hgen : ∀ X : HDiv k F, HDiv.deg X + 1 - g ≤ (Module.finrank k (LSp X) : ℤ) :=
    fun X => (hg.1 X).2
  obtain ⟨D₀, hD₀⟩ := hg.2
  have hup : ∀ E : HDiv k F, 0 ≤ E → WeilDifferentialsOfDivisor (D₀ + E) = WeilDifferentialsOfDivisor D₀ ∧
      (Module.finrank k (LSp (D₀ + E)) : ℤ) = HDiv.deg (D₀ + E) + 1 - g := by
    refine divisor_induction_add_single (fun X => WeilDifferentialsOfDivisor X = WeilDifferentialsOfDivisor D₀ ∧
      (Module.finrank k (LSp X) : ℤ) = HDiv.deg X + 1 - g) D₀ ⟨rfl, hD₀.symm⟩ ?_
    rintro X V - ⟨hX1, hX2⟩
    rcases h2 k F hB g hg X V with ⟨hl, hom⟩ | ⟨hl, -⟩
    · refine ⟨hom.trans hX1, ?_⟩
      rw [hl, hdeg]; push_cast; omega
    · exfalso
      have := hgen (X + Finsupp.single V 1)
      rw [hl, hdeg] at this; omega
  have hzero : WeilDifferentialsOfDivisor D₀ = ⊥ := by
    rw [eq_bot_iff]
    intro ω hω
    rw [Submodule.mem_bot]
    ext a
    obtain ⟨D', hD'⟩ := h0 k F hB a a.2
    have hE : 0 ≤ D' ⊔ D₀ - D₀ := Finsupp.le_def.2 fun x => by
      have := Finsupp.le_def.1 (le_sup_right : D₀ ≤ D' ⊔ D₀) x
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
      omega
    have e1 := (hup _ hE).1
    have e : D₀ + (D' ⊔ D₀ - D₀) = D' ⊔ D₀ := by abel
    rw [e] at e1
    have hω' : ω ∈ WeilDifferentialsOfDivisor (D' ⊔ D₀) := e1 ▸ hω
    have hA := repartitionSpace_le_of_sup h1s (le_sup_left : D' ≤ D' ⊔ D₀) hD'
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
    rcases h2 k F hB g hg X V with ⟨hl, hom⟩ | ⟨hl, ω₀, hω₀, hω₀n, hspan⟩
    · rw [hom] at hfin hr
      refine ⟨hfin, ?_⟩
      rw [hr, hl, hdeg]; push_cast; ring
    · have heq : WeilDifferentialsOfDivisor X = WeilDifferentialsOfDivisor (X + Finsupp.single V 1) ⊔ Submodule.span k {ω₀} := by
        apply le_antisymm
        · intro ω hω
          obtain ⟨c, hc⟩ := hspan ω hω
          have hω2 : ω = (ω - c • ω₀) + c • ω₀ := (sub_add_cancel _ _).symm
          rw [hω2]
          exact Submodule.add_mem_sup hc
            (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self ω₀))
        · exact sup_le (weilDifferential_le_of_sup h1s (hle X V))
            ((Submodule.span_singleton_le_iff_mem _ _).2 hω₀)
      have hne : ω₀ ≠ 0 := fun h => hω₀n (h ▸ Submodule.zero_mem _)
      have := hfin
      have hinf : WeilDifferentialsOfDivisor (X + Finsupp.single V 1) ⊓ Submodule.span k {ω₀} = ⊥ :=
        disjoint_iff.1 (Submodule.disjoint_span_singleton.2 fun h => absurd h hω₀n)
      have hr2 := Submodule.finrank_sup_add_finrank_inf_eq (WeilDifferentialsOfDivisor (X + Finsupp.single V 1))
        (Submodule.span k {ω₀})
      rw [hinf, finrank_bot, finrank_span_singleton hne, add_zero] at hr2
      rw [heq]
      refine ⟨inferInstance, ?_⟩
      rw [hr2]; push_cast; rw [hr, hl, hdeg]; ring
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

end K
end PadicSections
