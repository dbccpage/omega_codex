import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupSymbols

namespace PadicSections
namespace MagnusFiltration

section
variable {p : ℕ} {Q : Type} [Group Q] {V : Type} [AddCommGroup V] [Module (ZMod p) V]

def StepNil.W (ρ : Q →* Module.End (ZMod p) V) : ℕ → Submodule (ZMod p) V
  | 0 => ⊥
  | j + 1 => ⨅ g : Q, (StepNil.W ρ j).comap (ρ g - 1)

theorem StepNil.W_zero (ρ : Q →* Module.End (ZMod p) V) : StepNil.W ρ 0 = ⊥ := rfl

theorem StepNil.mem_succ (ρ : Q →* Module.End (ZMod p) V) (j : ℕ) (v : V) :
    v ∈ StepNil.W ρ (j + 1) ↔ ∀ g, ρ g v - v ∈ StepNil.W ρ j := by
  simp only [StepNil.W, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply,
    Module.End.one_apply]

theorem StepNil.stable (ρ : Q →* Module.End (ZMod p) V) (j : ℕ) (h : Q) :
    ∀ v ∈ StepNil.W ρ j, ρ h v ∈ StepNil.W ρ j := by
  induction j with
  | zero =>
    intro v hv
    rw [StepNil.W_zero, Submodule.mem_bot] at hv ⊢
    rw [hv, map_zero]
  | succ j ih =>
    intro v hv
    rw [StepNil.mem_succ] at hv ⊢
    intro g
    have e : ρ g (ρ h v) - ρ h v = ρ h (ρ (h⁻¹ * g * h) v - v) := by
      rw [map_sub, ← Module.End.mul_apply (ρ h), ← map_mul,
        show h * (h⁻¹ * g * h) = g * h by group, map_mul, Module.End.mul_apply]
    rw [e]
    exact ih _ (hv _)

theorem StepNil.le_succ (ρ : Q →* Module.End (ZMod p) V) (j : ℕ) :
    StepNil.W ρ j ≤ StepNil.W ρ (j + 1) := by
  induction j with
  | zero => rw [StepNil.W_zero]; exact bot_le
  | succ j ih =>
    intro v hv
    rw [StepNil.mem_succ] at hv ⊢
    exact fun g => ih (hv g)

theorem StepNil.mono (ρ : Q →* Module.End (ZMod p) V) : Monotone (StepNil.W ρ) :=
  monotone_nat_of_le_succ (StepNil.le_succ ρ)

noncomputable def StepNil.sm (ρ : Q →* Module.End (ZMod p) V) (j : ℕ) (g : Q) :
    (V ⧸ StepNil.W ρ j) →ₗ[ZMod p] (V ⧸ StepNil.W ρ j) :=
  Submodule.mapQ _ _ (ρ g) (fun v hv => StepNil.stable ρ j g v hv)

theorem StepNil.quotientAction_mk₂ (ρ : Q →* Module.End (ZMod p) V) (j : ℕ) (g : Q) (v : V) :
    StepNil.sm ρ j g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (ρ g v) :=
  Submodule.mapQ_apply _ _ _ _

@[instance_reducible] noncomputable def StepNil.act (ρ : Q →* Module.End (ZMod p) V) (j : ℕ) :
    MulAction Q (V ⧸ StepNil.W ρ j) where
  smul g y := StepNil.sm ρ j g y
  one_smul y := Submodule.Quotient.induction_on _ y fun v => by
    change StepNil.sm ρ j 1 (Submodule.Quotient.mk v) = Submodule.Quotient.mk v
    rw [StepNil.quotientAction_mk₂, map_one, Module.End.one_apply]
  mul_smul g g' y := Submodule.Quotient.induction_on _ y fun v => by
    change StepNil.sm ρ j (g * g') (Submodule.Quotient.mk v) =
      StepNil.sm ρ j g (StepNil.sm ρ j g' (Submodule.Quotient.mk v))
    rw [StepNil.quotientAction_mk₂, StepNil.quotientAction_mk₂, StepNil.quotientAction_mk₂, map_mul, Module.End.mul_apply]

theorem StepNil.exists_new [Fact p.Prime] [Finite Q] [Finite V] (hQ : IsPGroup p Q)
    (ρ : Q →* Module.End (ZMod p) V) (j : ℕ) (hj : StepNil.W ρ j ≠ ⊤) :
    ∃ v ∈ StepNil.W ρ (j + 1), v ∉ StepNil.W ρ j := by
  let := StepNil.act ρ j
  obtain ⟨v0, hv0⟩ : ∃ v, v ∉ StepNil.W ρ j := by
    by_contra h
    push Not at h
    exact hj (eq_top_iff.mpr fun v _ => h v)
  have hP : IsPGroup p (Multiplicative (V ⧸ StepNil.W ρ j)) := fun y => ⟨1, by
    apply Multiplicative.toAdd.injective
    rw [pow_one, toAdd_pow, toAdd_one, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self,
      zero_smul]⟩
  have : Nontrivial (Multiplicative (V ⧸ StepNil.W ρ j)) :=
    ⟨⟨Multiplicative.ofAdd (Submodule.Quotient.mk v0), 1, fun h =>
      hv0 ((Submodule.Quotient.mk_eq_zero _).mp (Multiplicative.ofAdd.injective h))⟩⟩
  have hfq : Finite (V ⧸ StepNil.W ρ j) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have : Finite (Multiplicative (V ⧸ StepNil.W ρ j)) := hfq
  obtain ⟨n, hn, hcard⟩ := hP.nontrivial_iff_card.mp inferInstance
  have hcong := hQ.card_modEq_card_fixedPoints (V ⧸ StepNil.W ρ j)
  have hcard' : Nat.card (V ⧸ StepNil.W ρ j) = p ^ n := hcard
  rw [hcard'] at hcong
  have hdvd : p ∣ Nat.card (MulAction.fixedPoints Q (V ⧸ StepNil.W ρ j)) :=
    (Nat.modEq_zero_iff_dvd).mp (hcong.symm.trans
      ((Nat.modEq_zero_iff_dvd).mpr (dvd_pow_self p hn.ne')))
  have h0 : (0 : V ⧸ StepNil.W ρ j) ∈ MulAction.fixedPoints Q (V ⧸ StepNil.W ρ j) :=
    fun g => map_zero (StepNil.sm ρ j g)
  have hpos : 0 < Nat.card (MulAction.fixedPoints Q (V ⧸ StepNil.W ρ j)) :=
    Nat.card_pos_iff.mpr ⟨⟨⟨0, h0⟩⟩, inferInstance⟩
  have h1 : 1 < Nat.card (MulAction.fixedPoints Q (V ⧸ StepNil.W ρ j)) :=
    lt_of_lt_of_le (Fact.out : p.Prime).one_lt (Nat.le_of_dvd hpos hdvd)
  have := Finite.one_lt_card_iff_nontrivial.mp h1
  obtain ⟨y, hy⟩ := exists_ne (⟨0, h0⟩ : MulAction.fixedPoints Q (V ⧸ StepNil.W ρ j))
  obtain ⟨v, hv⟩ := Submodule.Quotient.mk_surjective _ y.1
  refine ⟨v, (StepNil.mem_succ ρ j v).mpr fun g => ?_, fun h => hy (Subtype.ext ?_)⟩
  · have := y.2 g
    rw [← hv] at this
    change StepNil.sm ρ j g (Submodule.Quotient.mk v) = Submodule.Quotient.mk v at this
    rw [StepNil.quotientAction_mk₂] at this
    exact (Submodule.Quotient.eq _).mp this
  · rw [← hv]
    exact (Submodule.Quotient.mk_eq_zero _).mpr h

theorem StepNil.top [Fact p.Prime] [Finite Q] [Finite V] (hQ : IsPGroup p Q)
    (ρ : Q →* Module.End (ZMod p) V) :
    StepNil.W ρ (Module.finrank (ZMod p) V + 1) = ⊤ := by
  have key : ∀ j, StepNil.W ρ j = ⊤ ∨ j ≤ Module.finrank (ZMod p) (StepNil.W ρ j) := by
    intro j
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      by_cases h : StepNil.W ρ (j + 1) = ⊤
      · exact Or.inl h
      right
      have hne : StepNil.W ρ j ≠ ⊤ := fun e =>
        h (top_le_iff.mp (by rw [← e]; exact StepNil.le_succ ρ j))
      rcases ih with ih | ih
      · exact absurd ih hne
      obtain ⟨v, hv, hv'⟩ := StepNil.exists_new hQ ρ j hne
      have hlt : StepNil.W ρ j < StepNil.W ρ (j + 1) :=
        lt_of_le_of_ne (StepNil.le_succ ρ j) (fun e => hv' (e ▸ hv))
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
  rcases key (Module.finrank (ZMod p) V + 1) with h | h
  · exact h
  · have := Submodule.finrank_le (StepNil.W ρ (Module.finrank (ZMod p) V + 1))
    omega

theorem StepNil.prod_mem (ρ : Q →* Module.End (ZMod p) V) :
    ∀ (L : List Q) (j : ℕ), ∀ v ∈ StepNil.W ρ (j + L.length),
      (L.map fun g => ρ g - 1).prod v ∈ StepNil.W ρ j
  | [], j, v, hv => by simpa using hv
  | a :: L, j, v, hv => by
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.sub_apply,
      Module.End.one_apply]
    have e : j + (a :: L).length = j + 1 + L.length := by
      rw [List.length_cons]
      omega
    rw [e] at hv
    exact (StepNil.mem_succ ρ j _).mp (StepNil.prod_mem ρ L (j + 1) v hv) a

theorem StepNil.nil [Fact p.Prime] [Finite Q] [Finite V] (hQ : IsPGroup p Q)
    (ρ : Q →* Module.End (ZMod p) V) :
    ∃ N, ∀ L : List Q, N ≤ L.length → (L.map fun g => ρ g - 1).prod = 0 := by
  refine ⟨Module.finrank (ZMod p) V + 1, fun L hL => LinearMap.ext fun v => ?_⟩
  have h := StepNil.mono ρ (show Module.finrank (ZMod p) V + 1 ≤ 0 + L.length by omega)
  rw [StepNil.top hQ ρ, top_le_iff] at h
  have hv := StepNil.prod_mem ρ L 0 v (by rw [h]; trivial)
  rw [StepNil.W_zero, Submodule.mem_bot] at hv
  rw [hv, LinearMap.zero_apply]

end

end MagnusFiltration
end PadicSections
