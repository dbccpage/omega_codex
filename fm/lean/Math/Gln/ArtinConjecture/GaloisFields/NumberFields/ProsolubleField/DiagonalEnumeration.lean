import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.OddCyclicExtensions
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.Disjointness
import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.BaseFields
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.Omega

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.b1_omega

theorem exists_diagonal_enumeration_solving {X T : Type} [Preorder X] (A : X → Prop) (act sol : T → X → Prop) (E : ℕ → T)
    (hact : ∀ t x y, x ≤ y → act t x → act t y)
    (hstep : ∀ x, A x → ∀ k, act (E k) x → ∃ y, x ≤ y ∧ A y ∧ sol (E k) y) (x0 : X) (h0 : A x0) :
    ∃ s : ℕ → X, s 0 = x0 ∧ Monotone s ∧ (∀ n, A (s n)) ∧ ∀ n k, act (E k) (s n) → ∃ m, sol (E k) (s m) := by
  classical
  let step : {x // A x} → ℕ → {x // A x} := fun x n =>
    if h : act (E n.unpair.2) x.1 then
      ⟨Classical.choose (hstep x.1 x.2 _ h), (Classical.choose_spec (hstep x.1 x.2 _ h)).2.1⟩
    else x
  have hle : ∀ x n, (x.1 : X) ≤ (step x n).1 := by
    intro x n
    simp only [step]
    split_ifs with h
    · exact (Classical.choose_spec (hstep x.1 x.2 _ h)).1
    · exact le_rfl
  have hsol : ∀ x n, act (E n.unpair.2) x.1 → sol (E n.unpair.2) (step x n).1 := by
    intro x n h
    simp only [step, dif_pos h]
    exact (Classical.choose_spec (hstep x.1 x.2 _ h)).2.2
  let s' : ℕ → {x // A x} := fun n => Nat.rec ⟨x0, h0⟩ (fun n x => step x n) n
  have hs'succ : ∀ n, s' (n + 1) = step (s' n) n := fun n => rfl
  have hmono : Monotone fun n => (s' n).1 := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hs'succ]
    exact hle _ _
  refine ⟨fun n => (s' n).1, rfl, hmono, fun n => (s' n).2, ?_⟩
  intro n k h
  refine ⟨Nat.pair n k + 1, ?_⟩
  have h1 : act (E k) (s' (Nat.pair n k)).1 := hact _ _ _ (hmono (Nat.left_le_pair n k)) h
  have := hsol (s' (Nat.pair n k)) (Nat.pair n k)
  rw [Nat.unpair_pair] at this
  show sol (E k) (s' (Nat.pair n k + 1)).1
  rw [hs'succ]
  exact this h1

def FinAllowed (F W Ω : Fld) : Prop := Allowed F W Ω ∧ FiniteDimensional ℚ Ω

theorem join_a {F W Ω : Fld} [FiniteDimensional ℚ W] (hFW : F ≤ W) (hSW : Stab F W) {e n : ℕ} (ho : Odd e)
    (hcop : Nat.Coprime e n) (hn : ∀ g ∈ Gal F, g ^ n ∈ Gal W) (hΩ : FinAllowed F W Ω) {F' F'' : Fld} (h2 : F' ≤ Ω)
    [FiniteDimensional ℚ F'] (hc : CycExt e F' F'') : FinAllowed F W (Ω ⊔ RelativeGaloisClosure F F'') ∧ F'' ≤ Ω ⊔ RelativeGaloisClosure F F'' := by
  obtain ⟨⟨hFΩ, hSΩ, hTΩ, hPΩ, hdis⟩, hfd⟩ := hΩ
  obtain ⟨m, hm⟩ := exists_derived_le_gal_of_prosoluble hPΩ h2
  have hT' : TotReal F' := fun c hc x hx => hTΩ c hc x (h2 hx)
  have he : ∀ h ∈ Gal Ω, h ^ e ∈ Gal (RelativeGaloisClosure F F'') := by
    intro h hh
    apply mem_gal_galoisClosure
    intro g hg
    have hc' := Gal_conj' hSΩ hg hh
    have := cyc_pow hc _ (Gal_anti h2 hc')
    have hpow : (g⁻¹ * h * g) ^ e = g⁻¹ * h ^ e * g := by
      have := conj_pow (a := g⁻¹) (b := h) (i := e)
      simpa using this
    rw [hpow] at this
    exact this
  have : FiniteDimensional ℚ F'' := hc.2.1
  have : FiniteDimensional ℚ (RelativeGaloisClosure F F'') := finiteDimensional_galoisClosure F F''
  refine ⟨⟨⟨hFΩ.trans le_sup_left, Stab_sup hSΩ (stable_galoisClosure F F''), TotReal_sup hTΩ (totallyReal_galoisClosure (TotReal_cyc ho hT' hc)),
    sup_le hPΩ (prosoluble_galoisClosure_of_cyclic hm hc), disj hFΩ hFW hSW hdis hcop he hn⟩, inferInstance⟩,
    (le_galoisClosure F F'').trans le_sup_right⟩

def HasLocalCharacterSolution (F' Ω : Fld) (l : ℕ) (Z : Finset (Ideal Zb)) (χ : Ideal Zb → AbsGaloisRat → ZMod l) : Prop :=
  ∃ ψ : AbsGaloisRat → ZMod l, (∀ a ∈ Gal F', ∀ b ∈ Gal F', ψ (a * b) = ψ a + ψ b) ∧
    (∃ F1 : Fld, F' ≤ F1 ∧ F1 ≤ Ω ∧ FiniteDimensional ℚ F1 ∧ ∀ a ∈ Gal F', ∀ h ∈ Gal F1, ψ (a * h) = ψ a) ∧
    (∃ g ∈ Gal F', ψ g ≠ 0) ∧ ∀ P ∈ Z, ∀ g ∈ DecompositionGroupAt P ⊓ Gal F', ψ g = χ P g

structure LocalCharacterProblem where
  F' : Fld
  l : ℕ
  Z : Finset (Ideal Zb)
  χ : Ideal Zb → AbsGaloisRat → ZMod l

def LocalCharacterProblem.Valid (F : Fld) (t : LocalCharacterProblem) : Prop := F ≤ t.F' ∧ FiniteDimensional ℚ t.F' ∧ t.l.Prime ∧
  (∀ P ∈ t.Z, P.IsMaximal ∧ LocChar t.l t.F' P (t.χ P)) ∧ (∀ P ∈ t.Z, ∀ P' ∈ t.Z, LieOverSamePlace t.F' P P' → P = P')

def LocalCharacterStageStep (F W : Fld) : Prop := ∀ Ω, FinAllowed F W Ω → ∀ t : LocalCharacterProblem, t.Valid F → t.F' ≤ Ω →
  ∃ Ω', Ω ≤ Ω' ∧ FinAllowed F W Ω' ∧ HasLocalCharacterSolution t.F' Ω' t.l t.Z t.χ

def LocalCharacterProblemEnumeration (F : Fld) : Prop := ∃ E : ℕ → LocalCharacterProblem, (∀ k, (E k).Valid F) ∧ ∀ t : LocalCharacterProblem, t.Valid F →
  ∃ k, (E k).F' = t.F' ∧ ∀ Ω, HasLocalCharacterSolution (E k).F' Ω (E k).l (E k).Z (E k).χ → HasLocalCharacterSolution t.F' Ω t.l t.Z t.χ

def FieldPairEnumeration : Prop := ∃ E : ℕ → Fld × Fld, ∀ F' F'' : Fld, FiniteDimensional ℚ F' → FiniteDimensional ℚ F'' →
  ∃ k, E k = (F', F'')

end ArtinGaloisProofs.b1_omega
