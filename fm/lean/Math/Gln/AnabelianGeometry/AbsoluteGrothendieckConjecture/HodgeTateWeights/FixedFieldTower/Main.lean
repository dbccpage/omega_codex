import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.FixedFieldTower.SeparatingCharacters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.Statement

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 Polynomial
noncomputable section

theorem exists_injective_enumeration_finset_zero_eq {α : Type} (D : Finset α) {a0 : α} (h0 : a0 ∈ D) :
    ∃ a : Fin (D.card - 1 + 1) → α, Function.Injective a ∧ a 0 = a0 ∧ ∀ j : Fin (D.card - 1 + 1), a j ∈ D := by
  have hc : D.card = D.card - 1 + 1 := (Nat.sub_add_cancel (Finset.card_pos.2 ⟨a0, h0⟩)).symm
  let e : D ≃ Fin (D.card - 1 + 1) := D.equivFinOfCardEq hc
  refine ⟨fun j => (e.symm (Equiv.swap 0 (e ⟨a0, h0⟩) j) : α),
    Subtype.val_injective.comp (e.symm.injective.comp (Equiv.injective _)), ?_, fun j => (e.symm _).2⟩
  simp

variable (p : ℕ) [Fact p.Prime]

theorem fixedFieldTower_holds : CoreImpliesCurveStatement p := by
  intro hcore hp M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ G1 H0 ρ1 ρ s π D S ε n R b x e hL hG hε hC hF hfr hV hA hs _ hc _
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have : IsSepClosure M Ω := IsSepClosure.of_isAlgClosure_of_perfectField M Ω
  have : IsGalois M Ω := inferInstance
  obtain ⟨a0, h0, hU⟩ := hL.2.2.2
  obtain ⟨a, hinj, ha0, haD⟩ := exists_injective_enumeration_finset_zero_eq D h0
  subst ha0
  let C : Cv (contextArithAction hp hF hA) :=
    { T := kernelFieldTower hp hF hA hs hc hG
      full := rfl
      V := ⊤
      V_open := isOpen_univ
      R := R
      b := e
      free := hfr
      d := D.card - 1
      d1 := by have := hL.1; omega
      a := a
      inj := hinj
      kum := fun j => by
        obtain ⟨r, hr0, hr⟩ := exists_root_chain_linearParameter_kernelFixedField hL hG hε (haD j)
        exact ⟨r, hr0.trans (kernelFieldTower_x_sub_eq_linearParameter hp hF hA hs hc hG (a j)).symm, hr⟩
      unr := kernelFieldTower_par_top_x_sub_algebraMap hp hF hA hs hc hG (a 0) hU
      chars := separatingCharacters_holds p hp M Ω F G1 H0 ρ1 ρ s π D S ε n b x (a 0) hF hA hs hc hG hL hε hC hV h0 hU }
  have hN : C.N = Module.finrank (RatFunc (Qb p)) M := finrank_kernelFieldTower_top hp hF hA hs hc hG
  obtain ⟨h1, h2⟩ := hcore _ _ C
  rw [hN] at h1 h2
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨H, k1, k2, k3, k4⟩ := h2 h
  refine ⟨H, k1, k2, k3, fun φ hφ => ?_⟩
  obtain ⟨m, c, ψ, k, k5, k6⟩ := k4 φ hφ
  exact ⟨m, c, ψ, k, fun i => ⟨(k5 i).2, (k5 i).1⟩, k6⟩

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.FixedFieldTower
