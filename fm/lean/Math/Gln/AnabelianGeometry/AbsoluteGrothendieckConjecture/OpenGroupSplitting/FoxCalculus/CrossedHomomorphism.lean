import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Derivation

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V W : Subgroup F} {b : Fin R → V}
  {q : Fin m → F} {ab : F → Fin h → ℤ_[p]}

theorem D_crossed (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q)
    (hab : ∀ i, IsHom p V fun y => ab y i) {v y : F} (hv : v ∈ V) (hy : y ∈ W) :
    foxDerivation hb ab W q (v * y) = foxDerivation hb ab W q v + th p (ab v) • foxDerivation hb ab W q y := by
  by_cases hyV : y ∈ V
  · rw [D_V hb (V.mul_mem hv hyV), D_V hb hv, D_V hb hyV, E_crossed hb hab hv hyV]
  · obtain ⟨k, hk, -⟩ := hB.2.2.2 y hy hyV
    obtain ⟨u, hu, rfl⟩ : ∃ u ∈ V, y = u * q k := ⟨_, hk, by rw [inv_mul_cancel_right]⟩
    rw [← mul_assoc, foxDerivation_mul_coset_rep hb hB (V.mul_mem hv hu) k, foxDerivation_mul_coset_rep hb hB hu k, D_V hb hv,
      E_crossed hb hab hv hu, abelianCoords_mul hab hv hu, binomialMonomial_add, smul_add, mul_smul, add_assoc]

theorem foxDerivation_basis (hb : IsFreeProPBasis p V R b) (r : Fin R) :
    foxDerivation hb ab W q (b r : F) = Pi.single (Fin.castAdd m r) 1 := by
  rw [D_V hb (b r).2, paddedFoxDerivation_of_mem hb (b r).2, show (⟨(b r : F), (b r).2⟩ : V) = b r from rfl,
    foxDerivativeVector_basis]
  funext i
  refine Fin.addCases (fun s => ?_) (fun k => ?_) i
  · rw [Fin.append_left]
    rcases eq_or_ne s r with rfl | hs
    · simp
    · rw [Pi.single_eq_of_ne hs, Pi.single_eq_of_ne (fun e => hs (Fin.castAdd_inj.1 e))]
  · rw [Fin.append_right, Pi.zero_apply, Pi.single_eq_of_ne]
    intro e
    have h1 := congrArg Fin.val e
    have h2 := r.2
    simp only [Fin.coe_natAdd, Fin.coe_castAdd] at h1
    omega

theorem foxCrossedHom_q_eq_single_natAdd (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q)
    (hab : ∀ i, IsHom p V fun y => ab y i) (k : Fin m) :
    foxDerivation hb ab W q (q k) = Pi.single (Fin.natAdd R k) 1 := by
  have := foxDerivation_mul_coset_rep (ab := ab) hb hB V.one_mem k
  rw [one_mul] at this
  rw [this, paddedFoxDerivation_one, abelianCoords_one hab, binomialMonomial_zero, one_smul, zero_add]

theorem exists_open_eq_of_isLocallyConstant {X : Type} {f : V → X} (hf : IsLocallyConstant f) (u0 : V) :
    ∃ O : Set F, IsOpen O ∧ (u0 : F) ∈ O ∧ ∀ u : V, (u : F) ∈ O → f u = f u0 := by
  obtain ⟨U, hU, hu0, hc⟩ := (IsLocallyConstant.iff_exists_open f).1 hf u0
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.1 hU
  exact ⟨O, hO, hu0, fun u hu => hc u hu⟩

theorem isLocallyConstant_paddedFoxDerivation (hb : IsFreeProPBasis p V R b) (k : ℕ) (i : Fin (R + m)) :
    IsLocallyConstant fun v : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (paddedFoxDerivation hb ab m (v : F) i) := by
  refine Fin.addCases (fun r => ?_) (fun j => ?_) i
  · have e : (fun v : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (paddedFoxDerivation hb ab m (v : F) (Fin.castAdd m r))) =
        fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (pushedUniversalDerivation hb ab v r) := by
      funext v
      rw [paddedFoxDerivation_of_mem hb v.2, Fin.append_left]
    rw [e]
    exact isLocallyConstant_foxDerivativeVector_mod_pow hb k r
  · have e : (fun v : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (paddedFoxDerivation hb ab m (v : F) (Fin.natAdd R j))) =
        fun _ => 0 := by
      funext v
      rw [paddedFoxDerivation_of_mem hb v.2, Fin.append_right, Pi.zero_apply, map_zero]
    rw [e]
    exact IsLocallyConstant.const 0

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
