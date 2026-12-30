import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.KoszulLine.Jets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestrictionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.TorsionTranslates.Translation.CommutesWithPushforward
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Cofinality.FoxKernel.TorsionEvaluation

namespace AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.SenOperatorDepthTwo.E MvPowerSeries
open AbsoluteGrothendieck.L0 (shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {ζ : Fin h → ℂ_[p]}

def k1_sh (hζ : IsPrimePowerTorsionPoint p ζ) : polydiscFunctionSubring p h →+* padicComplexPowerSeries p h where
  toFun f := shift p ζ f
  map_one' := by simpa using torsionShift_C ζ 1
  map_zero' := by simpa using torsionShift_C ζ 0
  map_mul' f g := torsionShift_mul hζ f.2 g.2
  map_add' f g := torsionShift_add hζ f.2 g.2

theorem baseChange_mem_convergentSeries (g : padicIntMvPowerSeries p h) : zA p g ∈ polydiscFunctionSubring p h := Hd_iA g

theorem k1_sh_mul (hζ : IsPrimePowerTorsionPoint p ζ) {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    shift p ζ (f * g) = shift p ζ f * shift p ζ g := torsionShift_mul hζ hf hg

theorem k1_sh_add (hζ : IsPrimePowerTorsionPoint p ζ) {f g : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) (hg : g ∈ polydiscFunctionSubring p h) :
    shift p ζ (f + g) = shift p ζ f + shift p ζ g := torsionShift_add hζ hf hg

theorem k1_sh_sum (hζ : IsPrimePowerTorsionPoint p ζ) {ι : Type} [Fintype ι] {f : ι → padicComplexPowerSeries p h} (hf : ∀ i, f i ∈ polydiscFunctionSubring p h) :
    shift p ζ (∑ i, f i) = ∑ i, shift p ζ (f i) := by
  have := map_sum (k1_sh hζ) (fun i => ⟨f i, hf i⟩) Finset.univ
  rw [← show ((∑ i, (⟨f i, hf i⟩ : polydiscFunctionSubring p h) : polydiscFunctionSubring p h) : padicComplexPowerSeries p h) = ∑ i, f i by simp]
  exact this

theorem shift_sum_log_of_torsion (hζ : IsPrimePowerTorsionPoint p ζ) (a : Fin h → ℂ_[p]) : (∑ i, C (a i) * logOneAddX₂ p i) ∈ polydiscFunctionSubring p h ∧
    shift p ζ (∑ i, C (a i) * logOneAddX₂ p i) = ∑ i, C (a i) * logOneAddX₂ p i := by
  have hm : ∀ i, C (a i) * logOneAddX₂ p i ∈ polydiscFunctionSubring p h := fun i =>
    mul_mem (show _ ∈ polydiscFunctionSubring p h from Hd_C _) (Hd_log₂ i)
  refine ⟨sum_mem fun i _ => hm i, ?_⟩
  rw [k1_sh_sum hζ hm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [torsionShift_mul hζ (Hd_C _) (Hd_log₂ i), torsionShift_C, torsionShift_log hζ]

theorem shift_senDerivation_comm (hζ : IsPrimePowerTorsionPoint p ζ) (N : Matrix (Fin h) (Fin h) ℂ_[p]) {f : padicComplexPowerSeries p h} (hf : f ∈ polydiscFunctionSubring p h) :
    LogarithmicVectorField p N f ∈ polydiscFunctionSubring p h ∧ shift p ζ (LogarithmicVectorField p N f) = LogarithmicVectorField p N (shift p ζ f) := by
  have e : ∀ g, LogarithmicVectorField p N g = ∑ i, (∑ j, C (N i j) * logOneAddX₂ p j) * invariantDerivationPadicComplex p i g := fun g =>
    Finset.sum_congr rfl fun i _ => by
      show _ = _ * ((1 + X i) * pderiv (R := ℂ_[p]) i g)
      ring
  have hm : ∀ i, (∑ j, C (N i j) * logOneAddX₂ p j) * invariantDerivationPadicComplex p i f ∈ polydiscFunctionSubring p h := fun i =>
    mul_mem (shift_sum_log_of_torsion hζ _).1 (Hd_invariantDerivation hf i)
  rw [e, e]
  refine ⟨sum_mem fun i _ => hm i, ?_⟩
  rw [k1_sh_sum hζ hm]
  exact Finset.sum_congr rfl fun i _ => by
    rw [k1_sh_mul hζ (shift_sum_log_of_torsion hζ _).1 (Hd_invariantDerivation hf i), (shift_sum_log_of_torsion hζ _).2, shift_invariantDerivation hζ i hf]

def k1_chi (ζ : Fin h → ℂ_[p]) (a : Fin h → ℤ_[p]) : ℂ_[p] := constantCoeff (shift p ζ (zA p (th p a)))

theorem k1_sh_d (hζ : IsPrimePowerTorsionPoint p ζ) (a : Fin h → ℤ_[p]) :
    shift p ζ (zA p (th p a - 1)) = C (k1_chi ζ a) * zA p (th p a) - 1 := by
  rw [map_sub, map_one, k1_chi, constantCoeff_shift₂]
  exact torsionShift_iA_th_sub_one hζ a

theorem k1_chi_add (hζ : IsPrimePowerTorsionPoint p ζ) (a b : Fin h → ℤ_[p]) : k1_chi ζ (a + b) = k1_chi ζ a * k1_chi ζ b := by
  rw [k1_chi, (AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h).1, map_mul, k1_sh_mul hζ (baseChange_mem_convergentSeries _) (baseChange_mem_convergentSeries _), map_mul]
  rfl

theorem k1_chi_zero : k1_chi ζ 0 = 1 := by
  rw [k1_chi, (AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h).2.1, map_one, ← map_one (C : ℂ_[p] →+* padicComplexPowerSeries p h), torsionShift_C,
    constantCoeff_C]

theorem k1_chi_single (hζ : IsPrimePowerTorsionPoint p ζ) (l : Fin h) : k1_chi ζ (Pi.single l 1) = ζ l := by
  rw [k1_chi, zA_th_single_eq_one_add_X]
  have h1 : (1 + X l : padicComplexPowerSeries p h) ∈ polydiscFunctionSubring p h := zA_th_single_eq_one_add_X (p := p) l ▸ baseChange_mem_convergentSeries _
  have h2 : (X l : padicComplexPowerSeries p h) ∈ polydiscFunctionSubring p h := by simpa using sub_mem h1 (one_mem _)
  rw [k1_sh_add hζ (one_mem _) h2, torsionShift_X hζ, ← map_one (C : ℂ_[p] →+* padicComplexPowerSeries p h), torsionShift_C]
  simp

theorem k1_chi_smul (hζ : IsPrimePowerTorsionPoint p ζ) (c : ℤ_[p]) {a : Fin h → ℤ_[p]} (ha : k1_chi ζ a = 1) :
    k1_chi ζ (c • a) = 1 := by
  obtain ⟨n, hn⟩ := id hζ
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h1 : ∀ k : ℕ, k1_chi ζ ((k : ℤ_[p]) • a) = 1 := fun k => by
    induction k with
    | zero => simpa using k1_chi_zero
    | succ k ih => rw [Nat.cast_succ, add_smul, one_smul, k1_chi_add hζ, ih, ha, one_mul]
  rw [← sub_add_cancel c ((PadicInt.toZModPow n c).val : ℤ_[p]), add_smul, k1_chi_add hζ, h1, mul_one, k1_chi,
    constantCoeff_shift₂]
  refine AbsoluteGrothendieck.TransportRankOne.Cof.evZ_iA_th_eq_one_of_toZModPow_eq_zero hn _ fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self, zero_mul]

theorem k1_chi_ne (hζ : IsPrimePowerTorsionPoint p ζ) (h1 : ζ ≠ 1) {R : ℕ} {δ : Fin R → Fin h → ℤ_[p]}
    (hδ : ∀ a : Fin h → ℤ_[p], ∃ c : Fin R → ℤ_[p], a = ∑ r, c r • δ r) : ∃ r, k1_chi ζ (δ r) ≠ 1 := by
  by_contra hc
  push Not at hc
  refine h1 (funext fun l => ?_)
  obtain ⟨c, e⟩ := hδ (Pi.single l 1)
  rw [← k1_chi_single hζ, e]
  exact Finset.sum_induction _ (fun a => k1_chi ζ a = 1) (fun a b ha hb => by rw [k1_chi_add hζ, ha, hb, one_mul])
    k1_chi_zero fun r _ => k1_chi_smul hζ _ (hc r)

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

theorem leafRestriction_mem_vanishingIdeal (io : ℂ_[p] →+* CC) (β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC) {j : ℕ} {g : padicComplexPowerSeries p h}
    (hg : ∀ I, Finsupp.degree I < j → coeff I g = 0) : onL io β g ∈ k1_J m CC j := by
  rw [k1_J_mem, ← k1_ord_iff]
  refine le_trans ?_ (le_order_subst (onL_hs β) _)
  refine le_trans ((nat_le_order hg).trans (le_order_map io)) (le_mul_of_one_le_left' (le_iInf fun l => ?_))
  rw [one_le_order_iff_constCoeff_eq_zero, map_sub, constantCoeff_expSeries₃, map_one, sub_self]

end
end AbsoluteGrothendieck.OpenSubgroupModule.KoszulLine
