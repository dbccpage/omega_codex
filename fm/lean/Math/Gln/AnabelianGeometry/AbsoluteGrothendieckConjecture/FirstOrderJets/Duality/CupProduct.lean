import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.DualityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.Assembly.ExtensionByZero
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.Differences

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {W : Submodule ℂ_[p] (F → ℂ_[p])} {R : ℕ}

def inverseDifference (f : F → ℂ_[p]) (y : F) : F → ℂ_[p] := fun w => f (y * w)⁻¹ - f w⁻¹
def coboundaryEqCupProduct (Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p])) (f h : F → ℂ_[p]) : Prop :=
  Continuous h ∧ ∀ (y z : F) (m : W), (m : F → ℂ_[p]) = inverseDifference f y → h (y * z) = h y + h z + Φ m z

theorem inverseDifference_mul (f : F → ℂ_[p]) (y z : F) : inverseDifference f (y * z) = lt z (inverseDifference f y) + inverseDifference f z := by
  funext w
  simp only [inverseDifference, lt, Pi.add_apply, mul_assoc]
  ring

variable [ClosedNormalSubgroupData F] {T : Module.End ℂ_[p] (F → ℂ_[p])}

theorem inverseDifference_mem (hW : IsStableFunctionSpace p T W) {f : F → ℂ_[p]} (hf : f ∈ DifferencesInSpace p W) (y : F) : inverseDifference f y ∈ W := by
  have := hW.inv _ (hf.2.2 y⁻¹)
  convert this using 1
  funext w
  simp [inverseDifference]

theorem continuous_linear_comp_of_pointwise (hW : IsStableFunctionSpace p T W) {X : Type} [TopologicalSpace X] (l : W →ₗ[ℂ_[p]] ℂ_[p]) (c : X → W)
    (hc : ∀ w, Continuous fun y => (c y : F → ℂ_[p]) w) : Continuous fun y => l (c y) := by
  have := hW.fin
  exact l.continuous_of_finiteDimensional.comp (continuous_induced_rng.2 (continuous_pi hc))

theorem continuous_of_mem_stableFunctionSpace (hW : IsStableFunctionSpace p T W) {m : F → ℂ_[p]} (hm : m ∈ W) : Continuous m := by
  obtain ⟨V, j, -, -, h⟩ := hW.pol
  exact (h m hm).1

theorem crossedHom_apply_one₃ {Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p])} (hΦ : Crs W Φ) (m : W) : Φ m 1 = 0 := by
  have := hΦ m m 1 1 (by funext w; simp [lt])
  rw [mul_one, sub_self] at this
  exact this.symm

variable {s : Fin R → F}
  (hden : ∀ K : Set F, IsClosed K → 1 ∈ K → (∀ v ∈ K, ∀ r, v * s r ∈ K) → K = Set.univ)
  (hcr : ∀ m : Fin R → F → ℂ_[p], (∀ r : Fin R, Continuous (m r)) →
    ∃ h : F → ℂ_[p], Continuous h ∧ h 1 = 0 ∧ ∀ (r : Fin R) (w : F), h (w * s r) - h w = m r w)
include hden

theorem coboundary_of_coboundary_on_generators (hW : IsStableFunctionSpace p T W) {Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p])} (hΦ : Φ ∈ CrossedHomsToDual p W) (l : W →ₗ[ℂ_[p]] ℂ_[p])
    (h : ∀ r, Cob W Φ l (s r)) (z : F) : Cob W Φ l z := by
  have key := hden {z | ∀ m : W, Φ m z = l ⟨lt z m, hW.lft _ m.2 z⟩ - l m} (by
    rw [Set.ofPred_forall]
    refine isClosed_iInter fun m => isClosed_eq (hΦ.1 m) ((continuous_linear_comp_of_pointwise hW l _ fun w => ?_).sub continuous_const)
    exact (continuous_of_mem_stableFunctionSpace hW m.2).comp (continuous_id.mul continuous_const)) (fun m => by
      rw [crossedHom_apply_one₃ hΦ.2, show (⟨lt 1 m, hW.lft _ m.2 1⟩ : W) = m from Subtype.ext (funext fun w => by simp [lt]),
        sub_self]) fun v hv r m => by
      have e1 := hΦ.2 m ⟨lt v m, hW.lft _ m.2 v⟩ v (s r) rfl
      have e2 := h r ⟨lt v m, hW.lft _ m.2 v⟩ ⟨lt (v * s r) m, hW.lft _ m.2 _⟩ (funext fun w => by simp [lt, mul_assoc])
      linear_combination e1 + e2 + hv m
  intro m m' hm
  rw [show m' = ⟨lt z m, hW.lft _ m.2 z⟩ from Subtype.ext hm]
  exact (key.ge (Set.mem_univ z)) m

include hcr

theorem exists_inverseDifference_eq_on_basis (hW : IsStableFunctionSpace p T W) (a : Fin R → W) : ∃ f ∈ DifferencesInSpace p W, ∀ r, inverseDifference f (s r) = a r := by
  have := hW.fin
  have hm : ∀ r, (fun v : F => -(a r : F → ℂ_[p]) (v * s r)⁻¹) ∈ W := fun r =>
    W.neg_mem (hW.rgt _ (hW.inv _ (a r).2) (s r))
  obtain ⟨f, hf, h1, hs⟩ := hcr _ fun r => continuous_of_mem_stableFunctionSpace hW (hm r)
  refine ⟨f, ⟨hf, h1, fun y => ?_⟩, fun r => funext fun w => ?_⟩
  · refine (hden {y | (fun w : F => f (w * y) - f w) ∈ W} (W.closed_of_finiteDimensional.preimage
      (continuous_pi fun w => (hf.comp (continuous_const.mul continuous_id)).sub continuous_const)) ?_
      fun v hv r => ?_).ge (Set.mem_univ y)
    · show (fun w : F => f (w * 1) - f w) ∈ W
      simp only [mul_one, sub_self]
      exact W.zero_mem
    · have := W.add_mem (hW.rgt _ (hm r) v) hv
      show (fun w : F => f (w * (v * s r)) - f w) ∈ W
      convert this using 1
      funext w
      simp only [Pi.add_apply, ← mul_assoc]
      linear_combination hs r (w * v)
  · have := hs r (s r * w)⁻¹
    simp only [mul_inv_rev, inv_mul_cancel_right, inv_inv] at this
    simp only [inverseDifference, mul_inv_rev]
    linear_combination -this

theorem exists_cupProduct_solution (hW : IsStableFunctionSpace p T W) {Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p])} (hΦ : Φ ∈ CrossedHomsToDual p W) {f : F → ℂ_[p]}
    (hf : f ∈ DifferencesInSpace p W) : ∃ h, coboundaryEqCupProduct Φ f h := by
  let c : F → W := fun y => ⟨inverseDifference f y, inverseDifference_mem hW hf y⟩
  obtain ⟨h, hh, h1, hs⟩ := hcr (fun r w => Φ (c w) (s r)) fun r =>
    continuous_linear_comp_of_pointwise hW ((LinearMap.proj (s r)).comp Φ) c fun w =>
      (hf.1.comp (continuous_id.mul continuous_const).inv).sub continuous_const
  have key := hden {z | ∀ y, h (y * z) = h y + h z + Φ (c y) z} (by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun y => isClosed_eq (hh.comp (continuous_const.mul continuous_id))
      ((continuous_const.add hh).add (hΦ.1 _))) (fun y => by simp [h1, crossedHom_apply_one₃ hΦ.2]) fun v hv r y => by
      have e1 := hΦ.2 (c y) ⟨_, hW.lft _ (c y).2 v⟩ v (s r) rfl
      have e2 : c (y * v) = ⟨_, hW.lft _ (c y).2 v⟩ + c v := Subtype.ext (inverseDifference_mul f y v)
      have e3 := hs r (y * v)
      rw [e2, map_add, Pi.add_apply, mul_assoc] at e3
      linear_combination e3 - hs r v + hv y - e1
  refine ⟨h, hh, fun y z m hm => ?_⟩
  rw [show m = c y from Subtype.ext hm]
  exact (key.ge (Set.mem_univ z)) y

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
