import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CrossedHomomorphisms.Derivative
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Duality.ContinuousPrescribedDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.PolynomialDifferences.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.CuspsJetsWeights.JetFunctionals

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {W : Submodule ℂ_[p] (F → ℂ_[p])} {T : Module.End ℂ_[p] (F → ℂ_[p])} {R : ℕ} {s : Fin R → F}
  (hden : ∀ K : Set F, IsClosed K → 1 ∈ K → (∀ v ∈ K, ∀ r, v * s r ∈ K) → K = Set.univ)
include hden

theorem eq_of_differences_eq_on_generators {f g : F → ℂ_[p]} (hf : Continuous f) (hg : Continuous g) (h1 : f 1 = g 1)
    (h : ∀ r w, f (w * s r) - f w = g (w * s r) - g w) : f = g :=
  funext fun y => (hden {z | f z = g z} (isClosed_eq hf hg) h1 fun v hv r => by
    show f (v * s r) = g (v * s r)
    have hv' : f v = g v := hv
    linear_combination h r v + hv').ge (Set.mem_univ y)

variable [ClosedNormalSubgroupData F] (hW : IsStableFunctionSpace p T W)
  (hcr : ∀ m : Fin R → F → ℂ_[p], (∀ r : Fin R, Continuous (m r)) →
    ∃ h : F → ℂ_[p], Continuous h ∧ h 1 = 0 ∧ ∀ (r : Fin R) (w : F), h (w * s r) - h w = m r w)
include hW hcr

theorem exists_crossedHom_prescribed_difference (c : Fin R → ℂ_[p]) :
    ∃ Φ ∈ CrossedHomsToDual p W, ∀ (m : W) (r : Fin R) (w : F), Φ m (w * s r) - Φ m w = c r * (m : F → ℂ_[p]) w := by
  choose h hc h1 hs using fun m : W => hcr (fun r w => c r * (m : F → ℂ_[p]) w)
    fun r => continuous_const.mul (continuous_of_mem_translateSpace hW m.2)
  let Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p]) :=
    { toFun := h
      map_add' := fun m m' => eq_of_differences_eq_on_generators hden (hc _) ((hc m).add (hc m')) (by simp [h1]) fun r w => by
        rw [hs, Submodule.coe_add]
        simp only [Pi.add_apply]
        linear_combination - hs m r w - hs m' r w
      map_smul' := fun a m => eq_of_differences_eq_on_generators hden (hc _) ((hc m).const_smul a) (by simp [h1]) fun r w => by
        rw [hs, Submodule.coe_smul]
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        linear_combination (-a) * hs m r w }
  refine ⟨Φ, ⟨hc, fun m m' y z hm => ?_⟩, hs⟩
  refine congrFun (eq_of_differences_eq_on_generators hden (f := fun z => h m (y * z) - h m y) (g := h m')
    (((hc m).comp (continuous_const.mul continuous_id)).sub continuous_const) (hc m') (by simp [h1])
    fun r w => ?_) z
  rw [hs m', hm, ← mul_assoc]
  show _ = c r * (m : F → ℂ_[p]) (y * w)
  linear_combination hs m r (y * w)

theorem mem_span_crossedHom_values {f : F → ℂ_[p]} (hf : f ∈ DifferencesInSpace p W) :
    f ∈ Submodule.span ℂ_[p] {f' : F → ℂ_[p] | ∃ Φ ∈ CrossedHomsToDual p W, ∃ m : W, f' = Φ m} := by
  choose Φ hΦ hs using fun r : Fin R => exists_crossedHom_prescribed_difference hden hW hcr (Pi.single r 1)
  have e : f = fun w => ∑ r, Φ r ⟨_, hf.2.2 (s r)⟩ w :=
    eq_of_differences_eq_on_generators hden hf.1 (continuous_finsetSum _ fun r _ => (hΦ r).1 _)
      (hf.2.1.trans (Finset.sum_eq_zero fun r _ => (crossedHom_apply_mem_differencesInSpace hW (hΦ r) _).2.1).symm) fun r w => by
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r' _ => hs r' _ r w, Finset.sum_eq_single r]
      · simp
      · intro r' _ hr
        simp [Pi.single_eq_of_ne hr.symm]
      · simp
  have hm : ∑ r, Φ r ⟨_, hf.2.2 (s r)⟩ ∈
      Submodule.span ℂ_[p] {f' : F → ℂ_[p] | ∃ Φ ∈ CrossedHomsToDual p W, ∃ m : W, f' = Φ m} :=
    Submodule.sum_mem _ fun r _ => Submodule.subset_span ⟨Φ r, hΦ r, _, rfl⟩
  convert hm using 1
  funext w
  rw [Finset.sum_apply]
  exact congrFun e w
end

theorem jetSpacesBasicFacts_holds : JetSpacesBasicFacts p := by
  intro H0 F _ _ _ _ _ _ _ ρ hC T hT W hW
  have p2 := hC.1.1
  obtain ⟨V, j, hV, hVo, polarization_condition⟩ := hW.pol
  have hWn : ∀ m ∈ W, m ∈ Fn p (ac p ρ) := fun m hm => ((U.poly_difference_finite_dim p H0 F ρ hC T hT V hV hVo j).1 m (polarization_condition m hm)).1
  obtain ⟨hfn, S, hS, hSe⟩ := U.poly_difference_finite_dim p H0 F ρ hC T hT V hV hVo (j + 1)
  have hEn : ∀ f ∈ DifferencesInSpace p W, f ∈ Fn p (ac p ρ) := fun f hf => (hfn f (mem_pol_succ_of_differencesInSpace polarization_condition hf)).1
  have hTE : ∀ f ∈ DifferencesInSpace p W, T f ∈ DifferencesInSpace p W := fun f hf =>
    ⟨(hfn f (mem_pol_succ_of_differencesInSpace polarization_condition hf)).2.1.1, (hfn f (mem_pol_succ_of_differencesInSpace polarization_condition hf)).2.2 hf.2.1, T_dif p2 hT hW hWn hEn hf⟩
  obtain ⟨R, b, hb⟩ := hC.1.2.2.2.1
  have hP := hC.1.2.2.1
  refine ⟨⟨differencesInSpaceSubmodule W, Submodule.finiteDimensional_of_le (S₂ := S) fun f hf => ?_, rfl⟩,
    fun f hf => ⟨hEn f hf, hTE f hf, fun hN => CuspsJetsWeights.kil_senOperator_apply p2 hN hT (hEn f hf)⟩,
    fun Φ hΦ => ⟨crossedHom_apply_mem_differencesInSpace hW hΦ, fun m => ?_, adjoint_operator_crossedHom p2 hT hW hWn hEn hΦ⟩,
    fun f hf => mem_span_crossedHom_values (s := fun r => (b r : F)) (MagnusCoordinates.eq_univ_of_isClosed_of_mul_right_mem p hP hb) hW (JetDuality₂.continuousPrescribedDifferences_holds F R b hP hb) hf⟩
  · have := mem_pol_succ_of_differencesInSpace polarization_condition hf
    rw [← hSe] at this
    exact this
  · exact (hTE _ (crossedHom_apply_mem_differencesInSpace hW hΦ m)).1.sub (hΦ.1 (T.restrict hW.st m))

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.CrossedHomomorphisms
