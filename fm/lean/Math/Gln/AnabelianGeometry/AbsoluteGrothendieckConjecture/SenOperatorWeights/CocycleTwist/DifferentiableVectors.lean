import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.CocycleTwist.ActionDerivative

namespace AbsoluteGrothendieck.OpenSubgroupModule.Sec
open AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J AbsoluteGrothendieck.IwasawaAlgebraModules
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology
open AbsoluteGrothendieck.W71.Sn (mvSeriesVanishesToOrder Z_actV Z_coeff_eq actV_sub mvSeriesVanishesToOrder_sub_jetPolynomial taylorCoeffAt_zero_eq_coeff mvSeriesVanishesToOrder_mul_left mvSeriesVanishesToOrder_sum formalSeriesExp)
open AbsoluteGrothendieck.OpenSubgroupModule.Sen
open AbsoluteGrothendieck.L0 (form chi dZ)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}

def sc_S (act : OpenInertiaAction p h) (N : Matrix (Fin h) (Fin h) ℂ_[p]) (U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h))
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) : Set (Fin R → padicComplexPowerSeries p h) :=
  {u | hasCyclotomicDeriv (fun σ => semilinearVectorAction₂ p act U σ u) u (SenOperatorOnVectors p N T u)}

theorem sc_S_mem (hS : Sen p act N U T) (u : convergentVectors p h R (torsionPointRadius p 0)) {w : Fin R → padicComplexPowerSeries p h}
    (hd : hasSenDerivativeAtRadius p act (torsionPointRadius p 0) act.G U u w) : u.1 ∈ sc_S act N U T := by
  have e : w = SenOperatorOnVectors p N T u.1 := (hS.2.2.2.2.2 0).1 _ _ hd
  obtain ⟨-, hw, K, hK, -, hf, hl⟩ := hd
  rw [sc_l_eq hK] at hl
  refine ⟨⟨K, hK, hf⟩, ?_⟩
  rw [← e]
  refine tendsto_pi_nhds.2 fun r => (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _).2 fun I => ?_
  have h1 := jet_lim (jetLinearMap R sc_z0 (multiIndexTotalDegree I)) (jetL_bd sc_z0 _) _ (fun σ => actionConvergent act U 0 σ u) u
    ⟨w, hw⟩ hl
  have h2 := tendsto_pi_nhds.1 h1 (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 le_rfl⟩)
  have h3 : ∀ x : convergentVectors p h R (torsionPointRadius p 0), jetLinearMap R sc_z0 (multiIndexTotalDegree I) x (r, ⟨I, mem_multiIndicesDegreeLe_iff.2 le_rfl⟩) =
      coeff I (x.1 r) := fun x => taylorCoeffAt_zero_eq_coeff _ _
  simp only [Pi.smul_apply, Pi.sub_apply, h3] at h2
  refine h2.congr fun σ => ?_
  rw [Pi.smul_apply, Pi.sub_apply, map_smul, map_sub (coeff I)]
  rfl

theorem sc_S_span (hS : Sen p act N U T) (k : ℕ) (x : Fin R → padicComplexPowerSeries p h) :
    ∃ s ∈ Submodule.span ℂ_[p] (sc_S act N U T), ∀ r, mvSeriesVanishesToOrder k (x r - s r) := by
  obtain ⟨hx', hZ⟩ := mvSeriesVanishesToOrder_sub_jetPolynomial (p := p) k 0 x
  generalize jetPolynomial (0 : Fin h → ℂ_[p]) (jetCoeffsAt 0 k x) = x' at hx' hZ
  have h1 := mem_span_differentiable_vectors (jetLinearMap R sc_z0 k) (hS.2.2.2.2.2 0) (jetL_bd sc_z0 k) ⟨x', hx'⟩
  have h2 : ∀ y ∈ Submodule.span ℂ_[p] (Set.range fun u : {u : convergentVectors p h R (torsionPointRadius p 0) //
      ∃ w, hasSenDerivativeAtRadius p act (torsionPointRadius p 0) act.G U u w} => jetLinearMap R sc_z0 k u),
      ∃ s : convergentVectors p h R (torsionPointRadius p 0), s.1 ∈ Submodule.span ℂ_[p] (sc_S act N U T) ∧ y = jetLinearMap R sc_z0 k s := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨u, w, hw⟩, rfl⟩ := hy
      exact ⟨u, Submodule.subset_span (sc_S_mem hS u hw), rfl⟩
    | zero => exact ⟨0, Submodule.zero_mem _, (map_zero _).symm⟩
    | add y y' _ _ ih ih' =>
      obtain ⟨s, hs, rfl⟩ := ih
      obtain ⟨s', hs', rfl⟩ := ih'
      exact ⟨s + s', Submodule.add_mem _ hs hs', (map_add _ _ _).symm⟩
    | smul a y _ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      exact ⟨a • s, Submodule.smul_mem _ a hs, (map_smul _ _ _).symm⟩
  obtain ⟨s, hs, e⟩ := h2 _ h1
  refine ⟨s.1, hs, fun r => ?_⟩
  have h3 := AbsoluteGrothendieck.W71.Sn.mvSeriesVanishesToOrder_add k _ _ (hZ r) ((sc_jet_eq k _ _).1 e r)
  rwa [sub_add_sub_cancel] at h3

theorem sc_dense (hS : Sen p act N U T) {R' : ℕ} (L : (Fin R → padicComplexPowerSeries p h) →ₗ[padicComplexPowerSeries p h] (Fin R' → padicComplexPowerSeries p h))
    (hL : ∀ u ∈ sc_S act N U T, L u = 0) (x : Fin R → padicComplexPowerSeries p h) : L x = 0 := by
  classical
  funext i
  ext I
  obtain ⟨s, hs, hZ⟩ := sc_S_span hS (multiIndexTotalDegree I) x
  have h1 : L s = 0 := by
    clear hZ
    induction hs using Submodule.span_induction with
    | mem y hy => exact hL y hy
    | zero => exact map_zero _
    | add y y' _ _ ih ih' => rw [map_add, ih, ih', add_zero]
    | smul a y _ ih => rw [LinearMap.map_smul_of_tower, ih, smul_zero]
  have h2 : L x = L (x - s) := by rw [map_sub, h1, sub_zero]
  rw [h2, LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  refine mvSeriesVanishesToOrder_sum (multiIndexTotalDegree I) _ _ (fun r => ?_) I le_rfl
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  exact mvSeriesVanishesToOrder_mul_left _ _ _ (hZ r)

theorem sc_unit {U : padicInertiaSubgroup p → Matrix (Fin 1) (Fin 1) (padicIntMvPowerSeries p h)} {T : Matrix (Fin 1) (Fin 1) (padicComplexPowerSeries p h)}
    (hS : Sen p act N U T) : ∃ u ∈ sc_S act N U T, coeff 0 (u 0) ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨s, hs, hZ⟩ := sc_S_span hS 0 (fun _ => 1)
  have h1 : coeff 0 (s 0) = 0 := by
    clear hZ
    induction hs using Submodule.span_induction with
    | mem y hy => exact hn y hy
    | zero => exact map_zero _
    | add y y' _ _ ih ih' => rw [Pi.add_apply, map_add, ih, ih', add_zero]
    | smul a y _ ih => rw [Pi.smul_apply, map_smul, ih, smul_zero]
  have h2 := Z_coeff_eq 0 (hZ 0) (I := 0) (by rw [AbsoluteGrothendieck.W71.Sn.multiIndexTotalDegree_eq_degree₅]; simp)
  rw [h1] at h2
  simp at h2

end
end AbsoluteGrothendieck.OpenSubgroupModule.Sec
