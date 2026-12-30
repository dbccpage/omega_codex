import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TorsionPointFibre.TorsionPointValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Main

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.L0 (chi dZ shift eps)
open AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.TorsionPointFibre₂ AbsoluteGrothendieck.TransportRankOne.Fl
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open MvPowerSeries
attribute [local irreducible] evZ

theorem exists_open_subgroup_fixing_torsionPoint {d e R : ℕ} {act c up U T δ S lam} (hB : ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p d e R act c up U T δ S lam)
    {ζ : Fin (d + 1 + e) → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) : ∃ H : Subgroup (padicInertiaSubgroup p), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
      H ≤ act.G ∧ ∀ σ ∈ H, ∀ f ∈ polydiscFunctionSubring p _, evZ p ζ (inertiaActionPowerSeriesHom act σ f) = σ • evZ p ζ f := by
  obtain ⟨-, H0, H1, n1, c', hG, hA⟩ := hB
  obtain ⟨t, u, hL⟩ := hA.2.2.2.2.1
  obtain ⟨n, hn⟩ := id hζ
  have hn1 : ∀ i, ζ i ^ p ^ (n + 1) = 1 := fun i => by rw [pow_succ, pow_mul, hn, one_pow]
  obtain ⟨y, hy⟩ := hG.2.2.2.2.2 t u hL (n + 1) ζ hn1
  obtain ⟨H, h1, h2, h3, -⟩ := hy 0
  exact ⟨H, h1, h2, fun σ hσ f hf => by rw [← actA_eq_inertiaActionPowerSeriesHom]; exact evZ_act_eq_smul_of_matrix_congr_one (torsionTranslationRingHom_main p) hn1 (h3 σ hσ) f hf⟩

variable (p) in
theorem torsion_fibre_mod_values : FibreCoordinatesModuloSpanExist p := by
  intro hp d e R act c up U T δ S lam hB H0 hH0 hδ hd hst ζ hζ
  have hS := torsionTranslationRingHom_main p
  obtain ⟨hHT, H0', H1, n1, c', hG, hA⟩ := hB
  obtain ⟨t, u, hL⟩ := hA.2.2.2.2.1
  obtain ⟨n, hn⟩ := id hζ
  have hn1 : ∀ i, ζ i ^ p ^ (n + 1) = 1 := fun i => by rw [pow_succ, pow_mul, hn, one_pow]
  obtain ⟨y, hy⟩ := hG.2.2.2.2.2 t u hL (n + 1) ζ hn1
  obtain ⟨H, h1, h2, h3, N, K, L, a, m, w, v, hv, hw, hsp, hT, hN, hσ⟩ := hy 0
  have hfx := fun σ (hs : σ ∈ H ⊓ H0) => evZ_act_eq_smul_of_matrix_congr_one hS hn1 (h3 σ hs.1)
  have ho := fun σ (hs : σ ∈ H ⊓ H0) => value_action_eq_fibre_action hS hζ U (hfx σ hs)
  let k : (Fin R → padicComplexPowerSeries p (d + 1 + e)) →+ Fin R → ℂ_[p] :=
    AddMonoidHom.mk' (fun x r => constantCoeff (x r)) fun x x' => funext fun r => map_add _ _ _
  have k1 : ∀ (f : padicComplexPowerSeries p (d + 1 + e)) x, k (f • x) = constantCoeff f • k x := fun f x =>
    funext fun r => map_mul (constantCoeff (R := ℂ_[p])) f (x r)
  have k2 : ∀ x, k (ClosedSurfaceClasses.vectorAtPoint p ζ x) = vz p ζ x := fun x => funext fun r => constantCoeff_shift_eq_eval hS hζ _
  have k3 : ∀ {x}, ClosedSurfaceClasses.VanishesToOrderModuloSpan p S ζ 0 x → k x ∈ ValueSpanAtPoint p S ζ := fun hx => constantCoeff_mem_Cz_of_JZ hS hζ hx
  have k4 : ∀ x, constantCoeff (ClosedSurfaceClasses.dz p δ ζ x) = k x ⬝ᵥ dv p δ ζ := constantCoeff_dz_eq_dotProduct_dv hS hζ δ
  have k5 : ∀ i x, k ((ClosedSurfaceClasses.Nil p δ ζ (OpenSubgroupModule.lg p lam) y)^[i] x) =
      (fun x : Fin R → ℂ_[p] => (x ⬝ᵥ dv p δ ζ) • k y)^[i] (k x) := fun i x =>
    Function.Semiconj.iterate_right (f := k) (fun x => by
      rw [ClosedSurfaceClasses.Nil, map_sub, k1, k1, k4, constantCoeff_lg_eq_zero, zero_smul, sub_zero]) i x
  have k6 : ∀ x, k (ClosedSurfaceClasses.Thc p c t (T.map (shift p ζ)) (OpenSubgroupModule.lg p lam) x) = T.map (evZ p ζ) *ᵥ k x := fun x => by
    rw [ClosedSurfaceClasses.Thc, map_add, map_add, k1, constantCoeff_lg_eq_zero, zero_smul, add_zero]
    funext r
    show constantCoeff (senDerivation₂ p d e c t (x r)) + constantCoeff (∑ j, shift p ζ (T r j) * x j) = _
    rw [constantCoeff_euler_eq_zero hHT hL, zero_add, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_mul, (((hS _).2.2.2.2.2 ζ hζ).1 _ fun r' hr => hA.2.2.1 r' hr r j).2]; rfl
  obtain ⟨n', π, w', dl, hc⟩ := coordinates_mod_subspace_of_weight_zero_one hp act U ζ (T.map (evZ p ζ)) (dv p δ ζ) (k y) (ValueSpanAtPoint p S ζ) (H ⊓ H0)
    (h1.inter hH0) (inf_le_left.trans h2) hfx (fun l => k (v l)) w L (hw rfl) (fun x => by
      obtain ⟨b, hb⟩ := hsp fun r => C (x r)
      refine ⟨b, ?_⟩
      have := k3 hb
      simp only [map_sub, map_sum, k1, constantCoeff_C] at this
      convert this using 2
      funext r
      exact (constantCoeff_C (σ := Fin (d + 1 + e)) (x r)).symm)
    (dotProduct_dv_eq_zero_of_mem_Cz hS hζ hd) (fun l => by
      have := k3 (hT l)
      rwa [map_sub, map_sub, k6, k1, k1, k4, map_natCast] at this)
    (fun l => k5 L _ ▸ k3 (hN l)) (fun σ hs l => by
      have := k3 (hσ σ hs.1 l)
      simp only [map_sub, map_sum, k1, constantCoeff_C, k2, k5, ho σ hs] at this
      rw [← fibreAction_sum_smul] at this
      simpa only [hv l, map_sum, k1, constantCoeff_C, k2] using this)
    (fun σ hs x => by
      have e1 : ∀ r, vz p ζ (Pi.single r 1 : Fin R → padicIntMvPowerSeries p (d + 1 + e)) = Pi.single r 1 := fun r => funext fun j => by
        rw [vz_eq_torsionEvalRingHom hS hζ]
        simp [Pi.single_apply, apply_ite (torsionEvalRingHom hS hζ)]
      have e2 : x = ∑ r, x r • vz p ζ (Pi.single r 1 : Fin R → padicIntMvPowerSeries p (d + 1 + e)) := by
        simp only [e1]
        funext j
        simp [Finset.sum_apply, Pi.single_apply]
      rw [e2, fibreAction_sum_smul, sum_dotProduct, sum_dotProduct]
      refine Eq.trans ?_ (map_sum (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _ _).symm
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [smul_dotProduct, smul_dotProduct, ← ho σ hs, vz_dotProduct_dv hS hζ, vz_dotProduct_dv hS hζ, hδ σ hs.2, ← polydiscAction_iA,
        ← actA_eq_inertiaActionPowerSeriesHom, hfx σ hs _ ((hS _).1 _)]
      exact (inertia_smul_mul₅ σ _ _).symm)
    fun σ hs x hx => by
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨m, hm, rfl⟩ := hx; rw [← ho σ hs]; exact vz_mem_Cz_of_mem_span hS hζ (hst σ hs.2 m hm)
      | zero => rw [fibreAction_zero]; exact zero_mem _
      | add x y _ _ hx hy => rw [fibreAction_add]; exact add_mem hx hy
      | smul a x _ hx => rw [fibreAction_smul]; exact Submodule.smul_mem _ _ hx
  exact ⟨_, n', π, w', dl, k y, inf_le_right, hc⟩

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.TorsionPointFibre
