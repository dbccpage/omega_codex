import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.ProjectorIterates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.RadialSplitting.Translations

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.Res AbsoluteGrothendieck.W71.Ch PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC] {io : ℂ_[p] →+* CC} {h R f n : ℕ} {β : (Fin h → ℤ_[p]) → CC}
  {act : OpenInertiaAction p h} {N : Matrix (Fin h) (Fin h) ℂ_[p]}
  {U : padicInertiaSubgroup p → Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p h)} {T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)}
  {δ : Fin R → Fin h → ℤ_[p]} {ρ : Fin f → Fin R → padicIntMvPowerSeries p h} {lam ζ : Fin h → ℂ_[p]} {F : Subfield CC}
  {T' e : Matrix (Fin R) (Fin R) (PowerSeries CC)}

theorem e1_res_hol (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : W72.Lin io β) (hζ : IsPrimePowerTorsionPoint p ζ) {g : padicComplexPowerSeries p h} (hg : ConvergesOnOpenPolydisc₂ p g) :
    Hol β (res p io β ζ g) := ((W71.Fn.fn_fun CC io h β hio hβ).2.2.2.2.2.2.2.2.2 _ (Hd_shift₂ hζ hg)).1

theorem holomorphic_boundary_on_line (hio : ∀ a, ‖io a‖ = ‖a‖) (hβ : W72.Lin io β) (hζ : IsPrimePowerTorsionPoint p ζ) (i : Fin R) :
    Hol β (dL io β ζ δ i) :=
  (holomorphicSubring (e1_cl hio hβ)).sub_mem (e1_res_hol hio hβ hζ (Hd_iA _)) (holomorphicSubring (e1_cl hio hβ)).one_mem

theorem e1_cube (hS : Stab_Cut p) (H : IsCuspSplittingData p n act N U T δ ρ lam) (hN : IsNonzeroWeightOneForm io N β) (hζ : IsPrimePowerTorsionPoint p ζ)
    (hP : IsGradedKernelProjector F β (T.map (res p io β ζ)) (dL io β ζ δ) (cuspVectorOnLine io β ζ ρ) T' e)
    (hd : ∀ k, dL io β ζ δ ⬝ᵥ cuspVectorOnLine io β ζ ρ k = 0) (v : Fin R → PowerSeries CC) (hv : ∀ i, Hol β (v i))
    (ev : e *ᵥ v = v) : ∃ G : Fin R → PowerSeries CC,
      (∀ i, Hol β (G i)) ∧ ThetaConnection T' (ThetaConnection T' (ThetaConnection T' v)) - (3 : PowerSeries CC) • ThetaConnection T' (ThetaConnection T' v) +
        (2 : PowerSeries CC) • ThetaConnection T' v = (X ^ 2 : PowerSeries CC) • G := by
  classical
  obtain ⟨hio, hβ, -, -⟩ := id hN
  have hc := e1_cl hio hβ
  have hdiv := (W71.Fn.fn_fun CC io h β hio hβ).2.2.2.2.2.1
  have hTd : ∀ i j, ConvergesOnOpenPolydisc₂ p (T i j) := fun i j r hr => H.T_hol r hr i j
  set T0 := T.map (res p io β ζ) with hT0
  have hT : ∀ i j, Hol β (T0 i j) := fun i j => e1_res_hol hio hβ hζ (hTd i j)
  have he : ∀ i j, Hol β (e i j) := fun i j => (hP.hol i j).2
  have d0 : dL io β ζ δ ⬝ᵥ v = 0 := by rw [← ev]; exact (hP.quo v).2
  obtain ⟨e1, d1⟩ := e1_eT hP hd d0
  obtain ⟨e2, d2⟩ := e1_eT hP hd d1
  obtain ⟨e3, -⟩ := e1_eT hP hd d2
  have h1 := e1_Th_hol hc hT hv
  have h2 := e1_Th_hol hc hT h1
  have h3 := e1_Th_hol hc hT h2
  set u := ThetaConnection T0 (ThetaConnection T0 (ThetaConnection T0 v)) - (3 : PowerSeries CC) • ThetaConnection T0 (ThetaConnection T0 v) + (2 : PowerSeries CC) • ThetaConnection T0 v with hu
  have c3 : (3 : PowerSeries CC) = C 3 := (map_ofNat _ _).symm
  have c2 : (2 : PowerSeries CC) = C 2 := (map_ofNat _ _).symm
  have eu : ∀ i, u i = ThetaConnection T0 (ThetaConnection T0 (ThetaConnection T0 v)) i + C (-3) * ThetaConnection T0 (ThetaConnection T0 v) i + C 2 * ThetaConnection T0 v i := fun i => by
    simp only [hu, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_neg, ← c3, ← c2]
    ring
  have hC := fun c => hol_C₂ (β := β) hc.zero c
  have O := holomorphicSubring hc
  have uh : ∀ i, Hol β (u i) := fun i => by
    rw [eu]
    exact (holomorphicSubring hc).add_mem ((holomorphicSubring hc).add_mem (h3 i) ((holomorphicSubring hc).mul_mem (hC _) (h2 i)))
      ((holomorphicSubring hc).mul_mem (hC _) (h1 i))
  have euh : ∀ i, Hol β ((e *ᵥ u) i) := mulVec_apply_mem_of_mem (holomorphicSubring hc) he uh
  have key : ∀ ψ, Tors β ψ → ∀ i, val β ψ ((e *ᵥ u) i) = 0 ∧
      ∀ g, Hol β g → (e *ᵥ u) i = X * g → val β ψ g = 0 := fun ψ hψ => by
    obtain ⟨τ, ξ, hξ, tD, tO, tX, tC, tv, tr⟩ := e1_tau hio hβ hψ
    have t0 : τ 0 = 0 := by simpa using tC 0
    have td : ∀ a b : Fin R → PowerSeries CC, (∀ i, Hol β (a i)) → (∀ i, Hol β (b i)) →
        τ (a ⬝ᵥ b) = (fun i => τ (a i)) ⬝ᵥ fun i => τ (b i) := fun a b ha hb => by
      unfold dotProduct
      induction (Finset.univ : Finset (Fin R)) using Finset.induction_on with
      | empty => simpa using t0
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, (tO _ _ ((holomorphicSubring hc).mul_mem (ha j) (hb j))
          ((holomorphicSubring hc).sum_mem fun i _ => (holomorphicSubring hc).mul_mem (ha i) (hb i))).1, ih, (tO _ _ (ha j) (hb j)).2]
    have tT : ∀ a : Fin R → PowerSeries CC, (∀ i, Hol β (a i)) →
        (fun i => τ (ThetaConnection T0 a i)) = ThetaConnection (T.map (res p io β (ξ * ζ))) fun i => τ (a i) := fun a ha => funext fun i => by
      rw [ThetaConnection, ThetaConnection, (tO _ _ ((holomorphicSubring hc).mul_mem (hol_X hc.zero) (hol_deriv hc (ha i)))
        (mulVec_apply_mem_of_mem (holomorphicSubring hc) hT ha i)).1, (tO _ _ (hol_X hc.zero) (hol_deriv hc (ha i))).2, tX, tD]
      congr 1
      refine (td _ _ (hT i) ha).trans ?_
      congr 1
      exact funext fun j => tr _ _ hζ (hTd i j)
    have tdL : (fun i => τ (dL io β ζ δ i)) = dL io β (ξ * ζ) δ := funext fun i => by
      rw [dL, dL, sub_eq_add_neg, show (-1 : PowerSeries CC) = C (-1) by simp,
        (tO _ _ (e1_res_hol hio hβ hζ (Hd_iA _)) (hC _)).1, tC, tr _ _ hζ (Hd_iA _)]
      simp [sub_eq_add_neg]
    obtain ⟨-, g, hg⟩ := hS h R f n act N U T δ ρ lam H CC io β (ξ * ζ) hN (e1_tor_mul hζ hξ) (fun i => τ (v i))
      _ _ _ (by rw [← tdL, ← td _ _ (holomorphic_boundary_on_line hio hβ hζ) hv, d0, t0]) (tT v hv) (tT _ h1) (tT _ h2)
    have k1 := e1_kill (e.map τ) (fun k => funext fun i => by
      have a1 := td (e i) (cuspVectorOnLine io β ζ ρ k) (he i) fun l => e1_res_hol hio hβ hζ (Hd_iA _)
      have a2 : e i ⬝ᵥ cuspVectorOnLine io β ζ ρ k = 0 :=
        congrFun (hP.sat _ (e1_sat_of (Submodule.subset_span ⟨k, rfl⟩))).2 i
      rw [a2, t0, show (fun l => τ (cuspVectorOnLine io β ζ ρ k l)) = cuspVectorOnLine io β (ξ * ζ) ρ k from
        funext fun l => tr _ _ hζ (Hd_iA _)] at a1
      exact a1.symm) hg
    intro i
    have k2 : τ ((e *ᵥ u) i) = X ^ 2 * (e.map τ *ᵥ g) i := by
      rw [mulVec_sub, sub_eq_zero, mulVec_smul] at k1
      refine (td _ _ (he i) uh).trans (Eq.trans ?_ (congrFun k1 i))
      show _ = (fun j => τ (e i j)) ⬝ᵥ _
      congr 1
      funext j
      rw [eu, (tO _ _ ((holomorphicSubring hc).add_mem (h3 j) ((holomorphicSubring hc).mul_mem (hC _) (h2 j)))
        ((holomorphicSubring hc).mul_mem (hC _) (h1 j))).1, (tO _ _ (h3 j) ((holomorphicSubring hc).mul_mem (hC _) (h2 j))).1,
        (tO _ _ (hC _) (h2 j)).2, (tO _ _ (hC _) (h1 j)).2, tC, tC]
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_neg, ← c3, ← c2]
      ring
    refine ⟨by rw [← tv, k2]; simp, fun g' hg' eg => ?_⟩
    rw [eg, (tO _ _ (hol_X hc.zero) hg').2, tX, pow_two, mul_assoc] at k2
    rw [← tv, mul_left_cancel₀ X_ne_zero k2]
    simp
  choose g1 hg1 eg1 using fun i => hdiv _ (euh i) fun ψ hψ => (key ψ hψ i).1
  choose g2 hg2 eg2 using fun i => hdiv _ (hg1 i) fun ψ hψ => (key ψ hψ i).2 _ (hg1 i) (eg1 i)
  refine ⟨g2, hg2, ?_⟩
  rw [ev] at e1
  rw [e1] at e2
  rw [e2] at e3
  rw [← e3, ← e2, ← e1, ← mulVec_smul, ← mulVec_smul, ← mulVec_sub, ← mulVec_add]
  funext i
  rw [← hu, eg1, eg2, Pi.smul_apply, smul_eq_mul]
  ring

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
