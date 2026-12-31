import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainAction.Action
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.MagnusExpansion.Density

namespace AbsoluteGrothendieck.WeightTowerSplitting.Real
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def generatorEquivProdFinTwo (g : ℕ) : ProPSurfaceGroupDuality.Gen g 0 ≃ Fin g × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) (Sum.elim (fun i => (i, 1)) Fin.elim0)
  invFun q := if q.2 = 0 then ProPSurfaceGroupDuality.ga q.1 else ProPSurfaceGroupDuality.gb q.1
  left_inv := by rintro (i | i | c); · simp
                 · simp
                 · exact c.elim0
  right_inv := by rintro ⟨i, j⟩; fin_cases j <;> simp

theorem re_free {G : Type} [Group G] [TopologicalSpace G] {V : Subgroup G} {n R : ℕ} {a : Fin n → V}
    (ha : FreeSys p V n a) (ε : Fin R ≃ Fin n) : IsFreeProPBasis p V R fun r => a (ε r) := by
  intro P _ _ hP α
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ha P hP fun i => α (ε.symm i)
  exact ⟨t, ⟨t1, fun r => by simp [t2]⟩, fun t' ht' => t3 t' ⟨ht'.1, fun i => by rw [← ht'.2]; simp⟩⟩

theorem re_surf {F : Type} [Group F] [TopologicalSpace F] {W : Subgroup F} {g : ℕ} {a b : Fin g → W}
    (hS : SurfSys p (⊤ : Subgroup W) g (fun i => ⟨a i, Subgroup.mem_top _⟩) fun i => ⟨b i, Subgroup.mem_top _⟩) :
    SurfSys p W g a b := by
  obtain ⟨h2, hrel, hU⟩ := hS
  refine ⟨h2, ?_, fun P _ _ hP α β hαβ => ?_⟩
  · have e := congrArg (⊤ : Subgroup W).subtype hrel
    rw [map_list_prod, List.map_ofFn, map_one] at e
    exact e
  · obtain ⟨t, ⟨ht, hta, htb⟩, hu⟩ := hU P hP α β hαβ
    have hc : Continuous (Subgroup.topEquiv (G := W)).symm := continuous_id.subtype_mk _
    refine ⟨t.comp (Subgroup.topEquiv (G := W)).symm.toMonoidHom, ⟨ht.comp_continuous hc, hta, htb⟩, ?_⟩
    rintro t' ⟨hs, hsa, hsb⟩
    have e := hu (t'.comp (⊤ : Subgroup W).subtype) ⟨hs.comp_continuous continuous_subtype_val, hsa, hsb⟩
    ext z
    rw [← e]
    rfl

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {W : Subgroup F} {g h : ℕ} {ab : F → Fin h → ℤ_[p]}
  {ψ : W →* (padicIntMvPowerSeries p h)ˣ}

theorem re_lift {H0 H1 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {ρ1 : H1 →* MulAut W} (h10 : H1 ≤ H0)
    (hres : ∀ (σ : H1) (v : W), ((ρ1 σ v : W) : F) = ρ ⟨σ, h10 σ.2⟩ v) {Ph : Type} [Group Ph] [TopologicalSpace Ph]
    [IsTopologicalGroup Ph] [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph] {gen : Fin g × Fin 2 → Ph}
    {pr : Ph →* W} {ρt : H1 →* MulAut Ph} {e : Multiplicative ℤ_[p] →* Ph} (hL : IsSpecialLift p ρ1 Ph g gen pr ρt e)
    {act : OpenInertiaAction p h} (hG : act.G ≤ H1) (hP : Pair p ρ W act ab) (hC : Chr p W ab ψ) :
    ∃ U : padicInertiaSubgroup p → Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (padicIntMvPowerSeries p h),
      IsContinuousMatrixCocycle p act U ∧
      (∀ σ ∈ act.G, auxiliaryActionDatum p act U σ (fun r => ProPSurfaceGroupDuality.rho (ψ ∘ fun j => pr (gen (generatorEquivProdFinTwo g j))) ((eG g).symm r)) =
        (MvPowerSeries.C (inertiaCyclotomicCharVal p σ) : padicIntMvPowerSeries p h) •
          fun r => ProPSurfaceGroupDuality.rho (ψ ∘ fun j => pr (gen (generatorEquivProdFinTwo g j))) ((eG g).symm r)) ∧
      ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ act.G → re_K (fun j => pr (gen (generatorEquivProdFinTwo g j))) ψ (ρ1 σ) (U σ) := by
  classical
  obtain ⟨hPP, hfree, hpr, hsurj, -, hker, hAt, hcomm, hec, he1, hlift⟩ := hL
  have hb := re_free hfree (((eG g).symm.trans (generatorEquivProdFinTwo g)).trans finProdFinEquiv)
  set b : Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → (⊤ : Subgroup Ph) :=
    fun r => SenOperatorDepthTwo.surfaceBasisTop gen ((((eG g).symm.trans (generatorEquivProdFinTwo g)).trans finProdFinEquiv) r) with hbdef
  have hbv : ∀ r, (b r : Ph) = gen (generatorEquivProdFinTwo g ((eG g).symm r)) := fun r => by simp [hbdef, SenOperatorDepthTwo.surfaceBasisTop]
  have hPt : Pair p ρt ⊤ act fun y => ab (pr y) := by
    refine ⟨hG, fun _ _ _ => by simp, fun i => ⟨?_, fun x _ y _ => ?_⟩, fun a => ?_, fun σ hσ v _ i => ?_⟩
    · exact ((hP.2.2.1 i).1.comp_continuous (continuous_subtype_val.comp hpr) fun y => (pr y).2).continuousOn
    · simp only [map_mul, Subgroup.coe_mul]
      exact (hP.2.2.1 i).2 _ (pr x).2 _ (pr y).2
    · obtain ⟨v, hv, hva⟩ := hP.2.2.2.1 a
      obtain ⟨y, hy⟩ := hsurj ⟨v, hv⟩
      exact ⟨y, trivial, by simp [hy, hva]⟩
    · simp only [hcomm, hres]
      exact hP.2.2.2.2 ⟨σ, h10 σ.2⟩ hσ _ (pr v).2 i
  obtain ⟨D, U, ⟨f1, f2, -, f4, f5⟩, hU⟩ := OpenGroupFoxCalculus.foxDerivationExists_holds p H1 Ph ρt hPP hAt ⊤ ⊤ isOpen_univ _ 0 b Fin.elim0
    ⟨le_rfl, hb, fun k => k.elim0, fun _ _ hy => (hy trivial).elim⟩ h act _ hPt fun _ _ _ => by simp
  change Ph → Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0)) → padicIntMvPowerSeries p h at D
  change padicInertiaSubgroup p → Matrix (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (Fin (Fintype.card (ProPSurfaceGroupDuality.Gen g 0))) (padicIntMvPowerSeries p h) at U
  have h1 : ∀ v y, D (v * y) = D v + (ψ (pr v) : padicIntMvPowerSeries p h) • D y := fun v y => by
    rw [hC.2.2]; exact f1 v trivial y trivial
  have h2 : ∀ r, D (b r) = Pi.single r 1 := f2
  have h5 : ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ act.G → ∀ y, D (ρt σ y) = auxiliaryActionDatum p act U σ (D y) :=
    fun σ hσ y => f5 σ hσ y trivial
  have hD : Continuous D := continuous_pi fun i => W71.Du.continuous_of_isLocallyConstant_mk_pow fun k =>
    (f4 k i).comp_continuous (f := fun y : Ph => (⟨y, trivial⟩ : (⊤ : Subgroup Ph))) (continuous_id.subtype_mk _)
  have hx : D (SenOperatorDepthTwo.w21_x gen) = fun r => ProPSurfaceGroupDuality.rho (ψ ∘ fun j => pr (gen (generatorEquivProdFinTwo g j))) ((eG g).symm r) := by
    funext r
    have e1 : SenOperatorDepthTwo.w21_x gen = ProPSurfaceGroupDuality.surfaceRelator₄ fun j => gen (generatorEquivProdFinTwo g j) := by
      simp [SenOperatorDepthTwo.w21_x, ProPSurfaceGroupDuality.surfaceRelator₄, List.ofFn_eq_map, generatorEquivProdFinTwo]
    rw [e1, crossedHom_relG_eq_fox (χ := ψ.comp pr) (f := fun y => D y r) (fun v w => by simp [h1])]
    unfold ProPSurfaceGroupDuality.rho
    congr 1
    funext j
    have := congrFun (h2 (eG g j)) r
    rw [hbv, Equiv.symm_apply_apply] at this
    simp only [Function.comp_apply, this, Pi.single_apply, Equiv.eq_symm_apply, eq_comm]
  refine ⟨U, hU, fun σ hσ => ?_, fun σ hσ R' _ _ _ _ θ hθ χ hχ φ hφ r => ?_⟩
  · have hx1 : pr (e (Multiplicative.ofAdd 1)) = 1 := by
      rw [he1]
      exact (hker _).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (Set.mem_singleton _)))
    obtain ⟨c1, c0⟩ := re_D_comm hpr hD h1 _ (fun v hv => (hker v).2 hv) (hlift ⟨σ, hG hσ⟩).2
    have e2 := h1 (ρt ⟨σ, hG hσ⟩ (SenOperatorDepthTwo.w21_x gen) * (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ)))⁻¹)
      (e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ)))
    rw [inv_mul_cancel_right, c0, c1, re_D_pow hpr hD h1 e hec hx1, he1, h5 _ hσ, hx] at e2
    simpa using e2
  · have := re_D_chain hpr (SenOperatorOnFunctions.MagnusCoordinates.dense_closure_freeProPBasis p hPP hb) hD h1 h2 θ hθ hχ hφ (ρt σ (b r))
    rw [hcomm, h5 σ hσ, h2, omv_eq_mulVec] at this
    simp only [hbv] at this
    rw [this]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 2
    simp [mulVec, dotProduct, Pi.single_apply, apply_ite (re_sub act σ)]

end
end AbsoluteGrothendieck.WeightTowerSplitting.Real
