import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.MaximalLeafSemisimplicity.AnnihilatingProducts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Assembly.LocalData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Abelianisation.Main

namespace AbsoluteGrothendieck.UniformWeights.LA
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface
  AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.TM.OpenSubgroupModule.Jet AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries
  Filter Topology
open AbsoluteGrothendieck.L0 (form chi shift dZ)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem liftMaximalLeafCycleJetsSemisimple_holds : LiftMaximalLeafCycleJetsSemisimple p := by
  classical
  intro X M m b w hJ hM ζ hζ k
  obtain ⟨hw0, hb, hw, -⟩ := hM
  obtain ⟨n, hn⟩ := constantCoeff_translate_groupElem_sub_one hζ
  have hAb := ((TM.OpenSubgroupModule.Abelianisation.ab_main (p := p)) X M.V M.V_open).2 M.h M.act M.ab M.pair M.full
  have hφ : ∀ i, leafCoordinate M b n i ∈ HomsOfWeight₂ p X.ρ (powDivisibleSubgroup₂ M n) (w i) := fun i =>
    phi_mem_Hw_of_form_mem_Hw M b n i ((hAb.1 _ _).1 (hw i).2)
  obtain ⟨H, hHo, hH0, hK, hsp⟩ := hJ (powDivisibleSubgroup₂ M n) (JetFunctionals.isOpen_divisibilitySubgroup p M.V_open M.ab M.pair.2.2.1 n) (m + 1)
    (leafCoordinate M b n) w (linearIndependent_leafCoordinate M b hb n) (fun i => ⟨(hw i).1, hφ i⟩) (k + 1)
  choose Hi hHio _ hE using hφ
  obtain ⟨K, hKo, hKG, W, h1, h2, h3⟩ := jet_theta_sub_smul_mem M.toDat hζ k (TM.OpenSubgroupModule.LocalDataAssembly₂.as_sen M)
  let G : Subgroup (padicInertiaSubgroup p) := (H ⊓ K) ⊓ ⨅ i, Hi i
  have hG : IsOpen (G : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact (hHo.inter hKo).inter (isOpen_iInter_of_finite hHio)
  let r : G → powDivisibleSubgroup₂ M n → powDivisibleSubgroup₂ M n := fun σ v =>
    ⟨X.ρ ⟨σ, hH0 σ.2.1.1⟩ v, (hK ⟨σ, hH0 σ.2.1.1⟩ σ.2.1.1 v).2 v.2⟩
  let Θ := senOperatorLinearMap₂ M.N (M.T.map (shift p ζ))
  obtain ⟨Z, hZ1, hZ2⟩ := exists_submodule_of_eigenfunctions Θ (torsionPointJetMap M.R ζ k) W G (relationJets M.toDat ζ k) (fun σ hσ => h2 σ hσ.1.2)
    (fun Q hQ => h3 Q G hG (inf_le_left.trans inf_le_right) hQ)
    (fun y : powDivisibleSubgroup₂ M n => torsionPointJetMap M.R ζ k (translatedVector hζ (M.D (surfaceGroupLiftSection p X y)))) r (fun σ y => by
      rw [h1 σ σ.2.1.2, ← map_sub, torsionPointJetMap_mem_relationJets_iff M.toDat hζ]
      have := derivation_action_sub_mem_relationSpanModOrder M hζ (k + 1) (hKG σ.2.1.2) ⟨y, y.2.1⟩
      rwa [acW, dif_pos ⟨hH0 σ.2.1.1, (r σ y).2.1⟩] at this)
    (PolynomialFunctionAlgebra p (leafCoordinate M b n)).toSubmodule (fun σ f hf =>
      AbsoluteGrothendieck.UniformWeights.Jet.map_comp_mem_polynomialFunctionAlgebra p (leafCoordinate M b n) (leafCoordinate M b n) (r σ) _ (fun i =>
        ⟨AbsoluteGrothendieck.UniformWeights.Jet.inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹ (cyclotomicCharPow p σ (w i)), fun v => by
          have := (hE i).2 ⟨σ, hH0 σ.2.1.1⟩ (Subgroup.mem_iInf.1 σ.2.2 i) v (r σ v).2
          refine (congrArg (AbsoluteGrothendieck.UniformWeights.Jet.inertiaRingHom p (σ : padicInertiaSubgroup p)⁻¹) this).trans ?_
          rw [map_mul, AbsoluteGrothendieck.UniformWeights.Jet.smul_eq_inertiaRingHom, AbsoluteGrothendieck.UniformWeights.Jet.inertiaRingHom_inv_apply]⟩) f hf)
  let L := lfb p M.toDat b w ζ
  let pr : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] (Fin M.R → PS m ℂ_[p]) :=
    { toFun := fun x s => leafRestriction M b (x s)
      map_add' := fun x y => funext fun s => onL_add _ _ _ _
      map_smul' := fun c x => funext fun s => leafRestriction_smul M b c (x s) }
  let Q1 := (KoszulLine.k1_S L (k + 1)).comap pr
  have hQ1 : ∀ x, torsionPointJetMap M.R ζ k x ∈ Q1.map (torsionPointJetMap M.R ζ k) → x ∈ Q1 := by
    rintro x ⟨y, hy, e⟩
    have h0 : torsionPointJetMap M.R ζ k (x - y) ∈ relationJets M.toDat ζ k := by rw [map_sub, e, sub_self]; exact zero_mem _
    have h4 : x - y ∈ Q1 := pi_mem_S_of_mem_Qs M b w ((torsionPointJetMap_mem_relationJets_iff M.toDat hζ k).1 h0)
    simpa using add_mem h4 hy
  obtain ⟨d, Λ, -, hΛ, -⟩ := exists_surjective_ker_eq_and_dual_span (Q1.map (torsionPointJetMap M.R ζ k))
  have hGd : ∀ i : Fin d, (LinearMap.proj i).comp Λ ∈ functionalsKilledByThetaProduct Θ (torsionPointJetMap M.R ζ k) Z := fun i => by
    have h4 : ∀ x ∈ Q1, ((LinearMap.proj i).comp Λ).comp (torsionPointJetMap M.R ζ k) x = (0 : ℂ_[p]) := fun x hx =>
      congrFun ((hΛ _).2 ⟨x, hx, rfl⟩) i
    refine hZ2 _ ?_ (Submodule.span_mono ?_ (hsp _ (isLeafJetFunctional_leafCoordinate M b hb w hζ hn h4)))
    · rintro _ ⟨x, hx, rfl⟩
      exact h4 x (pi_mem_S_of_mem_Qs M b w hx)
    · rintro f ⟨-, c, hc⟩
      exact ⟨c, fun σ => hc ⟨σ, hH0 σ.2.1.1⟩ σ.2.1.1⟩
  choose s hs using hGd
  have hT : M.toDat.Tan (RingHom.id _) (fun i a => form (b i) a) w := by
    refine ⟨fun _ => rfl, hw0, fun i => ⟨fun h0 => hb.ne_zero i (funext fun l => ?_), fun a => ?_, fun l => ?_⟩⟩
    · exact (form_single_one₅ (b i) l).symm.trans (congrFun h0 (Pi.single l 1))
    · simp only [form_single_one₅]; rfl
    · simp only [form_single_one₅]
      exact congrFun (M.sen _ _ (hw i).2) l
  have hρ : KoszulLine.k1_St L := fun c => by
    obtain ⟨μ, -, h⟩ := KoszulLine.torsionLeaf_relation_eigenvector M.toDat hT hζ c
    exact ⟨μ, funext h⟩
  let t := Finset.univ.biUnion s
  refine ⟨t.toList, t.nodup_toList, fun v hv => KoszulLine.k1_S_mono L (Nat.le_succ k) ?_⟩
  choose x _ hx using fun c => exists_le_order_sub_onL_mem hb 0 (v c) (fun _ h => absurd h (Nat.not_lt_zero _)) (k + 1)
  have hxZ : x ∈ Z := hZ1 x fun l hl hf =>
    functional_eq_zero_of_congr_cycle M b hb w hζ hn (l := l.comp (torsionPointJetMap M.R ζ k)) (fun y hy => hl _ ((torsionPointJetMap_mem_relationJets_iff M.toDat hζ k).2 hy)) hf v hv x hx
  have h5 : Polynomial.aeval Θ (KoszulLine.integerRootPolynomial ℂ_[p] t) x ∈ Q1 := hQ1 _ ((hΛ _).1 (funext fun i =>
    hs i t (Finset.subset_biUnion_of_mem s (Finset.mem_univ i)) x hxZ))
  have e1 := KoszulLine.aeval_integerRootPolynomial_toFinset Θ t.toList t.nodup_toList x
  have e2 := KoszulLine.k1_fold M.toDat (ζ := ζ) hT t.toList x
  have e3 : (fun (u : ℤ) y => SenOperatorOnVectors p M.N (M.T.map (shift p ζ)) y - (u : padicComplexPowerSeries p M.h) • y) =
      fun (u : ℤ) y => Θ y - (u : ℂ_[p]) • y := by
    funext u y
    rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]; rfl
  rw [Finset.toList_toFinset] at e1
  rw [e3, ← e1, ← KoszulLine.aeval_integerRootPolynomial_toFinset _ _ t.nodup_toList] at e2
  have h6 := KoszulLine.k1_aeval_mem (KoszulLine.k1_A L) _ (KoszulLine.k1_A_S L hρ (k + 1)) (KoszulLine.integerRootPolynomial ℂ_[p] t.toList.toFinset)
    (KoszulLine.k1_S_J L (x := v - pr x) hx)
  have h7 : Polynomial.aeval (KoszulLine.k1_A L) (KoszulLine.integerRootPolynomial ℂ_[p] t.toList.toFinset) (pr x) ∈ KoszulLine.k1_S L (k + 1) := by
    have h8 : pr _ ∈ KoszulLine.k1_S L (k + 1) := h5
    exact (e2 : pr _ = _) ▸ h8
  rw [← KoszulLine.aeval_integerRootPolynomial_toFinset _ _ t.nodup_toList]
  have := add_mem h6 h7
  rwa [← map_add, sub_add_cancel] at this

end
end AbsoluteGrothendieck.UniformWeights.LA
