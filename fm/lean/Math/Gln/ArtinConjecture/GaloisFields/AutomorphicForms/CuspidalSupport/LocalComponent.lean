import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalSupport.GlobalToLocal
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionModule
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis
open LocalCorrespondence (lf)

section
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem lev_nhds (v : RamanujanSelberg.Pl k) (L : ℕ) (hL : 0 < L) (φ : RamanujanSelberg.G k r → ℂ) (h : Lev L φ) :
    ∀ᶠ j in 𝓝 (1 : AutomorphicComparison.GLv (Fin r) v), ∀ g, φ (g * RamanujanSelberg.finitePlaceEmbedding v j) = φ g := by
  have hγ : Valued.v ((L : v.adicCompletion k)) ≠ 0 := by
    intro h0
    have : ((L : v.adicCompletion k)) = 0 := (Valuation.zero_iff _).1 h0
    exact (Nat.cast_ne_zero.2 hL.ne') this
  have c : ∀ a b, ∀ᶠ j : AutomorphicComparison.GLv (Fin r) v in 𝓝 1,
      Valued.v ((j.val - 1) a b) ≤ Valued.v ((L : v.adicCompletion k)) := by
    intro a b
    have hc : Continuous fun j : AutomorphicComparison.GLv (Fin r) v => (j.val - 1) a b :=
      (SymplecticTransfer.gl_entry_cont a b).sub continuous_const
    have h0 : (fun j : AutomorphicComparison.GLv (Fin r) v => (j.val - 1) a b) 1 = 0 := by simp
    have hn : {y : v.adicCompletion k | Valued.v y ≤ Valued.v ((L : v.adicCompletion k))} ∈
        𝓝 ((fun j : AutomorphicComparison.GLv (Fin r) v => (j.val - 1) a b) 1) := by
      rw [h0]
      have hL' : ((L : v.adicCompletion k)) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
      have hr : Valued.v.restrict ((L : v.adicCompletion k)) ≠ 0 := (Valuation.ne_zero_iff _).2 hL'
      have ho := Valued.isOpen_closedBall (v.adicCompletion k) hr
      have e2 : {y : v.adicCompletion k | Valued.v.restrict y ≤ Valued.v.restrict ((L : v.adicCompletion k))} =
          {y | Valued.v y ≤ Valued.v ((L : v.adicCompletion k))} := by
        ext y; exact Valuation.restrict_le_iff _
      rw [e2] at ho
      exact ho.mem_nhds (by simp)
    exact hc.continuousAt.preimage_mem_nhds hn
  filter_upwards [SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem (SymplecticTransfer.IntegralGLSubgroup v (Fin r))),
    eventually_all.2 fun a => eventually_all.2 (c a)] with j hj hv g
  refine h _ (ArtinGaloisProofs.EigenfunctionModule₂.jFin_fst v j) (fun w => ?_) g
  by_cases hw : w = v
  · subst hw
    rw [ArtinGaloisProofs.EigenfunctionModule₂.cpt_jFin_same]
    exact ⟨by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hj, hv⟩
  · rw [ArtinGaloisProofs.EigenfunctionModule₂.cpt_jFin_ne _ _ hw]
    exact ⟨one_mem _, fun a b => by simp⟩
end
end ArtinGaloisProofs.EigenfunctionModule

namespace ArtinGalois.AutomorphicHeckeAnalysis
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
open LocalCorrespondence (lf)
open UnitaryConverseTheorem (leviLocalToNormOne)
open UnitaryConverseTheorem.B (keyQ inParabolicWithLeviPart_localEmbedding mul_localEmbedding_comm_of_component_eq_one localLeviHom open_of logDet_localEmbedding₂ det_s r_cont sL r_s)
open AutomorphicRepresentationsGL (finitePlaceEmbeddingGL tG)
open LocalHarmonicAnalysis.NumberFieldFlath (isLocalProductRight_finitePlace cA)
set_option maxHeartbeats 800000 in
theorem globalToLocalNonvanishing_holds : GlobalToLocalNonvanishing := by
  intro hIn hFO hSubgroupTreeOfCharts hSat k _ _ r Z hr Sg x f e t V l ρ R H H' sz v he hG hE hf hD hHV hHV' hexp ψ hψ hne
  obtain ⟨ht, hx, hfV, hMU, hcl, hmin⟩ := hD
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
  obtain ⟨⟨b, hb⟩, g₀, rfl⟩ := (isLocalProductRight_finitePlace v).surj a
  let Fm : (RamanujanSelberg.G k r → ℂ) → AutomorphicComparison.GLv (Fin r) v → R.B.E := fun φ g =>
    H' (LinearMap.funLeft ℂ ℂ e.symm φ) (b * finitePlaceEmbeddingGL v g)
  have hmV : ∀ φ ∈ V, LinearMap.funLeft ℂ ℂ e.symm φ ∈ V.map (LinearMap.funLeft ℂ ℂ e.symm) :=
    fun φ hφ => Submodule.mem_map_of_mem hφ
  have key : ∀ φ ∈ V, ∀ (m : ∀ i, GL (Fin (l.m i)) (AdelicSymplecticBasics.Fv k v)) p g, l.β.HasLeviComponent (fun i => l.r _ i (m i)) p →
      Fm φ (p * g) = Complex.exp (∑ i, sz i * tG (finitePlaceEmbeddingGL v (m i))) • R.B.ρ (leviLocalToNormOne l v m) (Fm φ g) := by
    intro φ hφ m p g hp
    obtain ⟨p', hp', e1⟩ := keyQ (inParabolicWithLeviPart_localEmbedding hp)
    have eqv := (hHV'.2 _ (hmV φ hφ)).2.1
    show H' _ (b * finitePlaceEmbeddingGL v (p * g)) = _
    have hc : b * finitePlaceEmbeddingGL v p = finitePlaceEmbeddingGL v p * b := mul_localEmbedding_comm_of_component_eq_one (MonoidHom.mem_ker.1 hb) p
    have e2 : b * finitePlaceEmbeddingGL v (p * g) = p' * (UnitaryConverseTheorem.B.SplitCentreHom k l (.ofAdd fun i => tG (finitePlaceEmbeddingGL v (m i))) * (b * finitePlaceEmbeddingGL v g)) :=
      calc b * finitePlaceEmbeddingGL v (p * g) = b * (finitePlaceEmbeddingGL v p * finitePlaceEmbeddingGL v g) := by rw [map_mul]
        _ = (b * finitePlaceEmbeddingGL v p) * finitePlaceEmbeddingGL v g := (mul_assoc _ _ _).symm
        _ = (finitePlaceEmbeddingGL v p * b) * finitePlaceEmbeddingGL v g := by rw [hc]
        _ = finitePlaceEmbeddingGL v p * (b * finitePlaceEmbeddingGL v g) := mul_assoc _ _ _
        _ = (p' * UnitaryConverseTheorem.B.SplitCentreHom k l (.ofAdd fun i => tG (finitePlaceEmbeddingGL v (m i)))) * (b * finitePlaceEmbeddingGL v g) := by rw [e1]
        _ = p' * (UnitaryConverseTheorem.B.SplitCentreHom k l (.ofAdd fun i => tG (finitePlaceEmbeddingGL v (m i))) * (b * finitePlaceEmbeddingGL v g)) := mul_assoc _ _ _
    have e3 := hexp _ (hmV φ hφ) (fun i => tG (finitePlaceEmbeddingGL v (m i))) (b * finitePlaceEmbeddingGL v g)
    exact (congrArg (H' (LinearMap.funLeft ℂ ℂ e.symm φ)) e2).trans ((eqv _ _ _ hp').trans
      ((congrArg (R.B.ρ _) e3).trans (map_smul _ _ _)))
  have eqv2 : ∀ φ ∈ V, ∀ (h : AutomorphicComparison.GLv (Fin r) v) g, Fm (fun a => φ (a * RamanujanSelberg.finitePlaceEmbedding v h)) g = Fm φ (g * h) := by
    intro φ hφ h g
    show H' _ _ = H' _ _
    rw [ArtinGaloisProofs.EigenfunctionModule.funLeft_rightTranslate, RamanujanSelberg.AdelicModelIsomorphism.e_fin he v h, (hHV'.2 _ (hmV φ hφ)).2.2.1]
    simp [SymplecticTransfer.rt, map_mul, mul_assoc]
  have sm : ∀ φ ∈ V, SymplecticTransfer.FSmooth (Fm φ) := fun φ hφ => by
    obtain ⟨L, hL, hLev⟩ := (hcl φ hφ).1.2.2.1
    refine SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ?_
    filter_upwards [ArtinGaloisProofs.EigenfunctionModule.lev_nhds v L hL φ hLev] with j hj
    funext g
    rw [SymplecticTransfer.rightTranslate_apply₂, ← eqv2 φ hφ j g]
    congr 1
    funext a
    exact hj a
  have lsm : ∀ φ ∈ V, ∀ g, IsOpen {m | R.B.ρ (leviLocalToNormOne l v m) (Fm φ g) = Fm φ g} := fun φ hφ g => by
    refine open_of R.B (localLeviHom l v) ?_
    have c1 : IsLocallyConstant fun m : ∀ i, GL (Fin (l.m i)) (AdelicSymplecticBasics.Fv k v) =>
        Fm φ (l.β.levi (fun i => l.r _ i (m i)) * g) := (sm φ hφ).isLocallyConstant.comp_continuous
      ((SymplecticTransfer.HeckeIntegralRelation.levi_cont'.comp (continuous_pi fun i => (r_cont i).comp (continuous_apply i))).mul continuous_const)
    filter_upwards [c1.eventually_eq 1, eventually_all.2 fun i => (continuous_apply i).continuousAt.preimage_mem_nhds
      (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (SymplecticTransfer.IntegralGLSubgroup v (Fin (l.m i))).one_mem)] with m h1 h2
    rw [key φ hφ m _ g (SymplecticTransfer.Blocks.hasLeviComponent_levi _), key φ hφ 1 _ g (SymplecticTransfer.Blocks.hasLeviComponent_levi _),
      show leviLocalToNormOne l v 1 = 1 from (localLeviHom l v).map_one, map_one] at h1
    have t : ∀ i, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin (l.m i)), tG (finitePlaceEmbeddingGL v k) = 0 := fun i k hk => LocalHarmonicAnalysis.NumberFieldFlath.tG_eq_zero_of_mem_KA (LocalHarmonicAnalysis.NumberFieldFlath.jF_mem_KA_of_integral hk)
    simp only [t _ _ (h2 _), Pi.one_apply, t _ _ (one_mem _)] at h1
    exact smul_right_injective _ (Complex.exp_ne_zero _) h1
  obtain ⟨q, hq, hqe⟩ := R.loc v (Fm ψ g₀) ha (lsm ψ hψ g₀)
  let T : (RamanujanSelberg.G k r → ℂ) →ₗ[ℂ] (AutomorphicComparison.GLv (Fin r) v → ⨂[ℂ] i, ((ρ i).loc v).Y) :=
    LinearMap.pi fun g => q ∘ₗ LinearMap.proj (b * finitePlaceEmbeddingGL v g) ∘ₗ H' ∘ₗ LinearMap.funLeft ℂ ℂ e.symm
  refine ⟨T, fun φ hφ => Submodule.subset_span ⟨(sm φ hφ).comp q, fun m p g hp => ?_⟩,
    fun φ hφ h => funext fun g => congrArg q (eqv2 φ hφ h g), Function.ne_iff.2 ⟨g₀, hq⟩⟩
  show q (Fm φ (p * g)) = _ • PiTensorProduct.map (fun i => ((ρ i).loc v).π (sL l _ i (m i))) (q (Fm φ g))
  rw [key φ hφ (fun i => sL l _ i (m i)) p g (by simpa only [r_s] using hp), map_smul, hqe _ _ (lsm φ hφ g)]
  congr 1
  simp only [Complex.exp_sum, zOf, sub_add_cancel]
  refine Finset.prod_congr rfl fun i _ => ?_
  have pos : 0 < ‖(m i).val.det‖ := norm_pos_iff.2 (m i).det_ne_zero
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast pos.ne'), ← Complex.ofReal_log pos.le, logDet_localEmbedding₂, det_s]
  congr 1
  push_cast
  ring

theorem cuspidalSupport_of_inducedEmbeds (hI : InducedEmbedsInLocalComponent) : ArtinGalois.ConditionalImplications.SecondClauseOfDerivativeCommutation := cuspidalSupport_of_globalToLocal globalToLocalNonvanishing_holds hI
end ArtinGalois.AutomorphicHeckeAnalysis
