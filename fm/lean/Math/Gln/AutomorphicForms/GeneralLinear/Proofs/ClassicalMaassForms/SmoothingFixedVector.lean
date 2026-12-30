import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassicalMaassForms.SmoothingInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FixedVectorSmoothing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassicalMaassForms
open GeneralLinearForms.GodementJacquet.RealConvolutionCuspidal (cw Cnv_cw_of_Cpt continuous_cw₃ Cu_cw_of_Cu Sat_cw_of_Sat e_eq)
open GeneralLinearForms.GodementJacquet.BumpConvolutionApproximation (rot bound lim)

theorem main : ConverseTheoremPreliminaries.St_base → AdelicAnalysis.St_cmp → AdelicAnalysis.St_cusp → SymmetricFunctions.St_cos → GodementJacquet.St_ht → GodementJacquet.St_lcR → GodementJacquet.ZetaIntegrandIntegrable → GodementJacquet.St_lin → GodementJacquet.RealPlaceAdelicEmbedding → GodementJacquet.RealConvolutionSmoothing → GodementJacquet.ExistsBumpNearIdentityMatrix → GodementJacquet.RealConvolutionSobolevSmoothing → ClassicalMaassForms.SmoothingAtRealPlace := by
  intro hb _ hcusp _ _ hlc _ hlin hglR hsm1 hbmp _ k _ _ _ _ τ e g v hCl hrot
  obtain ⟨hv, hsame, M, hMd, hlev⟩ := hCl
  have hL := hlc.2
  obtain ⟨e₀, ι, hι, hG⟩ := hglR k τ
  have hjm : (emb ι : GL (Fin g.n) ℝ →* G k g.n) = infinitePlaceEmbedding _ e := by rw [e_eq e e₀]; exact (hι g.n).1
  have hj : Continuous (infinitePlaceEmbedding _ e : GL (Fin g.n) ℝ →* G k g.n) := hjm ▸ (hG.hm g.n).1
  have hcm0 : ∀ (y : G k g.n), GeneralLinearGroup.map (grA τ) y = 1 → ∀ x, y * infinitePlaceEmbedding _ e x = infinitePlaceEmbedding _ e x * y := by
    intro y hy x
    rw [← hjm]
    exact (hG.pr.2 g.n x).2.2.2 _ hy
  have hcm : ∀ (u : Pl k) (x : GL (Fin g.n) (u.adicCompletion k)) (y : GL (Fin g.n) ℝ),
      finitePlaceEmbedding u x * infinitePlaceEmbedding _ e y = infinitePlaceEmbedding _ e y * finitePlaceEmbedding u x :=
    fun u x y => hcm0 _ (hG.off g.n u (Finset.notMem_empty u) x) y
  choose β hc hs h0 h1 hsup hinv using fun i : ℕ => hbmp g.n (1 / ((i : ℝ) + 1)) (by positivity)
  have hsm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun x => (β i x : ℂ)) := fun i => Complex.ofRealCLM.contDiff.comp (hs i)
  obtain ⟨g0, hg0⟩ := Function.ne_iff.mp hv.ne
  have hlim := lim (fun y => v (g0 * infinitePlaceEmbedding _ e y)) (hv.cont.comp (continuous_const.mul hj)) β hc h0 h1 hsup
  simp only [map_one, mul_one] at hlim
  obtain ⟨i, hi⟩ := (hlim.eventually_ne hg0).exists
  set v' := cw (infinitePlaceEmbedding _ e) (fun x => (β i x : ℂ)) v with hv'
  have hcnv : Cnv volume (infinitePlaceEmbedding _ e) (fun x => (β i x : ℂ)) v v' := Cnv_cw_of_Cpt _ _ (hc i) v
  have hsat : ∀ u b, Sat u v b → Sat u v' b := fun u b h => Sat_cw_of_Sat hb hj (hc i) hv.cont u (hcm u) b h
  obtain ⟨B, hB⟩ := hv.bdd
  have hcf : IsCuspForm v' := by
    refine (hcusp k g.n v').2 (continuous_cw₃ hj (hc i) hv.cont) (Cu_cw_of_Cu hb hj (hc i) hv.cont ((hcusp k g.n v).1 hv)) ?_ ⟨B, fun x => ?_⟩ ?_
    · intro z
      obtain ⟨c, hcz⟩ := hv.cen z
      exact ⟨c, fun x => cw_mul_left_equivariant hcz x⟩
    · rw [hcnv x]
      exact bound _ B (fun y => hB _) (β i) (hc i) (h0 i) (h1 i)
    · intro h
      apply hi
      rw [← hcnv g0, h]
  refine ⟨v', ⟨hcf, ?_, M, hMd, ?_⟩, rot hlin hL _ v v' (β i) (hinv i) hrot hcnv,
    (hsm1 k g.n τ e v v' _ hv.cont (hc i) (hsm i) hcnv).1.1, hsat⟩
  · exact hsame.mono fun u ⟨a, h1, h2⟩ => ⟨a, h1, hsat u a h2⟩
  · intro y x hy
    exact cw_mul_right_invariant (hcm0 y (map_grA_eq_one_of_ginf_eq_one τ y (ginf_eq_one_of_near M y hy))) (fun x => hlev y x hy) x

end GeneralLinearForms.Proofs₂.FixedVectorSmoothing
