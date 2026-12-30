import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralFubini.LocallyConstantFamily
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.OrbitColumnExchange
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem test_tr (Q : QL G) {n r c : ℕ} (hc : r ≤ c) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) (z : Fin r → Q.x.K) : Q.Test ω (Q.trS (Q.nUp n r c z) Φ) := by
  have h := ArtinGaloisProofs.TestFunctionAverage.test_weightedAverage_inert Q hc hΦ (isCompact_singleton (x := z)) (measurableSet_singleton z) (fun _ => 1)
    (Measure.dirac z)
  unfold QL.trS
  simpa using h

theorem tr_lc (Q : QL G) {n r c : ℕ} (hc : r ≤ c) {ω : Q.x.Kˣ →* ℂˣ} {Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ}
    (hΦ : Q.Test ω Φ) : IsLocallyConstant fun z : Fin r → Q.x.K => Q.trS (Q.nUp n r c z) Φ := by
  obtain ⟨V, hV, hinv⟩ := hΦ.2.1
  have hN : ∀ z i j, Q.nUp n r c z i j = if i = j then 1 else if h : j.val = c ∧ i.val < r then z ⟨i.val, h.2⟩ else 0 :=
    fun _ _ _ => rfl
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun z0 => ?_
  have ht : Tendsto (fun z => Q.nUp n r c (z - z0)) (𝓝 z0) (𝓝 1) := by
    have := ((ArtinGaloisProofs.TestFunctionAverage.continuous_columnUnipotent₆ _ hN).comp (continuous_id.sub (continuous_const (y := z0)))).tendsto z0
    simpa [Function.comp_def, ArtinGaloisProofs.TestFunctionAverage.columnUnipotent_zero₃ _ hN] using this
  filter_upwards [ht hV] with z hz
  funext s
  show Φ (Q.act s _) = Φ (Q.act s _)
  rw [← add_sub_cancel z0 z, ← ArtinGaloisProofs.TestFunctionAverage.columnUnipotent_mul₂ hc _ hN, ArtinGaloisProofs.RightInvarianceSupport.act_mul, hinv _ _ hz]

theorem main (hG : WGaugeUSt) : InertLatticeAverageFubini (F := F) (k := k) := by
  intro G m r' hmr Q _ _
  obtain ⟨K₀, hK⟩ := conv Q (n := m + 1) hmr (2 * (r' + 1))
  refine ⟨(K₀ : ℝ) + ((m : ℝ) + 1) + 1, fun ω Φ hΦ σ' hgen hexp W' hW L s hs => ?_⟩
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have hcont : Continuous (Q.Dx.ψ⁻¹ : AddChar Q.x.K Circle) := by
    rw [show ⇑(Q.Dx.ψ⁻¹) = Q.Dx.ψ ∘ Neg.neg from funext fun a => AddChar.inv_apply _ a]
    exact Q.Dx.cont.comp continuous_neg
  have hA : GaugeA Q.Dx W' ((Q.x.q : ℝ) ^ (2 * (r' + 1))) :=
    hG Q.x Q.Dx (r' + 1) σ' Q.Dx.ψ⁻¹ hcont (inv_ne_one.2 Q.Dx.ne) hgen hexp W' hW
  set z₀ : ℂ := s - (((m + 1 : ℕ) : ℂ) - ((r' + 1 : ℕ) : ℂ) - 1) / 2 with hz₀
  have hre : (K₀ : ℝ) < z₀.re := by
    have e : z₀.re = s.re - (((m + 1 : ℕ) : ℝ) - ((r' + 1 : ℕ) : ℝ) - 1) / 2 := by simp [hz₀]
    rw [e]
    push_cast
    have h1 : (0 : ℝ) ≤ r' := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  obtain ⟨S, c, hS, hc⟩ := split (Measure.pi fun _ : Fin (r' + 1) => Q.Dx.dx)
    (ArtinGaloisProofs.TestFunctionAverage.box_cpt (r' + 1) ((Q.x.q : ℝ) ^ L)) (ArtinGaloisProofs.TestFunctionAverage.box_meas (r' + 1) ((Q.x.q : ℝ) ^ L))
    (tr_lc Q (n := m + 1) (c := r' + 1) le_rfl hΦ)
    (φ := fun z => (Q.Dx.ψ (-(z (Fin.last r'))) : ℂ))
    (continuous_subtype_val.comp (Q.Dx.cont.comp (continuous_apply _).neg)) (fun z => (Circle.norm_coe _).le)
  have hf : ∀ f ∈ S, Q.Test ω f := fun f hf => by
    obtain ⟨z, rfl⟩ := hS f hf
    exact test_tr Q le_rfl hΦ z
  have hL : Q.TwistedColumnLatticeAverage (m + 1) r' L Φ = fun t => ∑ f ∈ S, c f * f t := funext fun t => hc fun f => f t
  have hR := hc fun f => Q.OrbitalZetaIntegral (m + 1) (r' + 1) f W' s
  rw [hL]
  refine Eq.trans ?_ (hR.symm.trans ?_)
  · exact iwasawaIntegral_finset_sum Q (m := m + 1) hmr S c (fun f => f) hf hW z₀ fun f hf' => hK hA (hf f hf') z₀ hre
  · exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)

end ArtinGaloisProofs.OrbitColumnExchange

theorem ArtinGalois.EllipticWhittakerLocal.inertLatticeFubiniOfGauge_holds : ArtinGalois.EllipticWhittakerLocal.InertLatticeFubiniOfGauge := by
  unfold ArtinGalois.EllipticWhittakerLocal.InertLatticeFubiniOfGauge
  intros
  apply ArtinGaloisProofs.OrbitColumnExchange.main
  assumption

end
