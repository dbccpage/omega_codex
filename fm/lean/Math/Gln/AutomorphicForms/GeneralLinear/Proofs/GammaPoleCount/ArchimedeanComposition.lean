import Gln.AutomorphicForms.GeneralLinear.GammaPoleCount.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GammaFactors.ParameterSum
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.LocalZetaIntegrals.SelfDualComplex
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.Conclusions
import Gln.AutomorphicForms.GeneralLinear.AdditiveExponents.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanParameterComposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.Proofs₂.PoleCountAdditivity

theorem main : AdelicAnalysis.AdelesLocallyCompact → ArchimedeanParameters.TotallyRealArchimedeanIdentification → ArchimedeanParameters.QuadraticCMExtensionExists → ArchimedeanParameters.TotallyComplexArchimedeanIdentification → ArchimedeanParameters.ComplexPlaceParametersExist → ArchimedeanParameters.St_P → ArchimedeanParameters.St_th → ArchimedeanParameters.CMQuadraticCharacterExists → ArchimedeanConverse.CofinalWeakProductsExist → ArchimedeanConverse.ExponentsAtInfinityAdditive → ArchimedeanConverse.ThetaForRealParameters → AdditiveExponents.WeakProductExponentsAdd → TwistsAndConjugates.ConjugateFormExists → WhittakerExponentBound.TemperedWeakProductHasNoShifts → ConverseTheoremPreliminaries.SymmetricRealParameterUniqueness → ConverseTheoremPreliminaries.ParameterListTensorRules → GammaPoleCount.St_top → GammaPoleCount.RealParametersOfLiftsAndBaseChange := by
  intro adl arR Fi arC phC hP th eta wp adQ thP hS cj ns uR tf top h0 hA hL F _ _ _ hF
  have := adl F
  obtain ⟨A, hAr⟩ := arR F
  obtain ⟨K, iK, iN, iA, iTC, iCM, iG, h2⟩ := Fi F
  have := adl K
  obtain ⟨A', -⟩ := arC K
  obtain ⟨Φ, hΦ⟩ := phC K (InfinitePlace K) A' _ SelfDualMeasureComplex.sdC
  obtain ⟨π, P, hPP⟩ := hP h0 hA hL hS F K A A' volume _ Φ h2 SelfDualMeasureComplex.sdR SelfDualMeasureComplex.sdC (fun n τ e => (hAr n τ).2 e) hΦ
  obtain ⟨T, η, κ, o1, o2, o3⟩ := eta h0 hA hL F K A A' volume _ SelfDualMeasureComplex.sdR SelfDualMeasureComplex.sdC h2 fun n τ e => (hAr n τ).2 e
  have ad := fun τ => adQ F A P τ (fun n τ e => (hAr n τ).2 e) hPP.isl (hS F)
  have t := top F K A A' _ Φ π P T η κ ⟨⟨h0, hL⟩, h2, SelfDualMeasureComplex.sdC, hAr, hΦ, hPP, ad, thP F P hPP.p0 (th h0 hA hL F), o1, o2, o3⟩ hF
  have p0 := hPP.p0
  have sys : ∀ c : Form F, c.IsTemperedAtAlmostAllPlaces → ∃ (S : Finset (Pl F)) (a : Sys F), Par c S a ∧ ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1 := fun c hc => by
    have hf : {v | ¬ ∃ a, Sat v c.φ a ∧ ∀ z ∈ a, ‖z‖ = 1}.Finite := hc
    have : ∀ v, ∃ a, v ∉ hf.toFinset → Sat v c.φ a ∧ ∀ z ∈ a, ‖z‖ = 1 := fun v => by
      by_cases h : ∃ a, Sat v c.φ a ∧ ∀ z ∈ a, ‖z‖ = 1
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨0, fun h' => absurd (hf.mem_toFinset.2 h) h'⟩
    choose a ha using this
    exact ⟨_, a, fun v hv => (ha v hv).1, fun v hv => (ha v hv).2⟩
  have mir : ∀ c : Form F, Eigen c → ∀ τ, ∀ x ∈ P c τ, (x.1, -conj x.2) ∈ P c τ := fun c hc τ x hx => by
    rw [← (p0.re c τ hc).2.2.2.1]
    exact Multiset.mem_map_of_mem _ hx
  have key : ∀ (j : ℕ) (c : Form F), c.IsTemperedAtAlmostAllPlaces → ∀ τ, ∀ x ∈ P c τ, -(1 / 2) ^ j < x.2.re := by
    intro j
    induction j with
    | zero => exact fun c hc τ x hx => by have := t c hc τ x hx; rw [pow_zero]; linarith
    | succ j ih =>
      intro c hc τ x hx
      obtain ⟨S₀, a, ha, h1⟩ := sys c hc
      obtain ⟨S, hS', hp⟩ := wp h0 F S₀
      obtain ⟨d, hd⟩ := cj F c
      have pa : Par c S a := fun v hv => ha v fun h => hv (hS' h)
      have pd : Par d S fun v => (a v).map conj := fun v hv => hd v _ (pa v hv)
      have m1 : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1 := fun v hv => h1 v fun h => hv (hS' h)
      have m2 : ∀ v ∉ S, ∀ z ∈ (a v).map conj, ‖z‖ = 1 := fun v hv z hz => by
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
        rw [RCLike.norm_conj, m1 v hv y hy]
      have td : d.IsTemperedAtAlmostAllPlaces := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, pd v hv, m2 v hv⟩
      have e : P d τ = (P c τ).map fun x => -x := p0.dual c d τ (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, pa v hv, by
        rw [Multiset.map_congr rfl fun z hz => Complex.inv_eq_conj (m1 v hv z hz)]
        exact pd v hv⟩)
      obtain ⟨Y, hY⟩ := hp c d _ _ pa pd
      have x0 := ns F c d Y td (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, _, pa v hv, pd v hv, hY v hv⟩)
      have hb : ∀ v, ∃ b : Fin Y.r → Multiset ℂ, v ∉ S → (∀ i, Sat v (Y.f i).φ (b i)) ∧ ten (a v) ((a v).map conj) = ∑ i, b i := fun v => by
        by_cases hv : v ∈ S
        · exact ⟨0, fun h => absurd hv h⟩
        · obtain ⟨b, b1, b2⟩ := hY v hv
          exact ⟨b, fun _ => ⟨b1, by simpa [x0] using b2⟩⟩
      choose b hb using hb
      have eY : ∀ i, Par (Y.f i) S fun v => b v i := fun i v hv => (hb v hv).1 i
      have q4 : ∀ y ∈ P c τ, |y.2.re| < 1 / 4 := fun y hy => by
        have h1 := t c hc τ y hy
        have h2 := t c hc τ _ (mir c (eig pa) τ y hy)
        simp only [neg_re, conj_re] at h2
        exact abs_lt.2 ⟨by linarith, by linarith⟩
      have ex := uR _ _ (symmetric_bind (Finset.univ.val.map fun i => ((0 : ℝ), Y.f i, fun v => b v i)) _ fun y hy => by
          obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
          exact symmetric_realShift (syP p0 _ τ (eig (eY i))) _) ((tf.r (P c τ) (P d τ) 0).2.2.2.2.2.1 (syP p0 c τ (eig pa)) (syP p0 d τ (eig pd)))
        (ad τ S c d _ _ _ ⟨pa, pd, fun y hy => by
          obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
          exact eY i, fun v hv => by rw [(hb v hv).2, shiftedSatakeUnion, Multiset.bind_map]; simp; rfl⟩) fun y hy => by
        rcases Multiset.mem_add.1 hy with h | h
        · obtain ⟨w, hw, h⟩ := Multiset.mem_bind.1 h
          obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hw
          rw [GammaFactorParameterSum.realShift_zero] at h
          exact (p0.re _ τ (eig (eY i))).2.1 y h
        · obtain ⟨y1, h1, h⟩ := Multiset.mem_bind.1 h
          obtain ⟨y2, h2, rfl⟩ := Multiset.mem_map.1 h
          rw [e] at h2
          obtain ⟨y3, h3, rfl⟩ := Multiset.mem_map.1 h2
          have := abs_lt.1 (q4 y1 h1)
          have := abs_lt.1 (q4 y3 h3)
          simp only [Prod.snd_add, Prod.snd_neg, add_re, neg_re]
          exact abs_lt.2 ⟨by linarith, by linarith⟩
      have hm : x + -(x.1, -conj x.2) ∈ tR (P c τ) (P d τ) := Multiset.mem_bind.2 ⟨x, hx, Multiset.mem_map_of_mem _ (e ▸ Multiset.mem_map_of_mem _ (mir c (eig pa) τ x hx))⟩
      rw [← ex] at hm
      obtain ⟨w, hw, h⟩ := Multiset.mem_bind.1 hm
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hw
      rw [GammaFactorParameterSum.realShift_zero] at h
      have := ih (Y.f i) (S.eventually_cofinite_notMem.mono fun v hv => ⟨_, eY i v hv, fun z hz => by
        have : z ∈ ten (a v) ((a v).map conj) := (hb v hv).2 ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, hz⟩
        obtain ⟨z1, h1, h⟩ := Multiset.mem_bind.1 this
        obtain ⟨z2, h2, rfl⟩ := Multiset.mem_map.1 h
        rw [norm_mul, m1 v hv z1 h1, m2 v hv z2 h2, one_mul]⟩) τ _ h
      simp only [Prod.snd_add, Prod.snd_neg, add_re, neg_neg, conj_re] at this
      rw [pow_succ]
      linarith
  have ge : ∀ c : Form F, c.IsTemperedAtAlmostAllPlaces → ∀ τ, ∀ x ∈ P c τ, 0 ≤ x.2.re := fun c hc τ x hx => by
    by_contra h
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (neg_pos.2 (not_le.1 h)) (by norm_num : (1 / 2 : ℝ) < 1)
    linarith [key j c hc τ x hx]
  intro f hf τ
  obtain ⟨S, a, ha, -⟩ := sys f hf
  obtain ⟨g, hg, h⟩ := p0.vec f S a ha
  obtain ⟨l, hl⟩ := h τ
  have hs : Same f g := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, ha v hv, hg v hv⟩
  refine ⟨g, l, hs, hl, fun z hz => ?_⟩
  rw [(p0.re g τ (eig hg)).2.2.2.2 l hl, ← p0.same f g hs] at hz
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
  have h1 := ge f hf τ x hx
  have h2 := ge f hf τ _ (mir f (eig ha) τ x hx)
  simp only [neg_re, conj_re] at h2
  exact ⟨x.1, by simp only [add_re, div_ofNat_re, intCast_re]; linarith⟩

end GeneralLinearForms.Proofs₂.ArchimedeanParameterComposition
