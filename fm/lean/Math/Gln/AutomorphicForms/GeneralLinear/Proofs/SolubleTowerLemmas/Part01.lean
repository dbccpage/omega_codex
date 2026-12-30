import Gln.AutomorphicForms.GeneralLinear.Proofs.ProductsFromTransfers.TensorSingleton
import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.TwistedLiftPoleOrders
open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical
noncomputable section
namespace GeneralLinearForms.Proofs₂.TwistedLiftPoleOrdersProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.GodementJacquet GeneralLinearForms.WeakTransferTowers GeneralLinearForms.ProductsFromTransfers GeneralLinearForms.SolubleTowerLemmas GeneralLinearForms.Proofs₂.WeakTransferResidueCardinality GeneralLinearForms.Proofs₂.TensorSingleton

theorem coreC (hqP : ArchimedeanConverse.InducedParameterProjectionFormula) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (u : Pl F) (S' : Finset (Pl E)) (hS' : ∀ w : Pl E, w ∈ S' ↔ w.under (𝓞 F) = u) (a : Multiset ℂ) (c : Pl E → ℂ) {r : ℕ}
    (b : Fin r → Pl E → Multiset ℂ)
    (h : ∀ w : Pl E, w.under (𝓞 F) = u → ten (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) {c w} = ∑ j, b j w) :
    ∑ j, ind F (b j) u = ten a (ind F (fun w : Pl E => ({c w} : Multiset ℂ)) u) := by
  have hs : {w : Pl E | w.under (𝓞 F) = u} = ↑S' := by ext w; simp [hS']
  rw [hqP F E (fun _ => a) (fun w => {c w}) u]
  unfold ind
  simp only [hs, finsum_mem_coe_finset]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [h w ((hS' w).1 hw), sum_bind]

theorem main : NumberFieldPlaces.St_up → SatakeUniqueness.SatakeParametersUnique₂ → ArchimedeanConverse.InducedParameterProjectionFormula → WeakTransferTowers.EqualIsobaricSumsPoleOrders → TwistedLiftInductionPoleOrders := by
  intro hup hsat hqP hsm F E _ _ _ _ _ _ _ v f D g₁ μ c Y Z W oZ oW hL hU hμ hg hY0 hZ hW gZ gW z hz
  obtain ⟨b0, hb0, hY⟩ := hY0
  choose bj hbj hZj using hZ
  have key := hsm F v (Σ j, Fin (Z j).r) (Σ m, Fin (W m).r) (fun p => (Z p.1).f p.2) (fun p => (Z p.1).x p.2)
    (fun p => (W p.1).f p.2) (fun p => (W p.1).x p.2 + Y.x p.1) (fun p => oZ p.1 p.2) (fun p => oW p.1 p.2) ?_
    (fun p => gZ _ _) (fun p => gW _ _) z hz
  · rw [Fintype.sum_sigma, Fintype.sum_sigma] at key
    rw [key]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    rw [Real.rpow_add (q_pos v)]; push_cast; congr 1; ring
  · filter_upwards [up F E _ hL, up F E _ hb0, hY, eventually_all.2 (fun j => up F E _ (hbj j)),
      eventually_all.2 hZj, eventually_all.2 hW] with u uL ub0 uY ubj uZ uW
    obtain ⟨w0, hw0⟩ := (hup F E).2.1 u
    obtain ⟨S', hS'⟩ := (hup F E).1 {u}
    have hS : ∀ w : Pl E, w ∈ S' ↔ w.under (𝓞 F) = u := fun w => by rw [hS' w, Finset.mem_singleton]
    obtain ⟨a, ha, -⟩ := uL w0 hw0
    rw [hw0] at ha
    have hA : ∀ w : Pl E, w.under (𝓞 F) = u →
        ten (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F))) {c w} = ∑ j, bj j w := by
      intro w hw
      obtain ⟨a', ha', d, hd, he⟩ := uL w hw
      rw [hw] at ha'
      have he' : a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = ∑ j, d j := by
        rw [hsat F f u a a' ha ha', he]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hU j]
        simp
      rw [ten_singleton_eq_map_mul, he', sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact hsat E (g₁ j) w _ _ (hg j w _ (hd j)) (ubj j w hw)
    obtain ⟨y, hy, hyE⟩ := uY
    have hyE' : ind F (fun w : Pl E => ({c w} : Multiset ℂ)) u = ∑ m, (y m).map fun z : ℂ => z * (q u ^ (-Y.x m) : ℝ) := by
      rw [← hyE]
      unfold ind
      refine finsum_mem_congr rfl fun w hw => ?_
      rw [hsat E μ w _ _ (ub0 w hw) (hμ w)]
    have uZ' : ∀ j, ∃ b : Fin (Z j).r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat u ((Z j).f i).φ (b i)) ∧
      ind F (bj j) u = ∑ i, (b i).map fun z : ℂ => z * (q u ^ (-(Z j).x i) : ℝ) := uZ
    have uW' : ∀ m, ∃ b : Fin (W m).r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat u ((W m).f i).φ (b i)) ∧
        ten (y m) a = ∑ i, (b i).map fun z : ℂ => z * (q u ^ (-(W m).x i) : ℝ) := by
      intro m
      obtain ⟨a1, a2, h1, h2, h3⟩ := uW m
      rw [hsat F (Y.f m) u _ _ (hy m) h1, hsat F f u _ _ ha h2]
      exact h3
    choose β hβ hβE using uZ'
    choose γ hγ hγE using uW'
    refine ⟨fun p => β p.1 p.2, fun p => γ p.1 p.2, fun p => hβ _ _, fun p => hγ _ _, ?_⟩
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    have e1 := coreC hqP F E u S' hS a c bj hA
    have e2 := rhs y (fun m => ((q u ^ (-Y.x m) : ℝ) : ℂ)) (fun m => (W m).r) γ
      (fun m i => ((q u ^ (-(W m).x i) : ℝ) : ℂ)) a hγE
    rw [hyE', ← e2] at e1
    simp only [hβE] at e1
    rw [e1]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
    rw [neg_add, Real.rpow_add (q_pos u)]; push_cast; rfl
end GeneralLinearForms.Proofs₂.TwistedLiftPoleOrdersProof
