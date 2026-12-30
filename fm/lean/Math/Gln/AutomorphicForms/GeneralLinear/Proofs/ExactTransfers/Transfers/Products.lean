import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Transfers.SatakeSystem
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Transfers.Part01

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExactTransfers_c2
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ExactTransfers

open GeneralLinearForms.Proofs₂.ExactTransfers_c16_a

theorem tensor_comm_products (a b : Multiset ℂ) : ten a b = ten b a := by
  unfold ten
  rw [Multiset.bind_map_comm]
  simp only [mul_comm]

theorem card_tensor₂ (a b : Multiset ℂ) : (ten a b).card = a.card * b.card := by
  unfold ten
  rw [Multiset.card_bind]
  simp [Function.comp_def]

theorem ht_mul {k : Type} [Field k] [NumberField k] (v : Pl k) (x y : ℂ) (h : ‖x‖ = 1) : ht v (x * y) = ht v y := by
  unfold ht
  rw [norm_mul, h, one_mul]

theorem main : AdelicAnalysis.AdelesLocallyCompact → NumberFieldPlaces.St_q1 → SatakeUniqueness.SatakeParametersUnique₂ → WhittakerRays.St_sph → WhittakerRays.St_half → RankinSelbergIntegrals.St_herm → SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → WhittakerExponentBound.TemperedWeakProductHasNoShifts → WhittakerRays.IwahoriExponentsMultiply → ExactTransfers.St_rep → ExactTransfers.St_fin → ExactTransfers.IsobaricParameterRules → ExactTransfers.St_hlP → ExactTransfers.St_c2 := by
  intro adl q1 sU sph half herm sphX ns supP rep fin hl hlP k _ _ hp ha hev
  have := adl k
  have : Infinite (Pl k) := (q1 k).2.1
  have key : ∀ g g' : Form k, Eigen g → Eigen g' → g.IsTemperedAtAlmostAllPlaces ∨ g'.IsTemperedAtAlmostAllPlaces → ∃ S : RealIsobaricSum k, S.rank = g.n * g'.n ∧ S.Unitary ∧
      (∀ v a a', Sat v g.φ a → Sat v g'.φ a' → S.HasIsobaricSatakeParameters v (a.bind fun z => a'.map (z * ·))) ∧ ∀ τ l l', RamanujanSelberg.HasInfinitesimalCharacter τ g.φ l → RamanujanSelberg.HasInfinitesimalCharacter τ g'.φ l' → S.HasIsobaricInfinitesimalCharacter τ (l.bind fun z => l'.map (z + ·)) := by
    intro g g' gE gE' hT
    obtain ⟨W, hW⟩ := hp g g' gE gE'
    have wU : W.Unitary := hT.elim (fun h => ns k g' g W h (hW.mono fun u ⟨a, b, h1, h2, h3⟩ => ⟨b, a, h2, h1, tensor_comm_products a b ▸ h3⟩)) fun h => ns k g g' W h hW
    obtain ⟨γ, hγ⟩ := sys g gE
    obtain ⟨γ', hγ'⟩ := sys g' gE'
    have h1 : ∀ᶠ v in cofinite, W.HasIsobaricSatakeParameters v (ProductsFromTransfers.tn γ γ' v) := by
      filter_upwards [hW, hγ, hγ'] with u ⟨a, b, h1, h2, h3⟩ h4 h5
      rw [sU k g u _ _ h1 h4, sU k g' u _ _ h2 h5] at h3
      exact h3
    obtain ⟨S, sR, sUn, sS, sI⟩ := fin k W (ProductsFromTransfers.tn γ γ') wU h1
    obtain ⟨L, hL, eL⟩ := (hl k).2.2.2.1 g γ hγ
    obtain ⟨L', hL', eL'⟩ := (hl k).2.2.2.1 g' γ' hγ'
    obtain ⟨M, hM, eM⟩ := hlP k hp γ γ' L L' hL hL'
    refine ⟨S, ?_, sUn, fun v a a' h h' => ?_, fun τ l l' h h' => ?_⟩
    · obtain ⟨u, a, b, h1, h2, h3⟩ := hW.exists
      rw [sR, ← ExactTransfers_c1F.card_sat W u _ h3, card_tensor₂, h1.1, h2.1]
    · obtain ⟨α, hα, rfl⟩ := sphX k v g a gE h
      obtain ⟨β, hβ, rfl⟩ := sphX k v g' a' gE' h'
      obtain ⟨δ, d1, d2⟩ := supP k v g g' W α β hW hα hβ
      refine sS v _ ⟨δ, d1, Eq.trans ?_ d2⟩ fun z hz => ?_
      · exact Finset.sum_congr rfl fun i _ => by rw [wU i, neg_zero, Real.rpow_zero, ofReal_one]; simp only [mul_one, Multiset.map_id']
      · obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
        rcases hT with t | t
        · rw [ht_mul v x y ((hev.1 g t).2.2.2.1 v _ h x hx)]
          exact hts adl sph half herm v g' gE' _ h' y hy
        · rw [mul_comm, ht_mul v y x ((hev.1 g' t).2.2.2.1 v _ h' y hy)]
          exact hts adl sph half herm v g gE _ h x hx
    · rw [eL τ l h, eL' τ l' h', ← eM ha τ]
      exact sI M hM τ
  refine ⟨fun f f' hT => ?_, fun hF f f' => ?_⟩
  · obtain ⟨g, gn, gE, gS, gI⟩ := rep k f
    obtain ⟨g', gn', gE', gS', gI'⟩ := rep k f'
    obtain ⟨S, s1, s2, s3, s4⟩ := key g g' gE gE' (hT.imp (fun h => h.mono fun v ⟨a, h1, h2⟩ => ⟨a, gS v a h1, h2⟩) fun h => h.mono fun v ⟨a, h1, h2⟩ => ⟨a, gS' v a h1, h2⟩)
    exact ⟨S, by rw [s1, gn, gn'], s2, fun v a a' h h' => s3 v a a' (gS v a h) (gS' v a' h'), fun τ l l' h h' => s4 τ l l' ((gI τ).2 l h) ((gI' τ).2 l' h')⟩
  · obtain ⟨g, gn, gE, gS, gI⟩ := rep k f
    obtain ⟨g', gn', gE', gS', gI'⟩ := rep k f'
    obtain ⟨S, s1, s2, s3, s4⟩ := key g g' gE gE' (Or.inl (hF _ g rfl gE))
    exact ⟨S, by rw [s1, gn, gn'], fun v a a' h h' => s3 v a a' (gS v a h) (gS' v a' h'), fun _ => ⟨s2, fun τ l l' h h' => s4 τ l l' ((gI τ).2 l h) ((gI' τ).2 l' h')⟩⟩

end GeneralLinearForms.Proofs₂.ExactTransfers_c2
