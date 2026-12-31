import Gln.AutomorphicForms.GeneralLinear.SelbergClass.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Transfers.Products
import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.IsobaricSums

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SelbergMembership_prod
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.ExactTransfers GeneralLinearForms.Proofs₂.ExactTransfers_c16_a GeneralLinearForms.Proofs₂.ExactTransfers_c2

variable {k : Type} [Field k] [NumberField k]

theorem sat_iff_exists_sum_of_unitary (Y : RealIsobaricSum k) (hU : Y.Unitary) (v : Pl k) (a : Multiset ℂ) : Y.HasIsobaricSatakeParameters v a ↔ ∃ b : Fin Y.r → Multiset ℂ, (∀ i, Sat v (Y.f i).φ (b i)) ∧ a = ∑ i, b i := by
  unfold RealIsobaricSum.HasIsobaricSatakeParameters
  simp only [hU _, neg_zero, Real.rpow_zero, ofReal_one, mul_one, Multiset.map_id']

theorem mem_t (Y : RealIsobaricSum k) (hU : Y.Unitary) (h : ∀ᶠ v in cofinite, ∃ a, Y.HasIsobaricSatakeParameters v a ∧ ∀ z ∈ a, ‖z‖ = 1) (j : Fin Y.r) : (Y.f j).IsTemperedAtAlmostAllPlaces :=
  h.mono fun v ⟨a, ha, h1⟩ => by
    obtain ⟨b, hb, rfl⟩ := (sat_iff_exists_sum_of_unitary Y hU v a).1 ha
    exact ⟨b j, hb j, fun z hz => h1 z (Multiset.mem_sum.2 ⟨j, Finset.mem_univ _, hz⟩)⟩

theorem norm_eq_one_of_mem_tensor₂ (a b : Multiset ℂ) (ha : ∀ z ∈ a, ‖z‖ = 1) (hb : ∀ z ∈ b, ‖z‖ = 1) : ∀ z ∈ ten a b, ‖z‖ = 1 := fun z hz => by
  obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_mul, ha x hx, hb y hy, one_mul]

theorem tensor_finset_sum₂ {ι : Type} (s : Finset ι) (a : Multiset ℂ) (b : ι → Multiset ℂ) : ten a (∑ i ∈ s, b i) = ∑ i ∈ s, ten a (b i) := by
  induction s using Finset.induction_on with
  | empty => simp [ten]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    simp only [ten, Multiset.map_add, Multiset.bind_add]

theorem card_fold (l : List (Multiset ℂ)) : (l.foldr ten {1}).card = (l.map Multiset.card).prod := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, card_tensor₂, ih, List.map_cons, List.prod_cons]

theorem pair (adl : AdelicAnalysis.AdelesLocallyCompact) (sU : SatakeUniqueness.SatakeParametersUnique₂) (sphX : SphericalZetaIntegral.UnramifiedEigenformOrderedSatake) (ns : WhittakerExponentBound.TemperedWeakProductHasNoShifts) (supP : WhittakerRays.IwahoriExponentsMultiply) (fin : ExactTransfers.St_fin) (hp : WPr k) (hev : TemperedOfAlmostEverywhereTempered k) (g g' : Form k)
    (t : g.IsTemperedAtAlmostAllPlaces) (t' : g'.IsTemperedAtAlmostAllPlaces) : ∃ S : RealIsobaricSum k, S.Unitary ∧ (∀ j, (S.f j).IsTemperedAtAlmostAllPlaces) ∧ ∀ v a a', Sat v g.φ a → Sat v g'.φ a' → S.HasIsobaricSatakeParameters v (ten a a') := by
  have := adl k
  have gE : Eigen g := t.mono fun v ⟨a, h, _⟩ => ⟨a, h⟩
  have gE' : Eigen g' := t'.mono fun v ⟨a, h, _⟩ => ⟨a, h⟩
  obtain ⟨W, hW⟩ := hp g g' gE gE'
  have wU : W.Unitary := ns k g g' W t' hW
  obtain ⟨γ, hγ⟩ := sys g gE
  obtain ⟨γ', hγ'⟩ := sys g' gE'
  have h1 : ∀ᶠ v in cofinite, W.HasIsobaricSatakeParameters v (ProductsFromTransfers.tn γ γ' v) := by
    filter_upwards [hW, hγ, hγ'] with u ⟨a, b, h1, h2, h3⟩ h4 h5
    rw [sU k g u _ _ h1 h4, sU k g' u _ _ h2 h5] at h3
    exact h3
  obtain ⟨S, -, sUn, sS, -⟩ := fin k W (ProductsFromTransfers.tn γ γ') wU h1
  have key : ∀ v a a', Sat v g.φ a → Sat v g'.φ a' → S.HasIsobaricSatakeParameters v (ten a a') := fun v a a' h h' => by
    obtain ⟨α, hα, rfl⟩ := sphX k v g a gE h
    obtain ⟨β, hβ, rfl⟩ := sphX k v g' a' gE' h'
    obtain ⟨δ, d1, d2⟩ := supP k v g g' W α β hW hα hβ
    refine sS v _ ⟨δ, d1, Eq.trans ?_ d2⟩ fun z hz => ?_
    · exact Finset.sum_congr rfl fun i _ => by rw [wU i, neg_zero, Real.rpow_zero, ofReal_one]; simp only [mul_one, Multiset.map_id']
    · rw [ht, norm_eq_one_of_mem_tensor₂ _ _ ((hev.1 g t).2.2.2.1 v _ h) ((hev.1 g' t').2.2.2.1 v _ h') z hz]
      simp
  refine ⟨S, sUn, mem_t S sUn ?_, key⟩
  filter_upwards [t, t'] with v ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ using ⟨_, key v a b a1 b1, norm_eq_one_of_mem_tensor₂ a b a2 b2⟩

theorem main : AdelicAnalysis.AdelesLocallyCompact → NumberFieldPlaces.St_q1 → SatakeUniqueness.SatakeParametersUnique₂ → SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → WhittakerExponentBound.TemperedWeakProductHasNoShifts → WhittakerRays.IwahoriExponentsMultiply → GammaMultiplicativity.St_triv → SolubleTowerLemmas.ShiftedIsobaricSumsCombine → ExactTransfers.St_fin → SelbergMembership.St_prod := by
  intro adl q1 sU sphX ns supP triv ufl fin k _ _ hp hev
  have : Infinite (Pl k) := (q1 k).2.1
  have key : ∀ (r : ℕ) (f : Fin r → Form k), (∀ i, (f i).IsTemperedAtAlmostAllPlaces) → ∃ Y : RealIsobaricSum k, Y.Unitary ∧ (∀ j, (Y.f j).IsTemperedAtAlmostAllPlaces) ∧
      ∀ v (a : Fin r → Multiset ℂ), (∀ i, Sat v (f i).φ (a i)) → Y.HasIsobaricSatakeParameters v ((List.ofFn a).foldr ten {1}) := by
    intro r
    induction r with
    | zero =>
      intro f _
      obtain ⟨e, -, he, -⟩ := triv k
      refine ⟨⟨1, fun _ => e, fun _ => 0⟩, fun _ => rfl, fun _ => Eventually.of_forall fun v => ⟨{1}, he v, by simp⟩, fun v a _ => ?_⟩
      exact (sat_iff_exists_sum_of_unitary _ (fun _ => rfl) v _).2 ⟨fun _ => {1}, fun _ => he v, by simp⟩
    | succ r ih =>
      intro f hf
      obtain ⟨Y, yU, yT, yS⟩ := ih (fun i => f i.succ) fun i => hf _
      choose D dU dT dS using fun j => pair adl sU sphX ns supP fin hp hev (f 0) (Y.f j) (hf 0) (yT j)
      obtain ⟨Z, z1, -, z3⟩ := ufl k Y.r D fun _ => 0
      refine ⟨Z, fun t => ?_, fun t => ?_, fun v a ha => ?_⟩
      · obtain ⟨j, i, -, e⟩ := z3 t
        rw [e, dU j i, add_zero]
      · obtain ⟨j, i, e, -⟩ := z3 t
        rw [e]
        exact dT j i
      · obtain ⟨b, hb, e⟩ := (sat_iff_exists_sum_of_unitary Y yU v _).1 (yS v (fun i => a i.succ) fun i => ha _)
        have h := z1 v _ fun j => dS j v _ _ (ha 0) (hb j)
        simp only [neg_zero, Real.rpow_zero, ofReal_one, mul_one, Multiset.map_id'] at h
        rw [List.ofFn_succ, List.foldr_cons, e, tensor_finset_sum₂]
        exact h
  intro r f hf
  obtain ⟨Y, yU, yT, yS⟩ := key r f hf
  refine ⟨Y, ?_, yU, yT, yS⟩
  obtain ⟨v, hv⟩ := (eventually_all.2 hf).exists
  choose a ha _ using hv
  rw [← ExactTransfers_c1F.card_sat Y v _ (yS v a ha), card_fold, List.map_ofFn, List.prod_ofFn]
  exact Finset.prod_congr rfl fun i _ => (ha i).1

end GeneralLinearForms.Proofs₂.SelbergMembership_prod
