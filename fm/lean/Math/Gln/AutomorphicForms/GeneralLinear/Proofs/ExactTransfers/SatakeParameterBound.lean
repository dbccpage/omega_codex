import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.InfinitesimalCharacterSpace
import Gln.AutomorphicForms.GeneralLinear.Proofs.TemperedEverywhere.LocalTypes
import Gln.AutomorphicForms.GeneralLinear.Proofs.DeterminantOperators.InfinitesimalCharacterCardinality
import Gln.AutomorphicForms.GeneralLinear.SphericalZetaIntegral.ZetaIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.OpenStabilisers
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.TrivialCharacters

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.TransferSatakeParameterBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.Proofs₂.InfinitesimalCharacterSpace

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem fin (hq : NumberFieldPlaces.St_q1) (sph : WhittakerRays.St_sph) (herm : RankinSelbergIntegrals.St_herm) (h1 : WhittakerExponentBound.T1F k) (f : Form k) (hb : ∀ j : ℕ, Bdd f ((1 / 2) ^ (j + 1))) : f.IsTemperedAtAlmostAllPlaces := by
  have hE : Eigen f := (hb 0).mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  refine hE.mono fun v ⟨a, ha⟩ => ⟨a, ha, fun z hz => ?_⟩
  have hl : 0 < Real.log (q v) := Real.log_pos (by have := (hq k).1 v; linarith)
  have le : ∀ z ∈ a, z ≠ 0 ∧ Real.log ‖z‖ ≤ 0 := fun z hz => by
    have r := sph k v f a hE ha z hz
    have : ht v z ≤ 0 := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (tendsto_add_atTop_nat 1))
      fun j => h1 v f _ z (hb j) r
    rw [ht, div_le_iff₀ hl, zero_mul] at this
    exact ⟨r.1, this⟩
  have h4 := (le (conj z)⁻¹ (herm k f v a ha ▸ Multiset.mem_map_of_mem _ hz)).2
  rw [norm_inv, norm_conj, Real.log_inv] at h4
  exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (le z hz).1) (by linarith [(le z hz).2])

theorem satake_bounded_of_weak_square (hq : NumberFieldPlaces.St_q1) (sU : SatakeUniqueness.SatakeParametersUnique₂) (sph : WhittakerRays.St_sph) (half : WhittakerRays.St_half) (C : Form k → Prop) (h : ∀ c, C c → ∃ W : RealIsobaricSum k, W.Unitary ∧ IsWeakProduct c c W ∧ ∀ i, C (W.f i)) (j : ℕ) :
    ∀ c, C c → Bdd c ((1 / 2) ^ (j + 1)) := by
  have q1 : ∀ v : Pl k, 1 < q v := fun v => by have := (hq k).1 v; linarith
  induction j with
  | zero =>
    intro c hc
    obtain ⟨W, -, hW, -⟩ := h c hc
    have eg : Eigen c := hW.mono fun v ⟨a, _, ha, _⟩ => ⟨a, ha⟩
    refine eg.mono fun v ⟨a, ha⟩ => ⟨a, ha, fun z hz => ?_⟩
    have r := sph k v c a eg ha z hz
    have := half k v c z r
    rw [ht, div_lt_iff₀ (Real.log_pos (q1 v))] at this
    rw [zero_add, pow_one, Real.le_rpow_iff_log_le (norm_pos_iff.2 r.1) (by linarith [q1 v])]
    exact this.le
  | succ j ih =>
    intro c hc
    obtain ⟨W, m3, hW, g1⟩ := h c hc
    filter_upwards [hW, eventually_all.2 fun i => ih _ (g1 i)] with v ⟨a, b, ha, hb, d, hd, e⟩ hv
    refine ⟨a, ha, fun z hz => ?_⟩
    have : z * z ∈ ten a b := Multiset.mem_bind.2 ⟨z, hz, Multiset.mem_map.2 ⟨z, sU k c v a b ha hb ▸ hz, rfl⟩⟩
    rw [e] at this
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 this
    obtain ⟨y, hy, e'⟩ := Multiset.mem_map.1 hi
    rw [m3 i, neg_zero, Real.rpow_zero, ofReal_one, mul_one] at e'
    obtain ⟨d', h2, h3⟩ := hv i
    have h4 := h3 y (sU k _ v _ _ (hd i) h2 ▸ hy)
    have q0 : 0 ≤ q v := by linarith [q1 v]
    rw [e', norm_mul, ← sq] at h4
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg q0 _) two_ne_zero).1 (h4.trans_eq ?_)
    rw [sq, ← Real.rpow_add (by linarith [q1 v])]
    congr 1
    ring

theorem re_sum (l : Multiset ℂ) (x : ℝ) (h : ∀ z ∈ l, z.re = x) : l.sum.re = l.card * x := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    rw [Multiset.sum_cons, add_re, h a (Multiset.mem_cons_self _ _), ih fun z hz => h z (Multiset.mem_cons_of_mem hz), Multiset.card_cons]
    push_cast
    ring

omit [AdeleTopologyProperties k] in
theorem clsI (mx : ExactTransfers.St_max) (trI : ExactTransfers.ConjugateInfinitesimalRealPartZero) (hw : WPr k) (ad : InfinitesimalCharactersAdd k) (τ : k →+* ℂ) (c : Form k)
    (hc : Eigen c ∧ ∃ l l', HasInfinitesimalCharacter τ c.φ l ∧ HasInfinitesimalCharacter (ComplexEmbedding.conjugate τ) c.φ l' ∧ ∀ z ∈ l + l', z.re = 0) : ∃ W : RealIsobaricSum k, W.Unitary ∧ IsWeakProduct c c W ∧
      ∀ i, Eigen (W.f i) ∧ ∃ l l', HasInfinitesimalCharacter τ (W.f i).φ l ∧ HasInfinitesimalCharacter (ComplexEmbedding.conjugate τ) (W.f i).φ l' ∧ ∀ z ∈ l + l', z.re = 0 := by
  obtain ⟨hE, l, l', h1, h2, h3⟩ := hc
  obtain ⟨W, hW⟩ := hw c c hE hE
  choose g g1 g2 g3 using fun i => mx k (W.f i) (hW.mono fun v ⟨_, _, _, _, b, hb, _⟩ => ⟨b i, hb i⟩)
  have hW' : IsWeakProduct c c ⟨W.r, g, W.x⟩ := hW.mono fun v ⟨a, a', ha, ha', b, hb, e⟩ =>
    ⟨a, a', ha, ha', b, fun i => ((g3 i).2.2 _ ((g2 i).mono fun _ ⟨r, r1, r2⟩ => ⟨r, r2, r1⟩)).1 v _ (hb i), e⟩
  choose L hL using fun i => (g3 i).2.1
  have key : ∀ σ m, HasInfinitesimalCharacter σ c.φ m → (∀ z ∈ m, z.re = 0) → ∀ i, ∀ z ∈ L i σ, z.re = -W.x i := fun σ m hm h0 i z hz => by
    have e := ad c c _ σ m m _ hW' hm hm ⟨fun i => L i σ, fun i => hL i σ, rfl⟩
    have : z + W.x i ∈ m.bind fun z => m.map (z + ·) := e ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map_of_mem _ hz⟩
    obtain ⟨y, hy, e'⟩ := Multiset.mem_bind.1 this
    obtain ⟨y', hy', e'⟩ := Multiset.mem_map.1 e'
    have := congrArg re e'
    simp only [add_re, h0 y hy, h0 y' hy', ofReal_re] at this
    linarith
  have k2 : ∀ i, ∀ z ∈ L i τ + L i (ComplexEmbedding.conjugate τ), z.re = -W.x i := fun i z hz => (Multiset.mem_add.1 hz).elim
    (key τ l h1 (fun z hz => h3 z (Multiset.mem_add.2 (Or.inl hz))) i z) (key _ l' h2 (fun z hz => h3 z (Multiset.mem_add.2 (Or.inr hz))) i z)
  have u : ∀ i, W.x i = 0 := fun i => by
    have e := trI k (g i) τ _ _ (hL i _) (hL i _)
    rw [re_sum _ _ (k2 i), mul_eq_zero, Multiset.card_add, InfinitesimalCharacterCardinality.card_inf _ _ _ (hL i τ), neg_eq_zero, Nat.cast_eq_zero] at e
    exact e.resolve_left (by have := (g i).pos; omega)
  exact ⟨⟨W.r, g, W.x⟩, u, hW', fun i => ⟨(g2 i).mono fun _ ⟨r, _, r2⟩ => ⟨r, r2⟩, _, _, hL i _, hL i _, fun z hz => by rw [k2 i z hz, u i, neg_zero]⟩⟩

theorem main : AdelicAnalysis.AdelesLocallyCompact → ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → ClassicalMaassForms.St_Etw → ClassicalMaassForms.GoodSpaceContainsEigenform → GodementJacquet.St_orth → LocalZetaFunction.SatakeParametersUnique → SatakeUniqueness.SatakeParametersUnique₂ → WhittakerRays.St_sph → WhittakerRays.St_half → RankinSelbergIntegrals.St_herm → CayleyRelation.CompletionRealOrComplex → LabelledPrincipalSeries.WeakProductMembersLabelled → LabelledPrincipalSeries.PrincipalSeriesListUnitarySymmetry → IwahoriForms.PrincipalSeriesOfRamifiedExponents → IwahoriForms.PrincipalSeriesOfTrivialCharacters → SphericalZetaIntegral.UnramifiedEigenformOrderedSatake → PoincareParseval.AllPlaceFactorProperties → PoincareParseval.InfinitePlaceFactorExists → ArchimedeanBounds.HaarMeasureAndTestFunctionsExist → ArchimedeanBounds.WeakInfinitesimalCharacterTranslates → GlobalArchimedeanVectors.WeakInfinitesimalCharacterTransfer → FiniteTemperedness.St_good → FiniteTemperedness.St_ptF → FiniteTemperedness.St_endF → TemperedEverywhere.FlatTypesOfWeakProducts → TemperedEverywhere.St_ev → ExactTransfers.St_max → ExactTransfers.ConjugateInfinitesimalRealPartZero → ExactTransfers.St_c2 → ExactTransfers.ExactTransferImplications := by
  intro adl B hq tw e0 orth sU sU' sph half herm exE XS mir XE XE1 sphX pc pcI hm wk kil gd ptF endF typ ev mx trI c2 k _ _ hw h1 hT
  have := adl k
  have rb : Rb k 0 := fun f u α hf hr => h1 u f 0 α (hf.mono fun v ⟨a, ha, h⟩ => ⟨a, ha, fun z hz => by rw [h z hz, Real.rpow_zero]⟩) hr
  have e := ev k hw h1 hT
  have G := fun f => @gen k _ _ _ B hq tw e0 orth sU exE pc pcI hm wk kil gd ptF endF hw rb hT e f (typ k _ hw h1)
  have un : ∀ v : Pl k, ∃ ϖ, Unif v ϖ ∧ LabelledPrincipalSeries.IsUniformiserAndLevel v ϖ ϖ.val := fun v => by
    obtain ⟨ϖ, h⟩ := GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc.unif_ex v
    exact ⟨ϖ, h, h, ϖ.ne_zero, by rw [Valued.toNormedField.norm_lt_one_iff, h, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.mpr (by norm_num)⟩
  have oF : TemperedOfOneFinitePlace₂ k := by
    rintro f (⟨v, a, ha, h⟩ | ⟨v, r, ξ, α, hα, a1⟩)
    · refine G f (T := {v}) (a := fun _ => a) (Q := ⊤) ⟨fun x hx => Finset.mem_singleton.1 hx ▸ ha, TemperedEverywhere_core.good, fun _ _ => trivial, fun w hw' _ ⟨_, hs, _⟩ hv => ?_⟩
      obtain ⟨α, h2, h3⟩ := sphX k v ⟨f.n, f.pos, w, hw'⟩ a (hs.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩) (hv v (Finset.mem_singleton_self v))
      obtain ⟨ϖ, -, hL⟩ := un v
      refine fin hq sph herm h1 _ fun j => FlatTypesProof.bdd hq sU' sph half XS mir hw hL j _ _ (XE1 k v ϖ _ _ α hL h2) fun x hx => ?_
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact h z (h3 ▸ hz)
    · obtain ⟨ϖ, hϖ, -⟩ := un v
      obtain ⟨t, L, hL, hF, h2⟩ := XE k v ϖ f r ξ α hϖ hα
      refine e.1 f (fin hq sph herm h1 _ fun j => FlatTypesProof.bdd hq sU' sph half XS mir hw hL j _ _ hF fun x hx => ?_)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi' : i < α.length := by rw [hα.2.1, ← hF.1]; exact hi
      have := (h2 i (hF.1 ▸ hi)).2
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this
      rw [this]
      exact a1 _ (List.getElem_mem _)
  have uns : Uns k := fun h f => e.2 f fun g _ hg => fin hq sph herm h1 g fun j => satake_bounded_of_weak_square hq sU' sph half Eigen (fun c hc => by
    obtain ⟨W, w1, w2⟩ := h c c hc hc
    exact ⟨W, w1, w2, fun i => w2.mono fun v ⟨_, _, _, _, b, hb, _⟩ => ⟨b i, hb i⟩⟩) j g hg
  refine ⟨oF, uns, fun ad => ⟨e, oF, fun f τ l l' hl hl' h0 => ?_, uns, c2 k hw ad e⟩⟩
  obtain ⟨Q, q1, q2, q3⟩ := spc exE pc pcI hm wk kil f hl
  obtain ⟨Q', r1, r2, r3⟩ := spc exE pc pcI hm wk kil f hl'
  refine G f (T := ∅) (a := fun _ => 0) (Q := Q ⊓ Q') ⟨fun _ h => absurd h (Finset.notMem_empty _), good_submodule_inf q1 r1, fun w h => ⟨q2 w h, r2 w h⟩, fun w h hQ hc _ => ?_⟩
  obtain ⟨g, -, g2, g3⟩ := mx k ⟨f.n, f.pos, w, h⟩ (hc.2.1.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩)
  obtain ⟨m, hm⟩ := g3.2.1 τ
  obtain ⟨m', hm'⟩ := g3.2.1 (ComplexEmbedding.conjugate τ)
  have hg : g.IsTemperedAtAlmostAllPlaces := fin hq sph herm h1 g fun j => satake_bounded_of_weak_square hq sU' sph half _ (clsI mx trI hw ad τ) j g
    ⟨g2.mono fun _ ⟨r, _, r2⟩ => ⟨r, r2⟩, m, m', hm, hm', by rw [q3 w h hQ.1 hc g m g2 hm, r3 w h hQ.2 hc g m' g2 hm']; exact h0⟩
  filter_upwards [g2, hg] with v ⟨a, a1, a2⟩ ⟨b, b1, b2⟩ using ⟨a, a1, sU' k g v _ _ b1 a2 ▸ b2⟩

end GeneralLinearForms.Proofs₂.TransferSatakeParameterBound
