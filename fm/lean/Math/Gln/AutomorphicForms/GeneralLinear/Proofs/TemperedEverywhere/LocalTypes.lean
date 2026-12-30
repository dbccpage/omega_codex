import Gln.AutomorphicForms.GeneralLinear.TemperedEverywhere.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FlatTypesProof
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions GeneralLinearForms.LabelledPrincipalSeries

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k]

theorem bdd (hq : NumberFieldPlaces.St_q1) (sU : SatakeUniqueness.SatakeParametersUnique₂) (sph : WhittakerRays.St_sph) (half : WhittakerRays.St_half) (XS : LabelledPrincipalSeries.WeakProductMembersLabelled) (mir : LabelledPrincipalSeries.PrincipalSeriesListUnitarySymmetry) (hw : WPr k) {u : Pl k} {ϖ t} (hL : IsUniformiserAndLevel u ϖ t) (j : ℕ) :
    ∀ (c : Form k) (L : List (CharactersOfLevelTrivialAt u ϖ t × ℂ)), HasFullPrincipalSeriesRelations c L → (∀ x ∈ L, ‖x.2‖ = 1) → Bdd c ((1 / 2) ^ (j + 1)) := by
  have q1 : ∀ v : Pl k, 1 < q v := fun v => by have := (hq k).1 v; linarith
  have eg : ∀ (c : Form k) (L : List (CharactersOfLevelTrivialAt u ϖ t × ℂ)), HasFullPrincipalSeriesRelations c L → Eigen c := fun c L ⟨_, _, φ, _, ⟨_, h, _⟩, _⟩ => h.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  induction j with
  | zero =>
    intro c L h _
    refine (eg c L h).mono fun v ⟨a, ha⟩ => ⟨a, ha, fun z hz => ?_⟩
    have r := sph k v c a (eg c L h) ha z hz
    have := half k v c z r
    rw [ht, div_lt_iff₀ (Real.log_pos (q1 v))] at this
    rw [zero_add, pow_one, Real.le_rpow_iff_log_le (norm_pos_iff.2 r.1) (by linarith [q1 v])]
    exact this.le
  | succ j ih =>
    intro c L h h1
    obtain ⟨W, hW⟩ := hw c c (eg c L h) (eg c L h)
    obtain ⟨γ, g1, g2⟩ := XS k u ϖ t c c W L L hL hW h h
    have pos : ∀ i, 0 < q u ^ (-W.x i) := fun i => Real.rpow_pos_of_pos (by linarith [q1 u]) _
    have m1 : ∀ i, ∀ x ∈ γ i, ‖x.2‖ * q u ^ (-W.x i) = 1 := fun i x hx => by
      have : (x.1, x.2 * ((q u ^ (-W.x i) : ℝ) : ℂ)) ∈ (L : Multiset (CharactersOfLevelTrivialAt u ϖ t × ℂ)).bind fun x => (L : Multiset (CharactersOfLevelTrivialAt u ϖ t × ℂ)).map fun y => x * y := by
        rw [← g2]
        exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, Multiset.mem_map.2 ⟨x, hx, rfl⟩⟩
      obtain ⟨y, hy, e⟩ := Multiset.mem_bind.1 this
      obtain ⟨y', hy', e⟩ := Multiset.mem_map.1 e
      have e2 := congrArg (fun p => ‖p.2‖) e
      simp only [Prod.snd_mul, norm_mul, h1 y hy, h1 y' hy', norm_real, Real.norm_of_nonneg (pos i).le] at e2
      linarith
    have m2 : ∀ i, ∀ x ∈ γ i, ‖x.2‖ = 1 := fun i x hx => by
      have hx' : (x.1, (conj x.2)⁻¹) ∈ (γ i : Multiset (CharactersOfLevelTrivialAt u ϖ t × ℂ)) := by
        rw [← mir k u ϖ t _ _ hL (g1 i)]
        exact Multiset.mem_map.2 ⟨x, hx, rfl⟩
      have e1 := m1 i x hx
      have e2 := m1 i _ hx'
      simp only [norm_inv, norm_conj] at e2
      have e3 : ‖x.2‖ = ‖x.2‖⁻¹ := mul_right_cancel₀ (pos i).ne' (e1.trans e2.symm)
      have p := norm_pos_iff.2 ((g1 i).2.1 x hx)
      have e4 : ‖x.2‖ ^ 2 = 1 := by rw [sq]; nth_rewrite 2 [e3]; exact mul_inv_cancel₀ p.ne'
      exact (pow_eq_one_iff_of_nonneg p.le two_ne_zero).1 e4
    have m3 : ∀ i, W.x i = 0 := fun i => by
      obtain ⟨x, hx⟩ := List.exists_mem_of_length_pos ((g1 i).1 ▸ (W.f i).pos : 0 < (γ i).length)
      have e := m1 i x hx
      rw [m2 i x hx, one_mul] at e
      have := congrArg Real.log e
      rw [Real.log_rpow (by linarith [q1 u]), Real.log_one, mul_eq_zero] at this
      exact neg_eq_zero.1 (this.resolve_right (Real.log_pos (q1 u)).ne')
    filter_upwards [hW, eventually_all.2 fun i => ih _ _ (g1 i) (m2 i)] with v ⟨a, b, ha, hb, d, hd, e⟩ hv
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

theorem main : AdelicAnalysis.AdelesLocallyCompact → NumberFieldPlaces.St_q1 → SatakeUniqueness.SatakeParametersUnique₂ → WhittakerRays.St_sph → WhittakerRays.St_half → LabelledPrincipalSeries.WeakProductMembersLabelled → LabelledPrincipalSeries.PrincipalSeriesListUnitarySymmetry → IwahoriForms.PrincipalSeriesOfRamifiedExponents → RankinSelbergIntegrals.St_herm → TemperedEverywhere.St_xi → TemperedEverywhere.IwahoriTypeHasExponent → TemperedEverywhere.FlatTypesOfWeakProducts := by
  intro adl hq sU sph half XS mir XE herm xi exq k _ _ m hw h1 T
  have := adl k
  obtain ⟨u, hu, ϖ, ξ, hϖ, hc, hd⟩ := xi k m T
  refine ⟨u, hu, ϖ.val, ξ, hc, fun f hn hf hI => ?_⟩
  obtain ⟨α, hα, a1⟩ := exq k u ϖ ξ f hϖ hc (hn ▸ hd) hf hI
  obtain ⟨t, L, hL, hF, h2⟩ := XE k u ϖ f 1 ξ α hϖ hα
  have h3 : ∀ x ∈ L, ‖x.2‖ = 1 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hi' : i < α.length := by rw [hα.2.1, ← hF.1]; exact hi
    have := (h2 i (hF.1 ▸ hi)).2
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at this
    rw [this]
    exact a1 _ (List.getElem_mem _)
  obtain ⟨_, hs, -⟩ := hf
  have hE : Eigen f := hs.mono fun v ⟨a, ha, _⟩ => ⟨a, ha⟩
  refine hE.mono fun v ⟨a, ha⟩ => ⟨a, ha, fun z hz => ?_⟩
  have hl : 0 < Real.log (q v) := Real.log_pos (by have := (hq k).1 v; linarith)
  have le : ∀ z ∈ a, z ≠ 0 ∧ Real.log ‖z‖ ≤ 0 := fun z hz => by
    have r := sph k v f a hE ha z hz
    have : ht v z ≤ 0 := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (tendsto_add_atTop_nat 1))
      fun j => h1 v f _ z (bdd hq sU sph half XS mir hw hL j f L hF h3) r
    rw [ht, div_le_iff₀ hl, zero_mul] at this
    exact ⟨r.1, this⟩
  have h4 := (le (conj z)⁻¹ (herm k f v a ha ▸ Multiset.mem_map_of_mem _ hz)).2
  rw [norm_inv, norm_conj, Real.log_inv] at h4
  exact Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 (le z hz).1) (by linarith [(le z hz).2])

end GeneralLinearForms.Proofs₂.FlatTypesProof
