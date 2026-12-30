import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.EulerProducts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RootPowerSums

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.Descent (IR auxiliary_assembly_step_holds degs allFieldsUnramifiedCharacterRules_holds was waP unr fl)
open LocalInverseRoots LocalRootsTwistInduction
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]

theorem has_one {f : Form k} (e : Eigen f) : Has ⟨1, fun _ => f, 0⟩ (FunctorialLifts₂.sat f) :=
  ⟨fun _ => rfl, e.mono fun v hv => (sat_iff fun _ => rfl).2 ⟨fun _ => FunctorialLifts₂.sat f v, fun _ => FunctorialLifts₂.HasSatakeParameterAt.sat hv, by simp⟩⟩
theorem single {f : Form k} (e : Eigen f) {Z : RealIsobaricSum k} (h : Has Z (FunctorialLifts₂.sat f)) : ∃ g : Form k, g.n = f.n ∧ Z.rank = f.n ∧ ∀ v a, Z.HasIsobaricSatakeParameters v a → Sat v g.φ a := by
  have hr := Multiset.card_eq_card_of_rel (FunctorialLifts₂.cancel (auxiliary_assembly_step_holds k) (unr k) (Finset.univ.val.map Z.f) {f} (by simpa using eigen h) (by simpa using e)
    (h.2.mono fun v hv => by rw [(FunctorialLifts₂.members h.1 hv).2]; simp [FunctorialLifts₂.sy]))
  obtain ⟨r, g, x⟩ := Z
  obtain rfl : r = 1 := by simpa using hr
  have s : ∀ v a, RealIsobaricSum.HasIsobaricSatakeParameters ⟨1, g, x⟩ v a → Sat v (g 0).φ a := fun v a s => by
    obtain ⟨b, hb, rfl⟩ := (sat_iff h.1).1 s
    simpa using hb 0
  obtain ⟨v, -, a, b⟩ := ((degs k).inf.and_eventually (h.2.and e)).exists
  have : (g 0).n = f.n := (s v _ a).1.symm.trans (FunctorialLifts₂.HasSatakeParameterAt.sat b).1
  exact ⟨g 0, this, by simpa [RealIsobaricSum.rank] using this, s⟩

theorem s_unr : St_unr := by
  intro k _ _ S Y γ h hS
  have A := s_lr k (unr k)
  have o := fun i => has_one (eigen h i)
  have e : lr γ = ∑ i, lr (FunctorialLifts₂.sat (Y.f i)) := by
    rw [← Descent.RootPowerSums.lr_sum A _ _ fun i => (A.sat _ _ (o i)).1]
    exact A.congr _ _ (h.2.mono fun v hv => by rw [← (FunctorialLifts₂.members h.1 hv).2, FunctorialLifts₂.sy_map_univ_eq_sum_sat, Finset.sum_apply])
  refine ⟨fun i => lr (FunctorialLifts₂.sat (Y.f i)), fun i => ?_, fun v _ => by rw [e, Finset.sum_apply]⟩
  obtain ⟨Z, hZ, full⟩ := A.full _ (A.sat _ _ (o i)).1
  obtain ⟨g, a, b, s⟩ := single (eigen h i) hZ
  refine ⟨g, a, fun v hv => s v _ ((full v).2 ?_ fun z hz => (hS v hv).2 z ?_)⟩
  · have := (hS v hv).1
    rw [e, Finset.sum_apply, Multiset.card_sum] at this
    exact ((Finset.sum_eq_sum_iff_of_le fun j _ => by simpa [RealIsobaricSum.rank] using (isobaric_inverseRoots_spec (o j) v).2.1).1 this i (Finset.mem_univ i)).trans b.symm
  · rw [e, Finset.sum_apply]; exact Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, hz⟩

theorem lr_ind {f : Form K} {S c} (h : Par f S c) (w : IsWeaklyAutomorphic (inductionToRat c)) : lr (inductionToRat c) = inductionToRat (lr c) := by
  have := s_Ra_adelesLocallyCompact K
  have := s_Ra_adelesLocallyCompact ℚ
  have ev : ∀ᶠ w in cofinite, Sat w f.φ (c w) := S.eventually_cofinite_notMem.mono h
  have ei : Eigen f := ev.mono fun w s => ⟨_, s⟩
  obtain ⟨Y, hs⟩ := has w
  have hY := hs.2
  choose o β ho p _ using fun w => form (v := w) ei
  obtain rfl : lr c = β := funext fun w => eq ⟨⟨1, fun _ => f, 0⟩, fun _ => o w,
    ⟨fun _ => rfl, ev.mono fun u s => (sat_iff fun _ => rfl).2 ⟨fun _ => c u, fun _ => s, by simp⟩⟩, fun _ => ho w, by simpa using p w⟩
  refine funext fun v => ?_
  choose o' ho' using fun i => s_WhittakerRays_St_o0 ℚ v _ (eigen hs i)
  refine eq ⟨Y, o', hs, ho', fun z => ?_⟩
  obtain ⟨T, hT⟩ := fib (K := K) v
  have key := s_SolubleTowerLemmas_St_indT ℚ K v f Y o o' ei ⟨c, ev, hY⟩ (fun w _ => ho w) ho' z
  have ct : ∀ w ∈ T, ((((lr c w).bind (Polynomial.nthRoots (w.asIdeal.inertiaDeg (𝓞 ℚ)))).count z : ℕ) : ℤ) =
      if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then o w (z ^ w.asIdeal.inertiaDeg (𝓞 ℚ)) else 0 := fun w hw => by
    obtain ⟨h0, hq⟩ := (numberFieldPlaces_aux_holds ℚ K).2.2 w
    rw [Proofs₂.ExactTransfers_c1F.cnt _ h0 _ _ (by simpa using p w 0), p, hq, show w.under (𝓞 ℚ) = v from hT.ge hw, norm_pow, pow_right_comm]
    simp only [pow_ne_zero_iff h0.ne', pow_lt_pow_iff_left₀ (sq_nonneg ‖z‖) (zero_le_two.trans ((numberFieldPlaces_residueCard_holds ℚ).1 v)) h0.ne']
  simp only [WhittakerExponentBound.ind, hT, finsum_mem_coe_finset] at key ⊢
  rw [Multiset.count_sum', Nat.cast_sum, Finset.sum_congr rfl ct]
  split_ifs with hz
  · simpa [hs.1 _] using (key hz.1).symm
  · simp

theorem local_factors_product_induction : LocalFactorsProductInduction := by
  rintro k _ _ S n τ ⟨d, -, hd⟩
  refine ⟨fun γ h h' v hv => ?_, lr_ind hd⟩
  have := s_Ra_adelesLocallyCompact k
  have A := s_lr k (unr k)
  have n1 := unr k d v _ (hd v hv)
  obtain ⟨Y, o, hY, ho, p⟩ := A.ex γ h v
  obtain ⟨W, o', hW, ho', -⟩ := A.ex _ h' v
  obtain ⟨α, hα, e1⟩ := s_SphericalZetaIntegral_St_sphX k v d _ ((ev_notMem S).mono fun u hu => ⟨_, hd u hu⟩) (hd v hv)
  have key := s_LiftsWithoutProducts_St_mulS k v _ Y.f d W _ o o' (((hY.2.and hW.2).and (ev_notMem S)).mono fun u ⟨⟨s, s'⟩, hu⟩ => by
    obtain ⟨b, hb, e2⟩ := (sat_iff hY.1).1 s
    rw [tn, e2, finsetSum_tensorMultiset] at s'
    exact ⟨b, _, hb, hd u hu, s'⟩) hα ho ho'
  refine A.eq _ v _ ⟨W, o', hW, ho', fun z => ?_⟩
  have ct : ∀ b ∈ τ v, (((lr γ v).map (b * ·)).count z : ℤ) = if z ≠ 0 ∧ ‖z‖ ^ 2 < q v then ∑ i, o i (z / b) else 0 := fun b hb => by
    have n0 : b ≠ 0 := fun h0 => by simpa [h0] using n1 b hb
    obtain ⟨x, rfl⟩ := mul_left_surjective₀ n0 z
    rw [Multiset.count_map_eq_count' _ _ (mul_right_injective₀ n0), p]
    simp [n0, n1 b hb]
  rw [tensor_comm₃, ten, Multiset.count_bind, Nat.cast_multiset_sum, Multiset.map_map, Function.comp_def, Multiset.map_congr rfl ct]
  split_ifs with hz
  · have := key z hz.1
    simp only [hW.1 _, Real.rpow_zero, ofReal_one, mul_one] at this
    rw [Finset.sum_apply, this, Multiset.sum_map_sum, ← e1]
    simp
  · simp

theorem s_testOf : St_testOf := by
  rintro k _ _ _ n D m hm α ⟨τ, φ, c, e, q, u⟩
  refine ⟨⟨φ, c, e, fun z c g => q.1.1 z g c,
      ⟨D.u₀, D.δ, D.ϖ, fun c => (Finset.mem_sdiff.1 D.sets.2.1).2 ((D.big.2.2.1 _).2 c), D.typ.1, D.typ.2, q.1.2.1⟩,
      fun v c => ⟨q.1.2.2.1 v ((D.big.2.2.1 v).2 c), q.2 v ((D.big.2.2.1 v).2 c)⟩⟩, ?_⟩
  have h := Arcs.LocalZetaIntegralTheory.cusp_of c e
  refine ⟨FunctorialLifts₂.sat ⟨m, hm, φ, h⟩, ⟨⟨m, hm, φ, h⟩, rfl, fun v hv => ?_⟩, (Arcs.LocalZetaIntegralTheory.sat_ae c).mono fun v hv => FunctorialLifts₂.sat_eq (g := ⟨m, hm, φ, h⟩) hv⟩
  obtain ⟨β, -, s⟩ := archimedean_converse_aux_one k v ⟨m, hm, φ, h⟩
  exact FunctorialLifts₂.HasSatakeParameterAt.sat ⟨β, s φ (Arcs.LocalZetaIntegralTheory.cl_of hm c h c e) (u v hv)⟩

theorem sep_at [IsGalois ℚ K] {α β : Sys K} {v : Pl K} (h0 : 0 ∉ α v + β v)
    (h : ∀ e, Chr e → inductionToRat (tw α e) (v.under (𝓞 ℚ)) = inductionToRat (tw β e) (v.under (𝓞 ℚ))) : α v = β v := by
  obtain ⟨r, μ, hμ, sep⟩ := s_fam s_fg K
  have gal := Main.Top.separating_hecke_characters_galois_statement ℚ K
  have up := (Main.Top.numberFieldPlaces_aux_holds ℚ K).2.2
  have mon : ∀ l : List (Fin r), Chr fun v => (l.map (μ · v)).prod := fun l => by
    induction l with
    | nil => exact (allFieldsUnramifiedCharacterRules_holds K).one
    | cons i l ih => exact (allFieldsUnramifiedCharacterRules_holds K).mul _ _ (hμ i) ih
  refine vandermonde_moment_uniqueness.2 _ _ h0 fun j hj => ?_
  obtain ⟨T, hd, hT⟩ := (degs K).fib (v.under (𝓞 ℚ))
  have hf : ∀ y ∈ T, y.asIdeal.inertiaDeg (𝓞 ℚ) = v.asIdeal.inertiaDeg (𝓞 ℚ) := fun y hy => by
    obtain ⟨σ, rfl⟩ := gal.trans v y ((hT y).1 hy).symm
    exact (gal.under σ v).2.1
  refine sub_eq_zero.1 (Sp.weights T _ hd (fun i y => μ i y ^ j) (fun y => ((α y).map (· ^ j)).sum - ((β y).map (· ^ j)).sum)
    (fun y hy z hz ne => ?_) (fun l hl => ?_) v ((hT v).2 rfl))
  · obtain ⟨i, hi⟩ := sep y z ne (by rw [(up y).2, (up z).2, hf y hy, hf z hz, (hT y).1 hy, (hT z).1 hz])
    refine ⟨i, fun e => hi (isOfFinOrder_iff_pow_eq_one.2 ⟨j, hj, ?_⟩)⟩
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (norm_ne_zero_iff.1 (by rw [(allFieldsUnramifiedCharacterRules_holds K).norm _ (hμ i)]; exact one_ne_zero)))]
    exact e
  · have e := congrArg (fun c : Multiset ℂ => (c.map (· ^ (v.asIdeal.inertiaDeg (𝓞 ℚ) * j))).sum) (h _ (mon l))
    simp only [Sp.power _ _ _ T hT _ j (up v).1 hj hf] at e
    replace e := sub_eq_zero.2 (mul_left_cancel₀ (Nat.cast_ne_zero.2 (up v).1.ne') e)
    rw [← Finset.sum_sub_distrib] at e
    refine (Finset.sum_congr rfl fun y _ => ?_).trans e
    have : (l.map (μ · y ^ j)).prod = (l.map (μ · y)).prod ^ j := by
      clear hl e
      induction l with
      | nil => simp
      | cons i l ih => simp only [List.map_cons, List.prod_cons, mul_pow, ih]
    rw [this, sub_mul]

end GeneralLinearForms.NoTransfers
