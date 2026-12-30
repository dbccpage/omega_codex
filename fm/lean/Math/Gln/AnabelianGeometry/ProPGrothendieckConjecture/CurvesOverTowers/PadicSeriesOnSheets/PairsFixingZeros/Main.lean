import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.PairsFixingZeros.SmallProjections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.PairsFixingZeros.PerturbedSheet

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal NormedSpace PadicInt Topology
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {e : X.Au → ℤ_[p]} {e' : X'.Au → ℤ_[p]} {m k n₀ : ℕ} {R : Subgroup (X.Au × X'.Au)}
  {E : Fin m → X.Au → ℤ_[p]} {E' : Fin m → X'.Au → ℤ_[p]} {d : SheetWithZero 2 X} {d' : Fin k → SheetWithZero 2 X'} {Φ : Fin m → ℕ → ℂ_[p]} {Φ' : Fin k → Fin m → ℕ → ℂ_[p]}
theorem exists_small_group_of_pairs_fixing_zeros (sm : SmallGroupProperties) (bv : SmallTowerSecondLemma) (hp : p ≠ 2) (P : A.IsSmallIsomorphismGraph A' n₀ R) (zo : IsSimpleZeroOffCusps A e d) (zo' : ∀ j, IsSimpleZeroOffCusps A' e' (d' j)) (hΦ : ∀ t, IsFormSeriesOnSheet A (E t) d (Φ t)) (hΦ' : ∀ j t, IsFormSeriesOnSheet A' (E' t) (d' j) (Φ' j t)) :
    ∃ N ≤ R, HasFewCyclicDegreePExtensions (N.map (X.res.comp (MonoidHom.fst _ _))) ∧ HasFewCyclicDegreePExtensions (N.map (X'.res.comp (MonoidHom.snd _ _))) ∧ ∀ g ∈ N, (A.NormalisesGroupAndCusps g.1 ∧ InertiaElementCondition A g.1 ∧ fixesDataAtZero X.ζ d.φ Φ d.z (X.res g.1) ∧ ∃ w ∈ A.J, d.FixesPlaceAndRoots (w⁻¹ * g.1)) ∧
      A'.NormalisesGroupAndCusps g.2 ∧ ∀ j, InertiaElementCondition A' g.2 ∧ fixesDataAtZero X'.ζ (d' j).φ (Φ' j) (d' j).z (X'.res g.2) ∧ ∃ w ∈ A'.J, (d' j).FixesPlaceAndRoots (w⁻¹ * g.2) := by
  obtain ⟨-, k₁, U, π, cπ, nr⟩ := bv p X hp A
  obtain ⟨-, k₂, U', π', cπ', nr'⟩ := bv p X' hp A'
  obtain ⟨W, hW⟩ := near_one_fixes_data_at_zero hp P.1 zo hΦ nr
  choose W' hW' using fun j => near_one_fixes_data_at_zero hp P.2.1 (zo' j) (hΦ' j) nr'
  have P0 : rsP (R.map (X.res.prodMap X'.res)) := ⟨P.2.2.1, by rw [Subgroup.map_map]; exact P.2.2.2.1, by rw [Subgroup.map_map]; exact P.2.2.2.2⟩
  have P1 := rsP_comap_inertia_inf sm hp (rsP_comap_inertia_inf sm hp P0 (MonoidHom.fst _ _) continuous_fst) (MonoidHom.snd _ _) continuous_snd
  obtain ⟨Δ₂, P2, m2⟩ := exists_rsP_kernel_of_continuous_rep sm hp P1 (MonoidHom.fst _ _) continuous_fst U π cπ
  obtain ⟨Δ₃, P3, m3⟩ := exists_rsP_kernel_of_continuous_rep sm hp P2 (MonoidHom.snd _ _) continuous_snd U' π' cπ'
  have fo {Δ : Subgroup (padicAbsGaloisGroup p × padicAbsGaloisGroup p)} (Q : rsP Δ) (f : padicAbsGaloisGroup p × padicAbsGaloisGroup p →* padicAbsGaloisGroup p) (c : Continuous f) (O : OpenSubgroup (padicAbsGaloisGroup p)) : rsP (Δ ⊓ O.toSubgroup.comap f) :=
    rsP_inf_of_closed_relIndex_ne_zero sm hp Q (O.isClosed.preimage c) (by rw [Subgroup.relIndex_comap]; exact openSubgroup_relIndex_ne_zero O _)
  have P4 := fo (fo P3 (MonoidHom.fst _ _) continuous_fst W) (MonoidHom.snd _ _) continuous_snd (Finset.univ.inf W')
  generalize h4 : Δ₃ ⊓ W.toSubgroup.comap (MonoidHom.fst _ _) ⊓ (Finset.univ.inf W').toSubgroup.comap (MonoidHom.snd _ _) = Δ₄ at P4
  have u4 {x} (hx : x ∈ Δ₄) : (x ∈ Δ₃ ∧ x.1 ∈ W) ∧ x.2 ∈ Finset.univ.inf W' := by rw [← h4] at hx; exact hx
  have a1 {x} (hx : x ∈ Δ₄) := (m2 _).1 ((m3 _).1 (u4 hx).1.1).1
  have f4 (g : X.Au × X'.Au) (hg : g ∈ R) (x : (X.res g.1, X'.res g.2) ∈ Δ₄) :=
    And.intro (hW g hg (u4 x).1.2 (a1 x).1.2.1 (a1 x).2) fun j => hW' j (g.2, g.1) ⟨g, hg, rfl⟩ ((Finset.inf_le (Finset.mem_univ j) : Finset.univ.inf W' ≤ W' j) (u4 x).2) (a1 x).1.1 ((m3 _).1 (u4 x).1.1).2
  have c1 : ∀ x ∈ Δ₄, ∀ k, x.1 • d.φ k = d.φ k := fun x hx k => by
    obtain ⟨g, hg, rfl⟩ := (a1 hx).1.2.2
    exact (f4 g hg hx).1.2.1 k
  have c2 : ∀ x ∈ Δ₄, ∀ j k, x.2 • (d' j).φ k = (d' j).φ k := fun x hx j k => by
    obtain ⟨g, hg, rfl⟩ := (a1 hx).1.2.2
    exact ((f4 g hg hx).2 j).2.1 k
  have P5 := rsP_inf_of_closed_relIndex_ne_zero sm hp P4 (B := (MulAction.stabilizer (padicAbsGaloisGroup p) d.z).comap (MonoidHom.fst _ _)) ((isClosed_stabilizer_padicComplex _).preimage continuous_fst) (by
    rw [Subgroup.relIndex_comap]
    exact relIndex_stabilizer_zero_ne_zero hp zo (by rintro _ ⟨x, hx, rfl⟩; exact c1 x hx))
  have P6 := rsP_inf_of_closed_relIndex_ne_zero sm hp P5 (B := (⨅ j, MulAction.stabilizer (padicAbsGaloisGroup p) (d' j).z).comap (MonoidHom.snd _ _)) (by
    rw [Subgroup.coe_comap, Subgroup.coe_iInf]
    exact (isClosed_iInter fun j => isClosed_stabilizer_padicComplex _).preimage continuous_snd) (by
    rw [Subgroup.relIndex_comap]
    exact Subgroup.relIndex_iInf_ne_zero fun j => relIndex_stabilizer_zero_ne_zero hp (zo' j) (by rintro _ ⟨x, hx, rfl⟩; exact c2 x hx.1 j))
  obtain ⟨Δ, P6, u6⟩ : ∃ Δ, rsP Δ ∧ ∀ x ∈ Δ, (x ∈ Δ₄ ∧ x.1 • d.z = d.z) ∧ ∀ j, x.2 • (d' j).z = (d' j).z := ⟨_, P6, fun x hx => ⟨hx.1, fun j => Subgroup.mem_iInf.1 hx.2 j⟩⟩
  refine ⟨R ⊓ Δ.comap (X.res.prodMap X'.res), inf_le_left, (sm p hp).1 _ _ P6.2.1 ?_, (sm p hp).1 _ _ P6.2.2 ?_, fun g hg => ?_⟩
  · rw [Subgroup.relIndex_eq_one.2]
    · exact one_ne_zero
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (a1 (u6 x hx).1.1).1.2.2
      exact ⟨g, ⟨hg, hx⟩, rfl⟩
  · rw [Subgroup.relIndex_eq_one.2]
    · exact one_ne_zero
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (a1 (u6 x hx).1.1).1.2.2
      exact ⟨g, ⟨hg, hx⟩, rfl⟩
  · obtain ⟨⟨h4, z1⟩, z2⟩ := u6 _ hg.2
    have F := f4 g hg.1 h4
    have h := (a1 h4).1
    exact ⟨⟨(P.1.nm g hg.1).1, F.1.1, ⟨h.2.1, F.1.1.1, F.1.2.1, F.1.2.2.1, z1⟩, F.1.2.2.2 z1⟩, (P.2.1.nm _ ⟨g, hg.1, rfl⟩).1,
      fun j => ⟨(F.2 j).1, ⟨h.1, (F.2 j).1.1, (F.2 j).2.1, (F.2 j).2.2.1, z2 j⟩, (F.2 j).2.2.2 (z2 j)⟩⟩
theorem pairsFixingZeros_of_smallGraphMatchedValues (sm : SmallGroupProperties) (sv : SmallGraphTransport) (bv : SmallTowerSecondLemma) (ra : OnePartnerResidues) (pv : SmallGraphMatchedValues) : ResiduesMatched := by
  intro p _ X hp A X' A' n₀ R P e e' k c d d' ev zf zf' mt sj i
  obtain ⟨-, -, tr, -, -⟩ := sv p X hp A X' A' n₀ R P
  obtain ⟨⟨m, E, -, sp⟩, -⟩ := bv p X hp A
  obtain ⟨⟨m', E₂, -, sp'⟩, -⟩ := bv p X' hp A'
  have hE t : A.IsPadicClass p (E t) := (sp _).2 (Submodule.subset_span ⟨t, rfl⟩)
  choose E' hE' using fun t => (tr ℤ_[p] (𝓝 0) (E t) (hE t) (k1_K (hE t))).exists
  choose Φ hΦ using fun i₁ t => exists_Lz_of_Zo (zf i₁).1 (hE t)
  choose Φ' hΦ' using fun j t => exists_Lz_of_Zo (zf' j).1 (hE' t).1
  obtain ⟨N, NR, s1, s2, key⟩ := exists_small_group_of_pairs_fixing_zeros sm bv hp P (zf i).1 (fun j => (zf' j).1) (hΦ i) hΦ'
  obtain ⟨η, zη⟩ := (kummerExponentsExist_holds p hp 2).1
  choose w hw bs using fun s : N => (key s.1 s.2).1.2.2.2
  choose w' hw' bs' using fun (s : N) j => ((key s.1 s.2).2.2 j).2.2
  obtain ⟨L, n, sz⟩ := Lz_and_norm_le_and_Sz_of_Zo hp (zf i).1
  obtain ⟨j, hj⟩ := ra p hp X.ζ X'.ζ N (fun s => (X.res s.1.1, X'.res s.1.2)) m k (d i).φ (d i).z (Φ i) ‖(d i).ρ‖ (fun j => (d' j).φ) (fun j => (d' j).z) Φ' (fun j => ‖(d' j).ρ‖)
    (fun s j => e (w s) - e' (w' s j)) (fun s j t => E t (w s) - E' t (w' s j)) X.ep X'.ep ⟨L.1, fun t => (hΦ i t).1, n, sz⟩
    (fun j => ⟨(Lz_and_norm_le_and_Sz_of_Zo hp (zf' j).1).1.1, fun t => (hΦ' j t).1, (Lz_and_norm_le_and_Sz_of_Zo hp (zf' j).1).2⟩) (fun δ d0 => by
    filter_upwards [eventually_all.2 fun i₁ => Vl_perturbed_sheet hp (zf i₁).1 (hΦ i₁) d0, eventually_all.2 fun j => Vl_perturbed_sheet hp (zf' j).1 (hΦ' j) d0,
      eventually_all.2 fun t => (show ∀ᶠ a : Fin m → ℤ_[p] in 𝓝 0, ‖a t‖ ≤ (p : ℝ)⁻¹ from ((continuous_apply t).norm.tendsto 0).eventually_le_const (by simpa using NeZero.pos p))] with a Ha Ha' sa
    choose y y1 y2 y3 y4 using Ha
    choose y' y1' y2' y3' y4' using Ha'
    have hz : A.IsPadicClass p (e + ∑ t, a t • E t) := (Lz_and_norm_le_and_Sz_of_Zo hp (y3 i)).1.2.2.1
    have hz' : A'.IsPadicClass p (e' + ∑ t, a t • E' t) := (Lz_and_norm_le_and_Sz_of_Zo hp (y3' i)).1.2.2.1
    have mta : MatchAlongGraph A R (e + ∑ t, a t • E t) (e' + ∑ t, a t • E' t) := fun g hg j => by
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, mt g hg j, (hE' _).2 g hg j]
    have iw : ∀ g ∈ N, IsInertiaFixingClasses A (e + ∑ t, a t • E t) (l := 2) 0 g.1 ∧ IsInertiaFixingClasses A' (e' + ∑ t, a t • E' t) (l := 2) 0 g.2 := fun g hg =>
      have K := key g hg
      ⟨⟨K.1.1, K.1.2.2.1.1, K.1.2.1.1, K.1.2.1.2 _ hz, conjAction_eq_self_iff.2 fun _ => rfl⟩, K.2.1, (K.2.2 i).2.1.1, (K.2.2 i).1.1, (K.2.2 i).1.2 _ hz', conjAction_eq_self_iff.2 fun _ => rfl⟩
    obtain ⟨j, N₁, -, r1, v1⟩ := pv p X hp A X' A' n₀ R P _ _ k c (fun i₁ => sheetWithSeriesAndZero (d i₁) _ (y i₁)) (fun j => sheetWithSeriesAndZero (d' j) _ (y' j)) ev (fun i₁ => ⟨y3 i₁, (zf i₁).2⟩) (fun j => ⟨y3' j, (zf' j).2⟩) mta
      (surjective_add_sum_smul_of_norm_le hp sj L.2.2.1 hz sa) η N NR zη iw i
    refine ⟨j, y i, y' j, y1 i, y1' j, y2 i, y2' j, fun s => ?_⟩
    obtain ⟨u, ku, vu⟩ := y4 i s.1.1 (key s.1 s.2).1.2.2.1
    obtain ⟨u', ku', vu'⟩ := y4' j s.1.2 ((key s.1 s.2).2.2 j).2.1
    refine ⟨u, u', ku, ku', ?_⟩
    obtain ⟨K, K0, -, mK⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero r1 s.2
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero K0.ne'
    obtain ⟨x₀, y₀, a1, a2⟩ := v1 _ mK.1
    have i1 (n : ℕ) := (iw _ (pow_mem s.2 n)).1
    have i2 (n : ℕ) := (iw _ (pow_mem s.2 n)).2
    have b1 := perturbedSheet_of_Ok_of_Iw hp zη ((y3 i).1 η zη) i1 (vu _ (hw s) (bs s) η zη) K
    have b2 := perturbedSheet_of_Ok_of_Iw hp zη ((y3' j).1 η zη) i2 (vu' _ (hw' s j) (bs' s j) η zη) K
    have c1 := (((vertexValues_holds p X hp A 2 η _ 0 _ (Ne.symm hp) zη ((y3 i).1 η zη)).2 _ _ _ _ _ _ (i1 _) (i1 _) a1 b1).2 rfl).1
    have c2 := (((vertexValues_holds p X' hp A' 2 η _ 0 _ (Ne.symm hp) zη ((y3' j).1 η zη)).2 _ _ _ _ _ _ (i2 _) (i2 _) a2 b2).2 rfl).1
    have := mul_left_cancel₀ (Nat.cast_add_one_ne_zero K) (c1.symm.trans c2)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination -this)
  refine ⟨j, N, NR, s1, s2, fun g hg n b b' φ φ' H => ?_⟩
  choose a ha using fun t => (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 ((sp _).1 (H t).2.1.2.2.1)
  have e1 : φ = fun t => ∑ i₁, zC p (a t i₁) • Φ i i₁ := funext fun t => formSeries_sum_smul_eq hp (zf i).1 (hΦ i) (a t) (ha t ▸ (H t).2.1)
  have eb t : b' t = ∑ i₁, a t i₁ • E' i₁ := (tr ℤ_[p] (𝓝 0) (b t) (H t).2.1.2.2.1 (k1_K (H t).2.1.2.2.1)).unique ⟨(H t).2.2.2.2.1, (H t).1⟩
    ⟨(sp' _).2 (Submodule.sum_mem _ fun i₁ _ => Submodule.smul_mem _ _ ((sp' _).1 (hE' i₁).1)), fun g hg j => by
      rw [← ha t]
      simp only [Finset.sum_apply, Pi.smul_apply, (hE' _).2 g hg j]⟩
  have e2 : φ' = fun t => ∑ i₁, zC p (a t i₁) • Φ' j i₁ := funext fun t => formSeries_sum_smul_eq hp (zf' j).1 (hΦ' j) (a t) (eb t ▸ (H t).2.2)
  rw [e1, e2]
  exact hj ⟨g, hg⟩ n a
end ProPGrothendieck.CurvesOverTowers
