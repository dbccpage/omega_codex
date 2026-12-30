import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.FormalCocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.InnerElements

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E]
theorem exists_continuous_mulAut_action_of_galois [TopologicalSpace E] [IsTopologicalGroup E] {X : ClosedCurveField p} {Y : ClosedProPSurfaceGroup p} {A : Cu X Y.Q} (tg : A.IsProPGroupOfCurve₂) {ι : E →* X.Au} (ti : Tendsto ι (𝓝 1) (nearOneFilter₂ X)) {κ : E → MulAut Y.Q} (g1 : ∀ e, A.IsCompatibleAutomorphismPair (ι e) (κ e)) :
    ∃ k : E →* MulAut Y.Q, ⇑k = κ ∧ ∀ u, Continuous fun e => k e u := by
  obtain ⟨-, uq, nr, -⟩ := galoisActionAndLayers_holds p X Y.odd Y.Q A tg
  obtain ⟨k, rfl⟩ : ∃ k : E →* MulAut Y.Q, ⇑k = κ := ⟨.mk' κ fun a b => uq _ _ _ (g1 _) (map_mul ι a b ▸ galoisAction_mul (g1 a) (g1 b)), rfl⟩
  refine ⟨k, rfl, fun u => continuous_iff_continuousAt.2 fun g => ?_⟩
  have kt : Tendsto (k · u) (𝓝 1) (𝓝 u) := tendsto_nhds.2 fun W w hu => by
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (w.preimage (continuous_const_mul u)) (by simpa using hu)
    exact (ti.eventually (p := fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ U.toOpenSubgroup) (nr U.toOpenSubgroup).1).mono fun e ⟨κ', a, b⟩ => by simpa [uq _ _ _ a (g1 e)] using hU (b u)
  exact (((g1 g).1.tendsto u).comp (kt.comp ((continuous_const_mul g⁻¹).tendsto' _ _ (inv_mul_cancel g)))).congr fun a => by simp
theorem characteristic_top_subgroup {Q : Type} [Group Q] [TopologicalSpace Q] : SubgroupLayerCondition (⊤ : Subgroup Q) := fun _ _ _ => Iff.rfl
theorem uniform_logarithm_estimates {Y : ClosedProPSurfaceGroup p} (st : NodalCurveWithGroup p Y.Q Y.g) {k : E →* MulAut Y.Q} (sm : ∀ e, ActsTriviallyOnFrattiniQuotient p ⊤ (k e)) {I : Type} [Finite I] (t : I → E) {ψ : Y.Q → ℂ_[p]} {δ : ℝ} (d1 : δ < 1) (d2 : ∀ u, ‖ψ u - 1‖ ≤ δ) :
    ∀ᶠ c₀ : ℕ in atTop, ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ c → (∀ u, ‖c u‖ ≤ 1) → ∀ e u (j : ℕ), c (k (e ^ p ^ j) u) - c u - p ^ j * lg (k e) c u ∈ p2B p (2 * j - c₀) ∧
      ∀ i, lg (k (t i)) c (k (e ^ p ^ j) u) - lg (k (t i)) c u ∈ p2B p (j - c₀) := by
  obtain ⟨h, x, s⟩ := (systemsCocyclesSecondHomology_holds p Y ⊤).1 isOpen_univ
  choose M hM using fun e => (j_p1 p Y st ⊤ h x s characteristic_top_subgroup _ (sm e)).2 δ d1
  obtain ⟨M₀, m0⟩ := ((Set.finite_range t).insert 1).image M |>.bddAbove
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (p2_p1 (p := p))).eventually_ge_atTop M₀] with c₀ hc c a b e u j
  exact ⟨by simpa using p2_in (((hM 1 _ (sm e) ψ c a (fun u _ => ⟨d2 u, b u⟩) u trivial j).1.trans (m0 ⟨_, .inl rfl, rfl⟩)).trans hc),
    fun i => by simpa using p2_in (((hM (t i) _ (sm e) ψ c a (fun u _ => ⟨d2 u, b u⟩) u trivial j).2.trans (m0 ⟨_, .inr ⟨i, rfl⟩, rfl⟩)).trans hc)⟩
theorem logCombination_mapDomain_apply {Q J : Type} [Group Q] (θ : J →₀ ℂ_[p]) (f : J → MulAut Q) (c : Q → ℂ_[p]) (u : Q) : lw (θ.mapDomain f) c u = ∑ i : θ.support, θ i * lg (f i) c u := by
  rw [lw, Finsupp.sum_mapDomain_index (h := fun κ a => a • lg κ c) (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _]
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (Finset.sum_coe_sort _ fun i => θ i * lg (f i) c u).symm
theorem logarithm_prod_action_fst_snd {P Q : Type} [Group P] [Group Q] (m : E →* MulAut P) (k : E →* MulAut Q) : ∃ K : E →* MulAut (P × Q), (∀ e u, K e u = (m e u.1, k e u.2)) ∧
    (∀ e (c : P → ℂ_[p]) u, lg (K e) (c ∘ Prod.fst) u = lg (m e) c u.1) ∧ ∀ e (c : Q → ℂ_[p]) u, lg (K e) (c ∘ Prod.snd) u = lg (k e) c u.2 :=
  ⟨.mk' (fun e => MulEquiv.prodCongr (m e) (k e)) fun a b => by rw [map_mul, map_mul]; rfl, fun _ _ => rfl,
    fun e c u => by simp only [lg, ← map_pow]; rfl, fun e c u => by simp only [lg, ← map_pow]; rfl⟩
theorem d2p_holds : D2' := by
  rintro p _ Y st O h x sy' ch X A tg - rfl Y₀ st₀ A₀ - tg₀ - - - - bad
  have hp := Y.odd
  obtain ⟨h₀, x₀, sy₀⟩ := (systemsCocyclesSecondHomology_holds p Y₀ ⊤).1 isOpen_univ
  obtain ⟨⟨d, y, l, H⟩, -⟩ := exists_dualBasis_and_character_sub_one_bound characterDiscOfFreeGroup_holds Y₀ st₀ sy₀ characteristic_top_subgroup
  obtain ⟨⟨_, _, _, H'⟩, hδ⟩ := exists_dualBasis_and_character_sub_one_bound characterDiscOfFreeGroup_holds Y st sy' ch
  obtain ⟨ρ, hρ⟩ := p2_rho H characteristic_top_subgroup
  obtain ⟨N₀, hN₀⟩ := exists_openSubgroup_trivialOnFrattini H sy₀.1 characteristic_top_subgroup
  obtain ⟨N, hN⟩ := exists_openSubgroup_trivialOnFrattini H' sy'.1 ch
  obtain ⟨-, uq, nr, -⟩ := galoisActionAndLayers_holds p X hp Y.Q A tg
  obtain ⟨-, uq₀, nr₀, -⟩ := galoisActionAndLayers_holds p X hp Y₀.Q A₀ tg₀
  obtain ⟨S, fS, hS⟩ := Eventually.and (f := nearOneFilter₂ X) (Eventually.and (f := nearOneFilter₂ X) (nr₀ N₀).1 (nr N).1) bad
  obtain ⟨E, _, _, _, _, ι, ti, hι⟩ := p2_E hp X A.mp.rc.1 S
  replace hS := fun e => hS (ι e) (Fx_le_Fx_of_subset (Set.subset_insert _ _) ((hι _).2 ⟨e, rfl⟩))
  choose μ f1 f2 using fun e => (hS e).1.1
  choose κ g1 g2 using fun e => (hS e).1.2
  have sc := fun e o => (hS e).2 _ ⟨g1 e, _, f1 e, o⟩
  have sm₀ := fun e => hN₀ _ (f1 e).1 (f2 e)
  have sm := fun e => hN _ (g1 e).1 (g2 e)
  obtain ⟨m, rfl, mc⟩ := exists_continuous_mulAut_action_of_galois tg₀ ti f1
  obtain ⟨k, rfl, kc⟩ := exists_continuous_mulAut_action_of_galois tg ti g1
  have lc : ∀ i u, Continuous fun e => l i (m e u) := fun i u => (H.1 i).2.1.2.1.comp_continuous (mc u) fun _ => trivial
  let ρ' : E →* Matrix (Fin d) (Fin d) ℤ_[p] := ⟨⟨ρ ∘ m, Matrix.ext fun i j => e1_iso.injective (((hρ _ (f1 1).1).1 i j).trans (by simp [(H.1 i).2.2.2, Matrix.one_apply, apply_ite]))⟩,
    fun a b => (congrArg ρ (map_mul m a b)).trans ((hρ _ (f1 a).1).2.2 _ (f1 b).1)⟩
  have r0 : ∀ e i j, zC p (ρ' e i j) = l i (m e (y j)) := fun e => (hρ _ (f1 e).1).1
  have rc : Continuous ρ' := continuous_pi fun i => continuous_pi fun j => e1_iso.isEmbedding.continuous_iff.2 ((lc i _).congr fun e => (r0 e i j).symm)
  refine ⟨_, fS.insert A.t, fun s hs => let ⟨e, q⟩ := (hι s).1 hs; ⟨_, _, q ▸ f1 e, q ▸ g1 e, sm₀ e, sm e⟩, fun θ hθ z ψ o => ?_⟩
  choose t ht₀ ht using fun i : θ.support => show ∃ e, i.1.1 = m e ∧ i.1.2 = k e from
    let ⟨s, hs, a⟩ := hθ i i.2; let ⟨e, q⟩ := (hι s).1 hs; ⟨e, uq₀ _ _ _ a.1 (q ▸ f1 e), uq _ _ _ a.2 (q ▸ g1 e)⟩
  obtain ⟨δ, d1, -, d2⟩ := hδ ψ
  obtain ⟨c₀, e₀, e₁⟩ := ((uniform_logarithm_estimates st₀ sm₀ t (ψ := 1) one_pos (by simp)).and (uniform_logarithm_estimates st sm t d1 fun u => d2 u trivial)).exists
  replace e₀ := fun i => e₀ (l i) (H.1 i).2.1 fun u => (H.1 i).2.2.1 u trivial
  obtain ⟨K, K0, K1, K2⟩ := logarithm_prod_action_fst_snd (p := p) m k
  let Z : Set (Y₀.Q × Y.Q → ℂ_[p]) := {F | (∃ i, F = l i ∘ Prod.fst) ∨ ∃ c, (NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 c ∧ ∀ u, ‖c u‖ ≤ 1) ∧ F = c ∘ Prod.snd}
  choose q hq using fun (ij : Fin d × Fin d) i => show lg (m (t i)) (l ij.1) (y ij.2) ∈ (algebraMap ℚ_[p] ℂ_[p]).fieldRange from
    (AddMonoidHomClass.isometry_of_norm (algebraMap ℚ_[p] ℂ_[p]) padicComplex_norm_algebraMap).isClosedEmbedding.isClosed_range.mem_of_tendsto
      (p2_tend (.of_forall fun j => p2_div (e₀ ij.1 (t i) (y ij.2) j).1)) (.of_forall fun j =>
      show _ ∈ (algebraMap ℚ_[p] ℂ_[p]).fieldRange from mul_mem (inv_mem (pow_mem (natCast_mem _ p) j)) (sub_mem ⟨_, r0 _ _ _⟩ ⟨_, (r0 1 ij.1 ij.2).trans (by simp)⟩))
  obtain ⟨W, cl, hW⟩ := p2_S (Z := {c // NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 c ∧ ∀ u, ‖c u‖ ≤ 1}) (fun c u => c.1 u) fun u => ψ.1 u - 1
  obtain ⟨a, e⟩ := (hW _).1 (p2_rat W (fun i c u => lg (k (t i)) c.1 u) q (fun a o' => by
    obtain ⟨n, n1, n2⟩ := p2_lim (O := ⊤) (Z := Z) (L := fun e => lg (K e)) (c₀ := c₀) (t := t) K (fun _ _ _ => trivial)
      (by
        rintro _ (⟨i, rfl⟩ | ⟨c, b, rfl⟩) u -
        exacts [(H.1 i).2.2.1 _ trivial, b.2 _])
      (by
        rintro e _ (⟨i, rfl⟩ | ⟨c, b, rfl⟩) u - j
        · rw [K0, K1]; exact (e₀ i e u.1 j).1
        · rw [K0, K2]; exact (e₁ c b.1 b.2 e u.2 j).1)
      (by
        rintro s e _ (⟨i, rfl⟩ | ⟨c, b, rfl⟩) u - j
        · rw [K0, K1, K1]; exact (e₀ i e u.1 j).2 s
        · rw [K0, K2, K2]; exact (e₁ c b.1 b.2 e u.2 j).2 s)
      (by
        rintro _ (⟨i, rfl⟩ | ⟨c, b, rfl⟩) u - <;> simp only [K0]
        exacts [lc i _, b.1.2.1.comp_continuous (kc _) fun _ => trivial])
      c9_holds hp ρ' rc (l := fun i => l i ∘ Prod.fst) (y := fun i => (y i, 1)) (fun i => ⟨.inl ⟨i, rfl⟩, trivial⟩) (fun e i j => by rw [K0]; exact r0 e i j) a
      fun i j => by simpa only [K1, ← hq (i, j)] using o' (i, j)
    refine cl.mem_of_tendsto (b := atTop) (f := fun j c u => ((p : ℂ_[p]) ^ j)⁻¹ * (c.1 (k (n j) u) - c.1 u))
      (tendsto_pi_nhds.2 fun c => tendsto_pi_nhds.2 fun u => by simpa [K0, K2] using n2 _ (.inr ⟨c.1, c.2, rfl⟩) (1, u) trivial) (.of_forall fun j => (hW _).2 ?_)
    obtain ⟨α, f⟩ := sc _ ((hρ _ (f1 _).1).2.1 (n1 j)) ψ o
    refine ⟨((p : ℂ_[p]) ^ j)⁻¹ * (α - 1), fun c => ?_⟩
    obtain ⟨b, f⟩ := f c.1 c.2.1
    refine ⟨((p : ℂ_[p]) ^ j)⁻¹ * b, funext fun u => ?_⟩
    have := f u trivial
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination ((p : ℂ_[p]) ^ j)⁻¹ * this) (fun i => θ i) fun ij => by
      simpa only [logCombination_mapDomain_apply, ht₀, ← hq ij, Pi.zero_apply] using congrFun (z _ (H.1 ij.1).2.1) (y ij.2))
  refine ⟨a, fun c zc => ?_⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn zc.2.1
  obtain ⟨r, hr⟩ := NormedField.exists_lt_norm ℂ_[p] (max C 0)
  have r0 : 0 < ‖r‖ := (le_max_right _ _).trans_lt hr
  obtain ⟨c, rfl⟩ : ∃ c', c = r • c' := ⟨r⁻¹ • c, (smul_inv_smul₀ (norm_pos_iff.1 r0) c).symm⟩
  have b : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ ψ.1 c ∧ ∀ u, ‖c u‖ ≤ 1 := ⟨by simpa [inv_smul_smul₀ (norm_pos_iff.1 r0)] using d1_lin r⁻¹ zc ψ.2.1, fun u =>
    le_of_mul_le_mul_left (by simpa using ((hC u trivial).trans (le_max_left _ _)).trans hr.le) r0⟩
  obtain ⟨w, e⟩ := e ⟨c, b⟩
  refine ⟨r * w, fun u _ => ?_⟩
  have f : ∀ i, lg (k (t i)) (r • c) u = r * lg (k (t i)) c u := fun i => Tendsto.limUnder_eq (((p2_tend (.of_forall fun j => p2_div (e₁ c b.1 b.2 (t i) u j).1)).const_mul r).congr fun j => by
    simp only [map_pow, Pi.smul_apply, smul_eq_mul]; ring)
  have := congrFun e u
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, logCombination_mapDomain_apply, ht, f, mul_left_comm _ r, ← Finset.mul_sum] at this ⊢
  linear_combination r * this
end ProPGrothendieck.HyperbolicCurves
