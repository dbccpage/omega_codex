import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.DiscretelyValuedSubfield
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Forms.ZerosAssembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AnalyticCharacters.Lemmas.Part06

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter Topology ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q}
theorem exists_eq_sum_mul_of_wv (hp : p ≠ 2) {O : Subgroup Q} (ga : HoldsNearIdentity₃ X fun s => ∃ κ, A.IsCompatibleAutomorphismPair s κ ∧ ∀ u, u⁻¹ * κ u ∈ O) {m n : ℕ} {e : Fin m → Q → ℂ_[p]} {l : Fin n → Q → ℂ_[p]} (he : ∀ i, A.HasWeight₂ O 0 (e i)) (hl : ∀ i, A.HasWeight₂ O 1 (l i))
    (un : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O 1 c → ∃! a : (Fin m → ℂ_[p]) × (Fin n → ℂ_[p]), ∀ u ∈ O, c u = ∑ i, a.1 i * e i u + ∑ i, a.2 i * l i u) {c} (hc : A.HasWeight₂ O 1 c) : ∃ b : Fin n → ℂ_[p], ∀ u ∈ O, c u = ∑ i, b i * l i u := by
  obtain ⟨⟨a, b⟩, h, uq⟩ := un c hc.1
  suffices a = 0 from ⟨b, fun u m => by simpa [this] using h u m⟩
  obtain ⟨S, f, k⟩ := nearOne_and (nearOne_and ga hc.2) (nearOne_and (nearOne_forall fun i => (he i).2) (nearOne_forall fun i => (hl i).2))
  obtain ⟨V, v⟩ := (((ev_holds₂ p X hp).2 _ A.mp.rc.1).2.1 0).1
  obtain ⟨U, hU⟩ := ((ev_holds₂ p X hp).1 V v.1).2.2.2 S f
  refine funext fun i => (tt_holds p U (a i) hp).1 (-1) (fun σ m => ?_) (by decide)
  obtain ⟨s, s1, -, rfl⟩ := hU σ m
  obtain ⟨⟨⟨κ, g, g'⟩, k1⟩, k2, k3⟩ := k s s1
  have z : zC p (X.χ s) ≠ 0 := ((X.χ s).isUnit.map (zC p)).ne_zero
  have := uq (fun i => (X.res s)⁻¹ • ((zC p (X.χ s))⁻¹ * a i), fun i => (X.res s)⁻¹ • b i) fun u m => MulAction.injective (X.res s) (mul_left_cancel₀ z (by
    have y := k1 κ g u m
    rw [h _ ((mul_mem_cancel_left (inv_mem m)).1 (g' u)), pow_one] at y
    simp only [k2 _ κ g u m, k3 _ κ g u m, pow_zero, pow_one, one_mul] at y
    have w : ∀ x : ℂ_[p], X.res s • (X.res s)⁻¹ • x = x := smul_inv_smul _
    refine y.symm.trans ?_
    simp only [smul_add, Finset.smul_sum, smul_mul' (X.res s), mul_add, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> erw [w] <;> field_simp <;> rfl))
  have := congrFun (congrArg Prod.fst this) i
  rw [zpow_neg_one]
  exact (inv_smul_eq_iff.1 this).symm
theorem eventually_nhds_zero_iff_norm_le {R : Qb p → Prop} : (∀ᶠ ρ in 𝓝 0, R ρ) ↔ ∃ ε > 0, ∀ ρ, ‖ρ‖ ≤ ε → R ρ := by
  simpa using (Metric.nhds_basis_closedBall (x := (0 : Qb p))).eventually_iff (q := R)
theorem eventually_form_injective_on_finiteDimensional {n : ℕ} (W : Submodule ℚ_[p] (Fin n → ℂ_[p])) [FiniteDimensional ℚ_[p] W] {a : Fin n → Qb p} (h : Fin n → Qb p) (i : ∀ w ∈ W, ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0) :
    ∀ᶠ t in 𝓝 (0 : Qb p), ∀ w ∈ W, ∑ j, ((a + t • h) j : ℂ_[p]) * w j = 0 → w = 0 := by
  let φ (b : Fin n → Qb p) : W →L[ℚ_[p]] ℂ_[p] := ∑ j, (b j : ℂ_[p]) • (ContinuousLinearMap.proj j).comp W.subtypeL
  have e b : Function.Injective (φ b) ↔ ∀ w ∈ W, ∑ j, (b j : ℂ_[p]) * w j = 0 → w = 0 := by simp [injective_iff_map_eq_zero, φ]
  have c : Continuous fun t : Qb p => φ (a + t • h) := continuous_finsetSum _ fun j _ => ((UniformSpace.Completion.continuous_coe _).comp (f := fun t : Qb p => a j + t * h j) (by fun_prop)).smul continuous_const
  simp only [← e] at i ⊢
  exact (ContinuousLinearMap.isOpen_injective.preimage c).mem_nhds (by simpa using i)
end
theorem formInjectivity_statement_of_vanishing_lemmas (hR : RestrictionCompositionFormRules ∧ OrderOfZeroOfForms ∧ GaloisActionAndLayers ∧ WeightsZeroAndOne₂ ∧ GeneratorsAndCharacterOnLine) (bb : BB) (kf : ExistsFixingSubPadicGaloisSubgroup) (ug : VanishingOfVanishingNearOne) (cl : NonvanishingIsOpen) (oi : IndependenceIsOpen) (mv : AdditionalZeroCondition) : LKg := by
  classical
  obtain ⟨co, zo, ga, we, zg⟩ := hR
  rintro p _ X hp Q _ _ _ _ _ _ A O tg s9 S ⟨Z, hZ, hS⟩
  obtain ⟨m, n, e, l, G, -, lw, he, hl, uq⟩ := we p X hp Q A tg O
  obtain ⟨⟨r, x, -, -, gx⟩, zb⟩ := zg p X hp Q A O tg
  obtain ⟨-, un, gk, -⟩ := ga p X hp Q A tg
  replace gk := (gk O.toOpenSubgroup).1
  have zl : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair O.toSubgroup 1 (l i) := fun i => (hl i).1.1
  let U := Submodule.span ℚ_[p] (Set.range fun j i => l i (x j))
  have : FiniteDimensional ℚ_[p] U := .span_of_finite _ (Set.finite_range _)
  obtain ⟨a₀, k, V₀, li, z₀, v₀, i₀⟩ := s9 n G (Finset.univ.image fun ij : Fin n × Fin r => l ij.1 (x ij.2)) _ (preimage_mem_comap hZ) lw
  obtain ⟨Γ, fΓ, gs, r₀⟩ := kf p X hp Q A O tg {∑ i, a₀ i • G i} (Set.singleton_subset_iff.2 z₀.1.1.1) k V₀ (Set.finite_singleton _)
  have c0 : ∑ i, (![1, -1, -1, 1] : Fin 4 → ℤ) i = 0 := by decide
  have key (F : Finset (Fin 4 → Fin k)) : ∃ (a : Fin n → Qb p) (V : Fin k → A.P), ((∀ w ∈ U, ∑ j, (a j : ℂ_[p]) * w j = 0 → w = 0) ∧ (∀ i, X.ev (V i) A.t ∈ Z) ∧ A.I6 O.toSubgroup V ∧
      (∀ s ∈ Γ, s (∑ i, a i • G i) = ∑ i, a i • G i) ∧ A.IsZeroSetRepresentatives O.toSubgroup (∑ i, a i • G i) V ∧ ∀ j, A.IsOrbitStablePlace O.toSubgroup Γ (V j)) ∧
      ∀ i ∈ F, ¬ (i 0 = i 1 ∧ i 2 = i 3 ∨ i 0 = i 2 ∧ i 1 = i 3) → ¬ A.DivisorClassKillsWeightOne O.toSubgroup Γ ![1, -1, -1, 1] (V ∘ i) := by
    induction F using Finset.induction_on with
    | empty =>
      refine ⟨a₀, V₀, ⟨fun w o h => funext fun i => congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun i => ⟨w i, ?_⟩) ((Finset.sum_congr rfl fun i _ => mul_comm _ _).trans h) i),
        v₀, i₀, fun s o => mem_Fx_iff_forall_apply_eq.1 (fΓ o) _ rfl, z₀, r₀⟩, by simp⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 o
      rw [Finset.sum_apply]
      exact sum_mem fun j _ => IntermediateField.smul_mem _ (IntermediateField.subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
    | insert i F _ ih =>
      obtain ⟨a, V, P, b⟩ := ih
      by_cases bad : i 0 = i 1 ∧ i 2 = i 3 ∨ i 0 = i 2 ∧ i 1 = i 3
      · exact ⟨a, V, P, (Finset.forall_mem_insert ..).2 ⟨fun o => absurd bad o, b⟩⟩
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := P
      obtain ⟨H, lH, hH⟩ := mv p X hp Q A O tg Γ _ k V i p3 gs p4 p5 p6 bad
      obtain ⟨h, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 ((lw H).1 lH)
      have q2 : ∀ᶠ ρ : Qb p in 𝓝 0, ∀ j, Metric.closedBall (X.ev (V j) A.t) ‖ρ‖ ⊆ Z := eventually_all.2 fun j => eventually_nhds_zero_iff_norm_le.2 <|
        (Metric.nhds_basis_closedBall.mem_iff.1 ((isClosed_compl_iff.1 (Set.Finite.isClosed hZ)).mem_nhds (p2 j))).imp fun _ o => ⟨o.1, fun _ y => (Metric.closedBall_subset_closedBall y).trans o.2⟩
      have q3 := eventually_nhds_zero_iff_norm_le.2 ((oi p X hp Q A O tg k V p3).imp fun _ o => ⟨o.1, fun ρ y b W => o.2 ρ b W y⟩)
      have q4 := eventually_all.2 fun j => eventually_all.2 fun u => eventually_all.2 fun v => eventually_nhds_zero_iff_norm_le.2
        ((cl p X hp Q A O tg Γ 4 _ _ gs c0 (fun _ => p6 _) (b j u v)).imp fun _ o => ⟨o.1, fun ρ y b W => o.2 ρ b W y⟩)
      obtain ⟨ε, ε0, hε⟩ := eventually_nhds_zero_iff_norm_le.1 ((eventually_form_injective_on_finiteDimensional U h p1).and (q2.and (q3.and q4)))
      obtain ⟨t, ρ, β, W, t1, t2, t3, t4, t5, t6⟩ := hH ε ε0
      rw [show ∑ i, a i • G i + t • ∑ i, h i • G i = ∑ i, (a + t • h) i • G i by simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]] at t3 t4
      obtain ⟨-, y2, y3, y4⟩ := hε ρ t2
      exact ⟨_, W, ⟨(hε t t1).1, fun j => y2 j (t5 j).2.1.1.2.2, y3 β W fun j => ⟨(t5 j).1, (t5 j).2.1⟩, t3, t4, fun j => (t5 j).2.2⟩,
        (Finset.forall_mem_insert ..).2 ⟨fun _ => t6, fun j u v => y4 j u v (β ∘ j) _ fun _ => t5 _⟩⟩
  obtain ⟨a, V, ⟨ij, vS, -, -, ⟨gd, -, ze⟩, rt⟩, ky⟩ := key .univ
  have lG : ∀ i, A.Lw O.toSubgroup (G i) := fun i => (lw _).2 (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨M, hM⟩ := O.toOpenSubgroup.isClosed.isCompact.exists_bound_of_continuousOn (cocycle_finset_sum_and_form_sum (A := A) hp co O.toOpenSubgroup .univ zl fun i => (a i : ℂ_[p])).1.2.1
  have M0 : 0 < |M| + 1 := by positivity
  obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt (Qb p) (inv_pos.2 M0)
  have t2 : (t : ℂ_[p]) ≠ 0 := by rw [← norm_pos_iff, PadicComplex.norm_extends]; exact t0
  have cm : ∀ a b : Qb p, ((a * b : Qb p) : ℂ_[p]) = a * b := fun a b => by simp only [PadicComplex.coe_eq, map_mul]
  obtain ⟨zL, bL⟩ := cocycle_finset_sum_and_form_sum (A := A) hp co O.toOpenSubgroup .univ zl fun i => ((t * a i : Qb p) : ℂ_[p])
  generalize hL : ∑ i, ((t * a i : Qb p) : ℂ_[p]) • l i = L at zL bL
  have e0 : ∀ v, L v = ∑ i, ((t * a i : Qb p) : ℂ_[p]) * l i v := fun v => by rw [← hL, Finset.sum_apply]; rfl
  have e1 : ∀ v, L v = t * ∑ i, (a i : ℂ_[p]) * l i v := fun v => by simp only [e0, cm, Finset.mul_sum, mul_assoc]
  have e2 : ∀ W : A.P, A.bz 1 L W = ∑ i, ((t * a i : Qb p) : ℂ_[p]) * X.ev W (G i) := fun W => by
    rw [bL, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [← (hl i).2]; rfl
  have e3 : ∀ W : A.P, A.bz 1 L W = t * X.ev W (∑ i, a i • G i) := fun W => by
    rw [e2, (sum_smul_mem_and_ev_sum_smul₂ W.2.1 (fun i => (lG i).2.1 W) a).2]
    simp only [PadicComplex.coe_eq, map_mul, map_sum, Finset.mul_sum, mul_assoc]
  have hb : IsBoundedHom O.toSubgroup L := ⟨zL, fun v o => by
    have := hM v o
    rw [Finset.sum_apply] at this
    rw [e1, norm_mul, PadicComplex.norm_extends]
    exact (mul_le_mul t1.le (this.trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))) (norm_nonneg _) (inv_pos.2 M0).le).trans_eq (inv_mul_cancel₀ M0.ne')⟩
  have wv : A.HasWeight₂ O.toSubgroup 1 L := ⟨zL, nearOne_mono (nearOne_and (nearOne_forall fun i => (hl i).1.2) (nearOne_forall fun i => nearOne_res_smul_eq (t * a i))) fun s o κ g v mv => by
    rw [e0, e0, galois_smul_sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [o.1 i κ g v mv, o.2 i]; ring⟩
  have z0 : ∀ i, A.bz 1 L (V i) = 0 := fun i => by
    rw [e3, (ze _).2 ⟨i, 1, ⟨one_mem _, (co_one A.mp).symm ▸ one_mem O.toSubgroup⟩, one_smul _ _⟩]; simp
  refine ⟨L, k, V, ⟨⟨hb, wv, fun i => ?_⟩, fun j z ψ c ow nz zc h => ?_, ?_⟩, fun i => hS (vS i)⟩
  · obtain ⟨J', j1, -, j2⟩ := (co p X hp _ _ _ Q _ A.mp O.toOpenSubgroup).1
    obtain ⟨D, hD⟩ := exists_derivation_parameter_eq_one ev_holds₂ hp A.mp.rc.1
    have ej : (J' : Set X.Au) = A.LayerAutomorphismSet O.toSubgroup := Set.ext j1
    obtain ⟨ρ, b, sh, bd⟩ := zo p X hp _ _ _ Q _ (j2 Q id continuousOn_id fun _ _ _ _ => rfl) n G (fun i => ((t * a i : Qb p) : ℂ_[p])) D 1 hD
      (fun i => ⟨fun s o => (lG i).1 s ((j1 s).1 o), fun W o => (lG i).2.1 ⟨W, o⟩, fun W w w' o => ((lG i).2.2 W w w' o).1⟩) (V i) (V i).2 fun j hj => by
        obtain rfl : j = 0 := by omega
        exact (e2 _).symm.trans (z0 i)
    exact ⟨ρ, b, ej ▸ sh, fun W o => (e2 W).symm ▸ bd W o⟩
  · have e4 : ∀ W, A.bz ψ.1 (ψ.1 - 1) W = z * t * X.ev W (∑ i, a i • G i) := fun W => by
      rw [zb L j z ψ hb ow, mul_assoc, ← e3]; rfl
    refine bb p X hp Q A O.toOpenSubgroup _ ψ.1 c (z * t) tg gd (mul_ne_zero nz t2) zc e4 fun W o => ?_
    obtain ⟨i, cj⟩ := (ze W).1 o
    exact form_zero_at_conjugate_place hp co O.toOpenSubgroup zc cj (h i) (by rw [e4, o]; simp)
  · rintro i _ ⟨o, mo, rfl⟩ qd
    obtain ⟨D, fD, hD⟩ := nearOne_and (nearOne_and gk qd) wv.2
    refine by_contra fun bad => ky i (Finset.mem_univ _) bad (ug p X hp Q A O tg Γ gs 4 _ _ D fD c0 (fun _ => rt _) ⟨o, mo, fun s ms κ γ c g hγ wc => ?_⟩)
    obtain ⟨⟨⟨κ', g', mκ⟩, q⟩, w⟩ := hD s ms.2
    obtain rfl := un s _ _ g g'
    replace mκ := (mul_mem_cancel_left (inv_mem mo)).1 (mκ o)
    have mγ : ∀ j, (A.π ∘ γ) j ∈ O.toSubgroup := fun j => (hγ j).1.2
    have mv := mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mγ 0) (inv_mem (mγ 1))) (inv_mem (mγ 2))) (mγ 3)) mo) (inv_mem mκ)
    obtain ⟨β, hβ⟩ := exists_eq_sum_mul_of_wv hp gk (fun i => (he i).1) (fun i => (hl i).1) uq wc
    obtain ⟨d, hd⟩ := gx _ mv
    have y := ij (fun j => l j _) ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => d j, funext fun j => by
      rw [hd _ (zl j), Finset.sum_apply]; exact Finset.sum_congr rfl fun u _ => Algebra.smul_def (d u : ℚ_[p]) (l j (x u))⟩) ((mul_eq_zero.1 ((e1 _).symm.trans (by
        rw [additive_map_alternating_product zL mγ mo mκ, w κ g o mo, pow_one]
        exact sub_eq_zero.2 (q γ hγ)))).resolve_left t2)
    have := hβ _ mv
    rw [additive_map_alternating_product wc.1 mγ mo mκ, Finset.sum_eq_zero fun j _ => by rw [show l j _ = 0 from congrFun y j, mul_zero]] at this
    rw [← sub_eq_zero.1 this, Fin.sum_univ_four]
    simp [sub_eq_add_neg]
end ProPGrothendieck.HyperbolicCurves
