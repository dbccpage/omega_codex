import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalFibres.NormaliserFiniteConjugates

noncomputable section
namespace ProPGrothendieck.NodalFibres
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open AbsoluteGrothendieck.MarkedGraphOfGroups (CuspidalGraphOfGroups IsPadicPower₄)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open scoped Pointwise Matrix
theorem nodalFibre_construction {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} (Z : Ac Y) (X : ClosedCurveField p) (t : X.Ω) (ht : Transcendental (Qb p) t) (r k : ℕ)
    (D E J : Fin (r + 1) → Type) [∀ v, Group (D v)] [∀ v, TopologicalSpace (D v)] [∀ v, Group (E v)] [∀ v, TopologicalSpace (E v)]
    (f : ∀ v, D v →* Y.Q) (m : ∀ v, E v →* Z.E) (ι : ∀ v, D v →* E v) (pr : ∀ v, E v →* padicAbsGaloisGroup p) (gv : Fin (r + 1) → ℕ) (u : Fin (r + 1) → ℤ_[p]ˣ)
    (η : Fin k × Bool → Σ v, J v) (y : ∀ v, J v → Multiplicative ℤ_[p] →* D v) (τ : Fin k → Y.Q)
    (hf : ∀ v, Continuous (f v) ∧ Function.Injective (f v)) (hm : ∀ v, Continuous (m v) ∧ (∀ d, m v (ι v d) = Z.j (f v d)) ∧ ∀ e, pr v e = Z.pr (m v e))
    (hη : Function.Bijective η) (hy : ∀ v c, Continuous (y v c) ∧ Function.Injective (y v c))
    (hV : ∀ v, ∃ L π P e, ∃ B : Finset (Qb p), B.card ≤ 4 * gv v + Nat.card (J v) ∧ relfinrank (Qb p)⟮t⟯ L ≤ gv v + 1 ∧ IsLocallyEquivariantOverGalois X L π (ι v) (pr v) ∧
      ∀ B' ⊇ (B : Set (Qb p)), IsVertexCurve X L t B' π (gv v) P e fun c => y v c (.ofAdd (u v : ℤ_[p])))
    (edge : ∀ i a, τ i * f _ (y _ (η (i, false)).2 a) * (τ i)⁻¹ * f _ (y _ (η (i, true)).2 a) = 1)
    (conn : ∀ φ : Fin (r + 1) → Y.Q → ZMod p, (∀ v, IsLocallyConstant (φ v)) → (∀ v q d, φ v (q * f v d) = φ v q) →
      (∀ i q, φ (η (i, false)).1 (q * τ i) = φ (η (i, true)).1 q) → ∀ v v' q q', φ v q = φ v' q')
    (cnt : ∑ v, gv v + k = Y.g + r) (stb : ∀ v, 3 ≤ 2 * gv v + Nat.card (J v))
    (sur : ∀ σ : Fin k → Y.Q → ZMod p, (∀ i, IsLocallyConstant (σ i)) → (∀ i q a, σ i (q * f _ (y _ (η (i, true)).2 a)) = σ i q) →
      ∃ φ : Fin (r + 1) → Y.Q → ZMod p, (∀ v, IsLocallyConstant (φ v)) ∧ (∀ v q d, φ v (q * f v d) = φ v q) ∧
        ∀ i q, φ (η (i, false)).1 (q * τ i) - φ (η (i, true)).1 q = σ i q) :
    ∃ S, Z.IsBoundedFibreOverLine ⊤ X t S ∧ Set.range (ed S) = Set.range (fun i => f _ (y _ (η (i, true)).2 (.ofAdd 1))) ∧ ∀ v, ∃ w, S.π w '' S.X.PointwiseFixingSubgroup (S.M w) = Set.range (f v) ∧
      (fun b => S.y b (.ofAdd 1)) '' {b | S.vx b = w} = (fun b => f _ (y _ (η b).2 (.ofAdd 1))) '' {b | (η b).1 = v} := by
  classical
  choose L π P e B hB hL hA hX using hV
  let B0 : Finset (Qb p) := insert 0 (Finset.univ.biUnion B)
  have hW := fun v => hX v (B0 : Set (Qb p)) (fun z hz => by
    simp only [B0, Finset.coe_insert, Finset.coe_biUnion]
    exact Or.inr (Set.mem_iUnion₂.2 ⟨v, by simp, hz⟩))
  have hJ : ∀ v, Nat.card {b // (η b).1 = v} = Nat.card (J v) := fun v =>
    Nat.card_congr (((Equiv.ofBijective η hη).subtypeEquiv fun _ => Iff.rfl).trans (Equiv.sigmaSubtype v))
  have hfin : Finite (Σ v, J v) := Finite.of_surjective η hη.2
  have hfJ : ∀ v, Finite (J v) := fun v => Finite.of_injective _ (sigma_mk_injective (β := J) (i := v))
  have hs : ∑ v, Nat.card (J v) = 2 * k := by
    rw [← Nat.card_sigma, ← Nat.card_congr (Equiv.ofBijective η hη)]
    simp [mul_comm]
  have h3 : 3 * (r + 1) ≤ 2 * ∑ v, gv v + 2 * k := by
    have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => stb v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs] at this
    simpa [mul_comm] using this
  have h4 : B0.card ≤ 4 * ∑ v, gv v + 2 * k + 1 := by
    refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_biUnion_le.trans ?_))
    have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hB v
    rwa [Finset.sum_add_distrib, ← Finset.mul_sum, hs] at this
  have h5 : ∀ v, gv v ≤ ∑ v, gv v := fun v => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
  have hP : ∀ v (R : X.ValuationRings → Prop), (∀ b, (η b).1 = v → R (P _ (η b).2)) ↔ ∀ c, R (P v c) := by
    intro v R
    constructor
    · intro h c
      obtain ⟨b, hb⟩ := hη.2 ⟨v, c⟩
      have := h b (by rw [hb])
      rwa [hb] at this
    · rintro h b rfl
      exact h _
  have hS : ∀ c c' : Σ v, J v, c.1 = c'.1 → ∀ s ∈ X.PointwiseFixingSubgroup (L c.1), s • P _ c.2 = P _ c'.2 → c = c' := by
    rintro ⟨v, c⟩ ⟨v', c'⟩ h s hs h'
    obtain rfl : v = v' := h
    exact congrArg _ ((hW v).sep c c' s hs h')
  have hAr : ∀ v (U : OpenSubgroup Z.E), ∃ T : Set X.Ω, T.Finite ∧ ∀ s ∈ X.PointwiseFixingSubgroup T, ∃ a ∈ (⊤ : Subgroup Z.E), a ∈ U ∧ Z.pr a = X.res s ∧
      ∀ γ ∈ X.PointwiseFixingSubgroup (L v), s * γ * s⁻¹ ∈ X.PointwiseFixingSubgroup (L v) ∧ f v (π v (s * γ * s⁻¹)) = Z.κ a (f v (π v γ)) := by
    intro v U
    obtain ⟨T, hT, h⟩ := hA v (U.comap (m v) (hm v).1)
    refine ⟨T, hT, fun s hs => ?_⟩
    obtain ⟨a, ha, h1, h2⟩ := h s hs
    refine ⟨m v a, trivial, ha, ((hm v).2.2 a).symm.trans h1, fun γ hγ => ⟨(h2 γ hγ).1, Z.con.2.1 ?_⟩⟩
    have := congrArg (m v) (h2 γ hγ).2
    rw [map_mul, map_mul, map_inv, (hm v).2.1, (hm v).2.1] at this
    exact this.trans (Z.inn _ _).1.symm
  refine ⟨{
    X := X, t := t, B := B0, r := r, k := k, M := L, π := fun v s => f v (π v s), gv := gv, u := u
    vx := fun b => (η b).1, P := fun b => P _ (η b).2, e := fun b => e _ (η b).2
    y := fun b => (f _).comp (y _ (η b).2), τ := τ, tr := ht
    fin := ⟨B0.finite_toSet, ⟨0, by simp [B0]⟩⟩
    curveCondition := fun v => (hW v).curveCondition
    mul := fun v s hs s' hs' => by rw [(hW v).mul s hs s' hs', map_mul]
    con := fun v N => (hW v).con (N.comap (f v) (hf v).1)
    et := fun v => (hW v).et
    ker := fun v s => by
      rw [map_eq_one_iff _ (hf v).2, (hW v).ker s]
      exact forall_congr' fun N => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_left <|
        forall_congr' fun V => imp_congr_right fun _ => imp_congr_left (hP v fun W => ∀ s ∈ X.PointwiseFixingSubgroup (L v), s • W ≠ V).symm
    sep := fun b b' h s hs h' => hη.1 (hS _ _ h s hs h')
    marking₂ := fun b => ⟨((hW _).marking₂ _).1, (hf _).1.comp (hy _ _).1, (hf _).2.comp (hy _ _).2, ((hW _).marking₂ _).2.1,
      fun s hs => congrArg (f _) (((hW _).marking₂ _).2.2 s hs)⟩
    edge := edge
    conn := fun φ h1 h2 h3 => conn φ h1 (fun v q d => by
      obtain ⟨s, hs, rfl⟩ := (hW v).ont d
      exact h2 v q s hs) h3
    cnt := cnt
    stb := fun v => by rw [hJ]; exact stb v
    sur := fun σ h1 h2 => by
      obtain ⟨φ, a1, a2, a3⟩ := sur σ h1 h2
      exact ⟨φ, a1, fun v q s _ => a2 v q _, a3⟩ }, ⟨rfl, hAr, ?_, ?_, ?_, fun v => ?_⟩, rfl, fun v => ⟨v, Set.ext fun q => ⟨fun ⟨s, _, e⟩ => ⟨_, e⟩, fun ⟨d, e⟩ => ((hW v).ont d).imp fun s a => ⟨a.1, (congrArg (f v) a.2).trans e⟩⟩, rfl⟩⟩
  · show r ≤ _
    omega
  · show k ≤ _
    omega
  · show (B0 : Set (Qb p)).ncard ≤ _
    rw [Set.ncard_coe_finset]
    omega
  · show relfinrank (Qb p)⟮t⟯ (L v) ≤ _
    have := hL v
    have := h5 v
    omega
theorem nodalFibre_N1 : GraphTransport → N1 := by
  have hDI := weightCriterion_di_holds
  have hDN := weightCriterion_dn_holds
  have hVX := weightCriterion_vx_holds
  have hSU := weightCriterion_su_holds
  intro tg p _ Y Z φ hE hφ hW hH hN X t ht
  obtain ⟨c1, c2, hP, hS, hw, hh⟩ := hDI p Y Z φ hE hφ
  have hπ : Continuous Z.pr.rangeRestrict := Z.con.2.2.subtype_mk _
  have hC : NodalSurfaceGroup.IsCyclotomicSurfaceExtension p Z.pr.rangeRestrict (tp (φ ∘ Y.a)) (tp (φ ∘ Y.b)) :=
    ⟨hE.2, hπ, Z.pr.rangeRestrict_surjective, hP, hS, fun e => (hh e).1 (hH e), hw.1 hW⟩
  have : CompactSpace Z.pr.rangeRestrict.ker := Function.Surjective.compactSpace c1 φ.surjective
  have hn : NodalSurfaceGroup.HasNode Z.pr.rangeRestrict := by
    by_contra h
    exact hN ((hDN p Y Z φ hE hφ).2 fun c hc _ h' => h ⟨c, hc, h'⟩)
  obtain ⟨k, G, k0, hG, -, hNo, -, -, -, -, C, u, hCr⟩ := NodalSurfaceGroup.nodalTheoremClosed_holds p Y.odd _ _ _ _ _ _ X.ζ hC hn X.ep
  choose w w1 w2 w3 w4 using (NodalSurfaceGroup.nodal_malnormality p _ _ _ _ hP hS).2.2.1
  have hD : ∀ v (c : MarkedGraphOfGroups.FlagAtVertex G v) a, w (G.y c.1) a ∈ G.D v := fun v c a => by
    have h1 : Cyc (G.y c.1) ≤ G.D v :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 (MarkedGraphOfGroups.yAt G v c).2) (hG.1.1 v).1
    exact h1 (w3 _ ▸ ⟨a, rfl⟩)
  let y : ∀ v, MarkedGraphOfGroups.FlagAtVertex G v → Multiplicative ℤ_[p] →* G.D v := fun v c => (w (G.y c.1)).codRestrict _ (hD v c)
  have hy : ∀ v c, Continuous (y v c) ∧ Function.Injective (y v c) := fun v c =>
    ⟨(w1 _).subtype_mk _, fun a b h => w4 _ (NodalSurfaceGroup.flag_generator_maximal_procyclic hG.1 hG.2.1 c.1).1 (congrArg Subtype.val h)⟩
  have hy1 : ∀ v, (fun c => y v c (.ofAdd 1)) = MarkedGraphOfGroups.yAt G v := fun v => funext fun c => Subtype.ext (w2 _)
  obtain ⟨S, h, m1, m2⟩ := nodalFibre_construction Z X t ht G.r k (fun v => G.D v) (fun v => MarkedGraphOfGroups.VertexStabiliser₂ G v) (MarkedGraphOfGroups.FlagAtVertex G)
    (fun v => φ.symm.toMonoidHom.comp (G.D v).subtype) (fun v => (MarkedGraphOfGroups.VertexStabiliser₂ G v).subtype) (MarkedGraphOfGroups.inc G) (fun v => MarkedGraphOfGroups.prj _ (MarkedGraphOfGroups.VertexStabiliser₂ G v)) G.gv u
    (fun b => ⟨G.vx (.inl b), .inl b, rfl⟩) y (fun i => φ.symm (G.t i))
    (fun v => ⟨c2.comp continuous_subtype_val, φ.symm.injective.comp Subtype.val_injective⟩)
    (fun v => ⟨continuous_subtype_val, fun d => by
      have := hφ (φ.symm d.1)
      rw [MulEquiv.apply_symm_apply] at this
      exact this, fun _ => rfl⟩)
    ⟨fun b b' h => Sum.inl_injective (congrArg (fun c : Σ v, MarkedGraphOfGroups.FlagAtVertex G v => c.2.1) h), by
      rintro ⟨v, b | j, rfl⟩
      · exact ⟨b, rfl⟩
      · exact j.elim0⟩ hy
    (fun v => by
      have := NodalSurfaceGroup.compactSpace_vertexGroup hC hG v
      have := NodalSurfaceGroup.compactSpace_vertexStabiliser (NodalSurfaceGroup.nodal_stabiliser_theorem p) Y.odd hC hG hNo v
      exact hVX p X (G.D v) (MarkedGraphOfGroups.VertexStabiliser₂ G v) (MarkedGraphOfGroups.FlagAtVertex G v) (C v) _ _ (y v) (u v) (G.gv v) (fun c => (hy v c).1)
        (NodalSurfaceGroup.curveHypotheses_vertexStabiliser (NodalSurfaceGroup.nodal_stabiliser_theorem p) Y.odd hC hG hNo v).2.2.2.1 (by rw [hy1]; exact hCr v) Y.odd t ht)
    (fun i a => by
      have h1 : MarkedGraphOfGroups.IsPadicPower₄ p _ a.toAdd _ := MarkedGraphOfGroups.padicPower_conj (G.t i) ⟨w (G.y (.inl (i, false))), w1 _, w2 _, rfl⟩
      have h2 : MarkedGraphOfGroups.IsPadicPower₄ p _ a.toAdd _ := MarkedGraphOfGroups.padicPower_inv_inv ⟨w (G.y (.inl (i, true))), w1 _, w2 _, rfl⟩
      rw [eq_inv_of_mul_eq_one_left (hG.1.2.1 i)] at h1
      have h3 := congrArg φ.symm (mul_eq_one_iff_eq_inv.2 (MarkedGraphOfGroups.padicPower_unique h1 h2))
      rw [map_mul, map_mul, map_mul, map_inv, map_one] at h3
      exact h3)
    (fun ψ h1 h2 h3 v v' q q' => by
      have := hG.2.2.1 (fun v f => ψ v (φ.symm f)) (fun v => (h1 v).comp_continuous c2)
        (fun v f d hd => by rw [map_mul]; exact h2 v _ ⟨d, hd⟩) (fun i f => by rw [map_mul]; exact h3 i _) v v' (φ q) (φ q')
      simpa only [MulEquiv.symm_apply_apply] using this)
    hG.2.2.2.1
    (fun v => by
      rw [← Nat.card_congr (G.ev v), Nat.card_eq_fintype_card, Fintype.card_fin]
      exact (hG.1.1 v).2.1.2.1)
    (fun σ h1 h2 => by
      obtain ⟨ψ, a1, a2, a3⟩ := hSU p _ k G hP hG.1 hG.2.2.2.2.1 (fun i f => σ i (φ.symm f)) (fun i => (h1 i).comp_continuous c2)
        (fun i f => by
          rw [map_mul, show G.c i = w (G.y (.inl (i, true))) (.ofAdd 1) from (w2 _).symm]
          exact h2 i _ _)
      refine ⟨fun v q => ψ v (φ q), fun v => (a1 v).comp_continuous c1, fun v q d => ?_, fun i q => ?_⟩
      · show ψ v (φ (q * φ.symm d.1)) = _
        rw [map_mul, MulEquiv.apply_symm_apply]
        exact a2 v _ _ d.2
      · have := a3 i (φ q)
        rw [MulEquiv.symm_apply_apply] at this
        show ψ _ (φ (q * φ.symm (G.t i))) - _ = _
        rw [map_mul, MulEquiv.apply_symm_apply]
        exact this)
  obtain ⟨G', σ, g1, g2, g3, g4⟩ := tg p _ _ φ.symm k _ G c2 c1 hG
  have gc : ∀ i, G'.c i = φ.symm (G.c i) := fun i => congrFun g2 _
  refine ⟨S, h, k, G', k0, g1, ⟨m1.trans (congrArg _ (funext fun i => ((gc i).trans (congrArg φ.symm (w2 _).symm)).symm)), fun v => (m2 (σ v)).imp fun x a => ⟨a.1.trans ?_, a.2.trans ?_⟩⟩, fun z hz fo => ?_⟩
  rotate_left
  · rw [g4]
    exact Set.ext fun q => ⟨fun ⟨d, e⟩ => ⟨d.1, d.2, e⟩, fun ⟨d, a, e⟩ => ⟨⟨d, a⟩, e⟩⟩
  · rw [g2]
    refine Set.ext fun q => ⟨fun ⟨b, a, e⟩ => ⟨.inl b, σ.injective ((congrFun g3 _).symm.trans a), (congrArg φ.symm (w2 _).symm).trans e⟩, ?_⟩
    rintro ⟨b | j, a, e⟩
    exacts [⟨b, (congrFun g3 _).trans (congrArg σ a), (congrArg φ.symm (w2 _)).trans e⟩, j.elim0]
  · classical
    obtain ⟨T, hT⟩ := exists_finset_conj_cyclic_of_finite_orbit Z hz fo
    obtain ⟨i, hi⟩ := (hNo (φ z) (maxCyc_map_mulEquiv φ c1 c2 hz) fun ⟨i, _⟩ => i.elim0).1 ⟨T.image φ, fun γ c' e => by
      obtain ⟨a, b, c⟩ := hT γ
      obtain rfl : c' = φ (Z.κ γ z) := Subtype.ext (by rw [e, hφ, hφ, (Z.inn _ _).1])
      exact ⟨_, Finset.mem_image_of_mem _ b, conjCyc_map_mulEquiv φ c1 c⟩⟩
    exact ⟨i, by simpa [gc] using conjCyc_map_mulEquiv φ.symm c2 hi⟩
theorem ng_of_n1 : N1 → NodalFibreWithGraph := by
  intro n1 p _ Y Z A lo we h ns X t ht
  obtain ⟨Z', ex, l1, l2⟩ := weightCriterion_qu_holds p Y Z A lo
  let φ : Y.Q ≃* Z'.pr.rangeRestrict.ker := (MonoidHom.ofInjective Z'.con.2.1).trans (MulEquiv.subgroupCongr (by rw [MonoidHom.ker_rangeRestrict, ex.1]))
  have h2 : ∀ e, Z'.H2 e := fun e => by
    obtain ⟨e', -, a, b⟩ := l2.1 e trivial
    have := h e'
    rwa [Ac.H2, a, b] at this
  have fo : ∀ x, PreservesCyclicConjugacyNearOne Z A x → PreservesCyclicConjugacyNearOne Z' ⊤ x := fun x => nr_pr_kappa_of_le l2 fun _ c => ∃ q, c x ∈ Cyc (q * x * q⁻¹)
  obtain ⟨S, f, k, G, a, b, c, d⟩ := n1 p Y Z' φ ex (fun _ => rfl) (we_of_le l2 we) h2 (fun n => ns fun x o k => n x o (fo x k)) X t ht
  exact ⟨S, fi_of_le l2 f, k, G, a, b, c, fun z m k => d z m (fo z k)⟩
end ProPGrothendieck.NodalFibres
