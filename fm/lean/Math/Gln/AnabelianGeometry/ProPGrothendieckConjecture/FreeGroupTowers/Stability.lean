import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.DeepLevelWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Towers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.LevelGenerators

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup ProPGrothendieck.MetabelianQuotients
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
theorem st_c (hp : p ≠ 2) {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    {n : ℕ} {S : Finset (Place (Qb p) M)} (hc : S.card = n) (c0 : Fin n) (h3 : 3 ≤ 2 * gen (Qb p) M + n) {π : GaM M →* F} (hπ : Grp p S π) : ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p))
      (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (s : G1 →* RingAut (AlgebraicClosure M)) (α β : Fin (gen (Qb p) M) → F) (y : Fin n → F),
      MarkedGaloisHypotheses p H0 F ρ α β y ∧ Act p ρ1 ρ ∧ HasHodgeTateHomology ρ1 ∧ OnlyWeightsZeroOne p ρ ∧ Sec p M s ∧ IsConjugationAction₂ p s π ρ1 := by
  classical
  have h := ProPCurveIsomorphisms.isomorphism_hypotheses_hold p
  let b : Fin n → Place (Qb p) M := fun c => (S.equivFinOfCardEq hc).symm c
  have hb : Function.Injective b := Subtype.val_injective.comp (S.equivFinOfCardEq hc).symm.injective
  have hS : ∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V := fun V =>
    ⟨fun h => ⟨S.equivFinOfCardEq hc ⟨V, h⟩, by simp [b]⟩, fun ⟨c, e⟩ => e ▸ ((S.equivFinOfCardEq hc).symm c).2⟩
  obtain ⟨⟨ε, hε⟩, -, h3⟩ := h.grp (Qb p) M (AlgebraicClosure M) S
  obtain ⟨hP, h4⟩ := h3 F π hπ
  choose O hO using fun c : Fin n => (h.pow (Qb p) M (AlgebraicClosure M) ε (b c) hε).1
  choose γ hγ using fun c : Fin n => h4 ε hε (b c) (O c) (hO c)
  obtain ⟨G1, s, hG1, hle, hs, hf, hfB, hsO⟩ := h.sec M (AlgebraicClosure M) S ∅ (b c0) (O c0) ⊤ (hO c0) isOpen_univ
  obtain ⟨H0, ρ1, ρ, ha, hj⟩ := h.rho M (AlgebraicClosure M) F π S G1 s hG1 hπ hs hf
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  have hi := (algebraMap M (AlgebraicClosure M)).injective
  have hsemi : ∀ (σ : G1) (c : Qb p), a σ (algebraMap (Qb p) M c) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) c) :=
    fun σ c => hi (by rw [← hsa, hs.1])
  have hfx : ∀ (σ : G1) (c : Fin n) (z : M), z ∈ (b c).1 ↔ a σ z ∈ (b c).1 :=
    fun σ c z => hf (b c) ((hS _).2 ⟨c, rfl⟩) σ z _ (hsa σ z)
  have hX : IsCurve1 p ρ1 (fun c => π (γ c)) (gen (Qb p) M) := by
    refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, S, π, a, ε, rfl, hb, hS,
      hπ.1, hπ.2.1, fun δ => (hπ.2.2 δ).trans (fixesMaxProPUnramifiedOutside_iff₂ S δ).symm, fun z => ?_,
      fun σ => ⟨hsemi σ, hfx σ, s σ, hsa σ, hj σ⟩, hε,
      fun c => ⟨O c, γ c, (hγ c).1.1, (hγ c).1.2, IsConj.refl _, (hγ c).2⟩⟩
    obtain ⟨U, hU, h⟩ := hs.2.2 (algebraMap M (AlgebraicClosure M) z)
    exact ⟨U, hU, fun σ hσ => hi (by rw [← hsa, h σ hσ])⟩
  obtain ⟨α, β, y, hy, hc0, hM, hE, hH, hW, hX'⟩ := h.conv hp G1 H0 F ρ1 ρ _ n _ c0 (by omega) ha hX
  exact ⟨G1, H0, ρ1, ρ, s, α, β, y, hM, ha, hH, hW, hs, hj⟩
theorem st_t {r : ℕ} (h : Fr p F r) (T : BranchedGaloisCover (Qb p) F) (m : Max T r) : ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (H0 : Subgroup (padicInertiaSubgroup p)) (ρ1 : G1 →* MulAut F) (ρ : H0 →* MulAut F) (t : G1 → RingAut T.KK)
    (g n : ℕ) (α β : Fin g → F) (y : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β y ∧ Act p ρ1 ρ ∧ HasHodgeTateHomology ρ1 ∧ OnlyWeightsZeroOne p ρ ∧ ∀ (B : Finset T.KK) (W : Subgroup (padicAbsGaloisGroup p)), IsOpen (W : Set (padicAbsGaloisGroup p)) →
      ∃ c : Finset (Qb p), ∀ σ : padicAbsGaloisGroup p, (∀ x ∈ c, σ x = x) → σ ∈ W ∧ ∃ o, T.LiesOverWithActionFixing σ (t ⟨σ, o⟩) (ρ1 ⟨σ, o⟩) B := by
  obtain ⟨p2, P, r2, e, f⟩ := h
  obtain ⟨n, S, a, b, c, d⟩ := m
  obtain ⟨R⟩ := rep_ex T
  obtain ⟨S', u, v⟩ := rep_unr p R P S d
  have := infinite_places (k := Qb p) (F := R.M)
  obtain ⟨U, u1, u2⟩ := Infinite.exists_superset_card_eq S' _ u
  replace v : ∀ γ, FixesMaxProPUnramifiedOutside p U γ → R.π γ = 1 := fun γ o => v γ fun N a b c d => o N a b c fun V O q => d V O (mt (u1 ·) q)
  obtain ⟨g1, g2⟩ := unramifiedQuotientGenusBound_holds₃ p _ R.M U r F e R.π (Finset.card_pos.1 (u2 ▸ b.card_pos)) P f R.cont R.surj v
  obtain rfl := rep_gen R a
  obtain ⟨G1, H0, ρ1, ρ, s, α, β, y, h1, h2, h3, h4, hs, hj⟩ := st_c p2 u2 ⟨0, b.card_pos⟩ (by omega) ⟨R.cont, R.surj, fun γ => .trans ⟨g2 (u2 ▸ c) γ, v γ⟩ (fixesMaxProPUnramifiedOutside_iff₂ U γ)⟩
  have inv : ∀ (σ : G1) w, s σ⁻¹ (s σ w) = w := fun σ w => by rw [map_inv]; exact (s σ).symm_apply_apply w
  have j := fun σ : G1 => as_conj (M := R.M) (s σ) fun z => (hs.2.1 σ⁻¹ z).imp fun _ e => by rw [← e]; simpa using inv σ⁻¹ _
  have k2 : ∀ (σ : G1) w, w ∈ Set.range R.ι → s σ w ∈ Set.range R.ι := fun σ w o => (R.img _).2 fun γ q => let ⟨δ, e⟩ := j σ⁻¹ γ; (s σ⁻¹).injective (by
    rw [← e, inv, (R.img w).1 o δ ((hj _ _ _ e).trans (by rw [q, map_one]))])
  have k3 : ∀ (σ : G1) w, w ∈ (algebraMap R.M (AlgebraicClosure R.M)).range → s σ w ∈ (algebraMap R.M _).range := by
    rintro σ _ ⟨m, rfl⟩; exact (hs.2.1 σ m).imp fun _ => .symm
  choose t κ t1 t2 t3 using fun σ => (towerMapsRestrictExtend_holds _ _ T T R R).1 (s σ) (fun w => ⟨fun h => inv σ w ▸ k3 σ⁻¹ _ h, k3 σ w⟩) fun w => ⟨fun h => inv σ w ▸ k2 σ⁻¹ _ h, k2 σ w⟩
  obtain rfl : ρ1 = κ := funext fun σ => MulEquiv.ext (R.surj.forall.2 fun γ => let ⟨δ, e⟩ := j σ γ; (hj _ _ _ e).symm.trans (t3 σ γ δ e))
  choose O o1 o2 using hs.2.2
  refine ⟨G1, H0, ρ1, ρ, t, _, _, α, β, y, h1, h2, h3, h4, fun B W w => ((openSubgroupsFiniteConstants_holds p).2 (W ⊓ (G1 ⊓ ⨅ z : B, O (R.ι z))) (by
    simp only [Subgroup.coe_inf, Subgroup.coe_iInf]; exact w.inter (h2.1.inter (isOpen_iInter_of_finite fun _ => o1 _)))).imp fun c q σ l => ⟨(q σ l).1, (q σ l).2.1, fun x => R.ι.injective ?_, t2 _,
      fun z m => R.ι.injective ((t1 ..).trans (o2 _ _ (Subgroup.mem_iInf.1 (q σ l).2.2 ⟨z, m⟩)))⟩⟩
  rw [t1, ← R.j.commutes, ← R.j.commutes, R.ovr, R.ovr, hs.1]
theorem auxiliary_conclusion (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] (r : ℕ) : FreeTowerSolutionStable p Q r := by
  classical
  rintro hF T _ ⟨T1, θ, m, hθ, rfl⟩
  obtain ⟨G1, H0, ρ1, ρ, t, g, n, α, β, y, h1, h2, h3, h4, h5⟩ := st_t hF T1 m
  obtain ⟨B1, hK⟩ : ∃ B1 : Finset T1.KK, ∀ (Ω : Type) [Field Ω] (e : T1.KK →+* Ω) (s : RingAut Ω) (σ : padicAbsGaloisGroup p), (∀ c, s (e (algebraMap _ _ c)) = e (algebraMap _ _ (σ c))) →
      (∀ z ∈ B1, s (e z) = e z) → ∀ w, s w ∈ Set.range e ↔ w ∈ Set.range e := by
    obtain ⟨B, -, b, -⟩ := exists_finset_determining_map_up_to_subgroup T1 ⊤ isOpen_univ
    obtain ⟨c, q⟩ := h5 B ⊤ isOpen_univ
    refine ⟨B ∪ c.image (algebraMap _ _), fun Ω _ e s σ a l w => ?_⟩
    obtain ⟨-, o, o1, -, o3⟩ := q σ fun x u => (algebraMap _ T1.KK).injective (e.injective ((a x).symm.trans (l _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ u)))))
    have := tower_isGalois_fixedField_top T1
    obtain ⟨u, v⟩ := tw_n (M := fx _ T1.af ⊤) ⊤ ((s.toRingHom.comp e).comp (algebraMap _ _)) (e.comp (t ⟨σ, o⟩).toRingHom) fun z => b Ω (s.toRingHom.comp e) (e.comp (t ⟨σ, o⟩).toRingHom)
      (fun x => (a x).trans (congrArg e (o1 x).symm))
      (fun z u => (l z (Finset.mem_union_left _ u)).trans (congrArg e (o3 z u).symm)) z ((tower_mem_fixedField_iff ..).1 z.2)
    exact ⟨fun ⟨z, x⟩ => ⟨u.symm ((t ⟨σ, o⟩).symm z), s.injective ((v ⟨_, trivial⟩).symm.trans (by simpa using x))⟩, fun ⟨z, x⟩ => ⟨_, (v ⟨z, trivial⟩).trans (congrArg s x)⟩⟩
  have k : ∀ (σ : padicAbsGaloisGroup p) τ κ B, B1.image θ ⊆ B → T.LiesOverWithActionFixing σ τ κ B → ∀ z, τ z ∈ θ.fieldRange ↔ z ∈ θ.fieldRange := fun σ τ κ B l o => hK _ θ.toRingHom τ σ
    (fun c => (congrArg τ (θ.commutes c)).trans ((o.1 c).trans (θ.commutes _).symm)) fun z u => o.2.2 _ (l (Finset.mem_image_of_mem _ u))
  refine ⟨fun B B' => ?_, ⟨_, fun σ τ κ => k σ τ κ _ le_rfl⟩, (st_w h1 h2 h3 h4).imp fun N => .imp_right fun s V l o => ?_⟩
  · obtain ⟨R⟩ := rep_ex T
    have : CharZero R.M := charZero_of_injective_algebraMap (algebraMap (Qb p) R.M).injective
    have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := R.M)
    obtain ⟨V⟩ : Nonempty (Place (Qb p) R.M) := inferInstance
    obtain ⟨O, hV⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := AlgebraicClosure R.M) V.1
    obtain ⟨G, s, hG, -, hs, -, hB, -⟩ := CurveSurfaceGroup.semilinear_action_closure_holds p R.M (AlgebraicClosure R.M) ∅ ((B ∪ B' ∪ B1.image θ).image R.ι) V O ⊤ hV
      isOpen_univ
    obtain ⟨c, hc⟩ := (openSubgroupsFiniteConstants_holds p).2 G hG
    have cst : ∀ x, R.ι (algebraMap (Qb p) T.KK x) = algebraMap R.M _ (algebraMap (Qb p) R.M x) := fun x => by
      rw [← R.j.commutes, R.ovr]
    have fx' : ∀ (σ : G), ∀ z ∈ B ∪ B' ∪ B1.image θ, s σ (R.ι z) = R.ι z := fun σ z hz => hB σ _ (Finset.mem_image_of_mem _ hz)
    have inv : ∀ (σ : G) w, s σ⁻¹ (s σ w) = w := fun σ w => by
      rw [map_inv]; exact (s σ).symm_apply_apply w
    have k1 : ∀ (σ : G) z, ∃ z', s σ (R.ι (θ z)) = R.ι (θ z') := fun σ z => by
      have hc' : ∀ x, s σ ((R.ι.comp (θ : T1.KK →+* T.KK)) (algebraMap (Qb p) T1.KK x)) =
          (R.ι.comp (θ : T1.KK →+* T.KK)) (algebraMap (Qb p) T1.KK ((σ : padicAbsGaloisGroup p).toRingEquiv x)) := fun x => by
        show s σ (R.ι (θ _)) = R.ι (θ _)
        rw [θ.commutes, θ.commutes, cst, cst, hs.1]
        rfl
      obtain ⟨z', h⟩ := (hK _ (R.ι.comp (θ : T1.KK →+* T.KK)) (s σ) _ hc' (fun z hz => fx' σ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))) _).2 ⟨z, rfl⟩
      exact ⟨z', h.symm⟩
    have k2 : ∀ (σ : G) w, w ∈ Set.range R.ι → s σ w ∈ Set.range R.ι := fun σ => keeps_tower_of_keeps_subtower R θ hθ _ (hs.2.1 σ) (k1 σ)
    have k3 : ∀ (σ : G) w, w ∈ (algebraMap R.M (AlgebraicClosure R.M)).range → s σ w ∈ (algebraMap R.M _).range := by
      rintro σ _ ⟨m, rfl⟩
      obtain ⟨m', h⟩ := hs.2.1 σ m
      exact ⟨m', h.symm⟩
    refine ⟨c, fun σ hσ => ?_⟩
    let σ' : G := ⟨σ, hc σ hσ⟩
    obtain ⟨τ, κ, t1, t2, -⟩ := (towerMapsRestrictExtend_holds _ _ T T R R).1 (s σ') (fun w => ⟨fun h => inv σ' w ▸ k3 σ'⁻¹ _ h, k3 σ' w⟩)
      (fun w => ⟨fun h => inv σ' w ▸ k2 σ'⁻¹ _ h, k2 σ' w⟩)
    have ov : ∀ D : Finset T.KK, D ⊆ B ∪ B' → T.LiesOverWithActionFixing σ τ κ D := fun D hD =>
      ⟨fun x => R.ι.injective (by rw [t1, cst, cst, hs.1]), t2,
        fun z hz => R.ι.injective (by rw [t1, fx' _ _ (Finset.mem_union_left _ (hD hz))])⟩
    exact ⟨τ, τ, κ, ov _ Finset.subset_union_left, ov _ Finset.subset_union_right, trivial⟩
  obtain ⟨d, f, f1, f2, f3⟩ := s V l o
  obtain ⟨-, P, r2, e, fr⟩ := hF
  have := riemannHurwitzFree_holds p Q P ⟨_, e, fr⟩ V o
  rw [RankFormulas.finrank_hc_eq_of_freeSys p ⊤ isOpen_univ e fr] at this
  obtain ⟨u, w⟩ : ∃ u : Fin d → Q → ℂ_[p], ∀ i (v : V), u i v = (f i).1 v := ⟨fun i v => if h : v ∈ V then (f i).1 ⟨v, h⟩ else 0, fun i v => dif_pos v.2⟩
  have a : ∀ i, ∀ v ∈ V, ∀ v' ∈ V, u i (v * v') = u i v + u i v' := fun i v h v' h' => by simpa [← w] using (f i).2.2 ⟨v, h⟩ ⟨v', h'⟩
  refine ⟨d, by rw [rk, Nat.mul_sub_one]; have := Nat.le_mul_of_pos_right V.index (show 0 < r by omega); omega, u, fun i => ⟨continuousOn_iff_continuous_restrict.2 ((f i).2.1.congr fun v => (w i v).symm), a i, ?_⟩,
    fun c z => funext fun i => (map_eq_zero _).1 (Fintype.linearIndependent_iff.1 f2 _ (Subtype.ext (funext fun v => by simpa [w] using z v v.2)) i)⟩
  obtain ⟨H, i1, i2⟩ := f3 i
  obtain ⟨B, -, -, b⟩ := exists_finset_determining_map_up_to_subgroup T1 V o
  obtain ⟨c, q⟩ := h5 B H i1
  refine ⟨B1.image θ ∪ (B.image θ ∪ c.image (algebraMap _ _)), fun σ τ κ x v h => ?_⟩
  obtain ⟨τ, -, x1, x2, x3⟩ := exists_restrict_ov_subtower T T1 θ hθ σ τ κ _ B (k σ τ κ _ Finset.subset_union_left x) x fun z u => by simp [Finset.mem_image_of_mem θ u]
  obtain ⟨q, o, o1, o2, o3⟩ := q σ fun z u => (algebraMap _ T.KK).injective ((x.1 z).symm.trans (x.2.2 _ (by simp [u])))
  obtain ⟨j, j1, j2⟩ := b σ _ τ σ.surjective o1 x1 o3 x3
  obtain ⟨i3, i4⟩ := i2 ⟨σ, o⟩ q ⟨v, h⟩
  rw [show κ v = j * ρ1 ⟨σ, o⟩ v * j⁻¹ from T1.inj (RingEquiv.ext (τ.surjective.forall.2 fun z => by rw [← x2, j2, j2, o2, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul, inv_mul_cancel_right])), ClosedSurfaceTowers.WeightOneInjectivity.additiveOn_conj (a i) j1 i3]
  simpa [← w] using i4
end ProPGrothendieck.FreeGroupTowers
