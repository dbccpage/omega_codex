import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.OpenCurves.CoordinatesExist
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.FieldOfCovering
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.ActionOnPlaces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.TripodMaps.KummerRigidity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.CurveOpenSubgroups

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {P Q : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {A₂ : Cu X P} {A : Cu X Q} (hp : p ≠ 2) (t : A₂.IsProPGroupOfCurve₂) {V : X.ValuationRings} (v : IsPlaceTrivialOnConstants ℚ_[p] V)
include hp t v
theorem inertia_topologically_cyclic : ∃ s₀ ∈ A₂.J, s₀ • V = V ∧ ∀ s ∈ A₂.J, s • V = V → A₂.π s ∈ (Subgroup.zpowers (A₂.π s₀)).topologicalClosure := by
  obtain ⟨M, C, k, G, hJ, hI⟩ := t
  have := G.1.2.2.2.1
  have hP := (compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)).2.2
  obtain ⟨y, hy⟩ := image_inertia_procyclic hp G v
  have e : ∀ s ∈ A₂.J, s • V = V → ∃ a, MarkedGraphOfGroups.IsPadicPower₄ p y a (A₂.π s) := fun s m o => by
    obtain ⟨u, a, b⟩ := hI s m
    refine MarkedGraphOfGroups.exists_padicPower_of_mem_cyc hP (closure_mono ?_ (b ▸ hy u fun z => (smul_valuationSubring_eq_iff₂.1 o z).symm.trans (by rw [show s z = u.1 z from a z])))
    rintro _ ⟨n, rfl⟩
    exact Subgroup.npow_mem_zpowers y n
  obtain ⟨a, ⟨s₀, m₀, o₀, h₀⟩, mn⟩ := (wellFounded_dvdNotUnit (α := ℤ_[p])).has_min {a | ∃ s ∈ A₂.J, s • V = V ∧ MarkedGraphOfGroups.IsPadicPower₄ p y a (A₂.π s)}
    ((e 1 (one_mem _) (one_smul _ _)).imp fun _ h => ⟨1, one_mem _, one_smul _ _, h⟩)
  refine ⟨s₀, m₀, o₀, fun s m o => ?_⟩
  obtain ⟨b, h⟩ := e s m o
  obtain ⟨c, rfl⟩ : a ∣ b := by_contra fun n => mn b ⟨s, m, o, h⟩ (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total a b).resolve_left n) n)
  obtain ⟨w, hw⟩ := MarkedGraphOfGroups.exists_padicPower hP (A₂.π s₀) c
  exact MarkedGraphOfGroups.padicPower_unique (MarkedGraphOfGroups.padicPower_trans h₀ hw) h ▸ MarkedGraphOfGroups.power_mem_aux hw
theorem key_auxiliary_relation (ta : A.IsProPGroupOfCurve₂) {Γ : Subgroup X.Au} (gq : A.IsStableHomTrivialSubgroup Γ) (ai : A.CommutatorsSpanMatricesOnFreeLines Γ) {l : Q → ℂ_[p]} (fo : A.HasCommonWeightOneKernel l) {m : P → ℂ_[p]} (hm : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 m) {S : Set X.Ω} (fS : S.Finite)
    (β : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] P → ℂ_[p]⟦X⟧) (b1 : ∀ c, IsFormalCocycle l c → IsFormalCocycle m (β c)) (b2 : β (ex ∘ l - 1) = ex ∘ m - 1)
    (b3 : ∀ s ∈ Γ ⊓ X.PointwiseFixingSubgroup S, ∀ μ κ, A₂.IsCompatibleAutomorphismPair s μ → A.IsCompatibleAutomorphismPair s κ → ∃ e : ℂ_[p], ∀ c, IsFormalCocycle l c → ∃ b : ℂ_[p]⟦X⟧, β (c ∘ κ) = ex e • β c ∘ μ + b • (ex ∘ m - 1))
    (un : ∀ s ∈ A₂.J, s • V = V → m (A₂.π s) = 0) {c} (F : IsFormalCocycle l c) : ∀ s ∈ A₂.J, s • V = V → β c (A₂.π s) = 0 := by
  obtain ⟨s₀, m₀, o₀, cy⟩ := inertia_topologically_cyclic hp t v
  have cl : ∀ d, IsFormalCocycle l d → β d (A₂.π s₀) = 0 → ∀ s ∈ A₂.J, s • V = V → ∀ y, m (y * A₂.π s * y⁻¹) = 0 ∧ β d (y * A₂.π s * y⁻¹) = 0 := fun d f z s a b y => by
    obtain ⟨N, n1, n2, n3⟩ := exists_closed_normal_hom_cocycle_zero hm (b1 d f)
    exact (n3 _).1 (n2.conj_mem _ (Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ((n3 _).2 ⟨un _ m₀ o₀, z⟩)) n1 (cy s a b)) y)
  suffices β c (A₂.π s₀) = 0 from fun s a b => by simpa using (cl c F this s a b 1).2
  obtain ⟨M, C, k, G, -⟩ := ta
  obtain ⟨-, ⟨D, hD⟩, -⟩ := curveProP_openSubgroups_holds p Q _ _ M C k G.1 (qt_of_gh G)
  obtain ⟨r, R, co⟩ := exists_isCohomologyCoordinates fo.1.1 hD
  obtain ⟨b, hb, d0⟩ := co.2
  obtain ⟨T, fT, hT⟩ := nr_and₂ (nr_and₂ gq ((galoisActionAndLayers_holds p X hp P A₂ t).2.2.1 ⊤).1) (nr_and₂ (nearOne_and_inv (nearOne_smul_place_eq v (homomorphismSpace_gm_of_rc A₂.mp.rc))) (show HoldsNearIdentity₃ X (· ∈ X.PointwiseFixingSubgroup S) from ⟨S, fS, fun _ a => a⟩))
  refine form_eq_zero_of_spanning_preserves_kernel (formalCocycleModule l) R b hb d0 (LinearMap.proj (A₂.π s₀) ∘ₗ β) (fun d o z => ?_) (fun B H => ai T l r R B fT fo co fun g a κ c N ga ma => H N fun d o z => ?_) c F
  · obtain ⟨a, n, b, e⟩ := (co.1 d o).1 z
    have := congrFun (congrArg β e) (A₂.π s₀)
    rw [map_smul, map_smul, b2] at this
    simpa [un _ m₀ o₀, expSeries_zero₃, n] using this
  replace a : g ∈ Γ ⊓ X.PointwiseFixingSubgroup T := Subgroup.commutator_le.2 (fun x u y w => mul_mem (mul_mem (mul_mem u w) (inv_mem u)) (inv_mem w)) a
  obtain ⟨⟨tv, μ, gm, -⟩, ⟨-, h, hJ, hV⟩, gS⟩ := hT g a.2
  replace tv := tv.1 a.1 κ ga
  have f' : IsFormalCocycle l (d ∘ κ.symm) := ⟨fun i => (o.1 i).comp (ga.1.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv)), fun x y => by
    rw [Function.comp_apply, map_mul, o.2, ← tv.2 l fo.1.1 (κ.symm x) trivial, κ.apply_symm_apply]; rfl⟩
  refine ⟨_, f', c, ?_, ma.2 d o⟩
  obtain ⟨e, he⟩ := b3 g ⟨a.1, gS⟩ μ κ gm ga
  obtain ⟨b', he⟩ := he _ f'
  have j := (gm.2 s₀ m₀).2.1
  have j' := mul_mem (inv_mem hJ) j
  obtain ⟨y1, y2⟩ := cl d o z _ (mul_mem j' hJ) (by rw [mul_smul, ← hV, mul_smul, mul_smul, smul_inv_smul, mul_smul, o₀, hV, inv_smul_smul]) (A₂.π h)
  rw [A₂.mp.mul _ j' _ hJ, A₂.mp.mul _ (inv_mem hJ) _ j, mk_inv hJ, ← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left] at y1 y2
  have y3 := (gm.2 _ j).2.2
  rw [show g * (g⁻¹ * s₀ * g) * g⁻¹ = s₀ by group] at y3
  have := congrFun he (A₂.π (g⁻¹ * s₀ * g))
  rw [show (d ∘ κ.symm) ∘ κ = d from funext fun x => congrArg d (κ.symm_apply_apply x), y2] at this
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Function.comp_apply, Pi.one_apply, y1, expSeries_zero₃, sub_self, smul_eq_mul, mul_zero, add_zero, ← y3] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (right_ne_zero_of_mul_eq_one (expSeries_neg_mul e))
omit hp t v [T2Space P] in
theorem kernel_auxiliary_relation {M : IntermediateField (Qb p) X.Ω} {C : Set (ValuationSubring M)} {k : ProPGrothendieck.Ge M →* P} (c : Continuous k) (su : Function.Surjective k) (hP : SecondMomentDistributions.ProP p P) (hJ : A₂.J = X.PointwiseFixingSubgroup M) (hI : InducesGroupMap A₂.J A₂.π .refl k)
    {N : Subgroup P} (n1 : IsClosed (N : Set P)) [N.Normal] (h : ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) ∉ C → ∀ s ∈ A₂.J, s • V = V → A₂.π s ∈ N) {u} (m : u ∈ MaxProPUnramifiedKernel M C p) : k u ∈ N := by
  by_contra n
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (n1.isOpen_compl.preimage (continuous_const_mul (k u))) (by simpa using n)
  have := U.isNormal'
  have o : IsOpen ((N ⊔ U.toSubgroup : Subgroup P) : Set P) := Subgroup.isOpen_mono le_sup_right U.isOpen
  obtain ⟨x, a, y, b, e⟩ := Subgroup.mem_sup_of_normal_right.1 (show k u ∈ N ⊔ U.toSubgroup from Subgroup.mem_sInf.1 m ((N ⊔ U.toSubgroup).comap k) ⟨inferInstance, o.preimage c,
    by rw [Subgroup.index_comap_of_surjective _ su]; exact exists_index_openSubgroup_eq_pow_of_proP Fact.out hP ⟨_, o⟩, fun W w i δ d => by
      have := mk_pi hJ hI (s := (algEquivMulEquivFixing X M δ.1).1) (u := δ) fun _ => rfl
      exact Subgroup.mem_sup_left (this.2 ▸ h W (Pl_Qb_iff_Pl_padic.1 w) i _ this.1 (smul_valuationSubring_eq_iff₂.2 fun z => ((inertia_iff_decomposition (Pl_Qb_iff_Pl_padic.1 w) _).1 d z).symm))⟩)
  exact hU (inv_mem b) (show k u * y⁻¹ ∈ N by rwa [← e, mul_inv_cancel_right])
end
theorem fillUnseenCusps_holds : FillUnseenCusps := by
  intro p _ X hp Q _ _ _ _ _ _ A ok P' _ _ _ _ _ _ A₂ t u uq Γ g₂ gq ⟨S, fS, ub⟩ ai
  obtain ⟨on, -, ga, -⟩ := galoisActionAndLayers_holds p X hp P' A₂ t
  replace ga := (ga ⊤).1
  have t' := t
  obtain ⟨M, C, k, G, hJ, hI⟩ := t'
  have := G.1.2.2.2.1
  let C₀ := {c ∈ C | ∃ V : X.ValuationRings, V.comap (algebraMap M _) = c ∧ ∃ s ∈ A₂.J, ∃ l, s • V = V ∧ NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ u l (A₂.π s) ≠ 0}
  obtain ⟨P, _, _, _, _, k₀, G₀⟩ := exists_isProPCurveGroup (p := p) (C := C₀) ⟨G.1.1, G.1.2.1, G.1.2.2.1, this, G.1.2.2.2.2.subset fun _ a => a.1⟩
  obtain ⟨q1, q2, -⟩ := compact_totallyDisconnected_proP_of_qt M (qt_of_gh G₀)
  obtain ⟨φ, cφ, hφ⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G k₀ G₀.2.1 (G₀.2.2.2 ▸ sInf_le_sInf fun U a => ⟨a.1, a.2.1, a.2.2.1, fun V v n => a.2.2.2 V v fun o => n o.1⟩)
  have su : Function.Surjective φ := fun x => (G₀.2.2.1 x).elim fun a e => ⟨_, (hφ a).trans e⟩
  obtain ⟨σ, hσ⟩ := su.hasRightInverse
  have qu := cφ.isClosedMap.isQuotientMap cφ su
  let A₀ : Cu X P := ⟨_, _, _, φ ∘ A₂.π, A₂.mp.rc, A₂.mp.ft, A₂.mp.ne, fun s a s' b => by simp only [Function.comp, A₂.mp.mul s a s' b, map_mul], fun N => A₂.mp.con (N.comap φ cφ),
    fun V v s a b => by simp only [Function.comp, A₂.mp.ur V v s a b, map_one]⟩
  have I₀ : InducesGroupMap A₀.J A₀.π .refl k₀ := fun s m => (hI s m).imp fun a e => ⟨e.1, (hφ a).symm.trans (congrArg φ e.2)⟩
  have un : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) ∉ C₀ → ∀ s ∈ A₂.J, s • V = V → u l (A₂.π s) = 0 := fun l z V v n s m e => by_contra fun o =>
    n ⟨mk_inc hJ hI G ⟨v, s, m, e, fun w => o (w ▸ hom_map_one_eq_zero (uq.1 l z).1)⟩, V, rfl, s, m, l, e, z, o⟩
  have ds : ∀ l d, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → IsFormalCocycle (u l) d → (∀ V : X.ValuationRings, IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap M _) ∉ C₀ → ∀ s ∈ A₂.J, s • V = V → d (A₂.π s) = 0) → ∀ x y, φ x = φ y → u l x = u l y ∧ d x = d y :=
    fun l d z F h x y => pair_eq_of_map_eq_of_vanish_on_ker (uq.1 l z).1 F (G.2.2.1.forall.2 fun a e => by
      obtain ⟨N, n1, n2, n3⟩ := exists_closed_normal_hom_cocycle_zero (uq.1 l z).1 F
      exact (n3 _).1 (kernel_auxiliary_relation G.2.1 G.2.2.1 (compact_totallyDisconnected_proP_of_qt M (qt_of_gh G)).2.2 hJ hI n1 (fun V v n s m o => (n3 _).2 ⟨un l z V v n s m o, h V v n s m o⟩) (G₀.2.2.2.le ((hφ a).symm.trans e))))
  have d1 : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → ∀ x y, φ x = φ y → u l x = u l y := fun l z x y e => (ds l 0 z (formalCocycleModule _).zero_mem (fun _ _ _ _ _ _ => rfl) x y e).1
  have vu : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (u l ∘ σ) ∘ φ = u l := fun l z => funext fun x => d1 l z _ _ (hσ _)
  have gg : ∀ s μ μ₀, A₂.IsCompatibleAutomorphismPair s μ → A₀.IsCompatibleAutomorphismPair s μ₀ → ∀ x, φ (μ x) = μ₀ (φ x) := fun s μ μ₀ a b x => by
    obtain ⟨g, m, rfl⟩ := on x
    exact (congrArg φ (a.2 g m).2.2).symm.trans (b.2 g m).2.2
  have sm : ∀ x y, φ (σ (x * y)) = φ (σ x * σ y) := fun x y => by rw [map_mul, hσ, hσ, hσ]
  obtain ⟨T, fT, hT⟩ := ga
  refine ⟨P, _, _, inferInstance, q1, inferInstance, q2, A₀, φ, fun l => u l ∘ σ, ⟨M, C₀, k₀, G₀, hJ, I₀⟩, ⟨rfl, rfl, rfl, rfl⟩, ⟨fun l z => ⟨?_, fun e => (uq.1 l z).2.1 ?_, fun a m y => ?_⟩, ?_⟩, ?_,
    ⟨S ∪ T, fS.union fT, fun l fo => ?_⟩, fun V c => ?_, vu⟩
  · exact ⟨continuousOn_const, (qu.continuous_iff.2 ((vu l z).symm ▸ continuousOn_univ.1 (uq.1 l z).1.2.1)).continuousOn, rfl, fun a _ b _ => ⟨(one_mul _).symm,
      (d1 l z _ _ (sm a b)).trans ((uq.1 l z).1.2.2.2 _ trivial _ trivial).2⟩⟩
  · rw [← vu l z, show u l ∘ σ = 0 from e]; rfl
  · exact congrArg (· ∘ σ) ((uq.1 l z).2.2 a m y)
  · refine (nr_and₂ uq.2 ⟨T, fT, hT⟩).imp fun _ a => ⟨a.1, fun s m μ₀ κ b c l z => ?_⟩
    obtain ⟨e, μ, f, -⟩ := a.2 s m
    obtain ⟨e, e'⟩ := e μ κ f c l z
    exact ⟨funext fun x => (congrFun e _).trans (d1 l z _ _ (by rw [gg s μ μ₀ f b, hσ, hσ])), congrArg (· ∘ σ) e'⟩
  · refine (nr_and₂ g₂ ⟨T, fT, hT⟩).imp fun _ a => ⟨a.1, fun s m => ⟨fun o μ₀ b => ⟨b.1, fun l z => su.forall.2 fun x _ => ?_⟩, (a.2 s m).1.2⟩⟩
    obtain ⟨e, μ, f, -⟩ := a.2 s m
    rw [← gg s μ μ₀ f b]
    exact (e.1 o μ f).2 (l ∘ φ) ⟨continuousOn_const, ((continuousOn_univ.1 z.2.1).comp cφ).continuousOn, rfl, fun a _ b _ => ⟨(one_mul _).symm, (congrArg l (map_mul φ a b)).trans (z.2.2.2 _ trivial _ trivial).2⟩⟩ x trivial
  · obtain ⟨β, b1, b2, b3⟩ := ub l fo
    have z := fo.1.1
    have d2 : ∀ c, IsFormalCocycle l c → ∀ x y, φ x = φ y → β c x = β c y := fun c F x y e => (ds l _ z (b1 c F).1 (fun V v n =>
      key_auxiliary_relation hp t v ok.1 gq ai fo (uq.1 l z).1 fS β (fun c F => (b1 c F).1) b2 b3 (un l z V v n) F) x y e).2
    refine ⟨LinearMap.funLeft _ _ σ ∘ₗ β, fun c F => ⟨⟨fun i => qu.continuous_iff.2 (((b1 c F).1.1 i).congr fun x => congrArg (coeff i) (d2 c F _ _ (hσ _).symm)), fun x y => (d2 c F _ _ (sm x y)).trans ((b1 c F).1.2 _ _)⟩,
      congrArg (· ∘ σ) (b1 c F).2⟩, congrArg (· ∘ σ) b2, fun s m μ₀ κ a b => ?_⟩
    obtain ⟨μ, f, -⟩ := hT s (Fx_le_Fx_of_subset Set.subset_union_right m.2)
    refine (b3 s ⟨m.1, Fx_le_Fx_of_subset Set.subset_union_left m.2⟩ μ κ f b).imp fun e h c F => (h c F).imp fun b' w => funext fun x => (congrFun w (σ x)).trans ?_
    exact congrArg (ex e * · + _) (d2 c F _ _ (by rw [gg s μ μ₀ f a, hσ, hσ]))
  · obtain ⟨-, W, e, s, m, l, a, z, n⟩ := mk_inc (A := A₀) hJ I₀ G₀ c
    obtain ⟨g, h, rfl⟩ := (comap_eq_comap_iff_exists_smul_eq W V).1 e.symm
    replace h : g ∈ A₂.J := hJ ▸ h
    refine ⟨g * s * g⁻¹, mul_mem (mul_mem h m) (inv_mem h), l, by rw [mul_smul, mul_smul, inv_smul_smul, a], z, fun o => n ?_⟩
    replace o : u l (A₂.π _) = 0 := (congrFun (vu l z) _).symm.trans o
    obtain ⟨N, -, n2, n3⟩ := exists_closed_normal_hom_cocycle_zero (uq.1 l z).1 (formalCocycleModule _).zero_mem
    rw [A₂.mp.mul _ (mul_mem h m) _ (inv_mem h), A₂.mp.mul _ h _ m, mk_inv h] at o
    simpa [mul_assoc] using ((n3 _).1 (n2.conj_mem' _ ((n3 _).2 ⟨o, rfl⟩) (A₂.π g))).1
end ProPGrothendieck.HyperbolicCurves
