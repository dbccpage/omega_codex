import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.GraphsAndZeros.PairsNearIdentity.Main

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Topology
open scoped Pointwise
variable {p n : ℕ} [hp : Fact p.Prime] {X X' : ClosedCurveField p} {A : CurveWithCusps X} {A' : CurveWithCusps X'} {R : Subgroup (X.Au × X'.Au)}
def nzG (R : Subgroup (X.Au × X'.Au)) : Subgroup (padicAbsGaloisGroup p × padicAbsGaloisGroup p) := R.map (X.res.prodMap X'.res) ⊓ (padicInertiaSubgroup p).prod ⊤
def nzB (R : Subgroup (X.Au × X'.Au)) : Subgroup (padicAbsGaloisGroup p) := (nzG R).map (MonoidHom.snd _ _)
theorem nz_mem {σ : padicAbsGaloisGroup p} : σ ∈ nzB R ↔ ∃ g ∈ R, X.res g.1 ∈ padicInertiaSubgroup p ∧ X'.res g.2 = σ := by
  constructor
  · rintro ⟨_, ⟨⟨g, u, rfl⟩, a⟩, rfl⟩
    exact ⟨g, u, a.1, rfl⟩
  · rintro ⟨g, u, a, rfl⟩
    exact ⟨_, ⟨⟨g, u, rfl⟩, a, trivial⟩, rfl⟩
theorem conj_mem_padicInertiaSubgroup₃ {σ : padicAbsGaloisGroup p} (h : σ ∈ padicInertiaSubgroup p) (τ : padicAbsGaloisGroup p) : τ * σ * τ⁻¹ ∈ padicInertiaSubgroup p := by
  simpa using mul_mem (commutator_mem_padicInertiaSubgroup τ σ) h
theorem nz_cl (w : A.Hh A' n R) : IsClosed (nzG R : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p)) := w.cl.inter ((padicInertiaSubgroup_closed p).prod isClosed_univ)
theorem inertialImage_subnormal (w : A.Hh A' n R) : Birational₂.IsSubnormalUpToFiniteIndex (n + 1) (nzB R) := by
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  refine ⟨((nz_cl w).isCompact.image continuous_snd).isClosed, _, ?_, .inr ⟨?_⟩, w.sn.2.1⟩
  · intro σ m
    obtain ⟨g, u, -, rfl⟩ := nz_mem.1 m
    exact ⟨g, u, rfl⟩
  · rintro ⟨x, hx⟩ m ⟨_, g, u, rfl⟩
    obtain ⟨y, v, a, e⟩ := nz_mem.1 m
    exact nz_mem.2 ⟨g * y * g⁻¹, mul_mem (mul_mem u v) (inv_mem u), by simpa using conj_mem_padicInertiaSubgroup₃ a (X.res g.1), by simpa using congrArg (fun c => X'.res g.2 * c * (X'.res g.2)⁻¹) e⟩
theorem inertialImage_ne_bot (w : A.Hh A' n R) : nzB R ≠ ⊥ := fun q => by
  obtain ⟨g, u, ne⟩ := w.sn.2.2
  refine ne (eq_one_of_commutator_eq_one_of_Sn w.sn.2.1 (fun e => ne (e.le ⟨g, u, rfl⟩)) ?_)
  rintro _ ⟨y, v, rfl⟩
  exact q.le (nz_mem.2 ⟨g * y * g⁻¹ * y⁻¹, mul_mem (mul_mem (mul_mem u v) (inv_mem u)) (inv_mem v), by simpa using commutator_mem_padicInertiaSubgroup (X.res g.1) (X.res y.1), by simp⟩)
theorem class_conj_eq_near_one_of_no_form (sh : GraphClassPullbackUnique) (zi : InertiaFixesClassesWithoutForm) (p2 : p ≠ 2) (w : A.Hh A' n R) (no : ∀ A₁ A₁' e e', IsPulledBackLevel A A' R A₁ A₁' → A₁.IsPadicClass p e → A₁'.IsPadicClass p e' → MatchAlongGraph A₁ R e e' → IsClassWithoutForm A₁ e) {D₂ : CurveWithCusps X'} (l : A'.IsCoveringWithSameCusps D₂) :
    HyperbolicCurves.HoldsNearIdentity₃ X' fun s' => X'.res s' ∈ nzB R → ∀ f, D₂.IsPadicClass p f → ∀ z ∈ D₂.J, f (s' * z * s'⁻¹) = f z := by
  have : T2Space (padicAbsGaloisGroup p) := krullTopology_t2
  obtain ⟨A₂, R₂, L, w₂, le, r1, nr⟩ := (sh p X p2 A X' A' n R w).2 D₂ l
  obtain ⟨t, ht, -⟩ := exists_transcendental_group_le_fixing_insert A
  obtain ⟨Y, y, -⟩ := PP_singleton_nonempty ht 0
  have n1 : HyperbolicCurves.HoldsNearIdentity₃ X fun s => X.res s ∈ (R.map (MonoidHom.fst _ _)).map X.res → s ∈ R.map (MonoidHom.fst _ _) := w.nr.1.imp fun S a => ⟨a.1, fun s m ⟨_, ⟨g, u, e⟩, q⟩ => (a.2 s m ⟨g, u, (congrArg _ e).trans q⟩).elim fun x v => ⟨_, v, rfl⟩⟩
  have n2 : ∀ g ∈ R.map (MonoidHom.fst _ _), X.res g = 1 → g ∈ A.J := by rintro _ ⟨g, u, rfl⟩ q; exact ((w.nm g u).2.2.1 q).1
  obtain ⟨O, lO, oO, h1⟩ := mem_nhds_iff.1 (eventually_exists_geometric_mul_stabilizer n1 n2 y (nearOne_inter nr (zi p X p2 A₂)))
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oO h1
  have i : ((nzG R ⊓ V.1.1.prod V.1.1).map (MonoidHom.snd _ _)).relIndex (nzB R) ≠ 0 := relIndex_map_ne_zero _ (by
    rw [Subgroup.inf_relIndex_left]
    have := Subgroup.quotient_finite_of_isOpen _ (V.1.prod V.1).isOpen
    exact fun q => Subgroup.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero (H := (V.1.prod V.1).toSubgroup) q))
  have c : IsClosed (((nzG R ⊓ V.1.1.prod V.1.1).map (MonoidHom.snd _ _) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) :=
    (((nz_cl w).inter (V.1.prod V.1).isClosed).isCompact.image continuous_snd).isClosed
  refine nearOne_mono (nearOne_inter (Nr_res_mem_of_closed_relIndex_ne_zero c i X') w₂.nr.2) fun s' q m f hf z hz => ?_
  obtain ⟨_, ⟨⟨⟨g, u, rfl⟩, a⟩, b⟩, e⟩ := q.1 m
  obtain ⟨j, k, τ, ⟨P1, P2⟩, -, gj⟩ := lO (v b.1) g.1 ⟨g, u, rfl⟩ rfl
  obtain ⟨j', r⟩ := w.su.1 j k
  have jj : j' ∈ A'.J := ((w.nm _ r).2.2.1 (res_eq_one_of_mem_J k)).2
  have m1 : (τ, j'⁻¹ * g.2) ∈ R := by
    convert mul_mem (inv_mem r) u using 1
    exact Prod.ext (eq_inv_mul_iff_mul_eq.2 gj.symm) rfl
  have m2 := P1 _ m1
  have rτ : X.res τ = X.res g.1 := by rw [gj, map_mul, res_eq_one_of_mem_J k, one_mul]
  have rτ' : X'.res (j'⁻¹ * g.2) = X'.res s' := by rw [map_mul, map_inv, res_eq_one_of_mem_J jj, inv_one, one_mul]; exact e
  obtain ⟨s₀, m3⟩ := q.2 ⟨_, m2, rτ'⟩
  generalize j'⁻¹ * g.2 = τ' at m1 m2 rτ' m3
  have aj : s' * τ'⁻¹ ∈ D₂.J := (w₂.nm _ (mul_mem m3 (inv_mem m2))).2.2.2 (by simp [rτ'])
  obtain ⟨e₂, he, mt⟩ := ((sh p X p2 A₂ X' D₂ _ R₂ w₂).1 _ _ f hf (t3_k hf)).exists
  have ze := no A₂ D₂ e₂ f L he hf fun g u j => mt g (r1 g u j) j
  have fx := P2 (rτ ▸ a.1) e₂ ze
  obtain ⟨x, xj, m4⟩ := w₂.su.2 z hz
  have N := w₂.nm _ m2
  have m5 : (τ * x * τ⁻¹, τ' * z * τ'⁻¹) ∈ R₂ := mul_mem (mul_mem m2 m4) (inv_mem m2)
  have e1 : e₂ (τ * x * τ⁻¹) = f (τ' * z * τ'⁻¹) := mt _ m5 ((N.1.1 x).2 xj)
  have e2 : e₂ x = f z := mt _ m4 xj
  have e3 : e₂ x = e₂ (τ * x * τ⁻¹) := by simpa [cj, mul_assoc] using congrFun fx (τ * x * τ⁻¹)
  calc f (s' * z * s'⁻¹) = f ((s' * τ'⁻¹) * (τ' * z * τ'⁻¹) * (s' * τ'⁻¹)⁻¹) := congrArg f (by group)
    _ = f (τ' * z * τ'⁻¹) := class_conj_eq hf aj ((N.2.1.1 z).2 hz)
    _ = f z := by rw [← e1, ← e3, e2]
theorem nz_of (sh : GraphClassPullbackUnique) (zi : InertiaFixesClassesWithoutForm) : MatchedClassWithFormExists := by
  intro p hp X p2 A X' A' n R w
  by_contra no
  replace no : ∀ A₁ A₁' e e', IsPulledBackLevel A A' R A₁ A₁' → A₁.IsPadicClass p e → A₁'.IsPadicClass p e' → MatchAlongGraph A₁ R e e' → IsClassWithoutForm A₁ e :=
    fun A₁ A₁' e e' a b c d => by_contra fun z => no ⟨A₁, A₁', e, e', a, b, c, d, z⟩
  have sn := inertialImage_subnormal w
  obtain ⟨D, l, dp⟩ := im_of levelsRanksParameters_holds p X' p2 A' w.hy.2.1 _ _ sn (inertialImage_ne_bot w)
  obtain ⟨Y, S, E, cp, io⟩ := dp D le_rfl
  have one : ∀ y : Y.Q, y = 1 := fun y => keptPowerLinesTrivialSubnormal_of_bigLayersCofinal bigLayersCofinal_holds op_holds finitelyManyWalls_holds keptPowerLinesTrivial_holds p X' Y S E cp.1 cp.2.1 _ _ y sn io (by
    intro O k ch o
    obtain ⟨M, C, κ₀, G, hJ, hI⟩ := cp.1
    obtain ⟨u, hu⟩ := G.2.2.1 (y ^ k)
    obtain ⟨z, zj, zp⟩ : ∃ z ∈ E.J, E.π z = y ^ k := ⟨_, (mem_J_and_proj_eq hJ hI u).1, (mem_J_and_proj_eq hJ hI u).2.trans hu⟩
    obtain ⟨H, h1, h2⟩ := go_op cp O
    obtain ⟨D₂, l₂, rfl⟩ := (levelsRanksParameters_holds p X' p2 D).1 _ h1
    obtain ⟨h, x, g, g1, g2⟩ := go_co levelsRanksParameters_holds cp l₂ O h2
    obtain ⟨Z, z1, z2⟩ := class_conj_eq_near_one_of_no_form sh zi p2 w no (hz_le p2 l l₂)
    refine ⟨Z, z1, ?_⟩
    rintro κ ⟨s', s1, s2, s4⟩ φ ψ hφ hψ
    have a1 : z ∈ D₂.J := (h2 _).2 ⟨zj, by rw [zp]; exact o⟩
    have a2 : s' * z * s'⁻¹ ∈ D₂.J := (h2 _).2 ⟨(s4.2 z zj).1, by rw [(s4.2 z zj).2.2, zp]; exact (ch κ s4.1 _).2 o⟩
    have key : ∀ c : Y.Q → ℂ_[p], (∀ s ∈ D₂.J, c (E.π s) = ∑ i, c (x i) * zC p (g i s)) → c (κ (y ^ k)) = c (y ^ k) := fun c hc => by
      rw [← zp, ← (s4.2 z zj).2.2, hc _ a2, hc _ a1]
      exact Finset.sum_congr rfl fun i _ => by rw [z2 s' s1 s2 _ (g1 i).2.1 _ a1]
    rw [key φ (g2 φ hφ), key ψ (g2 ψ hψ)])
  obtain ⟨κ, -, k⟩ := io ∅ Set.finite_empty
  exact k ⟨1, MulEquiv.ext fun y => (one _).trans (one _).symm⟩
end ProPGrothendieck.CurvesOverTowers
