import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.NormalizedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.DualBasis

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries IntermediateField AbsoluteGrothendieck ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p}
theorem Zc_comp_continuous_mulHom {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {F : Type} [FunLike F P Q] [MulHomClass F P Q] (e : F) (c : Continuous e)
    {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l ∘ e) := continuousHom_comp_of_map_mul z c.continuousOn (fun a _ b _ => map_mul e a b) fun _ _ => trivial
theorem hom_apply_conj₂ {Q : Type} [Group Q] [TopologicalSpace Q] {l : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) (a y : Q) : l (a * y * a⁻¹) = l y := by
  have h := (z.2.2.2 (a * y * a⁻¹) trivial a trivial).2
  rw [inv_mul_cancel_right, (z.2.2.2 a trivial y trivial).2] at h
  simp only [Pi.one_apply, one_mul] at h
  linear_combination -h
theorem Uq_Ub2_comp_symm {P Q : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A₀ : Cu X P} {A : Cu X Q} (e : P ≃* Q) (c : Continuous e.symm)
    (un : ∀ s κ κ', A.IsCompatibleAutomorphismPair s κ → A.IsCompatibleAutomorphismPair s κ' → κ = κ') (nr : HoldsNearIdentity₃ X fun s => ∀ κ, A.IsCompatibleAutomorphismPair s κ → ∃ μ a, A₀.IsCompatibleAutomorphismPair s μ ∧ ∀ y, μ (e.symm y) = e.symm (a * κ y * a⁻¹))
    {u} (q : IsInjectiveLinearOnHoms A₀ A u) (b : LiftsToCocyclesOverFiniteSet A₀ A u) : IsInjectiveLinearOnHoms A A (fun l => u l ∘ e.symm) ∧ LiftsToCocyclesOverFiniteSet A A fun l => u l ∘ e.symm := by
  obtain ⟨T, fT, hT⟩ := nr
  obtain ⟨q1, S, fS, hS⟩ := q
  obtain ⟨S', fS', b⟩ := b
  refine ⟨⟨fun l z => ⟨Zc_comp_continuous_mulHom _ c (q1 l z).1, fun o => (q1 l z).2.1 (funext fun x => by simpa using congrFun o (e x)), fun a m y => congrArg (· ∘ e.symm) ((q1 l z).2.2 a m y)⟩,
    _, fT.union fS, fun s m μ κ g g' l z => ?_⟩, _, fT.union fS', fun l z => ?_⟩
  · obtain rfl := un s _ _ g g'
    obtain ⟨ν, a, n1, n2⟩ := hT s (Fx_le_Fx_of_subset Set.subset_union_left m) _ g
    obtain ⟨h1, h2⟩ := hS s (Fx_le_Fx_of_subset Set.subset_union_right m) ν _ n1 g l z
    refine ⟨funext fun y => ?_, congrArg (· ∘ e.symm) h2⟩
    exact (congrFun h1 _).trans ((congrArg (u l) (n2 y)).trans (hom_apply_conj₂ (Zc_comp_continuous_mulHom _ c (q1 l z).1) a _))
  obtain ⟨β, b1, b2, b3⟩ := b l z
  have zu := Zc_comp_continuous_mulHom _ c (q1 l z).1
  have fc : ∀ f, IsFormalCocycle l f → IsFormalCocycle (u l ∘ e.symm) (β f ∘ e.symm) := fun f o => ⟨fun k => ((b1 f o).1.1 k).comp c, fun a b => by
    simp only [Function.comp, map_mul, (b1 f o).1.2]⟩
  refine ⟨LinearMap.funLeft _ _ e.symm ∘ₗ β, fun f o => ⟨fc f o, funext fun y => congrFun (b1 f o).2 (e.symm y)⟩, funext fun y => congrFun b2 (e.symm y), fun s m μ κ g g' tv => ?_⟩
  obtain rfl := un s _ _ g g'
  obtain ⟨ν, a, n1, n2⟩ := hT s (Fx_le_Fx_of_subset Set.subset_union_left m) _ g
  obtain ⟨t, ht⟩ := b3 s (Fx_le_Fx_of_subset Set.subset_union_right m) ν _ n1 g ⟨n1.1, fun n y => e.symm.surjective.forall.2 fun x _ =>
    (congrArg n (n2 x)).trans ((hom_apply_conj₂ (Zc_comp_continuous_mulHom _ c y) a _).trans (tv.2 _ (Zc_comp_continuous_mulHom _ c y) x trivial))⟩
  refine ⟨t + u l (e.symm a), fun f o => ?_⟩
  obtain ⟨d, hd⟩ := ht f o
  refine ⟨d - ex t * β f (e.symm a), funext fun y => ?_⟩
  have h1 := (fc f o).2 (a * μ y * a⁻¹) a
  rw [inv_mul_cancel_right, (fc f o).2 a, hom_apply_conj₂ zu, tv.2 _ zu y trivial] at h1
  have h2 := congrFun hd (e.symm y)
  simp only [Function.comp, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul, n2] at h1 h2
  change β (f ∘ μ) (e.symm y) = ex (t + u l (e.symm a)) * β f (e.symm (μ y)) + (d - ex t * β f (e.symm a)) * (ex (u l (e.symm y)) - 1)
  rw [expSeries_add₂]
  linear_combination h2 - ex t * h1
variable {M M' : IntermediateField (Qb p) X.Ω}
theorem exists_continuous_group_map_of_field_map {P Q : Type} [Group P] [TopologicalSpace P] [T2Space P] [Group Q] [TopologicalSpace Q] {k : ProPGrothendieck.Ge M →* P} {k' : ProPGrothendieck.Ge M' →* Q} (G : IsProPCurveGroup p ∅ k) (G' : IsProPCurveGroup p ∅ k')
    (g : X.Au) (h : ∀ x ∈ M', g x ∈ M) : ∃ (Γ : ProPGrothendieck.Ge M → ProPGrothendieck.Ge M') (w : P →* Q), Continuous w ∧ ∀ u, (∀ x, u.1 (g x) = g ((Γ u).1 x)) ∧ w (k u) = k' (Γ u) := by
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  obtain ⟨Γ, c, e⟩ := exists_continuous_galoisGroup_hom_of_mapsTo g h
  obtain ⟨w, a, b⟩ := exists_lift_of_maxProPUnramifiedKernel_le_ker G (k'.comp Γ) (G'.2.1.comp c) fun n o => G'.2.2.2.ge (Subgroup.mem_sInf.2 fun U ⟨a, b, ⟨_, d⟩, f⟩ =>
    Subgroup.mem_sInf.1 o (U.comap Γ) ⟨a.comap _, b.preimage c, exists_eq_pow_of_dvd_prime_pow Fact.out (by rw [← d, Subgroup.index_comap]; exact U.relIndex_dvd_index_of_normal _),
      fun W v _ s i => f _ (Pl_Qb_iff_Pl_padic.2 (Pl_smul_valuationSubring (Pl_Qb_iff_Pl_padic.1 v) g⁻¹)) (Set.notMem_empty _) _
        (inertia_smul_of_intertwines g⁻¹ (fun x => g.eq_symm_apply.2 ((e ..).symm.trans (congrArg s.1 (g.apply_symm_apply x)))) i)⟩)
  exact ⟨Γ, w, a, fun u => ⟨e u, b u⟩⟩
theorem surjective_of_genus_le {m n : ℕ} (g : IsFunctionFieldOfGenus (Qb p) M m) (g' : IsFunctionFieldOfGenus (Qb p) M' n) (n2 : 2 ≤ n) (le : m ≤ n) (f : M' →ₐ[Qb p] M) (θ : X.Ω ≃ₐ[Qb p] X.Ω) (e : ∀ z : M', θ z = f z) :
    Function.Surjective f := by
  have := isAlgebraic_of_gn g'
  let _ : Algebra M' M := f.toAlgebra
  have : IsScalarTower (Qb p) M' M := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : Algebra.IsAlgebraic M' M := ⟨fun z => by
    obtain ⟨q, q0, o⟩ := Algebra.IsAlgebraic.isAlgebraic (R := M') (θ.symm z)
    refine ⟨q, q0, (algebraMap M X.Ω).injective ?_⟩
    have := congrArg (θ : X.Ω →+* X.Ω) o
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at this ⊢
    convert this using 2
    · exact RingHom.ext fun z => (e z).symm
    · exact (θ.apply_symm_apply z).symm⟩
  have : Algebra.EssFiniteType (Qb p) M := essFiniteType_iff.2 (fg_of_gn g)
  have : Algebra.EssFiniteType M' M := .of_comp (Qb p) _ _
  have : FiniteDimensional M' M := Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨a, b⟩ := genus_le_of_finite_extension g g'
  have := Module.Free.of_divisionRing M' M
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.1 (b n2 (by omega))).2
theorem rank_le_of_Uq_surjective {Y₀ Y : ClosedProPSurfaceGroup p} {A₀ : Cu X Y₀.Q} {A : Cu X Y.Q} {m n : ℕ} {x₀ : Ix m → Y₀.Q} {x : Ix n → Y.Q} (s₀ : Y₀.IsSurfaceSystemOf ⊤ x₀) (s : Y.IsSurfaceSystemOf ⊤ x) {u} (q : IsInjectiveLinearOnHoms A₀ A u)
    (o : ∀ l₀, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l₀ → ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ u l = l₀) : m ≤ n := by
  have un : ∀ l α, NodalCurveWithGroup.IsCharacterCocyclePair (p := p) ⊤ 1 l → l ∘ x = α → NodalCurveWithGroup.hm ⊤ x α = l := fun l α z e => funext fun a =>
    (((weightCriterion_sy_holds p Y ⊤).2 n x s).2.2.1 _ _ _ _ (Zc_hm_and_hm_comp₂ s α).1 z rfl).2 ((Zc_hm_and_hm_comp₂ s α).2.trans e.symm) trivial
  have lin : ∀ (a : ℂ_[p]) α β, u (NodalCurveWithGroup.hm ⊤ x (a • α + β)) = a • u (NodalCurveWithGroup.hm ⊤ x α) + u (NodalCurveWithGroup.hm ⊤ x β) := fun a α β => by
    rw [← (q.1 _ (Zc_hm_and_hm_comp₂ s α).1).2.2 a _ (Zc_hm_and_hm_comp₂ s β).1, un _ _ (d1_lin a (Zc_hm_and_hm_comp₂ s α).1 (Zc_hm_and_hm_comp₂ s β).1) (by rw [Pi.add_comp, Pi.smul_comp, (Zc_hm_and_hm_comp₂ s α).2, (Zc_hm_and_hm_comp₂ s β).2])]
  have b0 : u (NodalCurveWithGroup.hm ⊤ x 0) = 0 := by simpa using lin 1 0 0
  let Φ : (Ix n → ℂ_[p]) →ₗ[ℂ_[p]] Ix m → ℂ_[p] :=
    { toFun := fun α => u (NodalCurveWithGroup.hm ⊤ x α) ∘ x₀
      map_add' := fun α β => by simpa [Pi.add_comp] using congrArg (· ∘ x₀) (lin 1 α β)
      map_smul' := fun a α => by simpa [b0, Pi.smul_comp] using congrArg (· ∘ x₀) (lin a α 0) }
  have := LinearMap.finrank_le_finrank_of_surjective (f := Φ) fun v => by
    obtain ⟨l, z, e⟩ := o _ (Zc_hm_and_hm_comp₂ s₀ v).1
    exact ⟨l ∘ x, by change u _ ∘ x₀ = _; rw [un l _ z rfl, e, (Zc_hm_and_hm_comp₂ s₀ v).2]⟩
  simp at this
  omega
theorem eq_comp_of_sub_mem_Fz (nsp : NS') (u1c : U1c) {Y₀ Y : ClosedProPSurfaceGroup p} (st : NodalCurveWithGroup p Y.Q Y.g) {A₀ : Cu X Y₀.Q} {A : Cu X Y.Q} {k : ProPGrothendieck.Ge M →* Y₀.Q} {k' : ProPGrothendieck.Ge M' →* Y.Q} (G : IsProPCurveGroup p ∅ k) (G' : IsProPCurveGroup p ∅ k')
    (J₀ : A₀.J = X.PointwiseFixingSubgroup M) (i₀ : InducesGroupMap A₀.J A₀.π .refl k) (J : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl k') {n : ℕ} {x : Ix n → Y.Q} (s : Y.IsSurfaceSystemOf ⊤ x) (nh : A.NonhyperellipticSeparation) (n6 : 6 ≤ n) {u}
    (q : IsInjectiveLinearOnHoms A₀ A u) (b : LiftsToCocyclesOverFiniteSet A₀ A u) (F : ScalarOnFormsGeneral ∨ ScalarOnFormsFullDisc ∧ ∀ ψ, A.KillsWeightOneKernel ψ) (o : ∀ l₀, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l₀ → ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l ∧ u l = l₀)
    (f : M' →ₐ[Qb p] M) (θ : X.Ω ≃ₐ[Qb p] X.Ω) (ψ : Y₀.Q →* Y.Q) (e : ∀ z : M', θ z = f z) (r : ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ x) = θ (v'.1 x)) → ψ (k v) = k' v')
    (z : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → (fun a : (⊤ : Subgroup Y₀.Q) => u l a - l (ψ a)) ∈ HodgeTateWeightZeroPart p k ⊤) : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → u l = l ∘ ψ := by
  have hp := Y.odd
  have := G.1.2.2.2.1
  have tg₀ : A₀.IsProPGroupOfCurve₂ := ⟨M, ∅, k, G, J₀, i₀⟩
  have tg : A.IsProPGroupOfCurve₂ := ⟨M', ∅, k', G', J, i⟩
  have nc := dualBasis_not_Cs A G' J i
  obtain ⟨m, x₀, s₀⟩ := (weightCriterion_sy_holds p Y₀ ⊤).1 isOpen_univ
  obtain ⟨L₀, e₀, g₀⟩ := s₀.2.elim fun _ o => exists_layer_field_genus_of_isProPSurfaceGroup tg₀ (dualBasis_not_Cs A₀ G J₀ i₀) s₀.1 o.2
  obtain ⟨L, e₁, g⟩ := s.2.elim fun _ o => exists_layer_field_genus_of_isProPSurfaceGroup tg nc s.1 o.2
  obtain rfl : M = L₀ := SetLike.coe_injective ((coe_field_eq_fibreSums_openTop A₀ G J₀).trans e₀.symm)
  obtain rfl : M' = L := SetLike.coe_injective ((coe_field_eq_fibreSums_openTop A G' J).trans e₁.symm)
  have sf := surjective_of_genus_le g₀ g (by omega) (rank_le_of_Uq_surjective s₀ s q o) f θ e
  let τ : X.Au := θ.restrictScalars ℚ_[p]
  obtain ⟨Γ, w', c', h1⟩ := exists_continuous_group_map_of_field_map G G' τ fun x m => (show τ x = _ from e ⟨x, m⟩) ▸ (f _).2
  obtain rfl : ψ = w' := MonoidHom.ext (G.2.2.1.forall.2 fun v => (r v _ (h1 v).1).trans (h1 v).2.symm)
  obtain ⟨Γ', w, c, h2⟩ := exists_continuous_group_map_of_field_map G' G τ⁻¹ fun x m => by
    obtain ⟨y, o⟩ := sf ⟨x, m⟩
    rw [show τ⁻¹ x = y from θ.symm_apply_eq.2 ((congrArg Subtype.val o).symm.trans (e y).symm)]
    exact y.2
  have h3 : ∀ v' x, (Γ' v').1 (θ x) = θ (v'.1 x) := fun v' x => θ.symm_apply_eq.1 (((h2 v').1 _).symm.trans (congrArg v'.1 (θ.symm_apply_apply x)))
  let E : Y₀.Q ≃* Y.Q := MonoidHom.toMulEquiv ψ w (MonoidHom.ext (G.2.2.1.forall.2 fun v => (congrArg w (h1 v).2).trans ((h2 _).2.trans (congrArg k
      (Subtype.ext (AlgEquiv.ext (θ.surjective.forall.2 fun x => (h3 _ x).trans ((h1 v).1 x).symm)))))))
    (MonoidHom.ext (G'.2.2.1.forall.2 fun v => (congrArg ψ (h2 v).2).trans (r _ v (h3 v))))
  have id' : InducesGroupMap A₀.J (ψ ∘ A₀.π) θ k' := J₀ ▸ (th_geo (J₀ ▸ i₀) ψ θ).2 ⟨f, e, r⟩
  have cj : ∀ g ∈ A₀.J, τ⁻¹ * g * τ ∈ A.J ∧ A.π (τ⁻¹ * g * τ) = ψ (A₀.π g) := fun g m => by
    obtain ⟨v, a, b⟩ := id' g m
    exact (mk_pi J i (u := v) fun x => θ.symm_apply_eq.2 (a x)).imp_right (·.trans b)
  obtain ⟨sj, -, ga, -⟩ := galoisActionAndLayers_holds p X hp _ A₀ tg₀
  obtain ⟨T, fT, hT⟩ := (ga ⊤).1
  obtain ⟨S, fS, hS⟩ := gm_mem_of_rc A.mp.rc
  obtain ⟨q', b'⟩ := Uq_Ub2_comp_symm E c (galoisActionAndLayers_holds p X hp _ A tg).2.1 ⟨_, (fT.union fS).union (fS.image τ), fun t m κ g => by
    obtain ⟨μ, g0, -⟩ := hT t (Fx_le_Fx_of_subset (fun _ o => .inl (.inl o)) m)
    have d : τ⁻¹ * t * τ * t⁻¹ ∈ A.J := hS _ (mem_Fx_iff_forall_apply_eq.2 fun y o => θ.symm_apply_eq.2 (by
      change t (θ (t⁻¹ y)) = θ y
      rcases o with o | ⟨a, rfl⟩
      · rw [mem_Fx_iff_forall_apply_eq.1 (inv_mem m) y (.inl (.inr o))]
        exact mem_Fx_iff_forall_apply_eq.1 m _ (.inr ⟨y, o, rfl⟩)
      · rw [← c_res_eq_apply_c, c_eq_algebraMap₂, θ.commutes, c_eq_algebraMap₂, θ.commutes, ← c_eq_algebraMap₂, c_res_eq_apply_c]
        exact t.apply_symm_apply _))
    refine ⟨μ, A.π (τ⁻¹ * t * τ * t⁻¹), g0, E.surjective.forall.2 fun y => E.eq_symm_apply.2 ?_⟩
    obtain ⟨γ, mγ, rfl⟩ := sj y
    obtain ⟨a1, -, a2⟩ := g0.2 γ mγ
    obtain ⟨a3, -, a4⟩ := g.2 _ (cj γ mγ).1
    rw [E.symm_apply_apply, ← a2]
    change ψ _ = _ * κ (ψ _) * _
    rw [← (cj _ a1).2, ← (cj γ mγ).2, ← a4, ← co_inv A.mp d, ← A.mp.mul _ d _ a3, ← A.mp.mul _ (mul_mem d a3) _ (inv_mem d)]
    congr 1
    group⟩ q b
  have ch : SubgroupLayerCondition (⊤ : Subgroup Y.Q) := fun _ _ _ => Iff.rfl
  have fz := j_P.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨J', a, -, mq⟩ := (co_holds p X hp _ _ _ _ _ A₀.mp ⊤).1
  obtain rfl : J' = A₀.J := Subgroup.ext fun s => (a s).trans (and_iff_left trivial)
  replace mq := mq _ ψ c'.continuousOn fun a _ b _ => map_mul ψ a b
  have key := u1c p Y st ⊤ n x s ch X A tg nc rfl nh n6 _ q' b' (fun bd => nsp p Y st ⊤ n x s ch X A tg nc rfl Y st A _ tg nc nh n6 q'
    (F.elim (fun fb => fb p Y st ⊤ n x s ch X A tg nc rfl Y st A _ tg nc nh n6 q' bd) fun fa => fa.1 p Y st ⊤ n x s ch X A tg nc rfl Y st A _ tg nc nh n6 q' fa.2 bd) bd) fun l zl => by
      have z1 : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (u l ∘ E.symm - l) := by simpa [neg_add_eq_sub] using d1_lin (-1) zl (q'.1 l zl).1
      refine (fz p X hp _ _ _ _ _ A.mp X M' ∅ k' _ G' i ⊤ _ z1).1 ((fz p X hp _ _ _ _ _ mq X M' ∅ k' θ G' id' ⊤ _ z1).2 ?_)
      refine (fz p X hp _ _ _ _ _ A₀.mp X M ∅ k _ G i₀ ⊤ _ (Zc_comp_continuous_mulHom ψ c' z1)).1 ?_
      exact (funext fun a : (⊤ : Subgroup Y₀.Q) => congrArg (fun y => u l y - l (ψ a)) (E.symm_apply_apply a.1)) ▸ z l zl
  exact fun l zl => funext fun a => (congrArg (u l) (E.symm_apply_apply a).symm).trans (congrFun (key l zl) (E a))
theorem Po_continuous {k Q : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (l : MetabelianPolynomialFunctions k Q) : Continuous l.1 :=
  Algebra.adjoin_induction (fun _ h => h.1) (fun _ => continuous_const) (fun _ _ _ _ a b => a.add b) (fun _ _ _ _ a b => a.mul b) l.2
theorem Zc_sum_and_map_sum {P Q ι : Type} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] {A₀ : Cu X P} {A : Cu X Q} {u} (q : IsInjectiveLinearOnHoms A₀ A u) (T : Finset ι) (a : ι → ℂ_[p])
    {l : ι → Q → ℂ_[p]} (z : ∀ i, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (l i)) : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 (∑ i ∈ T, a i • l i) ∧ u (∑ i ∈ T, a i • l i) = ∑ i ∈ T, a i • u (l i) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨d1_zero _, by simpa using (q.1 0 (d1_zero _)).2.2 1 0 (d1_zero _)⟩
  | insert i T h ih =>
    simp only [Finset.sum_insert h]
    exact ⟨d1_lin _ (z i) ih.1, ih.2 ▸ (q.1 _ (z i)).2.2 _ _ ih.1⟩
theorem additive_eq_apply_of_sub_mem_Fz (nsp : NS') (u1c : U1c) {Y₀ Y : ClosedProPSurfaceGroup p} (st : NodalCurveWithGroup p Y.Q Y.g) {A₀ : Cu X Y₀.Q} {A : Cu X Y.Q} {k : ProPGrothendieck.Ge M →* Y₀.Q} {k' : ProPGrothendieck.Ge M' →* Y.Q} (G : IsProPCurveGroup p ∅ k) (G' : IsProPCurveGroup p ∅ k')
    (J₀ : A₀.J = X.PointwiseFixingSubgroup M) (i₀ : InducesGroupMap A₀.J A₀.π .refl k) (J : A.J = X.PointwiseFixingSubgroup M') (i : InducesGroupMap A.J A.π .refl k') {n : ℕ} {x : Ix n → Y.Q} (s : Y.IsSurfaceSystemOf ⊤ x) (nh : A.NonhyperellipticSeparation) (n6 : 6 ≤ n) {u}
    (q : IsInjectiveLinearOnHoms A₀ A u) (b : LiftsToCocyclesOverFiniteSet A₀ A u) (F : ScalarOnFormsGeneral ∨ ScalarOnFormsFullDisc ∧ ∀ ψ, A.KillsWeightOneKernel ψ) (φ : Y₀.Q → MetabelianPolynomialFunctions (Qb p) Y.Q → Qb p) (hu : ∀ l : MetabelianPolynomialFunctions (Qb p) Y.Q, Ad' l → u (fun y => l.1 y) = fun y => (φ y l : ℂ_[p]))
    (o : ∀ m : Y₀.Q → Qb p, Continuous m → (∀ x y, m (x * y) = m x + m y) → ∃ l, Ad' l ∧ ∀ x, φ x l = m x)
    (f : M' →ₐ[Qb p] M) (θ : X.Ω ≃ₐ[Qb p] X.Ω) (ψ : Y₀.Q →* Y.Q) (e : ∀ z : M', θ z = f z) (r : ∀ (v : ProPGrothendieck.Ge M) (v' : ProPGrothendieck.Ge M'), (∀ x, v.1 (θ x) = θ (v'.1 x)) → ψ (k v) = k' v')
    (z : ∀ l, Ad' l → (fun x : (⊤ : Subgroup Y₀.Q) => ((φ x l - l.1 (ψ x) : Qb p) : ℂ_[p])) ∈ HodgeTateWeightZeroPart p k ⊤) : ∀ l, Ad' l → ∀ x, φ x l = l.1 (ψ x) := by
  have key := eq_comp_of_sub_mem_Fz nsp u1c st G G' J₀ i₀ J i s nh n6 q b F (fun l₀ z₀ => by
    obtain ⟨m, x₀, s₀⟩ := (weightCriterion_sy_holds p Y₀ ⊤).1 isOpen_univ
    obtain ⟨d, d1, -, d3⟩ := exists_dual_basis_additive s₀
    choose l l1 l2 using fun j => o _ (Po_continuous (d j)) (d1 j)
    obtain ⟨a, b⟩ := Zc_sum_and_map_sum q Finset.univ (l₀ ∘ x₀) fun j => Zc_of_continuous_additive (Po_continuous (l j)) (l1 j)
    refine ⟨_, a, b.trans (funext fun y => ?_)⟩
    simp [hu _ (l1 _), l2, d3 l₀ z₀ y, mul_comm]) f θ ψ e r fun l zl => by
    obtain ⟨d, d1, -, d3⟩ := exists_dual_basis_additive s
    obtain ⟨-, b⟩ := Zc_sum_and_map_sum q Finset.univ (l ∘ x) fun j => Zc_of_continuous_additive (Po_continuous (d j)) (d1 j)
    rw [show (∑ j, (l ∘ x) j • fun y => ((d j).1 y : ℂ_[p])) = l from funext fun y => by simp [d3 l zl y, mul_comm]] at b
    convert Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => Submodule.smul_mem _ (l (x j)) (z _ (d1 j)) using 1
    funext y
    rw [b, d3 l zl (ψ y)]
    simp only [hu _ (d1 _)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib, PadicComplex.coe_eq, map_sub, Function.comp]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exact fun l a y => (algebraMap (Qb p) ℂ_[p]).injective ((congrFun (hu l a) y).symm.trans (congrFun (key _ (Zc_of_continuous_additive (Po_continuous l) a)) y))
end ProPGrothendieck.HyperbolicCurves
