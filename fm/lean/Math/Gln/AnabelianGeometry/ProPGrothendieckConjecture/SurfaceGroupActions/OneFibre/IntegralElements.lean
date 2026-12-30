import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.Quotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.BadPlacesOverConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SemilinearMaps

noncomputable section
namespace ProPGrothendieck.OpenSubgroupCriterionThirdCase
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M
theorem exists_action_of_closed_correspondence {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {E G : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (j : Y.Q →* E) (κ : E →* MulAut Y.Q)
    (hc : Continuous j) (hi : Function.Injective j) (hn : ∀ e q, j (κ e q) = e * j q * e⁻¹) (r : G →* padicAbsGaloisGroup p) (hr : Continuous r) (H : Subgroup (G × E))
    (hH : IsClosed (H : Set (G × E))) (h1 : ∀ q, (1, j q) ∈ H) (h2 : ∀ s, ∃ a, (s, a) ∈ H) (h3 : ∀ a, (1, a) ∈ H → ∃ q, κ a = MulAut.conj q) :
    ∃ (Z : Ac Y) (π : Z.E →* G), (Continuous π ∧ Function.Surjective π ∧ π.ker = Z.j.range) ∧ (∀ e, Z.pr e = r (π e)) ∧ ∀ e, ∃ a, (π e, a) ∈ H ∧ Z.κ e = κ a := by
  let f : H →* G := (MonoidHom.fst G E).comp H.subtype
  let g : H →* MulAut Y.Q := κ.comp ((MonoidHom.snd G E).comp H.subtype)
  let N : Subgroup H := g.ker ⊓ f.ker
  have mem : ∀ e : H, e ∈ N ↔ κ e.1.2 = 1 ∧ e.1.1 = 1 := fun _ => Iff.rfl
  have kj : ∀ q, κ (j q) = MulAut.conj q := fun q => by
    ext u
    apply hi
    rw [hn]; simp
  have cl : IsClosed (N : Set H) := by
    have : (N : Set H) = (⋂ q, {e : H | e.1.2 * j q * e.1.2⁻¹ = j q}) ∩ {e : H | e.1.1 = 1} := by
      ext e
      simp only [SetLike.mem_coe, mem, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, ← hn, hi.eq_iff, MulEquiv.ext_iff, MulAut.one_apply]
    rw [this]
    exact (isClosed_iInter fun q => isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  have : CompactSpace H := isCompact_iff_compactSpace.1 hH.isCompact
  let J : Y.Q →* H := ((MonoidHom.inr G E).comp j).codRestrict H h1
  let π : H ⧸ N →* G := QuotientGroup.lift _ f fun _ h => h.2
  have cπ : Continuous π := Continuous.quotient_lift (continuous_fst.comp continuous_subtype_val) _
  let Z : Ac Y :=
    { E := H ⧸ N
      e6 := CurveSurfaceGroup.totallyDisconnectedSpace_quotient_of_isClosed₄ _ cl
      j := (QuotientGroup.mk' _).comp J
      κ := QuotientGroup.lift _ g fun _ h => h.1
      pr := r.comp π
      con := by
        refine ⟨continuous_quot_mk.comp ((continuous_const.prodMk hc).subtype_mk _), (injective_iff_map_eq_one _).2 fun q h => ?_, hr.comp cπ⟩
        have h1 : κ (j q) = 1 := ((QuotientGroup.eq_one_iff _).1 h).1
        rw [kj] at h1
        refine (NodalSurfaceGroup.malnormal_main p Y.Q Y.g _ _ (proP_su_group Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf)).2.2.2 q fun s => ?_
        have h2 : q * s * q⁻¹ = s := DFunLike.congr_fun h1 s
        rw [mul_inv_eq_iff_eq_mul] at h2; exact h2.symm
      inn := by
        rintro ⟨e⟩ q
        refine ⟨congrArg (QuotientGroup.mk' N) (Subtype.ext (Prod.ext ?_ (hn e.1.2 q)) : J (κ e.1.2 q) = e * J q * e⁻¹), r.map_one⟩
        change 1 = e.1.1 * 1 * e.1.1⁻¹
        simp }
  refine ⟨Z, π, ⟨cπ, fun s => ?_, le_antisymm ?_ ?_⟩, fun _ => rfl, ?_⟩
  · obtain ⟨a, ha⟩ := h2 s
    exact ⟨QuotientGroup.mk ⟨_, ha⟩, rfl⟩
  · rintro ⟨⟨s, a⟩, m⟩ he
    obtain rfl : s = 1 := he
    obtain ⟨q, hq⟩ := h3 a m
    refine ⟨q, QuotientGroup.eq.2 ((mem _).2 ?_)⟩
    change κ ((j q)⁻¹ * a) = 1 ∧ (1 : G)⁻¹ * 1 = 1
    simp [kj, hq]
  · rintro _ ⟨q, rfl⟩
    rfl
  · rintro ⟨e⟩
    exact ⟨e.1.2, e.2, rfl⟩
theorem exists_continuous_restriction_to_constants₃ {p : ℕ} [Fact p.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra (Qb p) Ω] [Algebra.IsAlgebraic F Ω]
    (h : ∀ c : ℚ_[p], ∃ b, algebraMap F Ω b = algebraMap (Qb p) Ω (algebraMap _ _ c)) :
    ∃ r : (Ω ≃ₐ[F] Ω) →* padicAbsGaloisGroup p, Continuous r ∧ ∀ s c, s (algebraMap (Qb p) Ω c) = algebraMap _ Ω (r s c) := by
  classical
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap _ _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have : ∀ s : Ω ≃ₐ[F] Ω, ∃ σ : padicAbsGaloisGroup p, ∀ c, s (algebraMap (Qb p) Ω c) = algebraMap _ Ω (σ c) := fun s => by
    have hs : ∀ c : ℚ_[p], s.toRingEquiv (algebraMap _ Ω c) = algebraMap _ Ω c := fun c => by
      obtain ⟨b, hb⟩ := h c
      change s (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)
      rw [← hb, s.commutes]
    exact ⟨(AlgEquiv.ofRingEquiv hs).restrictNormal (Qb p), fun c => ((AlgEquiv.ofRingEquiv hs).restrictNormal_commutes (Qb p) c).symm⟩
  choose r hr using this
  let R : (Ω ≃ₐ[F] Ω) →* padicAbsGaloisGroup p := MonoidHom.mk' r fun a b => AlgEquiv.ext fun c => (algebraMap (Qb p) Ω).injective (by
    rw [← hr, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hr, hr])
  refine ⟨R, continuous_of_continuousAt_one _ fun U hU => ?_, hr⟩
  rw [map_one, mem_nhds_one_galois_iff_exists_finset] at hU
  obtain ⟨S, hS⟩ := hU
  rw [Filter.mem_map, mem_nhds_one_galois_iff_exists_finset]
  exact ⟨S.image (algebraMap _ Ω), fun s hs => hS _ fun x hx => (algebraMap (Qb p) Ω).injective ((hr _ _).symm.trans (hs _ (Finset.mem_image_of_mem _ hx)))⟩
theorem map_mem_integralElements_comp {K N k Ω : Type} [Field K] [Field N] [Field k] [Field Ω] [Algebra K N] [Algebra k Ω] {d : ℕ} (t : Fin d → N) (i : N →+* Ω) (σ : K → k)
    (hc : ∀ c, i (algebraMap K N c) = algebraMap k Ω (σ c)) : ∀ a ∈ CoordinateIntegralClosure K t, i a ∈ CoordinateIntegralClosure k (i ∘ t) := fun a ha => by
  have st : ∀ z ∈ Algebra.adjoin K (Set.range t), i z ∈ Algebra.adjoin k (Set.range (i ∘ t)) := fun z hz => by
    induction hz using Algebra.adjoin_induction with
    | mem x m => obtain ⟨l, rfl⟩ := m; exact Algebra.subset_adjoin ⟨l, rfl⟩
    | algebraMap c => rw [hc]; exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ a b => rw [map_add]; exact add_mem a b
    | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
  have ha : IsIntegral (Algebra.adjoin K (Set.range t)) a := ha
  exact ha.map_of_comp_eq (R := Algebra.adjoin K (Set.range t)) (T := Algebra.adjoin k (Set.range (i ∘ t))) (i.restrict _ _ st) i (RingHom.ext fun _ => rfl)
end ProPGrothendieck.OpenSubgroupCriterionThirdCase
