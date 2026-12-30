import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.RatioFunction
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Continuity
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {Ω : Geo p} {J : Type} [Fintype J]
open PerfectoidCovers
theorem LegGrp.isClosedEmbedding_ker : IsClosedEmbedding (prod K J).ker.subtype := ((isClosed_singleton (x := 1)).preimage continuous_prod).isClosedEmbedding_subtypeVal
namespace FarguesFontaineRing
variable {V V' : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {A A' : Set Kˣ} {z : Pt p (Hol (MatrixLegDisc Λ N))} {ψ ψ' : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω}

variable (N) in
def DistinctLegsLocus : Set (Pt p (Hol (MatrixDisc F N))) := Pt.comap (prY Λ N) '' 𝔅.X .univ (Apart Λ _)

include 𝔅 in
theorem exists_compact_legDiscAction {C} (le : C ⊆ NonzeroLegsLocus Λ J) (c : IsCompact C) :
    ∃ S, IsCompact S ∧ ∀ γ, ∀ x ∈ C, x.comap (rhoP Λ J γ) ∈ C → γ ∈ S := by
  have P (j : J) : 𝔅.IsPoly C fun _ φ => 𝔅.legs φ j := 𝔅.isPoly_one fun _ h => mapsTo_legAt j (le h).1
  obtain ⟨R, cR, R0, m⟩ : ∃ R : Set ℝ, IsCompact R ∧ 0 ∉ R ∧ ∀ {Ω : Geo p} {φ : _ →ₐ[ℂ_[p]] Ω}, .of φ ∈ C → ∀ j, ‖𝔅.legs φ j‖ ∈ R := by
    refine ⟨_, isCompact_iUnion fun j => c.image_of_continuousOn (P j).continuousOn, fun h => ?_, fun h j => Set.mem_iUnion.2 ⟨j, _, h, (P j).nrm_of h⟩⟩
    obtain ⟨j, x, h, e⟩ := Set.mem_iUnion.1 h
    obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    rw [(P j).nrm_of h, norm_eq_zero] at e
    exact (𝔅.of_mem_legged (le h).1).1 (le h) j e
  have ne {r} (h : r ∈ R) : r ≠ 0 := ne_of_mem_of_not_mem h R0
  refine ⟨_, LegGrp.isCompact_u (isCompact_pi_infinite fun _ => PerfectoidCovers.isCompact_units
    ((cR.prod cR).image_of_continuousOn (continuousOn_fst.div continuousOn_snd fun _ h => ne h.2))
    fun ⟨_, h, e⟩ => div_ne_zero (ne h.1) (ne h.2) e), fun γ x h h' j => ?_⟩
  obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
  rw [Pt.comap_of, rhoP_apply] at h'
  exact ⟨(_, _), ⟨m h' j, m h (γ.w j)⟩, div_eq_of_eq_mul (ne (m h _)) (by rw [𝔅.legs_comp_actP (le h).1, norm_smul])⟩

include 𝔅 in
theorem legDiscAction_free {φ : Hol (LegDisc Λ J) →ₐ[ℂ_[p]] Ω} (h : .of φ ∈ Apart Λ J) {γ δ} (e : φ.comp (rhoP Λ J γ) = φ.comp (rhoP Λ J δ)) : γ = δ := by
  obtain ⟨y0, ap⟩ := (𝔅.of_mem_apart h.1.1).1 h
  have E (j) := congrFun (congrArg 𝔅.legs e) j
  simp only [rhoP_apply, 𝔅.legs_comp_actP h.1.1] at E
  have w : γ.w = δ.w := Equiv.ext fun j => by_contra fun ne => ap _ _ ne ((γ.u j)⁻¹ * δ.u j) (by rw [Units.val_mul, mul_smul, ← E]; simp)
  rw [w] at E
  exact LegGrp.ext (funext fun j => Units.ext (smul_left_injective K (y0 _) (E j))) w

include 𝔅 in
theorem matrixLegDiscAction_proper {C} (le : C ⊆ above (prP Λ N) (spec _) (NonzeroLegsLocus Λ _)) (c : IsCompact C) : IsCompact {γ | ∃ x ∈ C, x.comap (rhoL Λ N γ) ∈ C} := by
  obtain ⟨S, cS, H⟩ := 𝔅.exists_compact_legDiscAction (Set.image_subset_iff.2 fun _ h => (le h).2) (c.image (Pt.continuous_comap (prP Λ N)))
  convert ((cS.prod c).of_isClosed_subset (((isContFam_matrixLegDiscAction.continuousOn (isSpace_spec _)).mono
    (Set.prod_mono S.subset_univ fun _ h => (le h).1)).preimage_isClosed_of_isClosed (cS.prod c).isClosed c.isClosed) Set.inter_subset_left).image continuous_fst using 1
  refine Set.ext fun γ => ⟨fun ⟨x, h, h'⟩ => ⟨(γ, x), ⟨⟨H γ _ ⟨x, h, rfl⟩ ⟨_, h', ?_⟩, h⟩, h'⟩, rfl⟩, ?_⟩
  · simp only [Pt.comap_comap, rhoL_apply, rhoP_apply, actLegFactor_comp_prP]
  · rintro ⟨a, h, rfl⟩; exact ⟨a.2, h.1.2, h.2⟩

theorem exists_comp_matrixLegDiscAction_eq (hV : V ⊆ NonzeroLegsLocus Λ _) (h : .of ψ ∈ 𝔅.X A V) (h' : .of ψ' ∈ 𝔅.X A' V') (e : ψ.comp (prY Λ N) = ψ'.comp (prY Λ N)) :
    ∃ γ, ψ.comp (rhoL Λ N γ) = ψ' := by
  obtain ⟨m, v, ν, -, d⟩ := 𝔅.of_mem_X.1 h
  obtain ⟨m', -, ν', -, d'⟩ := 𝔅.of_mem_X.1 h'
  have y := PerfectoidCovers.comp_mem mapsTo_comap_prP m
  have y' := PerfectoidCovers.comp_mem mapsTo_comap_prP m'
  rw [e, d', Algebra.smul_def, Algebra.smul_def] at d
  obtain ⟨u, w, H⟩ := 𝔅.legs_unique (𝔅.legs_mem y) (𝔅.legs_mem y') ((𝔅.of_mem_legged y).1 (hV v)) ((ν.isUnit.map _).dvd_mul_left.1 (Dvd.intro_left _ d))
  refine ⟨⟨u, w⟩, (existsUnique_pointX (PerfectoidCovers.comp_mem mapsTo_comap_prY m') y').unique ⟨PerfectoidCovers.comp_mem (mapsTo_comap_actLegFactor u w) m, ?_, ?_⟩ ⟨m', rfl, rfl⟩⟩
  · rw [AlgHom.comp_assoc, rhoL_apply, actLegFactor_comp_prY, e]
  · rw [AlgHom.comp_assoc, rhoL_apply, actLegFactor_comp_prP, ← AlgHom.comp_assoc]
    exact 𝔅.legs_inj (PerfectoidCovers.comp_mem (mapsTo_comap_actP u w) y) y' (funext fun j => by rw [H, 𝔅.legs_comp_actP y])

theorem exists_comap_matrixLegDiscAction_eq {z'} (hV : V ⊆ NonzeroLegsLocus Λ _) (h : z ∈ 𝔅.X A V) (h' : z' ∈ 𝔅.X A' V') (e : z.comap (prY Λ N) = z'.comap (prY Λ N)) :
    ∃ γ, z.comap (rhoL Λ N γ) = z' := by
  obtain ⟨Ω, φ, rfl⟩ := z'.exists_geo
  obtain ⟨Ω', i, ψ, hi, rfl, c⟩ := Pt.exists_lift (φ.comp (prY Λ N)) z e
  rw [show Pt.of φ = .of (i.comp φ) from Pt.ext fun a => (hi _).symm] at h' ⊢
  exact (𝔅.exists_comp_matrixLegDiscAction_eq hV h h' c).imp fun γ k => by rw [Pt.comap_of, k]

theorem prY_mem_distinctLegsLocus (h : z ∈ 𝔅.X A V) : z.comap (prY Λ N) ∈ 𝔅.DistinctLegsLocus N ↔ z.comap (prP Λ N) ∈ Apart Λ _ := by
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun k => ⟨z, 𝔅.X_mono A.subset_univ le_rfl ⟨⟨h.1.1, k⟩, h.2⟩, rfl⟩⟩
  obtain ⟨γ, rfl⟩ := 𝔅.exists_comap_matrixLegDiscAction_eq (Set.sep_subset _ _) hy h e
  rw [Pt.comap_comap, rhoL_apply, actLegFactor_comp_prP, ← Pt.comap_comap]
  exact mapsTo_apart _ _ hy.1.2

variable [NeZero N]
theorem exists_compact_lift {C} (le : C ⊆ spec (MatrixDisc F N)) (c : IsCompact C) : ∃ C' ⊆ above (prY Λ N) (𝔅.X {1} .univ) C, IsCompact C' ∧
    ∀ {Ω : Geo p} {φ : _ →ₐ[ℂ_[p]] Ω}, .of φ ∈ C → ∃ ψ : _ →ₐ[ℂ_[p]] Ω, .of ψ ∈ C' ∧ ψ.comp (prY Λ N) = φ := by
  obtain ⟨M, hM⟩ := c.bddAbove_image (𝔅.isPoly_det.continuousOn.mono le)
  obtain ⟨r, hr, B⟩ := 𝔅.bdd_one (max M p)
  obtain ⟨ρ, h0, h1, rρ⟩ := Ser.exists_rho hr
  have mb {x} := mem_ball_iff (LegDisc Λ (LegIndex F N)) ⟨h0, h1⟩ (x := x)
  refine ⟨_, ?_, 𝔅.isCompact_inter_X (isCompact_singleton (x := 1)) isClosed_univ (Set.sep_subset _ _)
    (isCompact_comap_prY_mem_and_comap_prP_mem le c (fun _ h => (mb.1 h).1) (isCompact_ball _ h1)), fun {Ω φ} m => ?_⟩
  · exact fun _ h => ⟨h.2, h.1.2.1⟩
  obtain ⟨y, hy, e⟩ := 𝔅.exists_factor (𝔅.det_mem (le m))
  obtain ⟨χ, hχ, rfl⟩ := 𝔅.exists_legs y fun j => (hy j).1
  have b : .of χ ∈ ball _ ρ := mb.2 ⟨hχ, fun j => by
    simpa using (PerfectoidCovers.coord_le (B _ (PerfectoidCovers.comp_mem (mapsTo_legAt j) hχ) ((hy j).2.trans (max_le_max_right _ (hM ⟨_, m, 𝔅.isPoly_det.nrm_of (le m)⟩)))) 0).trans rρ⟩
  obtain ⟨ψ, hψ, rfl, rfl⟩ := (existsUnique_pointX (le m) hχ).exists
  exact ⟨ψ, ⟨⟨hψ, m, b⟩, 𝔅.of_mem_X.2 ⟨hψ, trivial, 1, rfl, by rw [e, Units.val_one, one_smul]⟩⟩, rfl⟩

theorem distinctLegsLocus_subset : 𝔅.DistinctLegsLocus N ⊆ spec _ := Set.image_subset_iff.2 fun _ h => mapsTo_comap_prY h.1.1
theorem openIn_distinctLegsLocus : OpenIn (𝔅.DistinctLegsLocus N) (spec _) := openIn_of_nhds 𝔅.distinctLegsLocus_subset fun x hx => by
  obtain ⟨C, le, c, n⟩ := isSpace_spec _ x (𝔅.distinctLegsLocus_subset hx)
  obtain ⟨C', le', c', H⟩ := 𝔅.exists_compact_lift le c
  obtain ⟨O, o, e⟩ := openIn_apart (Λ := Λ) (LegIndex F N)
  filter_upwards [n, nhdsWithin_le_nhds (((c'.diff (o.preimage (Pt.continuous_comap (prP Λ N)))).image (Pt.continuous_comap (prY Λ N))).isClosed.compl_mem_nhds
    (x := x) (by rintro ⟨z, h, rfl⟩; exact h.2 (e.le ((𝔅.prY_mem_distinctLegsLocus (le' h.1).1).1 hx)).2))] with y m k
  obtain ⟨Ω, φ, rfl⟩ := y.exists_geo
  obtain ⟨ψ, h, rfl⟩ := H m
  exact (𝔅.prY_mem_distinctLegsLocus (le' h).1).2 (e.ge ⟨mapsTo_comap_prP (le' h).1.1.1, by_contra fun n => k ⟨.of ψ, ⟨h, n⟩, rfl⟩⟩)

theorem isCover_of {Γ : Type} [Group Γ] [TopologicalSpace Γ] {ι : Γ →* LegGrp K (LegIndex F N)} (hι : IsClosedEmbedding ι) {H : Subgroup Kˣ}
    (hH : IsClosed (H : Set Kˣ)) (range : ι.range = H.comap (LegGrp.prod K _)) :
    IsCover ((rhoL Λ N).comp ι) (prY Λ N) (𝔅.X H (Apart Λ _)) (𝔅.DistinctLegsLocus N) := by
  have lg : Apart Λ (LegIndex F N) ⊆ NonzeroLegsLocus Λ _ := Set.sep_subset _ _
  have up {C} (le : C ⊆ 𝔅.DistinctLegsLocus N) : above (prY Λ N) (𝔅.X {1} .univ) C ⊆ 𝔅.X H (Apart Λ _) := fun z h =>
    𝔅.X_mono (Set.singleton_subset_iff.2 H.one_mem) le_rfl ⟨⟨h.1.1.1, (𝔅.prY_mem_distinctLegsLocus h.1).1 (le h.2)⟩, h.1.2⟩
  refine ⟨IsContFam.isAction (ρ := (rhoL Λ N).comp ι) (isContFam_matrixLegDiscAction.comp hι.continuous) (fun _ h => h.1.1) fun γ z h => ?_, 𝔅.isSpace hH lg isSpace_apart,
    (isSpace_spec _).openIn 𝔅.openIn_distinctLegsLocus, fun z h => (𝔅.prY_mem_distinctLegsLocus h).2 h.1.2, fun γ => actLegFactor_comp_prY (ι γ).u (ι γ).w,
    fun C le c => hι.isCompact_preimage (𝔅.matrixLegDiscAction_proper (fun _ h => ⟨(le h).1.1, (le h).1.2.1⟩) c), fun C le c => ?_, fun Ω φ m => ?_, fun Ω ψ ψ' h h' e => ?_⟩
  · exact (𝔅.comap_actLegFactor_mem_iff (ι γ).u (ι γ).w).2 (𝔅.X_mono (fun ν k => H.div_mem k (range.le ⟨γ, rfl⟩)) (mapsTo_apart _ _) h)
  · obtain ⟨C', le', c', L⟩ := 𝔅.exists_compact_lift (le.trans 𝔅.distinctLegsLocus_subset) c
    refine ⟨C', le'.trans (up le), c', fun x m => ?_⟩
    obtain ⟨Ω, φ, rfl⟩ := x.exists_geo
    obtain ⟨ψ, h, rfl⟩ := L m
    exact ⟨_, h, rfl⟩
  · have le := Set.singleton_subset_iff.2 m
    obtain ⟨C', le', -, L⟩ := 𝔅.exists_compact_lift (le.trans 𝔅.distinctLegsLocus_subset) isCompact_singleton
    exact (L (φ := φ) rfl).imp fun ψ h => ⟨up le (le' h.1), h.2⟩
  · obtain ⟨δ, rfl⟩ := 𝔅.exists_comp_matrixLegDiscAction_eq lg h h' e
    have := H.div_mem (𝔅.nu_mem lg h) (𝔅.nu_mem lg h')
    rw [← Pt.comap_of, rhoL_apply, 𝔅.nu_comap_actLegFactor _ _ lg h, div_div_cancel] at this
    obtain ⟨γ, rfl⟩ := range.ge (show δ ∈ H.comap (LegGrp.prod K _) from this)
    refine ⟨γ, rfl, fun γ' e => hι.injective (𝔅.legDiscAction_free (𝔅.of_mem_X.1 h).2.1 ?_)⟩
    simpa only [MonoidHom.comp_apply, rhoL_apply, rhoP_apply, AlgHom.comp_assoc, actLegFactor_comp_prP] using congrArg (·.comp (prP Λ N)) e

variable (N)
theorem isCover : IsCover (rhoL Λ N) (prY Λ N) (𝔅.X .univ (Apart Λ _)) (𝔅.DistinctLegsLocus N) :=
  𝔅.isCover_of (ι := .id _) (H := ⊤) .id isClosed_univ (by ext; simp)
theorem isCover_one : IsCover ((rhoL Λ N).comp (LegGrp.prod K _).ker.subtype) (prY Λ N) (𝔅.X {1} (Apart Λ _)) (𝔅.DistinctLegsLocus N) :=
  𝔅.isCover_of (H := ⊥) LegGrp.isClosedEmbedding_ker isClosed_singleton (by simp)
end FarguesFontaineRing
end ArtinSoluble.L.BerkovichSpaces
