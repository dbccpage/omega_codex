import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Sections
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Group
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ} {Ω : Geo p}
open PerfectoidCovers
theorem existsUnique_pointX {φ : Hol (MatrixDisc F N) →ₐ[ℂ_[p]] Ω} {χ : Hol (LegDisc Λ (LegIndex F N)) →ₐ[ℂ_[p]] Ω} (h : .of φ ∈ spec _) (k : .of χ ∈ spec _) :
    ∃! ψ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω, .of ψ ∈ spec _ ∧ ψ.comp (prY Λ N) = φ ∧ ψ.comp (prP Λ N) = χ := existsUnique_pair h k
theorem isCompact_comap_prY_mem_and_comap_prP_mem {C V} (hC : C ⊆ spec _) (cC : IsCompact C) (hV : V ⊆ spec _) (cV : IsCompact V) :
    IsCompact {z ∈ spec (MatrixLegDisc Λ N) | z.comap (prY Λ N) ∈ C ∧ z.comap (prP Λ N) ∈ V} := isCompact_pair hC cC hV cV
namespace FarguesFontaineRing
instance FarguesFontaineCovers.torsionFree : Module.IsTorsionFree K (𝔅.B Ω) := DivisionSemiring.to_moduleIsTorsionFree
section
variable {R : Type} [CommRing R] [Algebra ℂ_[p] R] {Z : Set (Pt p R)} {s t : ∀ Ω : Geo p, (R →ₐ[ℂ_[p]] Ω) → 𝔅.B Ω} {z : Pt p R} {k k' : K}
variable (s t k z) in
def IsRatio : Prop := ∀ (Ω : Geo p) (φ : R →ₐ[ℂ_[p]] Ω), .of φ = z → s Ω φ = k • t Ω φ

variable {𝔅}
theorem IsRatio.nrm_eq (h : 𝔅.IsRatio s t z k) (k' : K) : 𝔅.nrm (fun Ω φ => s Ω φ - k' • t Ω φ) z = ‖k - k'‖ * 𝔅.nrm t z := by
  rw [nrm, h _ _ z.exists_geo.choose_spec.choose_spec, ← sub_smul, norm_smul, nrm]
theorem IsRatio.unique (h : 𝔅.IsRatio s t z k) (h' : 𝔅.IsRatio s t z k') (t0 : 𝔅.nrm t z ≠ 0) : k = k' := by
  simpa [t0, sub_eq_zero] using (h.nrm_eq k').symm.trans (h'.nrm_eq k')
variable (hs : 𝔅.IsPoly Z s) (ht : 𝔅.IsPoly Z t)
include hs ht
theorem isRatio_of {φ : R →ₐ[ℂ_[p]] Ω} (m : .of φ ∈ Z) : 𝔅.IsRatio s t (.of φ) k ↔ s Ω φ = k • t Ω φ := hs.forall_iff (ht.smul k) m
theorem isRatio_iff (m : z ∈ Z) : 𝔅.IsRatio s t z k ↔ 𝔅.nrm (fun Ω φ => s Ω φ - k • t Ω φ) z = 0 := by
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  rw [isRatio_of hs ht m, (hs.sub (ht.smul k)).nrm_of m, norm_sub_eq_zero_iff]
theorem continuousOn_ratio : ContinuousOn (fun a : K × Pt p R => 𝔅.nrm (fun Ω φ => s Ω φ - a.1 • t Ω φ) a.2) (.univ ×ˢ Z) := fun a m => by
  have c {s} (h : 𝔅.IsPoly Z s) : ContinuousWithinAt (fun a : K × Pt p R => 𝔅.nrm s a.2) (.univ ×ˢ Z) a :=
    h.continuousOn.comp continuousOn_snd Set.mapsTo_snd_prod a m
  have := ((continuous_fst.dist (continuous_const (y := a.1))).continuousWithinAt.tendsto).mul (c ht)
  rw [dist_self, zero_mul] at this
  refine Tendsto.congr_dist (c (hs.sub (ht.smul a.1))) (squeeze_zero (fun _ => dist_nonneg) (fun b => ?_) this)
  simp only [nrm]
  refine (dist_norm_norm_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left, ← sub_smul, norm_smul, dist_eq_norm]
theorem isCompact_ratio {A : Set K} {C} (hA : IsCompact A) (le : C ⊆ Z) (hC : IsCompact C) : IsCompact {z ∈ C | ∃ k ∈ A, 𝔅.IsRatio s t z k} := by
  convert ((hA.prod hC).of_isClosed_subset (((continuousOn_ratio hs ht).mono (Set.prod_mono A.subset_univ le)).preimage_isClosed_of_isClosed
    (hA.prod hC).isClosed (isClosed_singleton (x := 0))) Set.inter_subset_left).image continuous_snd using 1
  refine Set.ext fun z => ⟨fun ⟨m, k, hk, h⟩ => ⟨(k, z), ⟨⟨hk, m⟩, (isRatio_iff hs ht (le m)).1 h⟩, rfl⟩, ?_⟩
  rintro ⟨a, ⟨m, h⟩, rfl⟩
  exact ⟨m.2, a.1, m.1, (isRatio_iff hs ht (le m.2)).2 h⟩
theorem IsRatio.eventually (h : 𝔅.IsRatio s t z k) (m : z ∈ Z) (t0 : 𝔅.nrm t z ≠ 0) {A} (hA : A ∈ 𝓝 k) :
    ∀ᶠ z' in 𝓝[Z] z, ∀ k', 𝔅.IsRatio s t z' k' → k' ∈ A := by
  obtain ⟨ε, hε, H⟩ := Metric.mem_nhds_iff.1 hA
  filter_upwards [Tendsto.eventually_lt ((hs.sub (ht.smul k)).continuousOn z m) (Tendsto.const_mul ε (ht.continuousOn z m))
    (((isRatio_iff hs ht m).1 h).trans_lt (mul_pos hε (t0.lt_of_le' (norm_nonneg _))))] with z' lt k' h'
  rw [h'.nrm_eq] at lt
  exact H (mem_ball_iff_norm.2 (lt_of_mul_lt_mul_right lt (norm_nonneg _)))
end

variable {V V' : Set (Pt p (Hol (LegDisc Λ (LegIndex F N))))} {A A' : Set Kˣ} {z : Pt p (Hol (MatrixLegDisc Λ N))} {φ : Hol (MatrixLegDisc Λ N) →ₐ[ℂ_[p]] Ω}
theorem isPoly_det : 𝔅.IsPoly (spec (MatrixDisc F N)) fun _ φ => (𝔅.mat φ).det := .det fun i j => 𝔅.isPoly_ent (mapsTo_entry i j)
theorem isPoly_det_mat : 𝔅.IsPoly (spec (MatrixLegDisc Λ N)) fun _ φ => (𝔅.mat (φ.comp (prY Λ N))).det := .det (𝔅.isPoly_mat mapsTo_comap_prY)
theorem isPoly_prod_legs : 𝔅.IsPoly (spec (MatrixLegDisc Λ N)) fun _ φ => ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j := .prod _ (𝔅.isPoly_legs mapsTo_comap_prP)
theorem of_mem_X : .of φ ∈ 𝔅.X A V ↔ .of φ ∈ spec _ ∧ .of (φ.comp (prP Λ N)) ∈ V ∧
    ∃ ν ∈ A, (𝔅.mat (φ.comp (prY Λ N))).det = (ν : K) • ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j :=
  and_assoc.trans (and_congr_right fun m => and_congr_right' (exists_congr fun _ => and_congr_right' (isRatio_of 𝔅.isPoly_det_mat 𝔅.isPoly_prod_legs m)))
theorem X_mono (h : A ⊆ A') (k : V ⊆ V') : 𝔅.X A V ⊆ 𝔅.X A' V' := fun _ ⟨m, ν, a, e⟩ => ⟨⟨m.1, k m.2⟩, ν, h a, e⟩
theorem above_X : above (prP Λ N) (𝔅.X A V) V' = 𝔅.X A (V ∩ V') :=
  Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1.1, h.1.1.2, h.2⟩, h.1.2⟩, fun h => ⟨⟨⟨h.1.1, h.1.2.1⟩, h.2⟩, h.1.2.2⟩⟩
theorem isCompact_inter_X {C} (hA : IsCompact A) (hV : IsClosed V) (le : C ⊆ spec _) (hC : IsCompact C) : IsCompact (C ∩ 𝔅.X A V) := by
  convert (isCompact_ratio 𝔅.isPoly_det_mat 𝔅.isPoly_prod_legs (hA.image Units.continuous_val) le hC).inter_right (hV.preimage (Pt.continuous_comap (prP Λ N))) using 1
  simp only [Set.exists_mem_image]
  exact Set.ext fun _ => ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1.2⟩, fun h => ⟨h.1.1, ⟨le h.1.1, h.2⟩, h.1.2⟩⟩

def nu (z : Pt p (Hol (MatrixLegDisc Λ N))) : Kˣ := Classical.epsilon fun ν : Kˣ =>
  𝔅.IsRatio (fun _ φ => (𝔅.mat (φ.comp (prY Λ N))).det) (fun _ φ => ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j) z ν
theorem nu_spec (h : z ∈ 𝔅.X A V) : 𝔅.IsRatio (fun _ φ => (𝔅.mat (φ.comp (prY Λ N))).det) (fun _ φ => ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j) z (𝔅.nu z) :=
  Classical.epsilon_spec (h.2.imp fun _ => And.right)
theorem mem_X_nu (h : z ∈ 𝔅.X A V) (k : 𝔅.nu z ∈ A') : z ∈ 𝔅.X A' V := ⟨h.1, _, k, 𝔅.nu_spec h⟩
theorem det_lY_sub_smul_prod_legAt_eq_zero {ν : Kˣ} (h : z ∈ 𝔅.X {ν} V) (σ) : z (prY Λ N (lY F N σ).det - (Λ.c σ ^ N * cEmb σ ν) • ∏ j, prP Λ N (legAt Λ j (lE Λ σ))) = 0 := by
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  obtain ⟨m, -, _, rfl, e⟩ := 𝔅.of_mem_X.1 h
  have := 𝔅.l_det (PerfectoidCovers.comp_mem mapsTo_comap_prY m) σ
  rw [e, Algebra.smul_def (A := 𝔅.B Ω), map_mul, 𝔅.l_const, ← Algebra.smul_def, smul_smul, map_prod] at this
  simp only [𝔅.l_legs (PerfectoidCovers.comp_mem mapsTo_comap_prP m), AlgHom.comp_apply] at this
  rw [Pt.of_apply, map_sub, map_smul, map_prod, this, sub_self, norm_zero]
theorem prY_mem_invertibleLocus (h : z ∈ 𝔅.X A V) : z.comap (prY Λ N) ∈ InvertibleLocus F N ↔ ∀ σ j, z (prP Λ N (legAt Λ j (lE Λ σ))) ≠ 0 :=
  (and_iff_right (mapsTo_comap_prY h.1.1)).trans (forall_congr' fun σ => by
    rw [Pt.comap_apply, sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_sub_map_le_sub z _ _).trans (𝔅.det_lY_sub_smul_prod_legAt_eq_zero (𝔅.mem_X_nu h (Set.mem_singleton _)) σ).le))]
    simp [Λ.c_ne, Finset.prod_eq_zero_iff])

section
variable (hV : V ⊆ NonzeroLegsLocus Λ _)
include hV
theorem norm_prod_legs_ne_zero (h : z ∈ 𝔅.X A V) : 𝔅.nrm (fun _ φ => ∏ j, 𝔅.legs (φ.comp (prP Λ N)) j) z ≠ 0 := by
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  obtain ⟨m, v, -⟩ := 𝔅.of_mem_X.1 h
  rw [𝔅.isPoly_prod_legs.nrm_of m, norm_ne_zero_iff]
  exact Finset.prod_ne_zero_iff.2 fun j _ => (𝔅.of_mem_legged (hV v).1).1 (hV v) j
theorem nu_mem (h : z ∈ 𝔅.X A V) : 𝔅.nu z ∈ A := by
  obtain ⟨ν, a, e⟩ := h.2
  rwa [Units.ext ((𝔅.nu_spec h).unique e (𝔅.norm_prod_legs_ne_zero hV h))]
theorem X_eq (A) : 𝔅.X A V = 𝔅.X .univ V ∩ 𝔅.nu ⁻¹' A :=
  Set.ext fun _ => ⟨fun h => ⟨𝔅.mem_X_nu h trivial, 𝔅.nu_mem hV h⟩, fun h => 𝔅.mem_X_nu h.1 h.2⟩
theorem continuousOn_nu : ContinuousOn 𝔅.nu (𝔅.X A V) := Units.isEmbedding_val₀.continuousOn_iff.2 fun z h => tendsto_def.2 fun B hB => by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono z (s := 𝔅.X A V) (fun _ k => k.1.1)
    ((𝔅.nu_spec h).eventually 𝔅.isPoly_det_mat 𝔅.isPoly_prod_legs h.1.1 (𝔅.norm_prod_legs_ne_zero hV h) hB)] with z' m H using H _ (𝔅.nu_spec m)
theorem closedIn_X (hA : IsClosed A) : ClosedIn (𝔅.X A V) (𝔅.X .univ V) :=
  (continuousOn_iff_isClosed.1 (𝔅.continuousOn_nu (A := .univ) hV) A hA).imp fun _ h => ⟨h.1, by rw [𝔅.X_eq hV A, Set.inter_comm, h.2, Set.inter_comm]⟩
theorem openIn_X (hA : IsOpen A) : OpenIn (𝔅.X A V) (𝔅.X .univ V) :=
  (continuousOn_iff'.1 (𝔅.continuousOn_nu (A := .univ) hV) A hA).imp fun _ h => ⟨h.1, by rw [𝔅.X_eq hV A, Set.inter_comm, h.2, Set.inter_comm]⟩
end

theorem isSpace (hA : IsClosed A) (hV : V ⊆ NonzeroLegsLocus Λ _) (hs : IsSpace V) : IsSpace (𝔅.X A V) := fun z h => by
  obtain ⟨B, cB, nB⟩ := exists_compact_mem_nhds (𝔅.nu z)
  obtain ⟨C, le, cC, nC⟩ := isSpace_spec _ z h.1.1
  obtain ⟨W, lW, cW, nW⟩ := hs _ h.1.2
  refine ⟨_, Set.inter_subset_right.trans (𝔅.X_mono Set.inter_subset_right lW), 𝔅.isCompact_inter_X (cB.inter_right hA) cW.isClosed le cC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono z (s := 𝔅.X A V) (fun _ k => k.1.1) nC, 𝔅.continuousOn_nu hV z h nB,
    (Pt.continuous_comap (prP Λ N)).continuousWithinAt.tendsto_nhdsWithin (s := 𝔅.X A V) (fun _ k => k.1.2) nW] with y m c b w
  exact ⟨c, ⟨m.1.1, w⟩, _, ⟨b, 𝔅.nu_mem hV m⟩, 𝔅.nu_spec m⟩

variable (g h : GL (Fin N) K) (u : LegIndex F N → Kˣ) (w : Equiv.Perm (LegIndex F N))
theorem comap_actMatrixFactor_mem_iff : z.comap (actMatrixFactor Λ g h) ∈ 𝔅.X A V ↔ z ∈ 𝔅.X ((g.det * h.det * ·) ⁻¹' A) V := by
  have sp : z.comap (actMatrixFactor Λ g h) ∈ spec _ ↔ z ∈ spec _ :=
    ⟨fun m => by simpa [Pt.comap_comap, actMatrixFactor_comp, actMatrixFactor_one] using mapsTo_comap_actMatrixFactor g⁻¹ h⁻¹ m, fun m => mapsTo_comap_actMatrixFactor g h m⟩
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  rw [Pt.comap_of] at sp ⊢
  rw [of_mem_X, of_mem_X, sp, AlgHom.comp_assoc, AlgHom.comp_assoc, actMatrixFactor_comp_prP, actMatrixFactor_comp_prY, ← AlgHom.comp_assoc]
  refine and_congr_right fun m => and_congr_right' ((Equiv.mulLeft (g.det * h.det)).exists_congr fun {ν} => and_congr_right' ?_).symm
  rw [𝔅.det_mat_comp_actY (PerfectoidCovers.comp_mem mapsTo_comap_prY m), Equiv.coe_mulLeft, Units.val_mul _ ν, mul_smul, smul_right_inj (Units.ne_zero _)]
theorem comap_actLegFactor_mem_iff : z.comap (actLegFactor Λ u w) ∈ 𝔅.X A V ↔ z ∈ 𝔅.X ((· / ∏ j, u j) ⁻¹' A) (Pt.comap (monomialPullback Λ u w) ⁻¹' V) := by
  have sp : z.comap (actLegFactor Λ u w) ∈ spec _ ↔ z ∈ spec _ :=
    ⟨fun m => by simpa [Pt.comap_comap, actLegFactor_comp, actLegFactor_one] using mapsTo_comap_actLegFactor (u ∘ ⇑w⁻¹)⁻¹ w⁻¹ m, fun m => mapsTo_comap_actLegFactor u w m⟩
  obtain ⟨Ω, φ, rfl⟩ := z.exists_geo
  rw [Pt.comap_of] at sp ⊢
  rw [of_mem_X, of_mem_X, sp, AlgHom.comp_assoc, AlgHom.comp_assoc, actLegFactor_comp_prP, actLegFactor_comp_prY, ← AlgHom.comp_assoc]
  refine and_congr_right fun m => and_congr_right' ((Equiv.divRight (∏ j, u j)).exists_congr fun {ν} => and_congr_right' ?_).symm
  simp only [𝔅.legs_comp_actP (PerfectoidCovers.comp_mem mapsTo_comap_prP m), Finset.prod_smul, Equiv.prod_comp, smul_smul, ← Units.coe_prod, ← Units.val_mul,
    Equiv.divRight_apply, div_mul_cancel]
theorem nu_comap_actMatrixFactor (hV : V ⊆ NonzeroLegsLocus Λ _) (m : z ∈ 𝔅.X A V) : 𝔅.nu (z.comap (actMatrixFactor Λ g h)) = g.det * h.det * 𝔅.nu z :=
  𝔅.nu_mem (A := {_}) hV ((𝔅.comap_actMatrixFactor_mem_iff g h).2 (𝔅.mem_X_nu m rfl))
theorem nu_comap_actLegFactor (hV : V ⊆ NonzeroLegsLocus Λ _) (m : z ∈ 𝔅.X A V) : 𝔅.nu (z.comap (actLegFactor Λ u w)) = 𝔅.nu z / ∏ j, u j :=
  𝔅.nu_mem (A := {_}) le_rfl ((𝔅.comap_actLegFactor_mem_iff u w).2 (𝔅.mem_X_nu (𝔅.X_mono le_rfl (hV.trans (mapsTo_legged u w)) m) rfl))
end FarguesFontaineRing
end ArtinSoluble.L.BerkovichSpaces
