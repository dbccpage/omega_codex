import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateFiltrationNotKept
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Curves

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Torelli
open Filter Topology Function Descent Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism

attribute [local instance] Levels.compactSpace_openSubgroup

variable {p g : ℕ} [Fact p.Prime]

section
variable {P P' : Type} [Group P] [TopologicalSpace P] [Group P'] [TopologicalSpace P'] {Y : Curve p (PadicAlgCl p) P}
  {Y' : Curve p (PadicAlgCl p) P'} {β : P → ℂ_[p]}

variable (Y β) in
def HasWeightZero : Prop := ∃ M : OpenSubgroup P, β ∈ weightZero (localAut Y) M.toSubgroup

variable [IsTopologicalGroup P] [CompactSpace P]

variable (Y) in
theorem eventually_small (M : OpenSubgroup P) : ∀ᶠ σ in 𝓝 1, ∀ y, y⁻¹ * localAut Y σ y ∈ M.toSubgroup :=
  localGalois_le_globalGalois (Y.eventually_inv_mul_aut_mem M)

theorem hasWeightZero_comp {j : P' →* P} (hj : IsGaloisCover Y Y' j) : HasWeightZero Y' (β ∘ j) ↔ HasWeightZero Y β := by
  refine ⟨fun ⟨M, h⟩ => ?_, fun ⟨M, h⟩ => ⟨M.comap j hj.1.continuous, hj.comp_mem h⟩⟩
  refine ⟨⟨M.map j, hj.1.isOpenMap _ M.isOpen⟩, mem_weightZero_congr (eventually_small Y _) (hj.comp_invFun_mem h) ?_⟩
  rintro _ ⟨y, -, rfl⟩
  simp only [comp_apply, leftInverse_invFun hj.1.injective y]

variable (Y) in
theorem isGaloisCover_restrict (V : OpenNormalSubgroup P) : IsGaloisCover Y (Y.restrict V.toOpenSubgroup) V.toSubgroup.subtype :=
  ⟨V.isOpen.isOpenEmbedding_subtypeVal, by simpa using V.isNormal',
    (Descent.eventually_mem_iff (eventually_small Y V.toOpenSubgroup)).mono fun _ => coe_restrictAut⟩

variable [TotallyDisconnectedSpace P]

theorem hasWeightZero_twist (a : MulAut P) (ha : Continuous a) : HasWeightZero Y (β ∘ a) ↔ HasWeightZero (Y.twist 1 a ha) β :=
  hasWeightZero_comp (j := a.toMonoidHom) ⟨(continuousAut a ha).toHomeomorph.isOpenEmbedding,
    by rw [MonoidHom.range_eq_top.2 a.surjective]; infer_instance, by simp [localAut]⟩

theorem HasWeightZero.eventually (h : HasWeightZero Y β) :
    ∀ᶠ N : OpenNormalSubgroup P in atBot, β ∈ weightZero (localAut Y) N.toSubgroup := by
  obtain ⟨M, h⟩ := h
  obtain ⟨V, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one M.isOpen M.one_mem
  filter_upwards [eventually_le_atBot V] with N le
  replace le : N.toSubgroup ≤ M.toSubgroup := fun _ h => sub (le h)
  refine Submodule.span_mono (fun b hb => ?_) h
  exact ⟨hb.1.mono le, hb.2.mono fun _ h y hy => h y (le hy)⟩

theorem HasWeightZero.mem [RiemannExistence] (h : HasWeightZero Y β) (hP : IsProSurfaceGroup p g P) (hg : 2 ≤ g)
    (M : OpenNormalSubgroup P) (hβ : IsCharacter M.toSubgroup β) : β ∈ weightZero (localAut Y) M.toSubgroup :=
  have := nonempty_openNormalSubgroup P
  have ⟨_, h, le⟩ := (h.eventually.and (eventually_le_atBot M)).exists
  Filtration.mem_weightZero_of_le hP hg le hβ h

end

variable [RiemannExistence] {P : ProfiniteGrp.{0}} (X Y : Curve p (PadicAlgCl p) P) (hP : IsProSurfaceGroup p g P)
include hP

theorem weightZero_le_of_members (hg : 3 ≤ g) (h : ∀ ψ : Character p P, IsOpen (ψ.ker : Set P) → ψ ≠ 1 →
      ∀ β ∈ weightZero (localAut X) ψ.ker, IsEigenclass ψ β → HasWeightZero Y β) :
    weightZero (localAut X) ⊤ ≤ weightZero (localAut Y) ⊤ := by
  obtain ⟨_, _, pencil⟩ := X.exists_isCanonicalPencil (by omega) hP
  obtain ⟨_, _, pencil'⟩ := Y.exists_isCanonicalPencil (by omega) hP
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
    exists_equivariantTheory (P := P) (X.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  obtain ⟨B', _, _, _, _, _, _, _, _, _, _, ⟨T'⟩⟩ :=
    exists_equivariantTheory (P := P) (Y.toCover hP.1 pencil') (Genus.isTateField_padicAlgCl p)
  obtain ⟨S, hS, ne⟩ := eventually_generic.1 (hP.eventually_ne_one (by omega))
  have hX := isLocalAction X
  have hY := isLocalAction Y
  refine fun β hβ => (T'.hasRatio_zero_iff hY (whole P)).1 <| hasRatio_zero_of_generic T.isUnit_sub
    (T'.hasManyForms (hg.trans (Y.le_genus_level hP ⊤))) (algebraMap (PadicAlgCl p) ℂ_[p]) (S := S) (fun y hy => ?_)
    (fun ψ hψ gen β eigen zero => ?_) ((T.hasRatio_zero_iff hX (whole P)).2 hβ)
  · obtain ⟨ε, hε⟩ := hS y hy
    have iso := AddMonoidHomClass.isometry_of_norm _ (norm_padic (p := p) (C := ℂ_[p]))
    exact ⟨fun γ => padic ℂ_[p] (ε γ).toAdd, ⟨(iso.continuous.comp ε.continuous).continuousOn, by simp⟩,
      (map_ne_zero_iff _ iso.injective).2 hε⟩
  let M : OpenNormalSubgroup P := ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩
  exact (T'.hasRatio_zero_iff hY M).2 <| (h ψ hψ (ne ψ hψ gen) β ((T.hasRatio_zero_iff hX M).1 zero)
    fun a γ hγ => (eigen a γ hγ).trans (Algebra.smul_def ..).symm).mem hP (by omega) M zero.1

variable (hg : 2 ≤ g)
include hg

theorem hasWeightZero_of_translates (keeps : ∀ᶠ V : OpenNormalSubgroup P in atBot, ∀ ψ : Character p V.toSubgroup,
      IsOpen (ψ.ker : Set V.toSubgroup) → ψ ≠ 1 → KeepsFiltration (X.restrict V.toOpenSubgroup) ψ)
    (h : ∀ β, (∀ᶠ σ in 𝓝 1, HasWeightZero X (β ∘ localAut X σ)) → HasWeightZero Y β) {β : P → ℂ_[p]}
    (hβ : HasWeightZero X β) : HasWeightZero Y β := by
  have := nonempty_openNormalSubgroup P
  obtain ⟨θ, hθ, ne⟩ := (eventually_isOpen_ker.and (hP.eventually_ne_one (by omega))).exists
  obtain ⟨V, keeps, mem, proper⟩ := (keeps.and (hβ.eventually.and (eventually_le_atBot ⟨⟨θ.ker, hθ⟩, θ.normal_ker⟩))).exists
  have index : 1 < V.toSubgroup.index := Subgroup.one_lt_index_of_ne_top fun e => ne (MonoidHom.ext fun γ => proper (e.ge trivial))
  refine (hasWeightZero_comp (isGaloisCover_restrict Y V)).1 ⟨⊤, weightZero_le_of_members (P := .of V.toSubgroup)
    (X.restrict V.toOpenSubgroup) (Y.restrict V.toOpenSubgroup) (hP.of_isOpen (by omega) V.isOpen)
    (Nat.succ_le_succ (Nat.mul_le_mul index (show 1 ≤ g - 1 by omega))) (fun ψ hψ ne (b : V.toSubgroup → _) hb eigen => ?_)
    ((mem_weightZero_restrict ((isLocalAction X).1 V)).2 mem)⟩
  obtain ⟨b, rfl⟩ := V.toSubgroup.subtype_injective.surjective_comp_right b
  refine (hasWeightZero_comp (isGaloisCover_restrict Y V)).2 (h b ?_)
  filter_upwards [keeps ψ hψ ne, (isGaloisCover_restrict X V).map_aut] with σ keeps e
  exact (hasWeightZero_comp (isGaloisCover_restrict X V)).1
    ⟨⟨ψ.ker, hψ⟩, Set.mem_of_eq_of_mem (funext fun y => congrArg b (e y).symm) (keeps _ hb eigen)⟩

theorem exists_algEquiv_of_iff (h : ∀ β, HasWeightZero X β ↔ HasWeightZero Y β) :
    ∃ ε : X.E ≃ₐ[PadicAlgCl p] Y.E, ∀ (γ : P) y, ε (γ • y) = γ • ε y := by
  have := nonempty_openNormalSubgroup P
  obtain ⟨_, _, pencil⟩ := X.exists_isCanonicalPencil hg hP
  obtain ⟨_, _, pencil'⟩ := Y.exists_isCanonicalPencil hg hP
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
    exists_equivariantTheory (P := P) (X.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  obtain ⟨B', _, _, _, _, _, _, _, _, _, _, ⟨T'⟩⟩ :=
    exists_equivariantTheory (P := P) (Y.toCover hP.1 pencil') (Genus.isTateField_padicAlgCl p)
  obtain ⟨N, hN, iso⟩ := ((X.eventually_adjoin_polar hg hP pencil).and (X.eventually_isomorphic Y.toUniversalCover hg hP)).exists
  refine (exists_algHom_of_kernels T.toTheory T'.toTheory (N := N) (fun M β => ?_) hN).elim iso
  rw [T.hasRatio_zero_iff (isLocalAction X) M, T'.hasRatio_zero_iff (isLocalAction Y) M]
  exact ⟨fun hβ => ((h β).1 ⟨_, hβ⟩).mem hP hg M (isCharacter_of_mem hβ),
    fun hβ => ((h β).2 ⟨_, hβ⟩).mem hP hg M (isCharacter_of_mem hβ)⟩

theorem eventually_inner : ∀ᶠ σ in 𝓝 1, (∀ β, HasWeightZero Y (β ∘ localAut Y σ) ↔ HasWeightZero Y β) →
    ∃ δ, ∀ γ, localAut Y σ γ = δ⁻¹ * γ * δ := by
  obtain ⟨N, rigid⟩ := UniversalCover.exists_rigid_level (PadicAlgCl p) hg hP
  filter_upwards [(isLocalAction Y).1 N] with σ small h
  have ha : Continuous (localAut Y σ) := Y.continuous_aut _
  obtain ⟨ε, hε⟩ := exists_algEquiv_of_iff (Y.twist 1 _ ha) Y hP hg fun β => (hasWeightZero_twist _ ha).symm.trans (h β)
  let φ := (AlgEquiv.ofRingEquiv (Y.twistEquiv_algebraMap 1 _ ha)).trans ε
  have hφ (γ : P) (y) : φ (γ • y) = localAut Y σ γ • φ y := (congrArg ε (Y.twistEquiv_smul 1 _ ha γ y)).trans (hε _ _)
  obtain ⟨δ, hδ⟩ := rigid Y.toUniversalCover φ _ hφ small
  exact ⟨δ⁻¹, fun γ => eq_mul_inv_of_mul_eq (eq_of_smul_eq_smul (α := Y.E) fun y => by simp only [inv_inv, mul_smul, hδ, hφ])⟩

theorem not_eventually_keeps : ¬ ∀ᶠ σ in 𝓝 1, ∀ β, HasWeightZero Y β → HasWeightZero Y (β ∘ localAut Y σ) := by
  intro h
  have inner : ∀ᶠ σ in 𝓝 1, ∃ δ, ∀ γ, localAut Y σ γ = δ⁻¹ * γ * δ := by
    filter_upwards [eventually_inner Y hP hg, h, (continuous_inv.tendsto' 1 1 inv_one).eventually h,
      eventually_map.1 (localGalois_le_globalGalois Y.eventually_mem_galois)] with σ inner h inv mem
    rw [show localAut Y σ⁻¹ = (localAut Y σ)⁻¹ from Y.aut_inv mem] at inv
    exact inner fun β => ⟨fun hβ => by simpa [comp_def] using inv _ hβ, h β⟩
  obtain ⟨_, _, pencil⟩ := Y.exists_isCanonicalPencil hg hP
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
    exists_equivariantTheory (P := P) (Y.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  obtain ⟨e, b, dual⟩ := Y.exists_isDualBasis hP.1 ⊤
  replace dual := dual.padic ℂ_[p]
  have := NormOneClass.nontrivial (G := B)
  refine one_ne_zero (α := B) <| HasRatio.unique (M := whole P) (.self T.isCharacter) (T.tate _) <|
    (T.hasRatio_zero_iff (isLocalAction Y) (whole P)).2 <| mem_weightZero_congr (eventually_small Y ⊤)
      (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨dual.2 i, ?_⟩)) (dual.eq_sum T.isCharacter)
  filter_upwards [inner] with σ ⟨δ, hδ⟩ γ _
  rw [Pi.one_apply, one_mul, hδ]
  exact (AnabelianReciprocityLaw.DeRham.act_algebraMap σ _).trans (IsCharacter.map_conj (dual.2 i) δ γ).symm

end MainClauses.AnabelianReciprocity.ProP.Two.Torelli
