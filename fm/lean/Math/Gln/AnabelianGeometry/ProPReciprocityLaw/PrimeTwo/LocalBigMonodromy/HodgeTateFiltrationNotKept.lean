import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LeafMonodromyStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology Function Module Descent Density Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism

variable {p g : ℕ} [Fact p.Prime] {P P' : Type} [Group P] [TopologicalSpace P] [Group P'] [TopologicalSpace P']
  {Y : Curve p (PadicAlgCl p) P} {Y' : Curve p (PadicAlgCl p) P'} {ψ : Character p P} {β : P → ℂ_[p]} {j : P' →* P}

variable (Y Y' j) in
structure IsGaloisCover : Prop where
  isOpenEmbedding : IsOpenEmbedding j
  normal : j.range.Normal
  map_aut : ∀ᶠ σ in 𝓝 1, ∀ y, j (localAut Y' σ y) = localAut Y σ (j y)

theorem IsGaloisCover.comp_mem (hj : IsGaloisCover Y Y' j) {M : Subgroup P} (h : β ∈ weightZero (localAut Y) M) :
    β ∘ j ∈ weightZero (localAut Y') (M.comap j) := by
  refine (Submodule.span_le (p := (weightZero _ _).comap (LinearMap.funLeft _ _ j))).2 (fun b hb => ?_) h
  refine Submodule.subset_span ⟨⟨hb.1.1.comp hj.1.continuous.continuousOn fun _ => id,
    fun x hx y hy => by simpa using hb.1.2 _ hx _ hy⟩, ?_⟩
  filter_upwards [hb.2, hj.map_aut] with σ h e y hy
  simpa only [LinearMap.funLeft_apply, e] using h _ hy

theorem IsGaloisCover.comp_invFun_mem (hj : IsGaloisCover Y Y' j) {M : Subgroup P'} {β : P' → ℂ_[p]}
    (h : β ∈ weightZero (localAut Y') M) : β ∘ invFun j ∈ weightZero (localAut Y) (M.map j) := by
  have inv : ∀ y, invFun j (j y) = y := leftInverse_invFun hj.1.injective
  refine (Submodule.span_le (p := (weightZero _ _).comap (LinearMap.funLeft _ _ (invFun j)))).2 (fun b hb => ?_) h
  refine Submodule.subset_span ⟨⟨hj.1.continuousOn_image_iff.2 (hb.1.1.congr fun y _ => by simp [inv]), ?_⟩, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa only [LinearMap.funLeft_apply, ← map_mul, inv] using hb.1.2 x hx y hy
  · filter_upwards [hb.2, hj.map_aut] with σ h e
    rintro _ ⟨y, hy, rfl⟩
    simpa only [LinearMap.funLeft_apply, ← e, inv] using h y hy

theorem IsGaloisCover.isWeightOne (hj : IsGaloisCover Y Y' j) (h : IsWeightOne Y β) : IsWeightOne Y' (β ∘ j) := by
  refine ⟨h.1.comp hj.1.continuous, fun x y => by simp [h.2.1], eventually_map.2 ?_⟩
  filter_upwards [eventually_map.1 h.2.2, hj.map_aut] with σ h e y
  rw [comp_apply, comp_apply, e]
  exact h _

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] [RiemannExistence]
  (hP : IsProSurfaceGroup p g P)
include hP

theorem Filtration.mem_weightZero_of_le (hg : 2 ≤ g) {M N : OpenNormalSubgroup P} (le : N ≤ M)
    (hβ : IsCharacter M.toSubgroup β) (h : β ∈ weightZero (localAut Y) N.toSubgroup) :
    β ∈ weightZero (localAut Y) M.toSubgroup := by
  suffices ∀ (P : ProfiniteGrp.{0}) (Y : Curve p (PadicAlgCl p) P) (M N : OpenNormalSubgroup P) (β : P → ℂ_[p]),
      IsProSurfaceGroup p g P → N ≤ M → IsCharacter M.toSubgroup β → β ∈ weightZero (localAut Y) N.toSubgroup →
      β ∈ weightZero (localAut Y) M.toSubgroup from this (.of P) Y M N β hP le hβ h
  intro P Y M N β hP le hβ h
  obtain ⟨_, _, pencil⟩ := Y.exists_isCanonicalPencil hg hP
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨T⟩⟩ :=
    exists_equivariantTheory (P := P) (Y.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  obtain ⟨w, -, -, hw⟩ := T.exists_ratio M β hβ
  rw [(hw.mono le).unique (T.tate N) ((T.hasRatio_zero_iff (isLocalAction Y) N).2 h)] at hw
  exact (T.hasRatio_zero_iff (isLocalAction Y) M).1 hw

theorem IsGaloisCover.keepsFiltration (hj : IsGaloisCover Y Y' j) (hg : 2 ≤ g) (hψ : IsOpen (ψ.ker : Set P))
    (h : KeepsFiltration Y' (ψ.comp j)) : KeepsFiltration Y ψ := by
  have := hj.normal
  have small (M : OpenNormalSubgroup P) : ∀ᶠ σ in 𝓝 1, ∀ y, y⁻¹ * localAut Y σ y ∈ M.toSubgroup :=
    localGalois_le_globalGalois (Y.eventually_inv_mul_aut_mem M.toOpenSubgroup)
  let M : OpenNormalSubgroup P := ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩
  let N : OpenNormalSubgroup P := ⟨⟨(ψ.ker.comap j).map j, hj.1.isOpenMap _ (hψ.preimage hj.1.continuous)⟩,
    show ((ψ.ker.comap j).map j).Normal by rw [Subgroup.map_comap_eq]; infer_instance⟩
  filter_upwards [h, hj.map_aut, eventually_mem_iff (small M)] with σ h e keep β hβ eigen
  have char := isCharacter_of_mem hβ
  have char' : IsCharacter ψ.ker (β ∘ localAut Y σ) :=
    ⟨char.1.comp (Y.continuous_aut σ.toRingEquiv).continuousOn fun y => (keep y).1, fun x hx y hy => by
      simpa only [comp_apply, map_mul] using char.2 _ ((keep x).1 hx) _ ((keep y).1 hy)⟩
  have le : N ≤ M := ψ.ker.map_comap_le j
  have above := h (β ∘ j) (by rw [← MonoidHom.comap_ker]; exact hj.comp_mem hβ) fun x y hy => by
    simpa using eigen (j x) (j y) hy
  rw [← MonoidHom.comap_ker] at above
  have below : β ∘ localAut Y σ ∈ weightZero (localAut Y) ((ψ.ker.comap j).map j) := by
    refine mem_weightZero_congr (small N) (hj.comp_invFun_mem above) ?_
    rintro _ ⟨y, -, rfl⟩
    simp only [comp_apply, leftInverse_invFun hj.1.injective y, e]
  have := Filtration.mem_weightZero_of_le (Y := Y) hP hg le char'
  dsimp only [M, N] at this
  exact this below

variable (Y) in
include Y in
theorem Filtration.exists_linearMap (hψ : IsOpen (ψ.ker : Set P)) (hβ : IsCharacter ψ.ker β) (eigen : IsEigenclass ψ β) :
    ∃ B : Member ψ →ₗ[PadicAlgCl p] ℂ_[p], ∀ y ∈ ψ.ker, B (memberClass ψ y) = β y := by
  obtain ⟨_, _, dual⟩ := Y.exists_isDualBasis hP.1 ⟨ψ.ker, hψ⟩
  let R := Submodule.span (PadicAlgCl p) ((fun y => (memberClass ψ y, β y)) '' ψ.ker)
  obtain ⟨B, hB⟩ := exists_linear_selection R
  refine ⟨B, fun y hy => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff (PadicAlgCl p) _).1 fun l => ?_)⟩
  let f : cohomology ψ := ⟨_, indicator_mem_cohomology (P := .of P) hψ dual hβ eigen l⟩
  have eq : ∀ x ∈ R, x.1 f = l x.2 := fun x hx => LinearMap.eqOn_span
    (f := Dual.eval _ _ f ∘ₗ LinearMap.fst _ _ _) (g := l ∘ₗ LinearMap.snd _ _ _)
    (Set.forall_mem_image.2 fun y hy => Set.indicator_of_mem hy (l ∘ β)) hx
  have mem : (memberClass ψ y, β y) ∈ R := Submodule.subset_span ⟨y, hy, rfl⟩
  rw [map_sub, sub_eq_zero]
  exact (eq _ (hB _ _ mem)).symm.trans (eq _ mem)

theorem not_keepsFiltration (facts : HasHodgeTateDecomposition₂ Y) (hψ : IsOpen (ψ.ker : Set P)) (ne : ψ ≠ 1)
    (irreducible : ActsIrreducibly ψ (localGalois p) Y.aut) : ¬ KeepsFiltration Y ψ := by
  intro h
  have := hP.finiteDimensional_cohomology hψ
  have small : ∀ᶠ σ in 𝓝 1, ∀ y, y⁻¹ * localAut Y σ y ∈ ψ.ker :=
    (isLocalAction (P := .of P) Y).1 ⟨⟨ψ.ker, hψ⟩, ψ.normal_ker⟩
  obtain ⟨β, mem, eigen, x, hx, nonzero⟩ := facts.exists_mem hψ ne
  obtain ⟨β', notMem, char, eigen'⟩ := facts.exists_notMem hψ ne
  obtain ⟨B, hB⟩ := Filtration.exists_linearMap Y hP hψ (isCharacter_of_mem mem) eigen
  obtain ⟨B', hB'⟩ := Filtration.exists_linearMap Y hP hψ char eigen'
  have all (a : End (PadicAlgCl p) (Member ψ)) : (fun y => B (a (memberClass ψ y))) ∈ weightZero (localAut Y) ψ.ker := by
    have := Submodule.eq_top_iff'.1 (irreducible _ (image_mem_map (h.and small))) a
    induction this using Submodule.span_induction with
    | mem _ ha =>
      obtain ⟨_, ⟨σ, ⟨h, fix⟩, rfl⟩, rfl⟩ := ha
      have fix : FixesCharacter ψ (localAut Y σ) := ⟨Y.continuous_aut _, fun y => ψ.eq_iff.2 (fix y)⟩
      refine mem_weightZero_congr small (h β mem eigen) fun y hy => ?_
      rw [memberAction_memberClass fix, hB _ ((fix.2 y).trans hy), comp_apply]
    | zero => simp [← Pi.zero_def]
    | add _ _ _ _ ha hb => simpa [Pi.add_def] using add_mem ha hb
    | smul c _ _ ha => simpa [Pi.smul_def] using Submodule.smul_of_tower_mem _ c ha
  let b := finBasis (PadicAlgCl p) (Member ψ)
  refine notMem (mem_weightZero_congr small (Submodule.sum_mem _ (t := .univ) fun i _ =>
    Submodule.smul_mem _ (B' (b i) / β x) (all ((b.coord i).smulRight (memberClass ψ x)))) fun y hy => ?_)
  rw [← hB' y hy, ← b.sum_repr (memberClass ψ y), map_sum]
  simp [hB x hx, nonzero]

end MainClauses.AnabelianReciprocity.ProP.Two
