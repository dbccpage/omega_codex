import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.CurvePlaces
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.LocalStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Topology Function MulAction Pointwise Layers.Places AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C

namespace Curve

section
variable (K : Type) {M Ω E : Type} [Field K] [Field M] [Field Ω] [Algebra K Ω] [Algebra M Ω] [Group E]
  {N : IntermediateField M Ω} (Φ : E →* RingAut N)

def compatible : Subgroup (Gal(Ω/K) × E) where
  carrier := {p | ∀ z : N, p.1 z = Φ p.2 z}
  one_mem' z := by simp
  mul_mem' ha hb z := by simp [hb z, ha _]
  inv_mem' {p} h z := p.1.injective (by simp [h _])

theorem isClosed_compatible [Algebra.IsAlgebraic K Ω] [TopologicalSpace E] [IsTopologicalGroup E]
    (smooth : ∀ z, IsOpen {e | Φ e z = z}) : IsClosed (compatible K Φ : Set (Gal(Ω/K) × E)) := by
  let _ : TopologicalSpace Ω := ⊥
  have : DiscreteTopology Ω := ⟨rfl⟩
  let _ := MulAction.compHom N Φ
  have : ContinuousSMul E N := continuousSMul_iff_stabilizer_isOpen.2 smooth
  convert isClosed_iInter fun z : N => isClosed_eq (isLocallyConstant_apply (F := K) z.1).continuous.fst'
    (by fun_prop : Continuous fun p : Gal(Ω/K) × E => (p.2 • z).1) using 1
  ext
  rw [Set.mem_iInter]
  rfl

end

variable {q : ℕ} [Fact q.Prime] {K M Ω E : Type} [Field K] [Field M] [Field Ω] [Algebra K Ω] [Algebra M Ω]
  [Algebra (PadicAlgCl q) M] [Algebra (PadicAlgCl q) Ω] [IsScalarTower (PadicAlgCl q) M Ω]
  [Group E] [TopologicalSpace E] {N : IntermediateField M Ω} {Φ : E →* RingAut N}
  {r : E →* LocalGalois q} {θ : Gal(Ω/M) →* E}

structure IsSemilinearAction (Φ : E →* RingAut N) (r : E →* LocalGalois q) (θ : Gal(Ω/M) →* E) : Prop where
  isOpenMap : IsOpenMap r
  injective : Injective Φ
  smooth : ∀ z, IsOpen {e | Φ e z = z}
  semilinear : ∀ e c, Φ e (algebraMap _ N c) = algebraMap _ Ω (r e c)
  range : θ.range = r.ker
  restrict : ∀ γ z, Φ (θ γ) z = γ z

variable [Algebra (RatFunc (PadicAlgCl q)) M] [Algebra (RatFunc (PadicAlgCl q)) Ω]
  [IsScalarTower (RatFunc (PadicAlgCl q)) M Ω] [IsAlgClosed Ω] [IsGalois M Ω] [IsTopologicalGroup E]
  [CompactSpace E]

theorem IsSemilinearAction.exists_open [IsGalois K Ω] (a : IsSemilinearAction Φ r θ)
    {π : Gal(Ω/K) →* LocalGalois q} (h : IsLineGroup π) {i : Gal(Ω/M) →* Gal(Ω/K)}
    (hi : ∀ γ z, i γ z = γ z) (index : i.range.relIndex π.ker ≠ 0) :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H) (_ : CompactSpace H) (j : H →* Gal(Ω/K))
      (p : H →* E) (κ : Gal(Ω/M) →* H), IsOpenEmbedding j ∧ Continuous p ∧ (∀ u, r (p u) = π (j u)) ∧
      j.comp κ = i ∧ p.comp κ = θ ∧ π.ker.comap j = κ.range ∧ IsOpen (Set.range π) := by
  let H := compatible K Φ
  have : CompactSpace H := isCompact_iff_compactSpace.1 (isClosed_compatible K Φ a.smooth).isCompact
  let j := (MonoidHom.fst _ _).comp H.subtype
  let p := (MonoidHom.snd _ _).comp H.subtype
  let κ := (i.prod θ).codRestrict H fun γ z => (hi γ z).trans (a.restrict γ z).symm
  have alike (u : H) (z : N) : j u z = Φ (p u) z := u.2 z
  have hj : IsClosedEmbedding j := continuous_subtype_val.fst.isClosedEmbedding fun u v (e : j u = j v) =>
    Subtype.ext <| Prod.ext e <| a.injective <| RingEquiv.ext fun z =>
      Subtype.ext ((alike u z).symm.trans (e ▸ alike v z))
  have comm (u) : r (p u) = π (j u) := AlgEquiv.ext fun c => (algebraMap _ Ω).injective <| by
    rw [← a.semilinear, ← h.semilinear, ← alike]
    rfl
  have image : IsOpen (j.range.map π : Set (LocalGalois q)) := by
    let t := algebraMap (RatFunc (PadicAlgCl q)) N RatFunc.X
    refine Subgroup.isOpen_of_mem_nhds _ (g := r 1) (Filter.mem_of_superset
      (a.isOpenMap.image_mem_nhds ((a.smooth t).mem_nhds (by simp))) ?_)
    rintro _ ⟨e, he, rfl⟩
    have : IsAlgClosure N Ω := ⟨inferInstance, inferInstance⟩
    have hT := IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (Φ e)
    obtain ⟨s, hs⟩ := h.exists_eq _ (r e) (fun c => (hT (algebraMap _ N c)).trans (a.semilinear e c))
      ((hT t).trans (congrArg _ he))
    let u : H := ⟨(s, e), fun z => (hs z).trans (hT z)⟩
    exact ⟨j u, ⟨u, rfl⟩, (comm u).symm⟩
  refine ⟨H, inferInstance, inferInstance, this, j, p, κ, ⟨hj.isEmbedding, ?_⟩, continuous_subtype_val.snd,
    comm, rfl, rfl, le_antisymm (fun u hu => ?_) ?_, Subgroup.isOpen_mono (j.range.map_le_range π) image⟩
  · exact isOpen_of_isOpen_map (U := j.range) h.continuous hj.isClosed_range image
      (mt (Subgroup.relIndex_eq_zero_of_le_left (H := i.range) (K := j.range) fun _ ⟨γ, e⟩ => ⟨κ γ, e⟩) index)
  · obtain ⟨γ, e⟩ := a.range.ge ((comm u).trans hu)
    refine ⟨.ofRingEquiv (f := (j u).toRingEquiv) fun m => (alike u (algebraMap M N m)).trans ?_,
      hj.injective (AlgEquiv.ext (hi _))⟩
    rw [← e, a.restrict]
    exact γ.commutes m
  · rintro _ ⟨γ, rfl⟩
    exact (comm _).symm.trans (a.range.le ⟨γ, rfl⟩)

theorem IsSemilinearAction.skeleton (line : LineSkeleton) (cover : SkeletonCover) (image : SkeletonImage)
    (fill : SkeletonCusps) [T2Space E] [FiniteDimensional (RatFunc (PadicAlgCl q)) M]
    [IsScalarTower (PadicAlgCl q) (RatFunc (PadicAlgCl q)) M] (a : IsSemilinearAction Φ r θ)
    (degree : Module.finrank (RatFunc (PadicAlgCl q)) M < q) {n : ℕ}
    {b : Fin n → Res.Place (PadicAlgCl q) M} (hb : Injective b)
    (unramified : ∀ v V γ, v ∉ Set.range b → CurveSurfaceGroup.Ine v V γ → θ γ = 1)
    {W : Res.Place (PadicAlgCl q) M → ValuationSubring Ω} (hW : ∀ v, (W v).comap (algebraMap M Ω) = v.1)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {f : E →* G} {π' : G →* LocalGalois q} (hf : Continuous f)
    (hπ' : Continuous π') (hr : π'.comp f = r) (prime : IsPrimeTo q (r.ker.map f)) :
    ∃ C : Fin n → Subgroup E,
      (∀ c, IsClosed (C c : Set E) ∧ C c ⊓ r.ker = (stabilizer _ (W (b c))).map θ) ∧
      Nonempty (Skeleton π' (r.ker.map f) (fun c => (C c).map f)
        (2 * FunctionFieldAdelesRiemannRoch.gen (PadicAlgCl q) M + n - 2)) := by
  classical
  have : IsScalarTower (PadicAlgCl q) (RatFunc (PadicAlgCl q)) Ω := .to₁₂₄ _ _ M _
  have : IsGalois (RatFunc (PadicAlgCl q)) Ω := isGalois_of_isAlgClosed (.trans _ M _)
  obtain ⟨K, _, _, _, π, h⟩ := exists_isLineGroup q Ω
  obtain ⟨i₀, hi₀, range₀⟩ := h.exists_inclusion
  obtain ⟨i, hi, index⟩ : ∃ i : Gal(Ω/M) →* Gal(Ω/K), (∀ γ z, i γ z = γ z) ∧
      i.range.relIndex π.ker = Module.finrank (RatFunc (PadicAlgCl q)) M := by
    refine ⟨i₀.comp (AlgEquiv.restrictScalarsHom _), fun _ => hi₀ _, ?_⟩
    rw [← range₀, ← Subgroup.index_comap, MonoidHom.range_comp, Subgroup.comap_map_eq_self_of_injective
      fun s t e => AlgEquiv.ext fun z => by rw [← hi₀, e, hi₀], CurveGroupType.Cv.index_range_restrictScalarsHom_eq_finrank]
  obtain ⟨H, _, _, _, j, p, κ, hj, hp, comm, rfl, rfl, ker, ho⟩ :=
    a.exists_open h hi (index.trans_ne Module.finrank_pos.ne')
  have range : (j.comp κ).range = j.range ⊓ π.ker := by
    rw [MonoidHom.range_comp, ← ker, Subgroup.map_comap_eq]
  rw [range, Subgroup.inf_relIndex_right] at index
  have geometric : (π.ker.comap j).map (f.comp p) = r.ker.map f := by
    rw [ker, ← a.range, MonoidHom.range_comp, Subgroup.map_map]
  obtain ⟨v, w, hv, hw⟩ := exists_infinite_finite (PadicAlgCl q)
  obtain ⟨D₀, hD₀⟩ := exists_branchPoints {v, w}
  obtain ⟨D₁, hD₁⟩ := exists_branchPoints (Finset.univ.image b)
  obtain ⟨D, hD, stable⟩ := exists_stable_superset (D₀ ∪ D₁)
  obtain ⟨S₀, hS₀, lay₀⟩ := hD₀ D (Finset.union_subset_left hD)
  obtain ⟨S, hS, lay⟩ := hD₁ D (Finset.union_subset_right hD)
  have hbS (c) : b c ∈ S := hS (by simp)
  choose W₀ hW₀ using fun v : Res.Place (PadicAlgCl q) (RatFunc (PadicAlgCl q)) =>
    exists_comap_eq (algebraMap _ Ω) v.1
  rw [← hW₀] at hv hw
  obtain ⟨T⟩ := h.skeleton_cover line cover image ho (range₀ ▸ represents lay₀ hi₀ hW₀) (fun _ h => h.1)
    (h.smul_mem_placesOver stable) ⟨⟨v, hS₀ (by simp)⟩, hv⟩ ⟨⟨w, hS₀ (by simp)⟩, hw⟩ (F := f.comp p) hj
    (hf.comp hp) hπ' (fun u => (DFunLike.congr_fun hr _).trans (comm u)) (range ▸ represents lay hi hW)
    (index.trans_lt degree) (geometric ▸ prime) fun V hVD hV s hs e => by
      obtain ⟨δ, rfl⟩ := range₀.ge hs
      rw [smul_eq_smul (hi₀ δ)] at e
      obtain ⟨γ, rfl⟩ := exists_restrictScalars_eq lay hV hVD e
      obtain ⟨v, hv⟩ := exists_place_under M hV
      have := unramified v V γ (fun ⟨c, hc⟩ => hVD ((mem_placesOver lay hv).2 (hc ▸ hbS c)))
        ⟨hv, (smul_eq_self_iff _ V).1 e⟩
      exact ⟨κ γ, (congrArg f this).trans f.map_one, AlgEquiv.ext fun z => by rw [hi₀]; exact hi γ z⟩
  rw [geometric, index, Fintype.card_coe, hurwitz lay₀ lay] at T
  simp only [← Subgroup.map_map] at T
  let C (v) := ((stabilizer _ (W v)).comap j).map p
  have closed (v) : IsClosed (C v : Set E) :=
    hp.isClosedMap _ ((isClosed_stabilizer K (W v)).preimage hj.continuous)
  have inertia (v) : C v ⊓ r.ker = (stabilizer _ (W v)).map (p.comp κ) := by
    refine le_antisymm ?_ (Subgroup.map_le_iff_le_comap.2 fun γ e =>
      ⟨⟨κ γ, (smul_eq_smul (hi γ) _).trans e, rfl⟩, a.range.le ⟨γ, rfl⟩⟩)
    rintro _ ⟨⟨u, e, rfl⟩, hu⟩
    obtain ⟨γ, rfl⟩ := ker.le ((comm u).symm.trans hu)
    exact ⟨γ, (smul_eq_smul (hi γ) _).symm.trans e, rfl⟩
  refine ⟨fun c => C (b c), fun c => ⟨closed _, inertia _⟩, ?_⟩
  have euler (g : ℕ) : (2 * g + n - 2 : ℤ) = 2 * g + S.card - 2 - Nat.card S + Nat.card (Fin n) := by
    rw [Nat.card_eq_finsetCard, Nat.card_fin]
    ring
  rw [euler]
  refine fill q G S (Fin n) π' _ _ _ _ ⟨fun c => ⟨b c, hbS c⟩, fun _ _ e => hb (congrArg Subtype.val e)⟩ hπ'
    (fun v hv => eq_bot_iff.2 ?_) (fun c => hf.isClosedMap _ (closed _))
    (fun c => ⟨1, one_mem _, .of_forall fun _ e _ => by rw [mem_conjugate, inv_one, one_mul, mul_one]; rfl⟩) T
  rintro _ ⟨⟨e, he, rfl⟩, h1⟩
  obtain ⟨γ, hγ, rfl⟩ := (inertia v).le ⟨he, hr ▸ h1⟩
  rw [unramified v _ γ (fun ⟨c, e⟩ => hv ⟨c, Subtype.ext e⟩) ⟨hW v, (smul_eq_self_iff _ _).1 hγ⟩]
  exact f.map_one

end Curve

open Curve in
theorem curveSkeleton_of (line : LineSkeleton) (cover : SkeletonCover) (image : SkeletonImage)
    (fill : SkeletonCusps) : CurveSkeleton := by
  intro q _ Γ E F G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι r f π g n x hq _ hΓ hr hrs hι _ hker curve hf hπ
    comm prime
  obtain ⟨M, _, A, finite, _, tower, b, S, ρ, a, ε, Φ,
    ⟨genus, hb, hS, hρ, hρs, unramified, ha, injective, smooth, hΦρ, hΦa, -, hε, hx⟩, -⟩ := curve
  obtain ⟨_, _, _, genus', degree⟩ := exists_coordinate _ M genus
  clear genus finite tower A
  subst genus'
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl q) M).injective
  have ker : (Γ.subtype.comp r).ker = r.ker := r.ker_comp_of_injective _ Γ.subtype_injective
  have action : IsSemilinearAction Φ (Γ.subtype.comp r) (ι.comp ρ) :=
    { isOpenMap := hΓ.isOpenMap_subtype_val.comp
        (MonoidHom.isOpenQuotientMap_of_isQuotientMap (hr.isClosedMap.isQuotientMap hr hrs)).isOpenMap
      injective, smooth
      semilinear e c := by
        rw [IsScalarTower.algebraMap_apply (PadicAlgCl q) M, hΦa, (ha _).1]
        rfl
      range := by rw [ker, ← hker]; exact SetLike.coe_injective (hρs.range_comp ι)
      restrict := hΦρ }
  have places (v : Res.Place (PadicAlgCl q) M) : ∃ V : ValuationSubring (AlgebraicClosure M),
      V.comap (algebraMap M _) = v.1 ∧ ∀ c, b c = v → (stabilizer _ V).map ρ = ProcyclicUniformWeights.Cyc (x c) := by
    by_cases hv : ∃ c, b c = v
    · obtain ⟨c, rfl⟩ := hv
      obtain ⟨γ, hγ, conj⟩ := hx c
      simpa only [hb.eq_iff, forall_eq] using exists_stabilizer_eq hρ hρs hε hγ conj
    · exact (exists_comap_eq _ v.1).imp fun V h => ⟨h, fun c e => (hv ⟨c, e⟩).elim⟩
  choose W hW cyclic using places
  simpa only [ker, ← Subgroup.map_map, cyclic _ _ rfl, ProfiniteSurfaceGroupLocal.Malnormality.procyclic_map_of_continuous ι hι] using
    action.skeleton line cover image fill (degree.trans_lt hq) hb
      (fun v V γ hv h => by simp [unramified γ fun _ _ _ H => H v V γ (mt (hS v).1 hv) h]) hW hf hπ
      (MonoidHom.ext comm) (ker ▸ prime)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
