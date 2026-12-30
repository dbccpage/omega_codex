import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.LocalDefs
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.Embeddings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
open NumberField Filter Topology Matrix
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal (padicAbsGaloisGroup padicCyclotomicChar padicAbsGalois_smul_coe galoisExtendCompletion_continuous)

variable {K : Type} [Field K] {ℓ : ℕ} [Fact ℓ.Prime] (X : Extension K)
  (ι : AlgebraicClosure K →+* PadicAlgCl ℓ)

variable {ι} in
theorem Induces.mem_iff [NumberField K] {v : Place K} (h : Induces ι v) (x : 𝓞 K) :
    x ∈ v.asIdeal ↔ ‖ι (algebraMap K _ (x : K))‖ < 1 :=
  Embedding.mem_iff_norm_lt_one (j := ι.comp (algebraMap K _)) h x

variable {ι} in
theorem Induces.prime_mem [NumberField K] {v : Place K} (h : Induces ι v) :
    (ℓ : 𝓞 K) ∈ v.asIdeal :=
  (h.mem_iff _).2 (by simpa using Embedding.norm_prime_lt_one (ℓ := ℓ))

theorem mem_decomposition {s : padicAbsGaloisGroup ℓ} :
    s ∈ decomposition ι ↔ ∀ x : K, s (ι (algebraMap K _ x)) = ι (algebraMap K _ x) :=
  (mem_fixingSubgroup_iff _).trans Set.forall_mem_range

theorem isOpen_decomposition [NumberField K] : IsOpen (decomposition ι : Set (padicAbsGaloisGroup ℓ)) :=
  Embedding.isOpen_fixingSubgroup (ι.comp (algebraMap K _))

instance compactSpace_decomposition [NumberField K] : CompactSpace (decomposition ι) :=
  isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ (isOpen_decomposition ι)).isCompact

theorem exists_restriction :
    ∃ r : decomposition ι →* GaloisGroup K, ∀ s y, ι (r s y) = s.1 (ι y) := by
  have h (s : decomposition ι) : ∃ σ : GaloisGroup K, ∀ y, ι (σ y) = s.1 (ι y) :=
    Embedding.exists_restriction ι s.1.toRingEquiv ((mem_decomposition ι).1 s.2)
  choose r hr using h
  exact ⟨.mk' r fun s t => AlgEquiv.ext fun y => ι.injective (by simp [hr]), hr⟩

def restriction : decomposition ι →* GaloisGroup K := (exists_restriction ι).choose

theorem restriction_apply (s : decomposition ι) (y) : ι (restriction ι s y) = s.1 (ι y) :=
  (exists_restriction ι).choose_spec s y

theorem restriction_eq_iff {s : decomposition ι} {σ : GaloisGroup K} :
    restriction ι s = σ ↔ ∀ y, ι (σ y) = s.1 (ι y) :=
  ⟨fun h => h ▸ restriction_apply ι s,
    fun h => AlgEquiv.ext fun y => ι.injective (by rw [h, restriction_apply])⟩

theorem restriction_injective : Function.Injective (restriction ι) := fun s t h =>
  Subtype.ext <| Embedding.algEquiv_ext ι fun y => by rw [← restriction_apply, h, restriction_apply]

theorem continuous_restriction [NumberField K] : Continuous (restriction ι) := by
  have h := (Embedding.isClosed_compatible ι).preimage
    (f := fun z : decomposition ι × GaloisGroup K => (z.2, z.1.1)) (by fun_prop)
  refine continuous_iff_isClosed.2 fun C hC => ?_
  convert isClosedMap_fst_of_compactSpace _ (h.inter (hC.preimage continuous_snd)) using 1
  refine Set.ext fun s => ⟨fun hs => ⟨(s, _), ⟨restriction_apply ι s, hs⟩, rfl⟩, ?_⟩
  rintro ⟨z, ⟨hz, hs⟩, rfl⟩
  rwa [Set.mem_preimage, (restriction_eq_iff ι).2 hz]

theorem isClosed_localGroup : IsClosed (localGroup X ι : Set (X.E × padicAbsGaloisGroup ℓ)) :=
  (Embedding.isClosed_compatible ι).preimage (X.continuous.prodMap continuous_id)

instance compactSpace_localGroup : CompactSpace (localGroup X ι) :=
  isCompact_iff_compactSpace.1 (isClosed_localGroup X ι).isCompact

def localInclusion : localGroup X ι →* X.E := (MonoidHom.fst _ _).comp (localGroup X ι).subtype

@[simp] theorem localInclusion_apply (z : localGroup X ι) : localInclusion X ι z = z.1.1 := rfl

@[simp] theorem coe_localProj (z : localGroup X ι) : (localProj X ι z).1 = z.1.2 := rfl

theorem restriction_localProj (z : localGroup X ι) :
    restriction ι (localProj X ι z) = X.proj z.1.1 :=
  (restriction_eq_iff ι).2 z.2

theorem continuous_localInclusion : Continuous (localInclusion X ι) := continuous_subtype_val.fst

theorem localInclusion_injective : Function.Injective (localInclusion X ι) :=
  fun z w (h : z.1.1 = w.1.1) => Subtype.ext <| Prod.ext h <|
    Embedding.algEquiv_ext ι fun y => by rw [← z.2 y, h, w.2 y]

theorem isClosedEmbedding_localInclusion : IsClosedEmbedding (localInclusion X ι) :=
  (continuous_localInclusion X ι).isClosedEmbedding (localInclusion_injective X ι)

theorem continuous_localProj : Continuous (localProj X ι) :=
  continuous_induced_rng.2 continuous_subtype_val.snd

theorem localProj_surjective : Function.Surjective (localProj X ι) := fun s =>
  let ⟨e, he⟩ := X.surjective (restriction ι s)
  ⟨⟨(e, s), (restriction_eq_iff ι).1 he.symm⟩, rfl⟩

theorem isOpenMap_localProj : IsOpenMap (localProj X ι) :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap <|
    (continuous_localProj X ι).isClosedMap.isQuotientMap (continuous_localProj X ι)
      (localProj_surjective X ι)).isOpenMap

theorem eventually_localGroup {P : localGroup X ι → Prop} :
    (∀ᶠ z in 𝓝 1, P z) ↔ ∃ R : OpenSubgroup X.E, ∀ z : localGroup X ι, z.1.1 ∈ R → P z := by
  rw [(isClosedEmbedding_localInclusion X ι).isInducing.nhds_eq_comap, map_one]
  refine ⟨fun ⟨S, hS, h⟩ => ?_, fun ⟨R, h⟩ => ⟨R, R.mem_nhds_one, h⟩⟩
  obtain ⟨U, hU, ho, h1⟩ := mem_nhds_iff.1 hS
  obtain ⟨R, hR⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨R.toOpenSubgroup, fun z hz => h (hU (hR hz))⟩

theorem mem_ker_localProj (z : localGroup X ι) : z ∈ (localProj X ι).ker ↔ z.1.1 ∈ X.Δ := by
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← restriction_localProj,
    map_eq_one_iff _ (restriction_injective ι)]

instance compactSpace_ker_localProj : CompactSpace (localProj X ι).ker :=
  isCompact_iff_compactSpace.1 (isClosed_singleton.preimage (continuous_localProj X ι)).isCompact

def localKerEquiv : (localProj X ι).ker ≃ₜ* X.Δ where
  toFun z := ⟨z.1.1.1, (mem_ker_localProj X ι z).1 z.2⟩
  invFun x := ⟨⟨(x, 1), fun y => by simp [MonoidHom.mem_ker.1 x.2]⟩, rfl⟩
  left_inv _ := Subtype.ext (localInclusion_injective X ι rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] theorem coe_localKerEquiv (z : (localProj X ι).ker) :
    (localKerEquiv X ι z).1 = z.1.1.1 := rfl

@[simp] theorem coe_localKerEquiv_symm (x : X.Δ) :
    ((localKerEquiv X ι).symm x).1.1 = (x.1, 1) := rfl

theorem continuous_ringEquiv_iff (t : ℂ_[ℓ] ≃+* ℂ_[ℓ]) :
    Continuous t ↔ ∃ s : padicAbsGaloisGroup ℓ, t = MulSemiringAction.toRingEquiv _ ℂ_[ℓ] s := by
  refine ⟨fun ht => ?_, fun ⟨s, h⟩ => h ▸ galoisExtendCompletion_continuous s⟩
  obtain ⟨s, hs⟩ := Embedding.exists_restriction_of_continuous ht
  exact ⟨s, RingEquiv.ext <| UniformSpace.Completion.ext' ht (galoisExtendCompletion_continuous s)
    fun y => (hs y).trans (padicAbsGalois_smul_coe s y).symm⟩

theorem cyclotomicCharacter_eq_local {σ : GaloisGroup K} {s : padicAbsGaloisGroup ℓ}
    (h : ∀ y, ι (σ y) = s (ι y)) : cyclotomicCharacter _ ℓ σ.toRingEquiv = padicCyclotomicChar s :=
  Embedding.cyclotomicCharacter_eq ι (s := s.toRingEquiv) h

theorem hodgeTatePart_eq_span {N : ℕ} (ρ : GaloisGroup K →ₜ* GL (Fin N) ℚ_[ℓ]) (w : ℕ) :
    hodgeTatePart ρ ((algebraMap _ _).comp ι) w = Submodule.span ℂ_[ℓ]
      {x | ∀ (σ : GaloisGroup K) (s : padicAbsGaloisGroup ℓ), (∀ y, ι (σ y) = s (ι y)) →
        matrixOver ρ ℂ_[ℓ] σ *ᵥ (fun i => s • x i) = AbsoluteGrothendieck.L0.chi ℓ s ^ w • x} := by
  refine congrArg (Submodule.span ℂ_[ℓ]) (Set.ext fun x => ⟨fun h σ s hs => ?_, fun h σ t ht hs => ?_⟩)
  · have := h σ (MulSemiringAction.toRingEquiv _ ℂ_[ℓ] s) (galoisExtendCompletion_continuous s)
      fun y => (padicAbsGalois_smul_coe s _).trans (congrArg _ (hs y).symm)
    rw [cyclotomicCharacter_eq_local ι hs] at this
    exact this
  · obtain ⟨s, rfl⟩ := (continuous_ringEquiv_iff t).1 ht
    have hs' (y) : ι (σ y) = s (ι y) :=
      (algebraMap _ ℂ_[ℓ]).injective ((hs y).symm.trans (padicAbsGalois_smul_coe s _))
    rw [cyclotomicCharacter_eq_local ι hs']
    exact h σ s hs'

theorem preAll_of_isSurfacePresentation {G H : Type} [Group G] [TopologicalSpace G] [Group H]
    [TopologicalSpace H] (e : G ≃ₜ* H) {g n : ℕ} {a b : Fin g → G} {c : Fin n → G}
    (h : IsSurfacePresentation a b c) : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll (e ∘ a) (e ∘ b) (e ∘ c) := by
  refine ⟨?_, fun Q _ _ a' b' c' hQ => ?_⟩
  · simpa only [surfaceWord, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_mul, map_inv, map_one, map_list_prod, List.map_ofFn,
      Function.comp_def] using congrArg e h.1
  obtain ⟨f, ⟨hf, rfl, rfl, rfl⟩, hu⟩ := h.2 Q a' b' c' hQ
  refine ⟨f.comp (e.symm : H →* G), ⟨hf.comp_continuous e.symm.continuous, by simp⟩,
    fun t ⟨ht, ha, hb, hc⟩ => ?_⟩
  rw [← hu (t.comp (e : G →* H))
    ⟨ht.comp_continuous e.continuous, funext ha, funext hb, funext hc⟩]
  ext
  simp

theorem localBasics : LocalBasics where
  embedding K _ _ v := by
    obtain ⟨ℓ, _, j, hj⟩ := Embedding.exists_of_place v
    obtain ⟨ι, hι⟩ := Embedding.exists_extension j
    have h : Induces ι v := fun x hx => hι x ▸ hj x hx
    exact ⟨ℓ, ‹_›, ι, h.prime_mem, h⟩
  compact _ _ _ _ _ _ _ := inferInstance
  surface K _ _ X ℓ _ ι g hg := by
    rintro ⟨a, b, c, h, -⟩
    have h := preAll_of_isSurfacePresentation (localKerEquiv X ι).symm h
    rw [Subsingleton.elim (_ ∘ c) (AbsoluteGrothendieck.NodalSurfaceGroup.nl _)] at h
    exact ⟨_, _, isOpen_decomposition ι, continuous_localProj X ι, localProj_surjective X ι, hg, h⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Weights
