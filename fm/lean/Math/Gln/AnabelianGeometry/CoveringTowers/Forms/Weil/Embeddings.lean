import Gln.AnabelianGeometry.CoveringTowers.Forms.Steps
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.InductionPlaces

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Weil

open NumberField Filter Topology AnabelianReciprocityLaw.Galois

open AnabelianReciprocityLaw (GaloisGroup)

section

variable {K L M : Type} [Field K] [Field L] [Field M]

def IsInduced (f : GaloisGroup L →ₜ* GaloisGroup K) : Prop :=
  ∃ e : AlgebraicClosure L ≃+* AlgebraicClosure K, ∀ σ x, f σ (e x) = e (σ x)

theorem nonempty_closureEquiv (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic L Ω] : Nonempty (AlgebraicClosure L ≃ₐ[L] Ω) :=
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  ⟨IsAlgClosure.equiv _ _ _⟩

theorem exists_hom {Ω : Type} [Field Ω] [Algebra K Ω] (e : AlgebraicClosure L ≃+* Ω)
    (h : ∀ (σ : GaloisGroup L) (x : K), e (σ (e.symm (algebraMap _ _ x))) = algebraMap _ _ x) :
    ∃ f : GaloisGroup L →ₜ* Gal(Ω/K), ∀ σ x, f σ (e x) = e (σ x) := by
  let f : GaloisGroup L →* Gal(Ω/K) :=
    .mk' (fun σ => .ofRingEquiv (f := e.symm.trans (σ.toRingEquiv.trans e)) (h σ))
      fun σ τ => AlgEquiv.ext fun x => congrArg (fun y => e (σ y)) (e.symm_apply_apply _).symm
  have hf (σ x) : f σ x = e (σ (e.symm x)) := rfl
  refine ⟨⟨f, continuous_of_continuousAt_one f ?_⟩, fun σ x => (hf σ _).trans (by simp)⟩
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, _, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hs
  let b := Module.finBasis K E
  have : ∀ᶠ σ : GaloisGroup L in 𝓝 1, ∀ i, σ (e.symm (b i)) = e.symm (b i) :=
    eventually_all.2 fun i =>
      (stabilizer_isOpen_of_isIntegral (K := L) (e.symm (b i))).mem_nhds (Subgroup.one_mem _)
  refine mem_map.2 (this.mono fun σ hσ => hE fun x => ?_)
  exact LinearMap.congr_fun (b.ext (f₁ := (f σ).toLinearMap ∘ₗ E.val.toLinearMap)
    (f₂ := E.val.toLinearMap) fun i => by simp [hf, hσ i]) x

theorem IsInduced.exists_factor {f : GaloisGroup L →ₜ* GaloisGroup K}
    {f' : GaloisGroup M →ₜ* GaloisGroup K} (hf : IsInduced f) (hf' : IsInduced f')
    (h : ∀ σ, ∃ τ, f τ = f' σ) :
    ∃ j : GaloisGroup M →ₜ* GaloisGroup L, IsInduced j ∧ ∀ σ τ, f τ = f' σ → j σ = τ := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨e', he'⟩ := hf'
  have key {σ τ} (hτ : f τ = f' σ) (x) : e.symm (e' (σ x)) = τ (e.symm (e' x)) := by
    rw [e.symm_apply_eq, ← he, ← he', hτ, e.apply_symm_apply]
  obtain ⟨j, hj⟩ := exists_hom (K := L) (e'.trans e.symm) fun σ x => by
    obtain ⟨τ, hτ⟩ := h σ
    simp [key hτ]
  refine ⟨j, ⟨_, hj⟩, fun σ τ hτ => AlgEquiv.ext ((e'.trans e.symm).surjective.forall.2 fun x => ?_)⟩
  exact (hj σ x).trans (key hτ x)

theorem IsInduced.isOpenEmbedding [NumberField K] [NumberField L]
    {f : GaloisGroup L →ₜ* GaloisGroup K} (hf : IsInduced f) : IsOpenEmbedding f :=
  InductionPlaces.isOpenEmbedding (f := f.toMonoidHom) hf.choose_spec f.continuous

end

variable {K : Type} [Field K] [NumberField K] (H : OpenSubgroup (galoisGroup K))

def closureEquiv : AlgebraicClosure (fieldOf H) ≃ₐ[fieldOf H] AlgebraicClosure K :=
  (nonempty_closureEquiv _ _).some

theorem exists_embedding : ∃ f : GaloisGroup (fieldOf H) →ₜ* GaloisGroup K,
    ∀ σ x, f σ ((closureEquiv H).toRingEquiv x) = (closureEquiv H).toRingEquiv (σ x) :=
  exists_hom _ fun σ x =>
    ((closureEquiv H).symm.trans (σ.trans (closureEquiv H))).commutes (algebraMap K _ x)

def embedding : GaloisGroup (fieldOf H) →ₜ* GaloisGroup K := (exists_embedding H).choose

theorem embedding_apply (σ : GaloisGroup (fieldOf H)) (x : AlgebraicClosure (fieldOf H)) :
    (embedding H).toMonoidHom σ ((closureEquiv H).toRingEquiv x) = (closureEquiv H).toRingEquiv (σ x) :=
  (exists_embedding H).choose_spec σ x

theorem isInduced_embedding : IsInduced (embedding H) := ⟨_, embedding_apply H⟩

theorem range_embedding : (embedding H).toMonoidHom.range = H.toSubgroup := by
  refine Eq.trans ?_ (InfiniteGalois.fixingSubgroup_fixedField (k := K) (K := AlgebraicClosure K)
    ⟨H.toSubgroup, H.isClosed⟩)
  ext σ
  rw [InductionPlaces.mem_range_iff (embedding_apply H)]
  refine forall_congr' fun y => ?_
  rw [show (closureEquiv H).toRingEquiv (algebraMap _ _ y) = y from (closureEquiv H).commutes y]
  rfl

theorem embedding_mem (σ : GaloisGroup (fieldOf H)) : embedding H σ ∈ H :=
  (range_embedding H).le ⟨σ, rfl⟩

def groupEquiv : GaloisGroup (fieldOf H) ≃ₜ* H.toSubgroup where
  toHomeomorph := Continuous.homeoOfEquivCompactToT2
    (f := .ofBijective (fun σ => (⟨embedding H σ, embedding_mem H σ⟩ : H.toSubgroup))
      ⟨fun _ _ h => (isInduced_embedding H).isOpenEmbedding.injective (congrArg Subtype.val h),
        fun σ => Exists.imp (fun _ => Subtype.ext) ((range_embedding H).ge σ.2)⟩)
    ((embedding H).continuous.subtype_mk _)
  map_mul' σ τ := Subtype.ext (map_mul (embedding H) σ τ)

@[simp]
theorem coe_groupEquiv (σ : GaloisGroup (fieldOf H)) : (groupEquiv H σ).1 = embedding H σ := rfl

theorem exists_openSubgroup {P : GaloisGroup K → Prop} (h : ∀ᶠ σ in 𝓝 1, P σ) :
    ∃ H : OpenSubgroup (galoisGroup K), ∀ σ ∈ H, P σ := by
  obtain ⟨U, hU, ho, h1⟩ := eventually_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
  exact ⟨N.toOpenSubgroup, fun σ hσ => hU σ (hN hσ)⟩

theorem eventually_isFrobenius {S : AnabelianReciprocityLaw.Place (fieldOf H) → Prop} (hS : ∀ᶠ w in cofinite, S w) :
    ∀ᶠ v : AnabelianReciprocityLaw.Place K in cofinite, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsPrime →
      𝔓.LiesOver v.asIdeal → ∀ σ : GaloisGroup (fieldOf H),
        (∀ x : 𝓞 (AlgebraicClosure K), (embedding H).toMonoidHom σ • x - x ^ v.asIdeal.absNorm ∈ 𝔓) →
          ∃ w, S w ∧ 𝔓.LiesOver w.asIdeal ∧ AnabelianReciprocityLaw.IsFrobenius w σ := by
  filter_upwards [InductionPlaces.eventually_exists_place (embedding_apply H) hS] with v hv 𝔓 h₁ h₂ σ h
  obtain ⟨w, d, hw, h₃, hd⟩ := hv 𝔓 h₁ h₂
  have := InductionPlaces.smulCommClass (fieldOf H)
  have key (x : 𝓞 (AlgebraicClosure (fieldOf H))) : σ • x - x ^ v.asIdeal.absNorm ∈
      𝔓.comap (RingOfIntegers.mapRingHom (closureEquiv H).toRingEquiv.toRingHom) := by
    rw [Ideal.mem_comap, map_sub, InductionPlaces.map_smul (embedding_apply H), map_pow]
    exact h _
  obtain rfl := Nat.dvd_one.1 <| (InductionPlaces.forall_sub_pow_mem_iff w
    (NumberField.HeightOneSpectrum.one_lt_absNorm v) hd 1).1 fun y => by
      have := key (algebraMap _ _ y)
      rw [smul_algebraMap, ← map_pow, ← map_sub] at this
      rw [pow_one, h₃.over]
      exact this
  refine ⟨w, hw, ⟨h₃.over.trans (Ideal.ext fun y => iff_of_eq (congrArg (· ∈ 𝔓)
    (RingOfIntegers.ext ((closureEquiv H).commutes y))))⟩, _, Ideal.comap_isPrime _ _, h₃, ?_⟩
  rwa [← hd, pow_one]

variable {H} {p n : ℕ} [Fact p.Prime]

theorem character_apply (R : OpenRep p H) (σ : H.toSubgroup) : R.character σ = (R.rep σ).trace :=
  Subtype.val_injective.extend_apply _ _ σ

def toRep (R : OpenRep p H) {H' : OpenSubgroup (galoisGroup K)} (h : H' ≤ H) :
    AbelianCuspForms.Rep (fieldOf H') p R.dim :=
  let r : GaloisGroup (fieldOf H') →ₜ* Matrix (Fin R.dim) (Fin R.dim) (PadicAlgCl p) := R.rep.comp
    ⟨(embedding H').toMonoidHom.codRestrict H.toSubgroup fun σ => h (embedding_mem H' σ),
      (embedding H').continuous.subtype_mk _⟩
  ⟨r.toMonoidHom.toHomUnits, Units.continuous_iff.2 ⟨r.continuous, r.continuous.comp continuous_inv⟩⟩

theorem character_embedding (R : OpenRep p H) {H' : OpenSubgroup (galoisGroup K)} (h : H' ≤ H)
    (σ : GaloisGroup (fieldOf H')) : R.character (embedding H' σ) = (toRep R h σ).val.trace :=
  character_apply R ⟨_, h (embedding_mem H' σ)⟩

def ofRep (r : AbelianCuspForms.Rep (fieldOf H) p n) : OpenRep p H where
  dim := n
  rep := ⟨(Units.coeHom _).comp (r.toMonoidHom.comp (groupEquiv H).symm.toMonoidHom),
    Units.continuous_val.comp (r.continuous.comp (groupEquiv H).symm.continuous)⟩

theorem toRep_ofRep (r : AbelianCuspForms.Rep (fieldOf H) p n) : toRep (ofRep r) le_rfl = r :=
  DFunLike.ext _ _ fun σ => Units.ext (congrArg (fun τ => (r τ).val) ((groupEquiv H).symm_apply_apply σ))

end MainClauses.AnabelianReciprocity.Tower.Forms.Weil
