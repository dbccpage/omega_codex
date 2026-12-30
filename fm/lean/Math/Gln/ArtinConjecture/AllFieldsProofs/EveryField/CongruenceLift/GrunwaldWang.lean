import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.RealTowers
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.GrunwaldWangLayers
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.GrunwaldWangTorsion
open ArtinSoluble ArtinSoluble.L Gal ArtinAllFields.EF.EveryFieldAutomorphy
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime]

theorem isLocallyConstant {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {A : Type} [AddGroup A] {f : G → A}
    (add : ∀ g h, f (g * h) = f g + f h) {U : Subgroup G} (oU : IsOpen (U : Set G)) (hU : ∀ g ∈ U, f g = 0) :
    IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open f).2 fun x => ⟨{y | x⁻¹ * y ∈ U}, oU.preimage (continuous_const.mul continuous_id), by simp, fun y hy => ?_⟩
  simpa [hU _ hy] using add x (x⁻¹ * y)

theorem exists_char {H : LimitField p} (fxH : IsFixedField H.toSubgroup) {σ : Type} [Fintype σ] (v : σ → Place p)
    (hv : ∀ i, (v i).IsFixed) (inj : ∀ i j, ∀ g ∈ H, g • v i = v j → i = j) (f : σ → 𝔾 p → ZMod p)
    (cont : ∀ i, IsLocallyConstant fun g : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => f i g)
    (add : ∀ i, ∀ g ∈ (v i).D ⊓ H.toSubgroup, ∀ h ∈ (v i).D ⊓ H.toSubgroup, f i (g * h) = f i g + f i h) :
    ∃ (ξ : 𝔾 p → ZMod p) (B : Finset ℕ), IsLocallyConstant (fun g : H => ξ g) ∧
      (∀ g ∈ H, toAbsoluteGalois p g = 1 → ξ g = 0) ∧ (∀ g ∈ H, ∀ h ∈ H, ξ (g * h) = ξ g + ξ h) ∧
      (∀ w, w.IsFixed → w ∉ above p B → ∀ g ∈ w.I ⊓ H.toSubgroup, ξ g = 0) ∧
      ∀ i, ∀ g ∈ (v i).D ⊓ H.toSubgroup, ξ g = f i g := by
  classical
  obtain ⟨M, oM, eM⟩ := R.Setting.Aux.exists_comap fxH
  obtain ⟨k, fd, rfl⟩ := GQ.exists_field oM
  have m : ∀ g, toAbsoluteGalois p g ∈ CharactersWithLocalConditions.Gal k ↔ g ∈ H := SetLike.ext_iff.1 eM
  have : NumberField k := { to_finiteDimensional := fd }
  choose q hq ha hD hI hφ using fun i => (hv i).exists_qPlace
  choose a hak hva using ha
  have mD : ∀ i y, y ∈ CharactersWithLocalConditions.Dec (q i).ideal ↔ y ∈ (q i).D := fun i y => by rw [QPlace.D_eq]; rfl
  let e : ∀ i, ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) ≃* AutomorphyLiftingStatement.loc k (q i).ideal := fun i => .ofBijective
    (((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype ((v i).D ⊓ H.toSubgroup))).codRestrict (AutomorphyLiftingStatement.loc k (q i).ideal)
      fun s => ⟨(mD i _).2 ((hD i).mapsTo s.2.1), (m _).2 s.2.2⟩)
    ⟨fun s t e => Subtype.ext ((hD i).injOn s.2.1 t.2.1 congr($e.1)), by
      rintro ⟨y, h1, h2⟩; obtain ⟨s, hs, rfl⟩ := (hD i).surjOn ((mD i y).1 h1); exact ⟨⟨s, hs, (m _).1 h2⟩, rfl⟩⟩
  have qinj : ∀ i j, ∀ g : GQ, g ∈ CharactersWithLocalConditions.Gal k → (q j).ideal = g • (q i).ideal → i = j := fun i j g hg e' => by
    have ext : ∀ a b : QPlace, a.ideal = b.ideal → a = b := fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl
    have eq : g • q i = q j := ext _ _ (by rw [QPlace.smul_ideal]; exact e'.symm)
    refine inj i j (a j * ofAbsGaloisRat p g * (a i)⁻¹) ((m _).1 (by simpa [hak] using hg)) ?_
    rw [hva i, hva j, mul_smul, inv_smul_smul, mul_smul, ← eq]
    exact congrArg _ (Place.ofSeq_smul _ _)
  let φ : ∀ i, AutomorphyLiftingStatement.loc k (q i).ideal →* Multiplicative (ZMod p) := fun i =>
    MonoidHom.comp (MonoidHom.mk' (fun s : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => Multiplicative.ofAdd (f i s)) fun s t =>
      congrArg Multiplicative.ofAdd (add i _ s.2 _ t.2)) (e i).symm.toMonoidHom
  have hφ0 : ∀ i, ∃ N : CharactersWithLocalConditions.Fld, FiniteDimensional ℚ N ∧ ∀ g : AutomorphyLiftingStatement.loc k (q i).ideal, g.1 ∈ CharactersWithLocalConditions.Gal N → φ i g = 1 := fun i => by
    have cl : IsClosed (((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) : Set (𝔾 p)) :=
      ((v i).isClosed_D).inter H.isClosed
    have := isCompact_iff_compactSpace.1 cl.isCompact
    have inj' : Function.Injective fun s : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => toAbsoluteGalois p s :=
      fun s t e => Subtype.ext ((hD i).injOn s.2.1 t.2.1 e)
    obtain ⟨O, oO, hO⟩ := (((toAbsoluteGalois p).continuous.comp continuous_subtype_val).isClosedEmbedding inj').isEmbedding.isOpen_iff.1
      ((cont i).isOpen_fiber 0)
    have one : f i 1 = 0 := by simpa using add i 1 (one_mem _) 1 (one_mem _)
    obtain ⟨N₀, f₀, h₀⟩ := (krullTopology_mem_nhds_one_iff ℚ Qb O).1
      (oO.mem_nhds (by simpa using (Set.ext_iff.1 hO 1).2 one))
    refine ⟨N₀, f₀, fun g hg => ?_⟩
    obtain ⟨s, rfl⟩ := (e i).surjective g
    simpa [φ] using (Set.ext_iff.1 hO s).1 (h₀ hg)
  choose N fN hN using hφ0
  let ψ : (Q : Ideal CharactersWithLocalConditions.Zb) → AutomorphyLiftingStatement.loc k Q →* Multiplicative (ZMod p) := fun Q =>
    if h : ∃ i, Q = (q i).ideal then (φ h.choose).comp (MulEquiv.subgroupCongr (congrArg (AutomorphyLiftingStatement.loc k) h.choose_spec)).toMonoidHom else 1
  let M₀ : Ideal CharactersWithLocalConditions.Zb → CharactersWithLocalConditions.Fld := fun Q => if h : ∃ i, Q = (q i).ideal then N h.choose else ⊥
  have qi : ∀ i j, (q i).ideal = (q j).ideal → i = j := fun i j e => qinj i j 1 (one_mem _) (by simpa using e.symm)
  have hψ : ∀ i g, ψ (q i).ideal g = φ i g := fun i g => by
    have h : ∃ j, (q i).ideal = (q j).ideal := ⟨i, rfl⟩
    simp only [ψ, dif_pos h]
    have key : ∀ j (hj : (q i).ideal = (q j).ideal),
        (φ j).comp (MulEquiv.subgroupCongr (congrArg (AutomorphyLiftingStatement.loc k) hj)).toMonoidHom g = φ i g := fun j hj => by
      obtain rfl := qi i j hj; rfl
    exact key _ h.choose_spec
  have hM : ∀ i, M₀ (q i).ideal = N i := fun i => by
    have h : ∃ j, (q i).ideal = (q j).ideal := ⟨i, rfl⟩
    simp only [M₀, dif_pos h]; rw [← qi i _ h.choose_spec]
  have fM : ∀ Q, FiniteDimensional ℚ (M₀ Q) := fun Q => by
    by_cases h : ∃ i, Q = (q i).ideal
    · rw [show M₀ Q = N h.choose from dif_pos h]; exact fN _
    · rw [show M₀ Q = ⊥ from dif_neg h]; infer_instance
  obtain ⟨ξ, L, fL, hL, -, hξ⟩ := PolarisedDeformation.hg.grunwald_character_trivial_at_real_places k (Fact.out : p.Prime) (Finset.univ.image fun i => (q i).ideal) ⟨by
      simp only [Finset.mem_image]; rintro _ ⟨i, -, rfl⟩; exact (q i).isMaximal, by
      simp only [Finset.mem_image]; rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ ⟨g, hg, e⟩; rw [qinj i j g hg e]⟩
    ψ M₀ fM (by
      simp only [Finset.mem_image]; rintro _ ⟨i, -, rfl⟩ g hg
      rw [hψ]; exact hN i g (hM i ▸ hg))
  have : FiniteDimensional ℚ L := fL
  let F : H.toSubgroup →* Multiplicative (ZMod p) :=
    ξ.comp (((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun x => (m _).2 x.2)
  let F' : 𝔾 p → ZMod p := fun g => if h : g ∈ H then (F ⟨g, h⟩).toAdd else 0
  have hF' : ∀ g (h : g ∈ H), F' g = (F ⟨g, h⟩).toAdd := fun g h => dif_pos h
  have hF0 : ∀ g ∈ H, toAbsoluteGalois p g ∈ CharactersWithLocalConditions.Gal L → F' g = 0 := fun g h hg => by
    rw [hF' g h, toAdd_eq_zero]; exact hL _ hg
  have hadd : ∀ g ∈ H, ∀ h ∈ H, F' (g * h) = F' g + F' h := fun g hg h hh => by
    rw [hF' g hg, hF' h hh, hF' _ (mul_mem hg hh), ← toAdd_mul, ← map_mul]; rfl
  obtain ⟨S₁, hS₁, hS₁L⟩ := (LimitField.ofField p L).exists_level
  have inj₀ : Set.InjOn (fun l : ℕ => (Filter.Germ.const l : Filter.Germ (NatHyperfilter : Filter ℕ) ℕ))
      ((fun l : ℕ => (Filter.Germ.const l : Filter.Germ (NatHyperfilter : Filter ℕ) ℕ)) ⁻¹' (Place.char '' S₁)) :=
    fun l _ l' _ e => Filter.Germ.const_inj.1 e
  refine ⟨F', (hS₁.finite.preimage inj₀).toFinset, ?_, fun g h hg => hF0 g h (hg ▸ one_mem _), hadd, fun w hw hwB g hg => ?_, fun i g hg => ?_⟩
  · exact isLocallyConstant (f := fun g : H.toSubgroup => F' g) (fun g h => hadd _ g.2 _ h.2)
      (U := L.fixingSubgroup.comap ((toAbsoluteGalois p).toMonoidHom.comp (Subgroup.subtype H.toSubgroup)))
      (L.fixingSubgroup_isOpen.preimage ((toAbsoluteGalois p).continuous.comp continuous_subtype_val))
      fun g hg => hF0 _ g.2 hg
  · refine hF0 g hg.2 (hS₁L w (fun hwS => ?_) hg.1)
    obtain ⟨l, hl⟩ := hw
    exact hwB ⟨l, (Set.Finite.mem_toFinset _).2 ⟨w, hwS, hl⟩, hl⟩
  · rw [hF' g hg.2]
    have h1 := hξ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (e i ⟨g, hg⟩)
    rw [hψ] at h1
    simp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h1
    exact congrArg Multiplicative.toAdd h1

theorem exists_coord {K : Type} [AddCommGroup K] [Finite K] [Module (ZMod p) K] :
    ∃ d, Nonempty (K ≃+ (Fin d → ZMod p)) :=
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  ⟨_, ⟨(Module.finBasis (ZMod p) K).equivFun.toAddEquiv⟩⟩

theorem exists_hom {H : LimitField p} (fxH : IsFixedField H.toSubgroup) {σ : Type} [Fintype σ] (v : σ → Place p)
    (hv : ∀ i, (v i).IsFixed) (inj : ∀ i j, ∀ g ∈ H, g • v i = v j → i = j) {K : Type} [AddCommGroup K] [Finite K]
    (hK : ∀ a : K, p • a = 0) (d : σ → 𝔾 p → K)
    (cont : ∀ i, IsLocallyConstant fun g : ((v i).D ⊓ H.toSubgroup : Subgroup (𝔾 p)) => d i g)
    (add : ∀ i, ∀ g ∈ (v i).D ⊓ H.toSubgroup, ∀ h ∈ (v i).D ⊓ H.toSubgroup, d i (g * h) = d i g + d i h) :
    ∃ (ξ : 𝔾 p → K) (B : Finset ℕ), IsLocallyConstant (fun g : H => ξ g) ∧
      (∀ g ∈ H, toAbsoluteGalois p g = 1 → ξ g = 0) ∧ (∀ g ∈ H, ∀ h ∈ H, ξ (g * h) = ξ g + ξ h) ∧
      (∀ w, w.IsFixed → w ∉ above p B → ∀ g ∈ w.I ⊓ H.toSubgroup, ξ g = 0) ∧
      ∀ i, ∀ g ∈ (v i).D ⊓ H.toSubgroup, ξ g = d i g := by
  classical
  obtain ⟨dim, ⟨b⟩⟩ := @exists_coord p _ K _ _ (AddCommGroup.zmodModule hK)
  choose ξ B c0 c1 c2 c3 c4 using fun r : Fin dim => exists_char fxH v hv inj (fun i g => b (d i g) r)
    (fun i => (cont i).comp fun a => b a r) fun i g hg h hh => by simp [add i g hg h hh]
  refine ⟨fun g => b.symm fun r => ξ r g, Finset.univ.biUnion B, ?_, fun g h1 h2 => ?_, fun g hg h hh => ?_,
    fun w hw hwB g hg => ?_, fun i g hg => ?_⟩
  · refine IsLocallyConstant.comp (f := fun g : H => fun r => ξ r g) ?_ b.symm
    exact IsLocallyConstant.iff_continuous _ |>.2 (continuous_pi fun r => (c0 r).continuous)
  · beta_reduce; rw [show (fun r => ξ r g) = 0 from funext fun r => c1 r g h1 h2, map_zero]
  · beta_reduce; rw [show (fun r => ξ r (g * h)) = (fun r => ξ r g) + fun r => ξ r h from funext fun r => c2 r g hg h hh, map_add]
  · beta_reduce; rw [show (fun r => ξ r g) = 0 from funext fun r => c3 r w hw
      (fun ⟨l, hl, e⟩ => hwB ⟨l, Finset.mem_biUnion.2 ⟨r, Finset.mem_univ _, hl⟩, e⟩) g hg, map_zero]
  · beta_reduce; rw [show (fun r => ξ r g) = b (d i g) from funext fun r => c4 r i g hg, AddEquiv.symm_apply_apply]

end ArtinAllFields.EF.EveryFieldAutomorphy.GaloisApproximation.GrunwaldWangTorsion
