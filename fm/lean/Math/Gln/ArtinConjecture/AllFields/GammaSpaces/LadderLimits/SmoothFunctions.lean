import Gln.ArtinConjecture.AllFields.GammaSpaces.LadderLimits.CoregularSequence
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.SmoothFunctions
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Lim
open CategoryTheory Tr ArtinSoluble Iwasawa IsLocalRing

variable {p j : ℕ} {W R R' Γ : Type} [CommRing W] [CommRing R] [CommRing R'] [CommGroup Γ] [TopologicalSpace Γ] {φ : W →+* R} {L L' : Set Γ}
  {E E' : ModuleCat.{0} (Iwasawa W Γ)}

theorem aug_kills (v : E) : augIdeal W L ≤ Ideal.torsionOf _ _ v ↔ ∀ g ∈ L, (of W g - 1) • v = 0 := Ideal.span_le.trans Set.image_subset_iff

theorem isFunctions_congr {π : W} {φ' : W →+* R'} (hφ : IsTrunc φ π j) (hφ' : IsTrunc φ' π j) (h : IsFunctions φ L E) : IsFunctions φ' L E := by
  obtain ⟨i, hi⟩ : ∃ i : R ≃+* R', ∀ w, i (φ w) = φ' w := ⟨(RingHom.quotientKerEquivOfSurjective hφ.surjective).symm.trans
    ((Ideal.quotEquivOfEq (hφ.ker.trans hφ'.ker.symm)).trans (RingHom.quotientKerEquivOfSurjective hφ'.surjective)), by simp⟩
  obtain ⟨e, inj, ran, h⟩ := h
  refine ⟨(i.toAddMonoidHom.compLeft Γ).comp e, i.injective.comp_left.comp inj, Set.ext fun f => ⟨?_, fun ⟨a, b⟩ => ?_⟩, by simp [h, hi]⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨a, b⟩ := ran.le ⟨v, rfl⟩
    exact ⟨a.comp i, fun l hl x => congrArg i (b l hl x)⟩
  · exact ((Set.ext_iff.1 ran _).2 ⟨a.comp i.symm, fun l hl x => congrArg i.symm (b l hl x)⟩).imp fun v hv => by ext; simp [hv]

variable [Fact p.Prime] [PComplete p W] [IsFiniteZpModule p Γ]
include p

theorem semi_ext {f g : Iwasawa W Γ →+ R} (sf : Semi (Iwasawa W Γ) φ f) (sg : Semi (Iwasawa W Γ) φ g) {U V : OpenSubgroup Γ}
    (hf : ∀ a ∈ augIdeal W (U : Set Γ), f a = 0) (hg : ∀ a ∈ augIdeal W (V : Set Γ), g a = 0) (h : ∀ x, f (of W x) = g (of W x)) (a) : f a = g a := by
  have k (a) (h : proj (U ⊓ V) a = 0) : f a = g a := by
    have := (ker_proj (A := W) (U ⊓ V)).le h
    rw [hf a (Ideal.span_mono (Set.image_mono Set.inter_subset_left) this), hg a (Ideal.span_mono (Set.image_mono Set.inter_subset_right) this)]
  have this (z) : ∃ a, proj (U ⊓ V) a = z ∧ f a = g a := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy => obtain ⟨⟨a, rfl, ha⟩, b, rfl, hb⟩ := And.intro hx hy; exact ⟨a + b, by simp [ha, hb]⟩
    | single x w =>
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      exact ⟨algebraMap W (Iwasawa W Γ) w • of W x, by rw [algebraMap_smul]; simp, by rw [sf, sg, h]⟩
  obtain ⟨b, e, hb⟩ := this (proj _ a)
  simpa [hb] using k (a - b) (by simp [e])

variable (φ L) in
theorem exists_isFunctions : ∃ E : ModuleCat.{0} (Iwasawa W Γ), IsFunctions φ L E := by
  let _ : SMul (Iwasawa W Γ) (Iwasawa W Γ →+ R) := ⟨fun a f => f.comp (.mulLeft a)⟩
  have ap (a b : Iwasawa W Γ) (f : Iwasawa W Γ →+ R) : (a • f) b = f (a * b) := rfl
  let _ : Module (Iwasawa W Γ) (Iwasawa W Γ →+ R) := .ofMinimalAxioms (fun _ _ _ => rfl) (by intros; ext; simp [ap, add_mul])
    (by intros; ext; simp only [ap]; congr 1; ring) (by intros; ext; simp [ap])
  let K : Submodule (Iwasawa W Γ) (Iwasawa W Γ →+ R) :=
    { carrier := {f | Semi (Iwasawa W Γ) φ f ∧ ∃ U : OpenSubgroup Γ, L ⊆ U ∧ ∀ a ∈ augIdeal W (U : Set Γ), f a = 0}
      zero_mem' := ⟨fun _ _ => (mul_zero _).symm, ⊤, fun _ _ => trivial, fun _ _ => rfl⟩
      add_mem' := fun ⟨s, U, l, h⟩ ⟨s', V, l', h'⟩ => ⟨fun w a => by simp only [AddMonoidHom.add_apply, s w, s' w, mul_add], U ⊓ V, Set.subset_inter l l', fun a m => by
        rw [AddMonoidHom.add_apply, h a (Ideal.span_mono (Set.image_mono Set.inter_subset_left) m), h' a (Ideal.span_mono (Set.image_mono Set.inter_subset_right) m), add_zero]⟩
      smul_mem' c f := fun ⟨s, U, l, h⟩ => ⟨fun w a => (congrArg f (mul_left_comm ..)).trans (s w _), U, l, fun a m => h _ (Ideal.mul_mem_left _ _ m)⟩ }
  refine ⟨.of _ K, .mk' (fun f x => f.1 (of W x)) fun _ _ => rfl, ?_, Set.ext fun f => ⟨?_, fun ⟨lc, inv⟩ => ?_⟩, fun w γ x f => ?_⟩
  · exact fun ⟨f, s, U, _, h⟩ ⟨g, s', V, _, h'⟩ e => Subtype.ext (AddMonoidHom.ext (semi_ext s s' h h' (congrFun e)))
  · rintro ⟨⟨f, s, U, l, h⟩, rfl⟩
    have (g) (hg : g ∈ U) (x) : f (of W (g * x)) = f (of W x) := by
      simpa [sub_mul, sub_eq_zero] using h _ (Ideal.mul_mem_right (of W x) _ (Ideal.subset_span ⟨g, hg, rfl⟩))
    exact ⟨(IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(· / x) ⁻¹' U, U.isOpen.preimage (by fun_prop), by simp, fun z hz => by simpa using this _ hz x⟩,
      fun g hg => this g (l hg)⟩
  · have : ∀ᶠ g in nhds 1, ∀ x ∈ Set.univ, f (g * x) = f x := isCompact_univ.eventually_forall_of_forall_eventually fun x _ => by
      filter_upwards [(lc.comp_continuous continuous_mul).eventually_eq (1, x), (lc.comp_continuous continuous_snd).eventually_eq ((1 : Γ), x)] with z a b
      exact a.trans ((congrArg f (one_mul x)).trans b.symm)
    let U : OpenSubgroup Γ := ⟨IwasawaLayers.periods f, Subgroup.isOpen_of_mem_nhds _ (this.mono fun g h x => h x trivial)⟩
    let _ := φ.toAlgebra
    let ℓ := (MonoidAlgebra.basis (Γ ⧸ U.toSubgroup) W).constr W fun x => f x.out
    refine ⟨⟨(ℓ ∘ₗ (proj U).toLinearMap).toAddMonoidHom, fun w a => ?_, U, inv, fun a m => ?_⟩, funext fun x => ?_⟩
    · rw [algebraMap_smul]; exact (ℓ ∘ₗ (proj U).toLinearMap).map_smul w a
    · exact (congrArg ℓ ((ker_proj U).ge m)).trans ℓ.map_zero
    · obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup x
      refine ((MonoidAlgebra.basis (Γ ⧸ U.toSubgroup) W).constr_basis W _ x).trans ?_
      rw [hg, mul_comm]; exact g.2 x
  · exact (congrArg f.1 (by rw [map_mul]; exact mul_assoc ..)).trans (f.2.1 w (of W (γ * x)))

theorem exists_embedding (h : IsFunctions φ L E) (h' : IsFunctions φ L' E') (le : augIdeal W L ≤ augIdeal W L') :
    ∃ u : E' ⟶ E, Function.Injective u ∧ ∀ v, augIdeal W L' ≤ Ideal.torsionOf _ E v ↔ ∃ w, u w = v := by
  obtain ⟨e, m⟩ := IwasawaLayers.exists_model h
  obtain ⟨e', m'⟩ := IwasawaLayers.exists_model h'
  have k {L s : Set Γ} {E : ModuleCat.{0} (Iwasawa W Γ)} {e : E →+ _} (m : IwasawaLayers.Model φ L e) {v} :
      augIdeal W s ≤ Ideal.torsionOf _ _ v ↔ ∀ g ∈ s, ∀ x, e v (g * x) = e v x := by
    simp only [aug_kills, sub_smul, one_smul, sub_eq_zero]; simp only [← m.inj.eq_iff, funext_iff, m.of]
  have mv {L L' : Set Γ} {E E' : ModuleCat.{0} (Iwasawa W Γ)} {e : E →+ _} {e' : E' →+ _} (m : IwasawaLayers.Model φ L e) (m' : IwasawaLayers.Model φ L' e') (v) :
      augIdeal W L' ≤ Ideal.torsionOf _ _ v ↔ ∃ w, e' w = e v := by
    obtain ⟨U, -, hU⟩ := (m.range _).1 ⟨v, rfl⟩
    rw [k m, ← Set.mem_range, m'.range]
    exact ⟨fun h => ⟨⟨IwasawaLayers.periods (e v), Subgroup.isOpen_mono (H₁ := U.1) hU U.isOpen⟩, h, fun _ => id⟩, fun ⟨V, l, h⟩ g hg => h g (l hg)⟩
  choose u hu using fun v => (mv m' m v).1 (le.trans ((mv m' m' v).2 ⟨v, rfl⟩))
  refine ⟨ModuleCat.ofHom ⟨⟨u, fun _ _ => m.inj (by simp [hu])⟩, fun a v => m.inj (funext fun x => ?_)⟩,
    fun a b h => m'.inj ((hu a).symm.trans ((congrArg e h).trans (hu b))), fun v => (mv m m' v).trans (exists_congr fun w => by rw [← hu]; exact m.inj.eq_iff)⟩
  obtain ⟨U, -, hU⟩ := (m'.range _).1 ⟨v, rfl⟩
  refine (congrFun (hu _) x).trans (semi_ext (φ := φ) (f := .mk' (fun a => e' (a • v) x) (by simp [add_smul])) (g := .mk' (fun a => e (a • u v) x) (by simp [add_smul]))
    (U := U) (V := U) (fun w a => ?_) (fun w a => ?_) (fun a h => ?_) (fun a h => ?_) (fun g => ?_) a) <;> simp only [AddMonoidHom.mk'_apply]
  · rw [smul_assoc, m'.alg]
  · rw [smul_assoc, m.alg]
  · rw [show a • v = 0 from (k m').2 hU h, map_zero]; rfl
  · rw [show a • u v = 0 from (k m).2 (hu v ▸ hU) h, map_zero]; rfl
  · rw [m.of, m'.of, hu]

variable [IsDomain W] [IsDiscreteValuationRing W] (hφ : IsTrunc φ p j)
include hφ

theorem range_of_injective (h : IsFunctions φ L E) (h' : IsFunctions φ L' E') (le : augIdeal W L ≤ augIdeal W L') (f : E' ⟶ E) (hf : Function.Injective f) (v) :
    augIdeal W L' ≤ Ideal.torsionOf _ E v ↔ ∃ w, f w = v := by
  obtain ⟨u, inj, ran⟩ := exists_embedding h h' le
  have := (IwasawaLayers.exists_model h').choose_spec.artinian hφ hφ.irreducible.maximalIdeal_eq
  choose r hr using fun w => (ran (f w)).1 fun a ha => by
    have : a • w = 0 := inj (by rw [map_smul, map_zero]; exact (ran _).2 ⟨w, rfl⟩ ha)
    rw [Ideal.mem_torsionOf_iff, ← map_smul, this, map_zero]
  have su : Function.Surjective r := IsArtinian.surjective_of_injective_endomorphism (R := Iwasawa W Γ) ⟨⟨r, fun _ _ => inj (by simp [hr])⟩, fun _ _ => inj (by simp [hr])⟩
    fun a b h => hf ((hr a).symm.trans ((congrArg u h).trans (hr b)))
  rw [ran, su.exists]; simp only [hr]

theorem exists_cocone (h : IsFunctions φ L E) (F : ℕ ⥤ ModuleCat.{0} (Iwasawa W Γ)) {Λ : ℕ → Set Γ} (hF : ∀ c, IsFunctions φ (Λ c) (F.obj c))
    (inj : ∀ {c c'} (f : c ⟶ c'), Function.Injective (F.map f)) (M : ℕ) (le : augIdeal W L ≤ augIdeal W (Λ M)) (const : ∀ c ≥ M, augIdeal W (Λ c) = augIdeal W (Λ M)) :
    ∃ u : ∀ c, F.obj c ⟶ E, (∀ c, Function.Injective (u c)) ∧ ∀ c c' (f : c ⟶ c'), F.map f ≫ u c' = u c := by
  obtain ⟨u, hu, -⟩ := exists_embedding h (hF M) le
  have (c) (f : M ⟶ c) : IsIso (F.map f) := (ConcreteCategory.isIso_iff_bijective _).2 ⟨inj f, fun v =>
    (range_of_injective hφ (hF c) (hF M) (const c f.le).le _ (inj f) v).1
      (const c f.le ▸ (range_of_injective hφ (hF c) (hF c) le_rfl (𝟙 _) (fun _ _ => id) v).2 ⟨v, rfl⟩)⟩
  refine ⟨fun c => F.map (homOfLE (le_max_left c M)) ≫ inv (F.map (homOfLE (le_max_right c M))) ≫ u,
    fun c => hu.comp ((ConcreteCategory.bijective_of_isIso (inv (F.map (homOfLE (le_max_right c M))))).1.comp (inj _)), fun c c' f => ?_⟩
  have e : inv (F.map (homOfLE (le_max_right c M))) = F.map (homOfLE (max_le_max_right M f.le)) ≫ inv (F.map (homOfLE (le_max_right c' M))) := by
    rw [IsIso.eq_comp_inv, IsIso.inv_comp_eq, ← F.map_comp]; rfl
  simp only [e, Category.assoc, ← F.map_comp_assoc]; rfl

end ArtinAllFields.GammaSpaceModel.Lim
