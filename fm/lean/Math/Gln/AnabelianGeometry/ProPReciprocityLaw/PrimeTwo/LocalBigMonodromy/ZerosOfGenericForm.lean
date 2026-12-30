import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.HodgeTateDecomposition
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelIntegral

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two
open Filter Topology Submodule Descent Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism Forms.Rigidity.MochizukiProPIsomorphism.Cover AnabelianReciprocityLaw.DeRham

variable {p g : ℕ} [Fact p.Prime]

namespace Sheets

open TensorProduct in
theorem injective_of_transcendental {k C Ω K : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field C] [Algebra k C]
    [Field Ω] [Algebra k Ω] [Field K] [Algebra C K] (t : Ω) [ht : IsParameter k t] (f : C ⊗[k] Ω →ₐ[C] K)
    (h : Transcendental C (f (1 ⊗ₜ t))) : Function.Injective f := by
  have : IsDomain (C ⊗[k] Ω) :=
    AnabelianReciprocityLaw.Schemes.Model.isDomain_tensorProduct (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _) Ω
  let j : Ω →ₐ[k] C ⊗[k] Ω := Algebra.TensorProduct.includeRight
  let R := Algebra.adjoin C {j t}
  have le : Algebra.adjoin k {t} ≤ (R.restrictScalars k).comap j :=
    Algebra.adjoin_singleton_le (Algebra.self_mem_adjoin_singleton C (j t))
  have algebraic (z : C ⊗[k] Ω) : IsAlgebraic R z := by
    induction z with
    | add _ _ a b => exact a.add b
    | tmul c y =>
      have := (IntermediateField.isAlgebraic_adjoin_iff.1 (ht.isAlgebraic.1 y)).ringHom_of_comp_eq
        (j.toRingHom.restrict (Algebra.adjoin k {t}) R le) j.toRingHom
        (fun _ _ e => Subtype.ext (j.toRingHom.injective (congrArg Subtype.val e))) rfl
      simpa [j] using (isAlgebraic_algebraMap (algebraMap C R c)).mul this
  refine (injective_iff_map_eq_zero f).2 fun z hz => by_contra fun z0 => ?_
  obtain ⟨a, a0, dvd⟩ := (algebraic z).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero z0)
  obtain ⟨q, hq⟩ := Algebra.adjoin_eq_exists_aeval C (j t) a
  obtain rfl := transcendental_iff.1 h q <| (Polynomial.aeval_algHom_apply f (j t) q).trans <|
    hq ▸ eq_zero_of_zero_dvd (hz ▸ map_dvd f dvd)
  exact a0 (Subtype.ext (hq.symm.trans (map_zero _)))

variable {Ω A F : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {D : GaussPointField p} {P : ProfiniteGrp.{0}}
  (Y : Curve p (PadicAlgCl p) P) [Algebra Y.E Ω]

section
variable {t : Ω} {R : RootSystem p (PadicAlgCl p)} (e : D.Embedding t R)

def conjugate (φ : Ω ≃ₐ[PadicAlgCl p] Ω) (ht : φ t = t) : D.Embedding t R where
  hom := e.hom.comp φ
  hom_algebraMap c := by simp [e.hom_algebraMap]
  hom_t := by simp [ht, e.hom_t]
  isGauss := (GaussPoint.isGaussValuation_algHom φ.toAlgHom e.isGauss.1 fun _ => rfl).1 (by simpa [ht] using e.isGauss)
  aut := (MulAut.conj φ.toRingEquiv⁻¹).toMonoidHom.comp e.aut
  hom_aut g x := (congrArg e.hom (φ.apply_symm_apply _)).trans (e.hom_aut g (φ x))
  eventually_aut_eq x := (e.eventually_aut_eq (φ x)).mono fun _ h => φ.symm_apply_eq.2 h
  kummer_eq g hg := (e.kummer_eq g hg).imp fun _ h => ⟨h.1, fun n y hy =>
    φ.symm_apply_eq.2 ((h.2 n (φ y) (by rw [← map_pow, hy, ht])).trans (map_smul φ _ y).symm)⟩

theorem aut_algebraMap (g : D.G) (c : PadicAlgCl p) : e.aut g (algebraMap _ Ω c) = algebraMap _ Ω (D.res g c) :=
  e.hom.injective <| by
    rw [e.hom_aut, e.hom_algebraMap, e.hom_algebraMap]
    exact (D.smul_algebraMap g _).trans (congrArg _ (act_coe _ c))

variable (D) in
theorem tendsto_res : Tendsto (fun g => (D.res g).toRingEquiv) (𝓝 1) (globalGalois _) :=
  Tendsto.comp (g := AlgEquiv.toRingEquiv) localGalois_le_globalGalois D.map_nhds.le

def IsKummerCocycle (κ : D.G → P) : Prop :=
  ∀ᶠ g in 𝓝 1, ∀ y, e.aut g (algebraMap Y.E Ω y) = algebraMap Y.E Ω (κ g • Y.lift (D.res g).toRingEquiv y)

theorem exists_isKummerCocycle [IsScalarTower (PadicAlgCl p) Y.E Ω] : ∃ κ, IsKummerCocycle Y e κ := by
  obtain ⟨s, hs⟩ := Y.fg_level_top
  refine Eventually.choice (r := fun g (γ : P) => ∀ y, e.aut g (algebraMap Y.E Ω y) =
    algebraMap Y.E Ω (γ • Y.lift (D.res g).toRingEquiv y)) ?_
  filter_upwards [(tendsto_res D).eventually Y.eventually_mem_galois, (eventually_all_finset s).2 fun y _ =>
    ((tendsto_res D).eventually (Y.eventually_lift_eq y)).and (e.eventually_aut_eq (algebraMap Y.E Ω y))] with g galois fix
  obtain ⟨f, hf⟩ : ∃ f : Y.E →+* Ω, ∀ y, f (Y.lift (D.res g).toRingEquiv y) = e.aut g (algebraMap Y.E Ω y) :=
    ⟨((e.aut g).toRingHom.comp (algebraMap Y.E Ω)).comp (Y.lift (D.res g).toRingEquiv).symm, by simp⟩
  have base (y : Y.F) : f y = algebraMap Y.E Ω y := by
    refine RingHom.eqOn_field_closure (s := Set.range (algebraMap (PadicAlgCl p) Y.E) ∪ s) ?_ (hs.ge y.2)
    rintro y (⟨c, rfl⟩ | hy)
    · obtain ⟨c, rfl⟩ := (D.res g).surjective c
      have := hf (algebraMap _ _ c)
      rwa [Y.lift_algebraMap _ galois, ← IsScalarTower.algebraMap_apply, aut_algebraMap,
        IsScalarTower.algebraMap_apply _ Y.E Ω] at this
    · simpa only [fix y hy] using hf y
  let φ : Y.E →ₐ[Y.F] Ω := ⟨f, base⟩
  refine ⟨Y.galoisEquiv.symm (φ.restrictNormal' Y.E), fun y => ?_⟩
  rw [← hf, Levels.galoisEquiv_symm_smul]
  exact (φ.restrictNormal_commutes Y.E _).symm

variable {Y e}

theorem IsKummerCocycle.eventually_mem {κ : D.G → P} (h : IsKummerCocycle Y e κ) (V : OpenSubgroup P) :
    ∀ᶠ g in 𝓝 1, κ g ∈ V := by
  obtain ⟨y, hy⟩ := Y.exists_stabilizer_eq V
  filter_upwards [h, (tendsto_res D).eventually (Y.eventually_lift_eq y), e.eventually_aut_eq (algebraMap Y.E Ω y)]
    with g h lift fix
  exact (hy _).1 ((algebraMap Y.E Ω).injective (by rwa [h, lift] at fix))

theorem exists_openSubgroup {ι : Type} [Finite ι] {e : ι → D.Embedding t R} {κ : ι → D.G → P}
    (h : ∀ i, IsKummerCocycle Y (e i) (κ i)) : ∃ U : OpenSubgroup D.G, ∀ i, ContinuousOn (κ i) U ∧
      ∀ a ∈ U, ∀ b ∈ U, κ i (a * b) = κ i a * localAut Y (D.res a) (κ i b) := by
  obtain ⟨S, hS, isOpen, one⟩ := eventually_nhds_iff.1 ((eventually_all.2 h).and ((tendsto_res D).eventually Y.eventually_mem_galois))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  choose eq galois using fun a (ha : a ∈ U) => hS a (hU ha)
  have mul i a (ha : a ∈ U) b (hb : b ∈ U) : κ i (a * b) = κ i a * localAut Y (D.res a) (κ i b) := by
    refine eq_of_smul_eq_smul ((Y.lift (D.res (a * b)).toRingEquiv).surjective.forall.2 fun y => (algebraMap Y.E Ω).injective ?_)
    rw [← eq _ (mul_mem ha hb), map_mul, map_mul, RingAut.mul_apply, eq b hb, eq a ha, Y.lift_smul, mul_smul,
      ← RingAut.mul_apply, ← Y.lift_mul _ (galois a ha) _ (galois b hb)]
    rfl
  refine ⟨U.toOpenSubgroup, fun i => ⟨HodgeTate.continuousOn_of_cocycle (fun a γ => κ i a * localAut Y (D.res a) γ)
    (fun _ => continuous_const.mul (Y.continuous_aut _)) (continuousAt_of_tendsto_nhds (y := 1) ?_) (mul i), mul i⟩⟩
  exact tendsto_nhds.2 fun W isOpen one => (ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one).elim
    fun V hV => ((h i).eventually_mem V.toOpenSubgroup).mono fun _ h => hV h

end

variable [NormedCommRing A] [CompleteSpace A] [NormedAlgebra ℂ_[p] A] [Algebra Ω A] [Algebra (PadicAlgCl p) A]
  [IsScalarTower (PadicAlgCl p) ℂ_[p] A] [IsScalarTower (PadicAlgCl p) Ω A]

theorem exists_algHom {t : Ω} [IsParameter (PadicAlgCl p) t] {R : RootSystem p (PadicAlgCl p)}
    (h : IsCompletion (PadicAlgCl p) t A) (e : D.Embedding t R) : ∃ f : A →ₐ[ℂ_[p]] D.K, Continuous f ∧
      (∀ x, f (algebraMap Ω A x) = e.hom x) ∧ ∀ w ∈ span ℂ_[p] (Set.range (algebraMap Ω A)), f w = 0 ↔ w = 0 := by
  obtain ⟨f, cont, hf⟩ : ∃ f : A →+* D.K, Continuous f ∧ ∀ x, f (algebraMap Ω A x) = e.hom x := by
    have le (x) : ‖e.hom x‖ ≤ 1 * ‖algebraMap Ω A x‖ := (e.isGauss.le_gaussNorm x).trans (by rw [one_mul, h.1])
    let := SeminormedRing.induced Ω A (algebraMap Ω A)
    have ui := (AddMonoidHomClass.isometry_of_norm (algebraMap Ω A) fun _ => rfl).isUniformInducing
    have uf := AddMonoidHomClass.uniformContinuous_of_bound e.hom 1 le
    exact ⟨IsDenseInducing.extendRingHom ui h.2 uf, (uniformContinuous_uniformly_extend ui h.2 uf).continuous,
      uniformly_extend_of_ind ui h.2 uf⟩
  let f' : A →ₐ[ℂ_[p]] D.K := ⟨f, fun c => (Genus.isTateField_padicAlgCl p).1.induction_on c
    (isClosed_eq (cont.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)) fun c => by
      rw [← IsScalarTower.algebraMap_apply _ _ A, IsScalarTower.algebraMap_apply _ Ω A]
      exact (hf _).trans (e.hom_algebraMap c)⟩
  refine ⟨f', cont, hf, fun w hw => ⟨fun zero => ?_, fun zero => zero ▸ map_zero f'⟩⟩
  let φ := Algebra.TensorProduct.lift (Algebra.ofId ℂ_[p] A) (IsScalarTower.toAlgHom (PadicAlgCl p) Ω A) fun _ _ => .all _ _
  have hφ (y) : φ (1 ⊗ₜ y) = algebraMap Ω A y := by simp [φ]
  obtain ⟨z, rfl⟩ := (span_le (p := φ.toLinearMap.range)).2 (Set.range_subset_iff.2 fun y => ⟨1 ⊗ₜ y, by exact hφ y⟩) hw
  have injective := injective_of_transcendental t (f'.comp φ) <| transcendental_iff_notMem_range.2 fun ⟨c, hc⟩ =>
    D.t_ne c (by rw [hc, ← e.hom_t, ← hf, ← hφ]; rfl)
  rw [(map_eq_zero_iff _ injective).1 zero, map_zero]

variable {Y} [Field F] [Algebra (PadicAlgCl p) F] [IsFunctionField (PadicAlgCl p) F] [Algebra F Y.E]
  [IsScalarTower (PadicAlgCl p) F Y.E] [IsGalois F Y.E] [Algebra F Ω] [IsScalarTower F Y.E Ω]
  [IsScalarTower (PadicAlgCl p) F Ω] [IsGalois F Ω] [IsAlgClosed Ω] [IsUltrametricDist A] [NormOneClass A]
  [MulSemiringAction Gal(Ω/F) A] [SMulDistribClass Gal(Ω/F) Ω A] [IsIsometricSMul Gal(Ω/F) A]
  [SMulCommClass Gal(Ω/F) ℂ_[p] A] {X : Cover p (PadicAlgCl p) F Y.E P} {M : OpenNormalSubgroup P} {β β' : P → ℂ_[p]} {w w' : A}

variable (Ω X M β w) in
structure IsImage : Prop where
  isCharacter : IsCharacter M.toSubgroup β
  smul_eq (γ : Gal(Ω/F)) : X.proj Ω γ ∈ M → γ • w = w
  hasImage : X.HasImage Ω M β w

theorem IsImage.smul (h : IsImage Ω X M β w) (c : ℂ_[p]) : IsImage Ω X M (c • β) (c • w) :=
  ⟨h.1.smul c, fun γ hγ => by rw [smul_comm, h.2 γ hγ], h.3.elim fun x hx => ⟨c • x, trivial, fun γ hγ => by
    rw [smul_comm, ← smul_sub, hx.2 γ hγ]
    simp only [Pi.smul_apply, smul_eq_mul]
    module⟩⟩

theorem IsImage.sub (h : IsImage Ω X M β w) (h' : IsImage Ω X M β' w') : IsImage Ω X M (β - β') (w - w') :=
  ⟨by simpa [sub_eq_add_neg] using h.1.add (h'.1.smul (-1)), fun γ hγ => by rw [smul_sub, h.2 γ hγ, h'.2 γ hγ],
    (IsCoboundary.add h.3 (h'.smul (-1)).3).congr fun γ _ => by
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      module⟩

theorem smul_embed (γ : Gal(Ω/F)) (y : Y.E) : γ • embed Ω A y = embed Ω A (X.proj Ω γ • y) := by
  simp only [embed, RingHom.comp_apply, proj_smul, conj_algebraMap]

theorem smul_eq_of_mem (hw : w ∈ span ℂ_[p] (embed Ω A '' X.forms M)) (u : F) (γ : Gal(Ω/F)) (hγ : X.proj Ω γ ∈ M) :
    γ • (embed Ω A (algebraMap F Y.E u) * w) = embed Ω A (algebraMap F Y.E u) * w := by
  rw [smul_mul', smul_embed (X := X), X.smul_algebraMap]
  refine congrArg _ (LinearMap.eqOn_span (f := DistribSMul.toLinearMap ℂ_[p] A γ) (g := .id) ?_ hw)
  rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
  exact (smul_embed γ y.1).trans (congrArg _ (X.mem_level.1 y.2 _ hγ))

variable (h : IsCompletion (PadicAlgCl p) (algebraMap F Ω X.t) A)
include h

theorem exists_isImage (hβ : IsCharacter M.toSubgroup β) :
    ∃ w ∈ span ℂ_[p] (Set.range (algebraMap Ω A)), IsImage Ω X M β w := by
  obtain ⟨n, e, b, w, dual, basis⟩ := X.exists_isHodgeTateBasis (Genus.isTateField_padicAlgCl p).1 h M
  have mem := basis.span_eq.le ((mem_span_range_iff_exists_fun ℂ_[p]).2 ⟨fun i => β (e i), rfl⟩)
  refine ⟨_, span_mono ?_ (apply_mem_span_image_of_mem_span (.mulLeft ℂ_[p] (embed Ω A (algebraMap F Y.E (X.t / X.r)))) mem),
    hβ, smul_eq_of_mem mem _, (basis.hasImage fun i => β (e i)).congr fun γ hγ => by rw [dual.eq_sum hβ _ hγ]; rfl⟩
  rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
  exact ⟨_, map_mul (algebraMap Ω A) _ _⟩

theorem isImage_zero_iff : IsImage Ω X M β (0 : A) ↔ β ∈ weightZero (localAut Y) M.toSubgroup := by
  obtain ⟨B, _, _, _, _, _, _, _, _, _, _, ⟨I⟩⟩ := X.exists_invariantPart ℂ_[p] Ω A
  obtain ⟨T⟩ := nonempty_equivariantTheory I h (Genus.isTateField_padicAlgCl p)
  rw [← T.hasRatio_zero_iff (isLocalAction Y)]
  constructor <;> rintro ⟨hβ, -, x, -, hx⟩
  · obtain ⟨y, -, hy⟩ := I.exists_coboundary (M := M) (c := (β · • 1)) (x := x) (by simp [hβ.map_one])
      fun γ hγ => by simpa using hx γ hγ
    exact ⟨hβ, by simp, y, trivial, fun γ hγ => by simpa using hy γ hγ⟩
  · exact ⟨hβ, by simp, I.i x, trivial, fun γ hγ => by simpa [I.i_smul] using congrArg I.i (hx _ hγ)⟩

theorem IsImage.eq_zero_iff (image : IsImage Ω X M β w) : w = 0 ↔ β ∈ weightZero (localAut Y) M.toSubgroup := by
  rw [← isImage_zero_iff h]
  refine ⟨fun zero => zero ▸ image, fun zero => ?_⟩
  obtain ⟨_, _, _, _, -, basis⟩ := X.exists_isHodgeTateBasis (Genus.isTateField_padicAlgCl p).1 h M
  obtain ⟨K, -, bound⟩ := basis.tate
  obtain ⟨x, -, hx⟩ := (zero.sub image).3
  exact eq_zero_of_norm_le_mul K fun δ hδ => bound w x δ hδ image.2 fun γ hγ => by simpa [hx γ hγ] using hδ.le

theorem IsImage.map (image : IsImage Ω X M β w) {e : D.Embedding (algebraMap F Ω X.t) X.roots} {κ : D.G → P}
    (hκ : IsKummerCocycle Y e κ) {f : A →ₐ[ℂ_[p]] D.K} (cont : Continuous f) (hf : ∀ x, f (algebraMap Ω A x) = e.hom x) :
    D.HasImage (fun g => algebraMap _ D.K (β (κ g))) (f w) := by
  obtain ⟨x, -, hx⟩ := image.3
  refine ⟨f x, eventually_inf_principal.2 ?_⟩
  filter_upwards [hκ, hκ.eventually_mem M.toOpenSubgroup] with g hg mem (res : D.res g = 1)
  rw [res, show Y.lift (1 : LocalGroup p).toRingEquiv = 1 from Y.lift_one] at hg
  let γ : Gal(Ω/F) := .ofRingEquiv (f := e.aut g) fun y => by
    rw [IsScalarTower.algebraMap_apply F Y.E Ω y, hg]
    exact congrArg _ (X.smul_algebraMap _ y)
  have proj : X.proj Ω γ = κ g := X.proj_eq hg
  have conj (x) : f (γ • x) = g • f x := h.2.induction_on x (isClosed_eq (cont.comp (continuous_const_smul γ))
    ((AddMonoidHomClass.isometry_of_norm (MulSemiringAction.toRingHom _ D.K g) (D.norm_smul g)).continuous.comp cont)) fun x => by
      rw [conj_algebraMap, hf, hf]
      exact e.hom_aut g x
  obtain ⟨a, ha, root⟩ := e.kummer_eq g res
  obtain rfl : X.roots.kummer (algebraMap F Ω X.t) γ = a := PadicInt.ext_of_toZModPow.1 fun n =>
    (IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω X.t) (NeZero.pos (p ^ n))).elim fun y hy =>
      X.roots.toZModPow_kummer (IsParameter.ne_zero (PadicAlgCl p) _) hy (root n y hy)
  rw [← proj] at mem
  refine ⟨by rw [← conj, image.2 γ mem], ?_⟩
  rw [← conj, ← map_sub, hx γ mem, map_sub, map_smul, map_smul, map_one, proj, ha, Algebra.algebraMap_eq_smul_one (β _)]
  rfl

variable [RiemannExistence] (tate : AxSenTate p) (hP : IsProSurfaceGroup p g P)
include tate hP

theorem exists_isSemiInvariant {y : Y.E} (hy : y ∈ X.forms M) :
    ∃ β, IsSemiInvariant (localAut Y) M.toSubgroup (fun σ => (cyclotomicValue σ)⁻¹) β ∧
      IsImage Ω X M β (embed Ω A (y * algebraMap F Y.E (X.t / X.r))) := by
  classical
  have hC := (Genus.isTateField_padicAlgCl p).1
  obtain ⟨β, image⟩ : ∃ β, IsImage Ω X M β (embed Ω A (y * algebraMap F Y.E (X.t / X.r))) := by
    obtain ⟨n, e, b, w, dual, basis⟩ := X.exists_isHodgeTateBasis hC h M
    have mem := subset_span (R := ℂ_[p]) (Set.mem_image_of_mem (embed Ω A) hy)
    obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun ℂ_[p]).1 (basis.span_eq.ge mem)
    rw [mul_comm, map_mul]
    exact ⟨_, .sum dual.2 c, smul_eq_of_mem mem _, hc ▸ basis.hasImage c⟩
  generalize y * algebraMap F Y.E (X.t / X.r) = u at image ⊢
  refine (HodgeTate.exists_weight_one Y hP tate image.1 ?_).elim fun b hb =>
    ⟨_, hb.2, by simpa only [sub_zero] using image.sub ((isImage_zero_iff h).2 hb.1)⟩
  filter_upwards [HodgeTate.isCharacter_translate Y image.1, (isLocalAction Y).2 {algebraMap F Y.E X.t, u}]
    with σ character ⟨α, e, lifts⟩
  obtain ⟨w, -, hw⟩ := exists_isImage h character
  obtain ⟨f, fix, -, eq⟩ := exists_map_image h hC image.3 hw.3 image.2 hw.2 lifts (by simp) (isExtension_act σ)
    fun γ _ _ => e ▸ HodgeTate.translate_apply Y σ γ
  exact (((hw.smul _).sub image).eq_zero_iff h).1 (sub_eq_zero.2 (eq.symm.trans (fix u (by simp))))

theorem nonempty_leaf_of_embeddings {r : ℕ} (e : Fin r → D.Embedding (algebraMap F Ω X.t) X.roots)
    (sidon : IsSidonFamily fun i => (e i).hom (algebraMap F Ω (X.t / X.r))) : Nonempty (Leaf Y r) := by
  have := IsScalarTower.to₁₃₄ (PadicAlgCl p) F Y.E Ω
  have := NormOneClass.nontrivial (G := A)
  choose κ hκ using fun i => exists_isKummerCocycle Y (e i)
  choose f cont hf zero using fun i => exists_algHom h (e i)
  have value (i x) : f i (embed Ω A (algebraMap F Y.E x)) = (e i).hom (algebraMap F Ω x) :=
    (hf i _).trans (by rw [← IsScalarTower.algebraMap_apply])
  obtain ⟨α₀, weight₀, image₀⟩ := exists_isSemiInvariant h tate hP (X.one_mem_forms (whole P))
  obtain ⟨α₁, weight₁, image₁⟩ := exists_isSemiInvariant h tate hP (X.t_mem_forms (whole P))
  exact ⟨{
    toGaussPointField := D, α₀, α₁, weight₀, weight₁, κ, q := _, isSidon := sidon, cocycle := exists_openSubgroup hκ
    ne_zero zero := by
      have := (map_eq_zero _).1 ((image₀.eq_zero_iff h).2 (zero ▸ zero_mem _))
      simp [IsParameter.ne_zero (PadicAlgCl p) X.t, X.pencil.ne_zero] at this
    exists_image i M β hβ := (exists_isImage h hβ).elim fun w hw =>
      ⟨_, hw.2.map h (hκ i) (cont i) (hf i), (zero i w hw.1).trans (hw.2.eq_zero_iff h)⟩
    image₀ i := by simpa only [one_mul, value] using image₀.map h (hκ i) (cont i) (hf i)
    image₁ i := by simpa only [map_mul, value, (e i).hom_t] using image₁.map h (hκ i) (cont i) (hf i) }⟩

omit h in
theorem nonempty_leaf_of_conjugates (gauss : GaussPointFieldExists₂ p) {r : ℕ}
    (sidon : ∀ (Ω : Type) [Field Ω] [Algebra (PadicAlgCl p) Ω] [Algebra F Ω] [IsScalarTower (PadicAlgCl p) F Ω] [IsAlgClosure F Ω],
      ∃ φ : Fin r → Ω ≃ₐ[PadicAlgCl p] Ω, (∀ i, φ i (algebraMap F Ω X.t) = algebraMap F Ω X.t) ∧
        IsSidonFamily fun i => φ i (algebraMap F Ω (X.t / X.r))) : Nonempty (Leaf Y r) := by
  let Ω := AlgebraicClosure Y.E
  have := charZero_of_injective_algebraMap (algebraMap (PadicAlgCl p) F).injective
  have : IsAlgClosure F Ω := .ofAlgebraic F Y.E _
  obtain ⟨φ, fix, sidon⟩ := sidon Ω
  have hC := (Genus.isTateField_padicAlgCl p).1
  obtain ⟨A, _, _, _, _, _, _, _, _, _, h⟩ := exists_completion (algebraMap F Ω X.t) hC
  obtain ⟨_, _, _, _⟩ := h.exists_action hC Gal(Ω/F) (·.commutes _)
  obtain ⟨D, ⟨e⟩⟩ := gauss Ω (algebraMap F Ω X.t) X.roots
  exact nonempty_leaf_of_embeddings h tate hP (fun i => conjugate e (φ i) (fix i)) fun i j k l eq =>
    sidon i j k l (e.hom.injective (by rw [map_add, map_add]; exact eq))

end Sheets

theorem nonempty_leaf [RiemannExistence] (tate : AxSenTate p) {P : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P)
    (Y : Curve p (PadicAlgCl p) P) (gauss : GaussPointFieldExists₂ p) (sidon : HasSidonPencil (PadicAlgCl p) Y.F) :
    Nonempty (Leaf Y (2 * g - 2)) := by
  obtain ⟨t, r, pencil, sidon⟩ := sidon
  exact Y.genus_eq hP ▸ Sheets.nonempty_leaf_of_conjugates (P := .of P) (Y := Y) (X := Y.toCover hP.1 pencil)
    tate hP gauss sidon

end MainClauses.AnabelianReciprocity.ProP.Two
