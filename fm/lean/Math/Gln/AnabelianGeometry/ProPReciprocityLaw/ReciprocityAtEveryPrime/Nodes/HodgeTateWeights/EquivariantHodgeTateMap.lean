import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.HodgeTateWeights.SerreMapDlogLimit

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights
open Filter Topology Submodule Descent Forms.Rigidity Forms.Rigidity.MochizukiProPIsomorphism
open scoped TensorProduct

variable {p g : ℕ} [Fact p.Prime]

namespace HodgeTate
variable {k C F E Ω A : Type} {P : ProfiniteGrp.{0}} [NormedField k] [NontriviallyNormedField C] [NormedAlgebra k C]
  [Field F] [Algebra k F] [NormedCommRing A] [NormedAlgebra C A] [Algebra k A] [Algebra F A] [IsScalarTower k C A]
  [IsScalarTower k F A]

variable (A) in
def extend : C ⊗[k] F →ₗ[C] A := (IsScalarTower.toAlgHom k F A).toLinearMap.liftBaseChange C

@[simp] theorem extend_tmul (c : C) (y : F) : extend A (c ⊗ₜ[k] y) = c • algebraMap F A y := rfl

variable (A) in
theorem exists_approximation (hC : DenseRange (algebraMap k C)) {Z : Submodule k F} {z} (hz : z ∈ Z.baseChange C) :
    ∃ ω : ℕ → Z, ∀ φ : F →ₗ[k] F, Tendsto (fun n => algebraMap F A (φ (ω n))) atTop (𝓝 (extend A (φ.baseChange C z))) := by
  obtain ⟨z, rfl⟩ := hz
  induction z with
  | tmul c y =>
    obtain ⟨x, mem, lim⟩ := mem_closure_iff_seq_limit.1 (hC c)
    choose a ha using mem
    exact ⟨(a · • y), fun φ => (lim.smul_const (algebraMap F A (φ y))).congr fun n => by
      simp [← ha, ← IsScalarTower.toAlgHom_apply k F A, -IsScalarTower.coe_toAlgHom']⟩
  | add _ _ x y => exact let ⟨a, ha⟩ := x; let ⟨b, hb⟩ := y; ⟨a + b, fun φ => by simpa using (ha φ).add (hb φ)⟩

variable [NormedAlgebra ℚ_[p] C] [IsAlgClosed k] [CharZero k] [IsFunctionField k F] [Field E] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [MulSemiringAction P E] (X : Cover p k F E P)

structure IsKummer (f : ℕ → F) (β : P → ℤ_[p]) : Prop where
  dvd_ord (n : ℕ) (v : Place k F) : (p : ℤ) ^ n ∣ v.ord (f n)
  exists_root (n : ℕ) : ∃ y : E, y ≠ 0 ∧ y ^ p ^ n = algebraMap F E (f n) ∧ ∀ x, x • y = X.roots.pow n (β x) • y

structure IsMap (T : (P → C) →ₗ[C] C ⊗[k] F) : Prop where
  mem (β) : T β ∈ (polar k X.t).baseChange C
  surjective {y} : y ∈ polar k X.t → ∃ β, IsCharacter ⊤ β ∧ T β = 1 ⊗ₜ y
  kernel_le {β} : IsCharacter ⊤ β → T β = 0 → β ∈ span C
    {b | IsCharacter ⊤ b ∧ ∃ s : Finset E, ∀ (σ : k ≃+* k) α, Lifts σ α s → IsInvariant p (whole P) σ α b}
  le_kernel {β} : IsCharacter ⊤ β → (∀ s : Finset E, ∃ s' : Finset k, ∀ σ : k ≃+* k, (∀ c ∈ s', σ c = c) →
    ∃ α, Lifts σ α s ∧ IsInvariant p (whole P) σ α β) → T β = 0
  kummer (γ : F ≃ₐ[k] F) {f β β'} : IsCharacter ⊤ β → IsCharacter ⊤ β' → IsKummer X f β → IsKummer X (γ ∘ f) β' →
    T (padic C ∘ β') = (differentialFormAction X.t X.r γ).baseChange C (T (padic C ∘ β))

variable [IsGalois F E] [IsUltrametricDist C]

theorem surjective_algebraMap : Function.Surjective (algebraMap F (X.level (whole P))) := fun y =>
  ((InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) y.1).2 fun σ =>
    (X.galois_smul σ y).symm.trans (X.mem_level.1 y.2 _ trivial)).imp fun _ => Subtype.ext

theorem forms_whole : X.forms (whole P) = algebraMap F E '' polar k X.t := by
  rw [Cover.forms, ← (surjective_algebraMap X).image_preimage (polar k (algebraMap F (X.level (whole P)) X.t) : Set _),
    Set.image_image]
  exact congrArg _ (Set.ext fun _ => map_mem_polar_iff (IsScalarTower.toAlgHom k F (X.level (whole P))))

theorem exists_isKummer {β : P → ℤ_[p]} (hβ : IsCharacter ⊤ β) : ∃ f, IsKummer X f β := by
  choose y f y0 pow dvd eigen using X.kummer (M := whole P) hβ
  let e := AlgEquiv.ofBijective (IsScalarTower.toAlgHom k F _) ⟨RingHom.injective _, surjective_algebraMap X⟩
  exact ⟨fun n => e.symm.toAlgHom (f n), fun n v => v.ord_map e.symm.toAlgHom _ ▸ (dvd n _).mul_left _,
    fun n => ⟨y n, y0 n, (pow n).trans (congrArg Subtype.val (e.apply_symm_apply (f n)).symm), (eigen n · trivial)⟩⟩

variable {X} in
theorem IsMap.equivariant {T : (P → C) →ₗ[C] C ⊗[k] F} (hT : IsMap X T) (γ : F ≃ₐ[k] F) (ε : E ≃ₐ[k] E) (α : MulAut P)
    {β : P → C} (continuous : Continuous α) (hγ : ∀ y, ε (algebraMap F E y) = algebraMap F E (γ y))
    (hα : ∀ x y, ε (x • y) = α x • ε y) (hβ : IsCharacter ⊤ β) : T β = (differentialFormAction X.t X.r γ).baseChange C (T (β ∘ α)) := by
  obtain ⟨e, b, dual⟩ := X.dualBasis (whole P)
  refine LinearMap.eqOn_span (g := (differentialFormAction X.t X.r γ).baseChange C ∘ₗ T ∘ₗ .funLeft C C α)
    (Set.forall_mem_range.2 fun i => ?_)
    ((mem_span_range_iff_exists_fun C).2 ⟨_, funext ((dual.padic C).eq_sum hβ · trivial)⟩)
  have character : IsCharacter ⊤ (b i ∘ α) := ⟨((continuousOn_univ.1 (dual.2 i).1).comp continuous).continuousOn,
    fun x _ y _ => by simpa using (dual.2 i).2 (α x) trivial (α y) trivial⟩
  obtain ⟨f, hf⟩ := exists_isKummer X character
  refine hT.kummer γ character (dual.2 i) hf ⟨fun n v => ((hf.1 n _).mul_left _).trans (v.ord_map γ.toAlgHom _).symm.dvd,
    fun n => (hf.2 n).imp' ε fun y ⟨y0, pow, eigen⟩ => ⟨by simpa, ?_, α.surjective.forall.2 fun x => ?_⟩⟩
  · rw [← map_pow, pow, hγ, Function.comp_apply]
  · rw [← hα, eigen, map_smul, Function.comp_apply]

variable [IsUltrametricDist k] [CompleteSpace C] [Field Ω] [Algebra k Ω] [Algebra E Ω] [Algebra F Ω] [IsScalarTower F E Ω]
  [IsScalarTower k F Ω] [IsGalois F Ω] [IsAlgClosed Ω] [CompleteSpace A] [IsUltrametricDist A] [NormOneClass A]
  [Algebra Ω A] [IsScalarTower k Ω A] [IsScalarTower F Ω A] [MulSemiringAction Gal(Ω/F) A]
  [SMulDistribClass Gal(Ω/F) Ω A] [IsIsometricSMul Gal(Ω/F) A] [SMulCommClass Gal(Ω/F) C A]

theorem smul_extend (γ : Gal(Ω/F)) (z : C ⊗[k] F) : γ • extend A z = extend A z := by
  induction z <;> simp_all [smul_comm γ (_ : C), IsCompletion.conj_level]

section
variable (h : IsCompletion k (algebraMap F Ω X.t) A) {f : ℕ → F} {z : C ⊗[k] F}
include h

theorem tendsto_dlog {β} (hf : IsKummer X f β)
    (image : X.HasImage Ω (whole P) (padic C ∘ β) (algebraMap F A (X.t / X.r) * extend A z)) :
    Tendsto (fun n => algebraMap F A (dlog k X.t X.r (f n))) atTop (𝓝 (extend A z)) := by
  have := IsScalarTower.to₁₃₄ k F E Ω
  have represents : X.roots.Represents f fun γ => β (X.proj Ω γ) := by
    refine ⟨hf.1, fun n γ => toZModPow_eq_iff.1 ?_⟩
    obtain ⟨y, y0, pow, eigen⟩ := hf.2 n
    have : algebraMap E Ω y ^ p ^ n = algebraMap F Ω (f n) := by rw [← map_pow, pow, ← IsScalarTower.algebraMap_apply]
    refine X.roots.toZModPow_kummer (by simp [← this, y0]) this ((X.proj_smul γ _).symm.trans ?_)
    rw [eigen]
    exact map_smul (IsScalarTower.toAlgHom k E Ω) _ _
  obtain ⟨w, lim, x, hx⟩ := h.exists_tendsto_dlog C X.pencil represents
  obtain ⟨x', -, hx'⟩ := image
  obtain ⟨K, -, tate⟩ := h.tate C X.roots
  convert lim
  refine ((div_ne_zero (IsParameter.ne_zero k X.t) X.pencil.ne_zero).isUnit.map (algebraMap F A)).mul_left_cancel <|
    sub_eq_zero.1 <| eq_zero_of_norm_le_mul K fun δ hδ => tate _ (x - x') δ hδ (fun γ => ?_) fun γ =>
      (norm_le_zero_iff.2 ?_).trans hδ.le
  · have := tendsto_nhds_unique ((lim.const_smul γ).congr fun _ => IsCompletion.conj_level γ _) lim
    simp only [smul_sub, smul_mul', this, smul_extend, IsCompletion.conj_level]
  · have := hx' γ trivial
    simp only [smul_sub, Function.comp_apply] at this ⊢
    linear_combination hx γ - this

theorem tendsto_dlog_differentialFormAction (hC : DenseRange (algebraMap k C)) (γ : F ≃ₐ[k] F)
    (hf : ∀ n (v : Place k F), (p : ℤ) ^ n ∣ v.ord (f n)) (hz : z ∈ (polar k X.t).baseChange C)
    (lim : Tendsto (fun n => algebraMap F A (dlog k X.t X.r (f n))) atTop (𝓝 (extend A z))) :
    Tendsto (fun n => algebraMap F A (dlog k X.t X.r (γ (f n)))) atTop
      (𝓝 (extend A ((differentialFormAction X.t X.r γ).baseChange C z))) := by
  obtain ⟨ω, hω⟩ := exists_approximation A hC hz
  have := Limit.isNull_dlog_sub_differentialFormAction (norm_prime_lt_one p k C) X.pencil hf γ (fun n => (ω n).2)
  simp only [Limit.IsNull, ← h.norm_level, ← tendsto_zero_iff_norm_tendsto_zero, map_sub] at this
  simpa using (this (by simpa using lim.sub (hω .id))).add (hω (differentialFormAction X.t X.r γ))

theorem exists_isMap_of_completion (field : IsTateField p (algebraMap k C)) : ∃ T : (P → C) →ₗ[C] C ⊗[k] F, IsMap X T := by
  have hC := field.1
  have base (y : F) : Cover.embed Ω A (algebraMap F E y) = algebraMap F A y := by
    simp only [Cover.embed, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have injective : Function.Injective (extend (k := k) (C := C) (F := F) A) := by
    obtain ⟨ι, b⟩ := Module.Free.exists_basis k F
    refine LinearMap.injective_of_linearIndependent (b.baseChange C).span_eq ?_
    simpa [Function.comp_def, ← IsScalarTower.algebraMap_apply] using h.linearIndependent hC
      (b.linearIndependent.map_injOn (IsScalarTower.toAlgHom k F Ω).toLinearMap (algebraMap F Ω).injective.injOn)
  obtain ⟨n, e, b, w, dual, basis⟩ := X.exists_isHodgeTateBasis hC h (whole P)
  have span_eq : span C (Set.range w) = ((polar k X.t).baseChange C).map (extend A) := by
    simp [basis.span_eq, forms_whole, baseChange_eq_span, map_span, Set.image_image, base]
  choose z mem hz using fun i => span_eq.le (subset_span ⟨i, rfl⟩)
  obtain ⟨T, mem, hT⟩ : ∃ T : (P → C) →ₗ[C] C ⊗[k] F, (∀ β, T β ∈ (polar k X.t).baseChange C) ∧
      ∀ β, extend A (T β) = ∑ i, β (e i) • w i :=
    ⟨Fintype.linearCombination C z ∘ₗ .funLeft C C e, fun β => sum_smul_mem (t := .univ) _ (β ∘ e) fun i _ => mem i,
      by simp [Fintype.linearCombination_apply, hz]⟩
  have sum {β : P → C} (hβ : IsCharacter ⊤ β) : ∑ i, β (e i) • b i = β := funext (dual.eq_sum hβ · trivial)
  have image {β : P → C} (hβ : IsCharacter ⊤ β) : X.HasImage Ω (whole P) β (algebraMap F A (X.t / X.r) * extend A (T β)) := by
    simpa only [sum hβ, base, hT] using basis.hasImage fun i => β (e i)
  refine ⟨T, mem, fun {y} hy => ?_, fun {β} hβ zero => ?_, fun {β} hβ invariant => injective ?_,
    fun γ f β β' hβ hβ' hf hf' => injective ?_⟩
  · obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun C).1 (span_eq.ge (mem_map_of_mem (tmul_mem_baseChange_of_mem 1 hy)))
    exact ⟨_, .sum dual.2 c, injective (by rw [hT, ← hc]; simp [dual.apply_eq])⟩
  · rw [← sum hβ]
    refine span_mono ?_ (apply_mem_span_image_of_mem_span (Fintype.linearCombination C b)
      (basis.kernel (fun i => β (e i)) (by rw [← hT, zero, map_zero])))
    rintro _ ⟨c, ⟨_, -, split⟩, rfl⟩
    exact ⟨.sum dual.2 c, X.isInvariant_of_splits hC h split⟩
  · rw [map_zero, ← ((div_ne_zero (IsParameter.ne_zero k X.t) X.pencil.ne_zero).isUnit.map (algebraMap F A)).mul_right_eq_zero]
    refine X.eq_zero_of_isInvariant h field (image hβ) ?_ (fun γ _ => by rw [smul_mul', smul_extend, IsCompletion.conj_level])
      invariant
    induction T β with
    | tmul c y => rw [extend_tmul, mul_smul_comm, ← map_mul]; exact smul_mem _ _ (subset_span ⟨_, base _⟩)
    | add _ _ x y => rw [map_add, mul_add]; exact add_mem x y
  · have lim {f β} (hβ : IsCharacter ⊤ β) (hf : IsKummer X f β) := tendsto_dlog X h hf <| image (β := padic C ∘ β)
      ⟨(AddMonoidHomClass.isometry_of_norm _ norm_padic).continuous.comp_continuousOn hβ.1,
        fun x hx y hy => by simp [hβ.2 x hx y hy]⟩
    exact tendsto_nhds_unique (lim hβ' hf') (tendsto_dlog_differentialFormAction X h hC γ hf.1 (mem _) (lim hβ hf))

end

theorem exists_isMap (field : IsTateField p (algebraMap k C)) : ∃ T : (P → C) →ₗ[C] C ⊗[k] F, IsMap X T := by
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have : IsAlgClosure F (AlgebraicClosure E) := .ofAlgebraic F E _
  obtain ⟨A, _, _, _, _, _, _, _, _, _, h⟩ := exists_completion (algebraMap F (AlgebraicClosure E) X.t) field.1
  obtain ⟨_, _, _, _⟩ := h.exists_action field.1 Gal(AlgebraicClosure E/F) (·.commutes _)
  let := ((algebraMap _ A).comp (algebraMap F (AlgebraicClosure E))).toAlgebra
  have : IsScalarTower F (AlgebraicClosure E) A := .of_algebraMap_eq' rfl
  have := IsScalarTower.to₁₂₄ k F (AlgebraicClosure E) A
  exact exists_isMap_of_completion X h field

end HodgeTate

open AnabelianReciprocityLaw.DeRham

theorem HodgeTate.exists_lifts {P : ProfiniteGrp.{0}} (Y : Curve p (PadicAlgCl p) P) {β : P → ℂ_[p]}
    (h : IsSemiInvariant (localAut Y) ⊤ 1 β) (s : Finset Y.E) :
    ∀ᶠ σ in globalGalois (PadicAlgCl p), ∃ α, Lifts σ α s ∧ IsInvariant p (whole P) σ α β := by
  have invariant := h.2
  rw [nhds_one_eq_comap_globalGalois, eventually_comap] at invariant
  filter_upwards [invariant, Y.eventually_mem_galois, (eventually_all_finset s).2 fun y _ => Y.eventually_lift_eq y]
    with σ invariant mem fix
  refine ⟨continuousAut _ (Y.continuous_aut σ), ⟨_, Y.lift_algebraMap _ mem, Y.lift_smul _, fix⟩, fun τ iso hτ x _ _ => ?_⟩
  let σ' : LocalGroup p := .ofRingEquiv (f := σ) fun c => (algebraMap _ ℂ_[p]).injective <| by
    rw [← hτ, ← IsScalarTower.algebraMap_apply, τ.commutes]
  have : ⇑τ = act σ' := UniformSpace.Completion.ext iso.continuous (continuous_act σ') fun z => (hτ z).trans (act_coe σ' z).symm
  rw [this, invariant σ' rfl x trivial]
  exact (one_mul _).symm

theorem nonempty_hodgeTateMap [RiemannExistence] {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [TotallyDisconnectedSpace P] (hP : IsProSurfaceGroup p g P) (Y : Curve p (PadicAlgCl p) P)
    {t r : Y.F} (pencil : IsCanonicalPencil (PadicAlgCl p) t r) : Nonempty (HodgeTateMap Y t r) := by
  obtain ⟨T, hT⟩ := HodgeTate.exists_isMap (Y.toCover hP.1 pencil) (Genus.isTateField_padicAlgCl p)
  refine ⟨T, fun _ => hT.mem _, hT.surjective, fun hβ => ⟨fun zero => span_mono ?_ (hT.kernel_le hβ zero),
    fun mem => (span_le (p := T.ker)).2 (fun b hb => ?_) mem⟩, hT.equivariant⟩
  · rintro b ⟨hb, s, hs⟩
    refine ⟨hb, ((isLocalAction (P := .of P) Y).2 s).mono fun σ ⟨α, e, lifts⟩ x _ => ?_⟩
    exact (hs _ α lifts _ (isExtension_act σ).1 (isExtension_act σ).2 x trivial trivial).symm.trans
      ((congrArg b (congrFun e x)).trans (one_mul _).symm)
  · exact hT.le_kernel hb.1 fun s => ProP.eventually_globalGalois.1 (HodgeTate.exists_lifts (P := .of P) Y hb s)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes.BothWeights
