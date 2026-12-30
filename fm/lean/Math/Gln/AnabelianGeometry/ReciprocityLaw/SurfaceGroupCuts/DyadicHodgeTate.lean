import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.DyadicCharacters
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.ModelIntegral
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.TateInvariants

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
open Filter Topology Module Submodule TensorProduct Forms.Rigidity.MochizukiProPIsomorphism
open Forms.Rigidity (IsFunctionField genus)

theorem exists_finset_conj (k F Ω : Type) [Field k] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω]
    [Algebra F Ω] [IsScalarTower k F Ω] [IsFunctionField k F] : ∃ s : Finset Ω, ∀ (σ : k → k) (ε : Ω ≃+* Ω),
      (∀ c, ε (algebraMap k Ω c) = algebraMap k Ω (σ c)) → (∀ y ∈ s, ε y = y) →
      ∀ γ' : Gal(Ω/F), ∃ γ : Gal(Ω/F), ∀ x, ε (γ x) = γ' (ε x) := by
  classical
  have := ((Forms.Rigidity.isFunctionField_iff k F).1 ‹_›).1
  refine ⟨(Algebra.EssFiniteType.finset k F).image (algebraMap F Ω), fun σ ε const fix γ' => ?_⟩
  let γ : Gal(Ω/k) := .ofRingEquiv (f := ε.trans (γ'.toRingEquiv.trans ε.symm)) fun c =>
    ε.symm_apply_eq.2 (show γ' • ε _ = _ by rw [const, smul_algebraMap])
  have := Algebra.EssFiniteType.algHom_ext Ω (γ.toAlgHom.comp (IsScalarTower.toAlgHom k F Ω))
    (IsScalarTower.toAlgHom k F Ω) fun y hy => ε.symm_apply_eq.2 <|
      show γ' (ε (algebraMap F Ω y)) = ε (algebraMap F Ω y) by
        rw [fix _ (Finset.mem_image_of_mem _ hy), γ'.commutes]
  exact ⟨.ofRingEquiv (f := γ.toRingEquiv) (DFunLike.congr_fun this), fun x => ε.apply_symm_apply _⟩

variable {p : ℕ} [Fact p.Prime] {k C F Ω A : Type} [NormedField k] [NontriviallyNormedField C]
  [NormedAlgebra ℚ_[p] C] [Field F] [Field Ω] [Algebra k F] [Algebra k Ω] [Algebra F Ω] [IsScalarTower k F Ω]
  [NormedCommRing A] [NormedAlgebra C A] [Algebra Ω A] [Algebra F A] [IsScalarTower F Ω A]

section
variable [NormedAlgebra k C] [Algebra k A] [IsScalarTower k C A] [IsScalarTower k Ω A]

theorem span_range_le_span_basis {ι : Type} [IsScalarTower k F A] (e : Basis ι k F) :
    span C (Set.range (algebraMap F A)) ≤ span C (Set.range fun i => algebraMap F A (e i)) := by
  refine span_le.2 (Set.range_subset_iff.2 fun y => span_le_restrictScalars k C _ ?_)
  rw [Set.range_comp' (algebraMap F A)]
  exact apply_mem_span_image_of_mem_span (IsScalarTower.toAlgHom k F A).toLinearMap (e.mem_span y)

variable [IsUltrametricDist k] [IsAlgClosed k] [CharZero k] [CompleteSpace A] {t : Ω} [IsParameter k t]
  (h : IsCompletion k t A) (hC : DenseRange (algebraMap k C))
include h hC

theorem linearIndependent_algebraMap {ι : Type} {x : ι → F} (hx : LinearIndependent k x) :
    LinearIndependent C fun i => algebraMap F A (x i) := by
  simpa [← IsScalarTower.algebraMap_apply] using h.linearIndependent hC
    (hx.map_injOn (IsScalarTower.toAlgHom k F Ω).toLinearMap (algebraMap F Ω).injective.injOn)

theorem prod_ne_zero_of_mem_span {ι : Type} [Fintype ι] {w : ι → A}
    (mem : ∀ i, w i ∈ span C (Set.range (algebraMap F A))) (ne : ∀ i, w i ≠ 0) : ∏ i, w i ≠ 0 := by
  have := IsScalarTower.to₁₂₄ k F Ω A
  have : IsDomain (C ⊗[k] F) :=
    Schemes.Model.isDomain_tensorProduct (IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _) F
  let φ := Algebra.TensorProduct.lift (Algebra.ofId C A) (IsScalarTower.toAlgHom k F A) fun _ _ => .all _ _
  obtain ⟨_, e⟩ := Free.exists_basis k F
  have injective : Function.Injective φ :=
    LinearMap.injective_of_linearIndependent (f := φ.toLinearMap) (e.baseChange C).span_eq <| by
      simpa [Function.comp_def, φ] using linearIndependent_algebraMap h hC e.linearIndependent
  have le : span C (Set.range (algebraMap F A)) ≤ φ.toLinearMap.range :=
    span_le.2 (Set.range_subset_iff.2 fun y => ⟨1 ⊗ₜ y, by simp [φ]⟩)
  choose x hx using fun i => le (mem i)
  simp only [← hx, AlgHom.toLinearMap_apply, ← map_prod, map_ne_zero_iff φ injective] at ne ⊢
  exact Finset.prod_ne_zero_iff.2 fun i _ => ne i

end

variable [IsAlgClosed Ω] [MulSemiringAction Gal(Ω/F) A]

structure HasHodgeTateImage (R : Forms.Rigidity.MochizukiProPIsomorphism.RootSystem p k) (t : F) (β : Gal(Ω/F) → C) (w : A) :
    Prop where
  mem_span : w ∈ span C (Set.range (algebraMap F A))
  exists_eq : ∃ x : A, ∀ γ, γ • x - x = β γ • 1 - padic C (R.kummer (algebraMap F Ω t) γ) • w

variable [SMulDistribClass Gal(Ω/F) Ω A] {t r : F}

theorem HasHodgeTateImage.smul_eq [SMulCommClass Gal(Ω/F) C A] {R : Forms.Rigidity.MochizukiProPIsomorphism.RootSystem p k}
    {β : Gal(Ω/F) → C} {w : A} (h : HasHodgeTateImage R t β w) (γ : Gal(Ω/F)) : γ • w = w :=
  LinearMap.eqOn_span (f := DistribSMul.toLinearMap C A γ) (g := .id) (Set.forall_mem_range.2 fun y => by
    simp [IsScalarTower.algebraMap_apply F Ω A, conj_algebraMap]) h.mem_span

variable [CompleteSpace A] [IsUltrametricDist A] [NormOneClass A] [IsIsometricSMul Gal(Ω/F) A] [IsGalois F Ω]

section
variable [NormedAlgebra k C] [Algebra k A] [IsScalarTower k C A] [IsScalarTower k Ω A] [IsUltrametricDist k]
  [IsAlgClosed k] [CharZero k] [CompleteSpace C] [IsFunctionField k F]
  (h : IsCompletion k (algebraMap F Ω t) A) (hC : DenseRange (algebraMap k C)) (pencil : IsCanonicalPencil k t r)
include h hC pencil

theorem exists_hasHodgeTateImage {R : Forms.Rigidity.MochizukiProPIsomorphism.RootSystem p k} {f : ℕ → F} {β : Gal(Ω/F) → ℤ_[p]}
    (hf : R.Represents f β) : ∃ w, Tendsto (fun n => algebraMap F A (dlog k t r (f n))) atTop (𝓝 w) ∧
      HasHodgeTateImage R t (fun γ => padic C (β γ)) (algebraMap F A (t / r) * w) := by
  have := IsParameter.of_transcendental pencil.transcendental
  obtain ⟨w, hw, image⟩ := h.exists_tendsto_dlog C pencil hf
  obtain ⟨_, _, sides⟩ := h.exists_sides R pencil hC
  refine ⟨w, hw, span_mono ?_ (apply_mem_span_image_of_mem_span (.mulLeft C (algebraMap F A (t / r)))
    (sides f β w hf hw).1), image⟩
  rintro _ ⟨_, ⟨y, -, rfl⟩, rfl⟩
  exact ⟨t / r * y, map_mul ..⟩

theorem exists_hodgeTateImage_ne_zero [Forms.Rigidity.RiemannExistence] [SMulCommClass Gal(Ω/F) C A]
    (R : Forms.Rigidity.MochizukiProPIsomorphism.RootSystem p k) {S : Finset Gal(Ω/F)} (hS : S.card < genus k F) :
    ∃ (β : Gal(Ω/F) → C) (w : A), IsUnramifiedCharacter k β ∧ (∀ γ ∈ S, β γ = 0) ∧
      HasHodgeTateImage R t β w ∧ w ≠ 0 := by
  have := IsParameter.of_transcendental pencil.transcendental
  have : IsAlgClosure F Ω := ⟨‹_›, inferInstance⟩
  obtain ⟨e, β, hβ, dual⟩ := exists_dual_characters k F Ω p
  choose f hf using fun i => (hβ i).exists_represents R
  choose w hw image using fun i => exists_hasHodgeTateImage h hC pencil (hf i)
  obtain ⟨onto, -⟩ := h.hodgeTate pencil hC
    (Fintype.linearIndependent_iff.2 fun c hc i => by simpa [dual] using congrFun hc (e i)) hf hw
  let T := Fintype.linearCombination C w
  let E := Fintype.linearCombination C fun i (γ : S) => padic C (β i γ)
  have lower : genus k F ≤ finrank C T.range := by
    have : FiniteDimensional k (polar k t) := by rw [polar_eq_sections]; infer_instance
    have b := finBasisOfFinrankEq k (polar k t) pencil.finrank_polar
    have independent := b.linearIndependent.map' (polar k t).subtype (polar k t).ker_subtype
    have rank := (finrank_span_eq_card (linearIndependent_algebraMap h hC independent)).trans (Fintype.card_fin _)
    refine rank.ge.trans (finrank_mono ?_)
    rw [Fintype.range_linearCombination, onto]
    exact span_mono (Set.range_subset_iff.2 fun i => ⟨_, (b i).2, rfl⟩)
  obtain ⟨c, kill, ne⟩ : ∃ c ∈ E.ker, c ∉ T.ker := SetLike.not_le_iff_exists.1 fun le => by
    have : finrank C E.range ≤ S.card := by simpa using E.range.finrank_le
    linarith [finrank_mono le, T.finrank_range_add_finrank_ker, E.finrank_range_add_finrank_ker]
  choose x hx using fun i => (image i).exists_eq
  refine ⟨fun γ => ∑ i, c i * padic C (β i γ), ∑ i, c i • (algebraMap F A (t / r) * w i),
    ⟨continuous_finsetSum _ fun i _ => continuous_const.mul <|
      (AddMonoidHomClass.isometry_of_norm _ norm_padic).continuous.comp (hβ i).continuous,
      by simp [(hβ _).map_mul, mul_add, Finset.sum_add_distrib], fun w γ hγ => by simp [(hβ _).unramified w γ hγ]⟩,
    fun γ hγ => by simpa [E, Fintype.linearCombination_apply] using congrFun (LinearMap.mem_ker.1 kill) ⟨γ, hγ⟩,
    ⟨sum_mem fun i _ => smul_mem _ _ (image i).mem_span, ∑ i, c i • x i, fun γ => ?_⟩, ?_⟩
  · simp only [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm, ← smul_sub, hx]
    module
  · simp only [← mul_smul_comm, ← Finset.mul_sum]
    exact mt ((div_ne_zero (IsParameter.ne_zero k t) pencil.ne_zero).isUnit.map _).mul_right_eq_zero.1 ne

end

theorem HasHodgeTateImage.eq_zero [Algebra (PadicAlgCl p) F] [Algebra (PadicAlgCl p) Ω] [Algebra (PadicAlgCl p) A]
    [NormedAlgebra ℂ_[p] A] [IsScalarTower (PadicAlgCl p) F Ω] [IsScalarTower (PadicAlgCl p) ℂ_[p] A]
    [IsScalarTower (PadicAlgCl p) Ω A] [IsFunctionField (PadicAlgCl p) F] [IsParameter (PadicAlgCl p) t]
    [SMulCommClass Gal(Ω/F) ℂ_[p] A] {R : Forms.Rigidity.MochizukiProPIsomorphism.RootSystem p (PadicAlgCl p)}
    {β : Gal(Ω/F) → ℤ_[p]} {w : A} (image : HasHodgeTateImage R t (fun γ => padic ℂ_[p] (β γ)) w)
    (h : IsCompletion (PadicAlgCl p) (algebraMap F Ω t) A)
    (invariant : ∀ s : Finset Ω, ∀ᶠ σ : Gal(PadicAlgCl p/ℚ_[p]) in 𝓝 1, ∃ ε : Ω ≃+* Ω,
      (∀ c, ε (algebraMap _ Ω c) = algebraMap _ Ω (σ c)) ∧ (∀ y ∈ s, ε y = y) ∧
      ∀ γ γ' : Gal(Ω/F), (∀ x, ε (γ x) = γ' (ε x)) → β γ' = β γ) : w = 0 := by
  classical
  have := IsScalarTower.to₁₂₄ (PadicAlgCl p) F Ω A
  have hC : DenseRange (algebraMap (PadicAlgCl p) ℂ_[p]) := UniformSpace.Completion.denseRange_coe
  obtain ⟨ι, e⟩ := Free.exists_basis (PadicAlgCl p) F
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (span_range_le_span_basis e image.mem_span)
  obtain ⟨s, conj⟩ := exists_finset_conj (PadicAlgCl p) F Ω
  obtain ⟨G, hG⟩ := DeRham.eventually_nhds_one_iff.1 <|
    invariant (insert (algebraMap F Ω t) (s ∪ c.support.image fun i => algebraMap F Ω (e i)))
  simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image] at hG
  refine hc ▸ Finset.sum_eq_zero fun i hi =>
    smul_eq_zero_of_left (eq_zero_of_act_eq_cyclotomic_smul G fun σ hσ => ?_) _
  obtain ⟨ε, const, ⟨ht, hs, he⟩, invariant⟩ := hG σ hσ
  choose γ hγ using conj σ ε const hs
  obtain ⟨f, iso, hf⟩ := h.exists_extension (ε : Ω →+* Ω) σ.toRingEquiv (DeRham.Tate.norm_conj σ) const ht
  have smul (c : ℂ_[p]) (x : A) : f (c • x) = DeRham.act σ c • f x := by
    refine hC.induction_on c (isClosed_eq (iso.continuous.comp (continuous_id.smul continuous_const))
      ((DeRham.continuous_act σ).smul continuous_const)) fun c => ?_
    rw [show DeRham.act σ (algebraMap _ _ c) = algebraMap _ _ (σ c) from DeRham.act_coe σ c, algebraMap_smul,
      algebraMap_smul]
    simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply (PadicAlgCl p) Ω A, map_mul, hf, RingHom.coe_coe, const]
  have fconj (g) (x : A) : f (γ g • x) = g • f x := h.denseRange.induction_on x
    (isClosed_eq (iso.continuous.comp (continuous_const_smul _)) (iso.continuous.const_smul g)) fun x => by
      simp only [conj_algebraMap, hf, RingHom.coe_coe, AlgEquiv.smul_def, hγ]
  let a : ℤ_[p] := cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv
  obtain ⟨K, -, bound⟩ := h.tate ℂ_[p] R
  obtain ⟨x, hx⟩ := image.exists_eq
  have twist : f w - padic ℂ_[p] a • w = 0 := by
    refine eq_zero_of_norm_le_mul K fun δ hδ => bound _ (padic ℂ_[p] a • (x - f x)) δ hδ (fun g => ?_)
      fun g => (norm_le_zero_iff.2 ?_).trans hδ.le
    · rw [smul_sub, smul_comm, ← fconj, image.smul_eq, image.smul_eq]
    have h₁ := congrArg f (hx (γ g))
    have h₂ := hx g
    have h₃ (b : ℤ_[p]) : DeRham.act σ (padic ℂ_[p] b) = padic ℂ_[p] b := DeRham.act_algebraMap σ b
    have h₄ := R.kummer_conj (a := a) (γ := γ g) (γ' := g) (ε : Ω →+* Ω) (hγ g)
      (IsParameter.ne_zero (PadicAlgCl p) _) ((γ g).commutes t) ht
      fun n ζ hζ => (const ζ).trans (congrArg _ (cyclotomicCharacter.spec p σ.toRingEquiv ζ hζ))
    simp only [map_sub, fconj, smul, invariant _ _ (hγ g), h₃, h₄, map_one, smul_sub, smul_comm g (_ : ℂ_[p])] at h₁ h₂ ⊢
    simp only [Algebra.smul_def, map_mul] at h₁ h₂ ⊢
    linear_combination algebraMap ℂ_[p] A (padic ℂ_[p] a) * (h₂ - h₁)
  refine (sub_eq_zero.1 (linearIndependent_iff'.1 (linearIndependent_algebraMap h hC e.linearIndependent) _
    (fun i => DeRham.act σ (c i) - padic ℂ_[p] a * c i) ?_ i hi)).trans (Algebra.smul_def (a : ℚ_[p]) _).symm
  rw [← twist, ← hc, Finsupp.sum, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [smul, IsScalarTower.algebraMap_apply F Ω A, hf, RingHom.coe_coe, he hi, sub_smul, mul_smul]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Dyadic
