import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower

open IsLocalRing TensorProduct Function

universe u

variable {R S K F M N : Type u} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup K] [Module R K]
  [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}

variable (R M) in
def ProjectiveDimensionLE (n : ℕ) : Prop :=
  CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R M) n

namespace ProjectiveDimensionLE

theorem zero_iff : ProjectiveDimensionLE R M 0 ↔ Module.Projective R M :=
  ((IsProjective.iff_projective M).trans
    (CategoryTheory.projective_iff_hasProjectiveDimensionLE_zero _)).symm

theorem zero_iff_free [IsLocalRing R] [Module.Finite R M] :
    ProjectiveDimensionLE R M 0 ↔ Module.Free R M :=
  zero_iff.trans ⟨fun _ => Module.free_of_flat_of_isLocalRing, fun _ => inferInstance⟩

theorem succ_iff [Module.Projective R F] {f : K →ₗ[R] F} {g : F →ₗ[R] M} (hf : Injective f)
    (h : Exact f g) (hg : Surjective g) :
    ProjectiveDimensionLE R M (n + 1) ↔ ProjectiveDimensionLE R K n :=
  (ModuleCat.shortComplex_shortExact (ModuleCat.shortComplexOfCompEqZero f g h.linearMap_comp_eq_zero)
    h hf hg).hasProjectiveDimensionLT_X₃_iff n ((IsProjective.iff_projective F).1 ‹_›)

theorem succ_iff_ker [Module.Projective R F] {g : F →ₗ[R] M} (hg : Surjective g) :
    ProjectiveDimensionLE R M (n + 1) ↔ ProjectiveDimensionLE R (LinearMap.ker g) n :=
  succ_iff (Submodule.injective_subtype _) g.exact_subtype_ker_map hg

theorem of_retract (h : ProjectiveDimensionLE R M n) (i : N →ₗ[R] M) (r : M →ₗ[R] N)
    (hr : ∀ v, r (i v) = v) : ProjectiveDimensionLE R N n :=
  have : CategoryTheory.HasProjectiveDimensionLE (ModuleCat.of R M) n := h
  CategoryTheory.Retract.hasProjectiveDimensionLT (Y := ModuleCat.of R M)
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, by ext v; exact hr v⟩ _

theorem of_linearEquiv (h : ProjectiveDimensionLE R M n) (e : M ≃ₗ[R] N) :
    ProjectiveDimensionLE R N n :=
  h.of_retract e.symm.toLinearMap e.toLinearMap e.apply_symm_apply

variable (S) in
theorem baseChange [Module.Flat R S] (h : ProjectiveDimensionLE R M n) :
    ProjectiveDimensionLE S (S ⊗[R] M) n := by
  induction n generalizing M with
  | zero =>
    have := zero_iff.1 h
    exact zero_iff.2 inferInstance
  | succ n ih =>
    obtain ⟨g, hg⟩ : ∃ g : (M →₀ R) →ₗ[R] M, Surjective g :=
      ⟨_, Finsupp.linearCombination_id_surjective R M⟩
    exact (succ_iff (f := (LinearMap.ker g).subtype.baseChange S) (g := g.baseChange S)
      (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _))
      (lTensor_exact S g.exact_subtype_ker_map hg) (g.lTensor_surjective S hg)).2
        (ih ((succ_iff_ker hg).1 h))

variable [IsLocalRing R] [IsNoetherianRing R] [Module.Finite R M]

variable (S) in
theorem isStablyFree_baseChange [Module.Flat R S] [Module.Projective S (S ⊗[R] M)]
    (h : ProjectiveDimensionLE R M n) : Module.IsStablyFree S (S ⊗[R] M) := by
  induction n generalizing M with
  | zero =>
    have := zero_iff_free.1 h
    infer_instance
  | succ n ih =>
    obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin' R M
    have hex : Exact ((LinearMap.ker g).subtype.baseChange S) (g.baseChange S) :=
      lTensor_exact S g.exact_subtype_ker_map hg
    obtain ⟨s, hs⟩ := Module.projective_lifting_property (g.baseChange S) .id
      (g.lTensor_surjective S hg)
    obtain ⟨e, -⟩ := hex.splitSurjectiveEquiv
      (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)) ⟨s, hs⟩
    have : Module.Projective S (S ⊗[R] LinearMap.ker g) :=
      .of_split (e.symm.toLinearMap ∘ₗ .inl _ _ _) (.fst _ _ _ ∘ₗ e.toLinearMap)
        (LinearMap.ext fun _ => by simp)
    have := ih ((succ_iff_ker hg).1 h)
    obtain ⟨N, _, _, _, _, _⟩ := Module.IsStablyFree.exist_free_prod S (S ⊗[R] LinearMap.ker g)
    have : Module.Free S ((S ⊗[R] M) × (S ⊗[R] LinearMap.ker g) × N) :=
      .of_equiv ((e ≪≫ₗ .prodComm _ _ _).prodCongr (.refl S N) ≪≫ₗ .prodAssoc _ _ _ _)
    exact .of_free_prod _ _ ((S ⊗[R] LinearMap.ker g) × N)

theorem free_of_injective (h : ProjectiveDimensionLE R M n) {j : ResidueField R →ₗ[R] R}
    (hj : Injective j) : Module.Free R M := by
  induction n generalizing M with
  | zero => exact zero_iff_free.1 h
  | succ n ih =>
    obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin' R M
    have := ih ((succ_iff_ker hg).1 h)
    refine Module.free_of_lTensor_residueField_injective _ g hg g.exact_subtype_ker_map
      (.of_comp (f := j.rTensor _) ?_)
    rw [← LinearMap.coe_comp, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
    exact (Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)).comp
      (Module.Flat.rTensor_preserves_injective_linearMap _ hj)

theorem quotSMulTop_iff {x : R} (hx : x ∈ maximalIdeal R) (hR : IsSMulRegular R x)
    (hM : IsSMulRegular M x) :
    ProjectiveDimensionLE (R ⧸ Ideal.span {x}) (QuotSMulTop x M) n ↔ ProjectiveDimensionLE R M n := by
  induction n generalizing M with
  | zero =>
    have := Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top hx)
    have : IsLocalRing (R ⧸ Ideal.span {x}) := .of_surjective' _ Ideal.Quotient.mk_surjective
    have := Module.finitePresentation_of_finite R M
    have := Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x M)
    rw [zero_iff_free, zero_iff_free]
    exact Module.free_quotSMulTop_iff_free R M (maximalIdeal_le_jacobson _ hx) hM
  | succ n ih =>
    obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin' R M
    have hF : IsSMulRegular (Fin d → R) x := fun a b h => funext fun i => hR (congrFun h i)
    have hq : Surjective (algebraMap R (R ⧸ Ideal.span {x})) := Ideal.Quotient.mk_surjective
    have hi := QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last
      ((LinearMap.exact_zero_iff_injective R _).2 (Submodule.injective_subtype _))
      g.exact_subtype_ker_map hM
    rw [map_zero, LinearMap.exact_zero_iff_injective] at hi
    rw [succ_iff_ker hg, ← ih (hF.submodule (LinearMap.ker g) x)]
    exact succ_iff (f := (QuotSMulTop.map x (LinearMap.ker g).subtype).extendScalarsOfSurjective hq)
      (g := (QuotSMulTop.map x g).extendScalarsOfSurjective hq) hi
      (QuotSMulTop.map_exact x g.exact_subtype_ker_map hg) (QuotSMulTop.map_surjective x hg)

theorem map_maximalIdeal (h : ProjectiveDimensionLE R (maximalIdeal R) n) {x : R}
    (hx : x ∈ maximalIdeal R) (hx' : x ∉ maximalIdeal R ^ 2) (hR : IsSMulRegular R x) :
    ProjectiveDimensionLE (R ⧸ Ideal.span {x})
      ((maximalIdeal R).map (algebraMap R (R ⧸ Ideal.span {x}))) n := by
  have hq : Surjective (algebraMap R (R ⧸ Ideal.span {x})) := Ideal.Quotient.mk_surjective
  let y : maximalIdeal R := ⟨x, hx⟩
  let π := Algebra.idealMap (R ⧸ Ideal.span {x}) (maximalIdeal R)
  have hπ : Surjective π := fun z => by
    obtain ⟨a, ha, h⟩ := (Ideal.mem_map_iff_of_surjective _ hq).1 z.2
    exact ⟨⟨a, ha⟩, Subtype.ext h⟩
  have hy : π y = 0 := Subtype.ext (Ideal.Quotient.mk_singleton_self x)
  have comm (a : maximalIdeal R) : x • a = a.1 • y := Subtype.ext (mul_comm _ _)
  let r : QuotSMulTop x (maximalIdeal R) →ₗ[R] _ := Submodule.liftQ _ π <| by
    rintro _ ⟨a, -, rfl⟩
    change π (x • a) = 0
    rw [comm, map_smul, hy, smul_zero]
  obtain ⟨φ, hφ⟩ : ∃ φ : maximalIdeal R →ₗ[R] R ⧸ maximalIdeal R, φ y = 1 := by
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one (ResidueField R)
      (mt ((maximalIdeal R).toCotangent_eq_zero y).1 hx')
    exact ⟨(φ.restrictScalars R ∘ₗ (maximalIdeal R).toCotangent :), hφ⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : R ⧸ maximalIdeal R →ₗ[R] QuotSMulTop x (maximalIdeal R),
      ∀ a, ψ (Ideal.Quotient.mk _ a) = a • Submodule.Quotient.mk y :=
    ⟨Submodule.liftQ _ (.toSpanSingleton R _ (Submodule.Quotient.mk y)) fun a ha =>
      (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨a, ha⟩, trivial, comm _⟩, fun _ => rfl⟩
  let θ := Submodule.mkQ _ - ψ ∘ₗ φ
  have hθ : LinearMap.ker π ≤ LinearMap.ker θ := fun a ha => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1
      (Ideal.Quotient.eq_zero_iff_mem.1 (congrArg Subtype.val (LinearMap.mem_ker.1 ha)))
    obtain rfl : c • y = a := Subtype.ext hc
    refine Submodule.smul_mem _ _ ?_
    simpa [θ, sub_eq_zero, hφ] using (hψ 1).symm
  let i := Submodule.liftQ _ θ hθ ∘ₗ (π.quotKerEquivOfSurjective hπ).symm.toLinearMap
  refine ((quotSMulTop_iff hx hR (hR.submodule _ x)).2 h).of_retract (i.extendScalarsOfSurjective hq)
    (r.extendScalarsOfSurjective hq) (hπ.forall.2 fun a => ?_)
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (φ a)
  simp [i, θ, r, ← hc, hψ, hy]

end ProjectiveDimensionLE

end MainClauses.AnabelianReciprocity.Tower
