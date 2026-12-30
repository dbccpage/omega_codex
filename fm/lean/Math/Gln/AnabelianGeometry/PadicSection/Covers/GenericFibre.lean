import Gln.AnabelianGeometry.ReciprocityLaw.Layers.RiemannExistenceFunctionFields
import Gln.AnabelianGeometry.PadicSection.Basic.Genus
import Gln.AnabelianGeometry.PadicSection.Basic.Order
import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannHurwitz

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ Forms Curve Module
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (IsUnif dx)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
open AnabelianReciprocityLaw.Layers.SectionRiemann
open scoped Pointwise IntermediateField

namespace GenericFibre

section Fields
variable {K K' E : Type} [Field K] [Field K'] [Field E] [Algebra K E] [Algebra K' E]

theorem finiteDimensional_of_toSubfield_eq {L : IntermediateField K E} {L' : IntermediateField K' E}
    [hL : FiniteDimensional L E] (h : L.toSubfield = L'.toSubfield) : FiniteDimensional L' E := by
  change FiniteDimensional L'.toSubfield E
  rwa [← h]

theorem isCurve_and_genus_eq [CharZero K] [CharZero K'] (hE : IsCurve K E)
    (h : (algebraMap K E).fieldRange = (algebraMap K' E).fieldRange) :
    IsCurve K' E ∧ genus K E = genus K' E := by
  obtain ⟨e, he⟩ : ∃ e : K ≃+* K', ∀ a, algebraMap K E a = algebraMap K' E (e a) :=
    ⟨(algebraMap K E).rangeRestrictFieldEquiv.trans
      ((RingEquiv.subfieldCongr h).trans (algebraMap K' E).rangeRestrictFieldEquiv.symm),
    fun a => congrArg Subtype.val ((algebraMap K' E).rangeRestrictFieldEquiv.apply_symm_apply
      ⟨_, h.le ⟨a, rfl⟩⟩).symm⟩
  let := e.toRingHom.toAlgebra
  have : IsScalarTower K K' E := .of_algebraMap_eq he
  have : Algebra.IsAlgebraic K K' := ⟨e.surjective.forall.2 isAlgebraic_algebraMap⟩
  constructor
  · obtain ⟨t, ht, _⟩ := hE.finite
    have ht' : K⟮t⟯.toSubfield = K'⟮t⟯.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, IntermediateField.adjoin_toSubfield,
        ← RingHom.coe_fieldRange, h, RingHom.coe_fieldRange]
    exact ⟨⟨t, ht.extendScalars K', finiteDimensional_of_toSubfield_eq ht'⟩,
      fun a ha => h.le (hE.const a (ha.restrictScalars K))⟩
  let := e.symm.toRingHom.toAlgebra
  have : IsScalarTower K' K E := .of_algebraMap_eq fun a => by
    simpa [RingHom.algebraMap_toAlgebra] using (he (e.symm a)).symm
  let m := KaehlerDifferential.map K K' E E
  let m' := KaehlerDifferential.map K' K E E
  have h₁ : m' ∘ₗ m = .id :=
    LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation _ _) (by simp [m, m'])
  have h₂ : m ∘ₗ m' = .id :=
    LinearMap.ext_on_range (KaehlerDifferential.span_range_derivation _ _) (by simp [m, m'])
  refine rank_eq_of_equiv_equiv (M := regular K E) (M₁ := regular K' E) e
    { toFun ω := ⟨m ω, Basic.map_mem_regular K' E ω.2⟩
      invFun ω := ⟨m' ω, Basic.map_mem_regular K E ω.2⟩
      left_inv ω := Subtype.ext congr($h₁ ω.1)
      right_inv ω := Subtype.ext congr($h₂ ω.1)
      map_add' _ _ := Subtype.ext (map_add m _ _) } e.bijective fun a ω => Subtype.ext ?_
  change m (a • ω.1) = e a • m ω
  rw [← algebraMap_smul E a, map_smul, he, algebraMap_smul]

theorem isCurve_of_essFiniteType {F : Type} [Field F] [Algebra K F] [Algebra F E] [IsScalarTower K F E]
    [Algebra.IsAlgebraic F E] [Algebra K K'] [IsScalarTower K K' E] [Algebra.IsAlgebraic K K']
    [IsAlgClosed K'] [Algebra.EssFiniteType K' E] (hF : IsCurve K F) : IsCurve K' E := by
  refine ⟨?_, fun a ha => minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible ha.isIntegral))⟩
  obtain ⟨t, ht⟩ : ∃ t : E, Transcendental K t := let ⟨t, ht, _⟩ := hF.finite
    ⟨_, (transcendental_algebraMap_iff (algebraMap F E).injective).2 ht⟩
  have := hF.isAlgebraic_adjoin ht
  have h : K⟮t⟯ ≤ K'⟮t⟯.restrictScalars K :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self K' t)
  let : Algebra K⟮t⟯ K'⟮t⟯ := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower K⟮t⟯ K'⟮t⟯ E := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic K'⟮t⟯ E := .tower_top (K := K⟮t⟯) _
  have := Algebra.EssFiniteType.of_comp K' K'⟮t⟯ E
  exact ⟨t, ht.extendScalars K', Algebra.finite_of_essFiniteType_of_isAlgebraic⟩

variable (K E) in
theorem genus_eq_gen [CharZero K] [IsAlgClosed K] [Algebra (RatFunc K) E]
    [FiniteDimensional (RatFunc K) E] [IsScalarTower K (RatFunc K) E] : genus K E = gen K E := by
  have := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.rr (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv K E)).2.1
  have : FiniteDimensional K (regular K E) := .of_injective
    (((dx K E).liftKaehlerDifferential.restrictScalars K).restrict
      (q := .span K (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.WW (0 : AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.Dv K E)))
      fun ω h => Submodule.subset_span ((mem_regular_iff ω).1 h))
    fun _ _ h => Subtype.ext ((bijective_lift_dx K E).1 (congrArg Subtype.val h))
  rw [gen_eq_finrank_regular, finrank_eq_rank, genus]

theorem genus_le_of_linearIndependent {F : Type} [Field F] [Algebra K F] [Algebra F E]
    [IsScalarTower K F E] [Algebra.IsAlgebraic F E] [Algebra K K'] [IsScalarTower K K' E]
    [Algebra.IsAlgebraic K K'] [CharZero K] [CharZero K'] (hF : IsCurve K F) (hE : IsCurve K' E)
    (h : ∀ (ι : Type) (f : ι → F), LinearIndependent K f → LinearIndependent K' (algebraMap F E ∘ f)) :
    genus K F ≤ genus K' E := by
  obtain ⟨t, ht, _⟩ := hF.finite
  have ht' : Transcendental K' (algebraMap F E t) :=
    ((transcendental_algebraMap_iff (algebraMap F E).injective).2 ht).extendScalars _
  have := hE.isAlgebraic_adjoin ht'
  obtain ⟨e, he⟩ := Basic.exists_linearEquiv_kaehlerDifferential ht
  obtain ⟨e', he'⟩ := Basic.exists_linearEquiv_kaehlerDifferential ht'
  have key (a : F) : KaehlerDifferential.map K K' F E (e a) = e' (algebraMap F E a) := by
    rw [show e a = a • e 1 by rw [← map_smul, smul_eq_mul, mul_one], he, map_smul,
      KaehlerDifferential.map_D, ← he', ← algebraMap_smul E, ← map_smul, smul_eq_mul, mul_one]
  obtain ⟨ι, b⟩ := Module.Free.exists_basis (R := K) (M := regular K F)
  have h₁ : LinearIndependent K fun i => e.symm (b i) :=
    (b.linearIndependent.map' _ (regular K F).ker_subtype).map'
      (e.symm.restrictScalars K).toLinearMap (LinearEquiv.ker _)
  have h₂ : LinearIndependent K' fun i => e' (algebraMap F E (e.symm (b i))) :=
    (h _ _ h₁).map' (e'.restrictScalars K').toLinearMap (LinearEquiv.ker _)
  simp only [← key, e.apply_symm_apply] at h₂
  have h₃ : LinearIndependent K' fun i => (⟨_, Basic.map_mem_regular K' E (b i).2⟩ : regular K' E) :=
    .of_comp (regular K' E).subtype h₂
  rw [genus, genus, ← b.mk_eq_rank'']
  exact h₃.cardinal_le_rank

theorem mem_of_smul_mem_regular [CharZero K] [IsAlgClosed K] (hE : IsCurve K E)
    {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place K E} {π f : E} (hπ : IsUnif V π)
    (h : f • KaehlerDifferential.D K E π ∈ regular K E) : f ∈ V.1 := by
  obtain ⟨_, _, _⟩ := exists_algebra_ratFunc hE
  simp only [regular, Submodule.mem_iInf] at h
  have := (mem_span_iff_differentialOrder_nonneg V _).1 (h _ ⟨V.2.2, V.2.1⟩)
  rwa [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ordw_eq_ord_div_dx_uniformizer V hπ, ← AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.mem_iff_ord, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul,
    mul_div_cancel_right₀ _ (AbsoluteGrothendieck.ResiduesAndForms.C.Res.dx_ne_zero_of_uniformiser V hπ)] at this

theorem exists_genus_eq [CharZero K] [IsAlgClosed K] (hE : IsCurve K E) :
    ∃ g : ℕ, genus K E = g ∧ ProPGrothendieck.IsFunctionFieldOfGenus K E g :=
  let ⟨i₁, i₂, i₃⟩ := exists_algebra_ratFunc hE
  ⟨_, genus_eq_gen K E, i₁, i₂, i₃, rfl⟩

theorem genus_sub_one [CharZero K] [IsAlgClosed K] {F : Type} [Field F] [Algebra K F] (i : F →ₐ[K] E)
    (hF : IsCurve K F) (hE : IsCurve K E) {g g' n : ℕ} (hg : genus K F = g) (hg' : genus K E = g')
    (hn : (letI := i.toRingHom.toAlgebra; finrank F E) = n) (h0 : n ≠ 0)
    (h : ∀ (V' : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place K E) (V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place K F) t,
      V'.1.comap i.toRingHom = V.1 → IsUnif V t → IsUnif V' (i t)) : (g' : ℤ) - 1 = n * (g - 1) := by
  obtain ⟨_, _, _⟩ := exists_algebra_ratFunc hF
  obtain ⟨_, _, _⟩ := exists_algebra_ratFunc hE
  rw [genus_eq_gen, Nat.cast_inj] at hg hg'
  let := i.toRingHom.toAlgebra
  have : IsScalarTower K F E := .of_algHom i
  have : FiniteDimensional F E := .of_finrank_pos (hn ▸ Nat.pos_of_ne_zero h0)
  have := (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.rh (k := K) (F := F) E (fun _ => 1) fun V' V t hV ht =>
    (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_unif V' (h V' V t hV ht)).symm).2
  simp only [sub_self, finsum_zero, hg, hg', hn] at this
  linarith

theorem eq_zero_of_forall_sum_mul_apply [IsGalois K E] {ι : Type} {b : ι → E}
    (hb : LinearIndependent K b) (s : Finset ι) (u : ι → E)
    (h : ∀ σ : E ≃ₐ[K] E, ∑ i ∈ s, b i * σ (u i) = 0) : ∀ i ∈ s, u i = 0 := by
  classical
  induction s using Finset.strongInduction generalizing u with | _ s ih =>
  intro j hj
  by_contra h0
  have h' (σ : E ≃ₐ[K] E) : ∑ i ∈ s, b i * σ (u i / u j) = 0 := by
    simp only [map_div₀, ← mul_div_assoc, ← Finset.sum_div, h, zero_div]
  have hfix (i) (hi : i ∈ s) : ∃ c, algebraMap K E c = u i / u j := by
    refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun τ => ?_
    obtain rfl | hij := eq_or_ne i j
    · rw [div_self h0, map_one]
    refine sub_eq_zero.1 (ih _ (Finset.erase_ssubset hj) (fun i => τ (u i / u j) - u i / u j)
      (fun σ => ?_) i (Finset.mem_erase.2 ⟨hij, hi⟩))
    rw [Finset.sum_erase _ (by simp [div_self h0])]
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib, ← AlgEquiv.mul_apply, h', sub_self]
  choose! c hc using hfix
  have := linearIndependent_iff'.1 hb s c ((Finset.sum_congr rfl fun i hi => by
    rw [Algebra.smul_def, hc i hi, mul_comm, AlgEquiv.one_apply]).trans (h' 1)) j hj
  simpa [this, div_self h0] using hc j hj

theorem mem_of_forall_sum_apply_smul [IsGalois K E] {ι V : Type} [AddCommGroup V] [Module E V]
    {b : ι → E} (hb : LinearIndependent K b) (N : Submodule E V) (s : Finset ι) (u : ι → V)
    (h : ∀ σ : E ≃ₐ[K] E, ∑ i ∈ s, σ (b i) • u i ∈ N) {i : ι} (hi : i ∈ s) : u i ∈ N := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N _).1 fun φ hφ => ?_
  refine eq_zero_of_forall_sum_mul_apply hb s (fun i => φ (u i)) (fun σ => ?_) i hi
  simpa using congrArg σ ((N.mem_dualAnnihilator φ).1 hφ _ (h σ.symm))

theorem valuation_comap_le_iff (w : ValuationSubring E) (a b : K) :
    (w.comap (algebraMap K E)).valuation a ≤ (w.comap (algebraMap K E)).valuation b ↔
      w.valuation (algebraMap K E a) ≤ w.valuation (algebraMap K E b) :=
  (Valuation.isEquiv_iff_val_le_one (v' := w.valuation.comap (algebraMap K E))).2
    (by simp [ValuationSubring.valuation_le_one_iff]) a b

end Fields

variable {p : ℕ} [Fact p.Prime] {X : Curve p}

scoped instance isAlgClosed_constants : IsAlgClosed X.constants := IsAlgClosure.isAlgClosed X.k

theorem isPlace_constants_iff {w : ValuationSubring X.Ω} : IsPlace X.constants w ↔ IsPlace X.k w :=
  ⟨fun h => ⟨h.ne, fun a => h.mem (algebraMap X.k _ a)⟩,
    fun h => ⟨h.ne, fun a => h.mem_of_isAlgebraic (mem_algebraicClosure_iff.1 a.2)⟩⟩

section Places
variable {M : Type} [Field M] [Algebra X.F M] [Algebra M X.Ω] [IsScalarTower X.F M X.Ω]
  [Algebra X.constants M]

theorem isUnif_iff (hM : ∀ f : M, algebraMap M X.Ω f ∈ X.universalCover) {w : ValuationSubring X.Ω}
    (hw : IsPlace X.k w) {V : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place X.constants M}
    (hV : w.comap (algebraMap M X.Ω) = V.1) (t : M) :
    IsUnif V t ↔ X.HasOrder w (algebraMap M X.Ω t) 1 := by
  obtain ⟨_, hV'⟩ := V
  obtain rfl : _ = _ := hV
  have hlt (a : M) : (w.comap (algebraMap M X.Ω)).valuation a < 1 ↔
      algebraMap M X.Ω a ∈ w.nonunits := by
    simpa [w.mem_nonunits_iff] using (valuation_comap_le_iff w 1 a).not
  have hord {a : M} (h : a ≠ 0) := exists_hasOrder hw (hM a) ((map_ne_zero _).2 h)
  simp only [IsUnif, hlt, valuation_comap_le_iff]
  constructor
  · rintro ⟨h0, h1, h⟩
    obtain ⟨m, hm⟩ := hord h0
    obtain ⟨_, hπ, ho⟩ := exists_uniformizer hw
    obtain ⟨π, rfl⟩ := IntermediateField.mem_bot.1 hπ
    rw [IsScalarTower.algebraMap_apply X.F M X.Ω] at ho
    have := (ho.le_iff hm hw).1 (h _ ((ho.mem_nonunits_iff hw).2 one_pos))
    rwa [← this.antisymm ((hm.mem_nonunits_iff hw).1 h1)]
  · refine fun h => ⟨(map_ne_zero _).1 (h.ne_zero hw), (h.mem_nonunits_iff hw).2 one_pos,
      fun a ha => ?_⟩
    obtain rfl | h0 := eq_or_ne a 0
    · simp
    obtain ⟨m, hm⟩ := hord h0
    exact (hm.le_iff h hw).2 ((hm.mem_nonunits_iff hw).1 ha)

variable [IsScalarTower X.constants M X.Ω]

theorem isPlace_comap (w : ValuationSubring X.Ω) :
    IsPlace X.constants (w.comap (algebraMap M X.Ω)) ↔ IsPlace X.k w :=
  have : Algebra.IsAlgebraic M X.Ω := .tower_top (K := X.F) M
  (isPlace_comap_iff w).trans isPlace_constants_iff

end Places

theorem exists_sum_eq_of_mem_geometric {ι : Type} (b : Basis ι X.k X.constants) {f : X.Ω}
    (hf : f ∈ X.geometric) :
    ∃ (s : Finset ι) (u : ι → X.F), ∑ i ∈ s, (b i).1 * algebraMap X.F X.Ω (u i) = f := by
  have hle : X.geometric ≤ .adjoin X.F X.constants.toSubmonoid :=
    IntermediateField.adjoin.mono _ _ _ fun a => mem_algebraicClosure_iff.2
  have h : f ∈ (IntermediateField.adjoin X.F (X.constants.toSubmonoid : Set X.Ω)).toSubalgebra :=
    hle hf
  rw [IntermediateField.adjoin_toSubalgebra, ← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span,
    Submonoid.closure_eq] at h
  replace h : f ∈ Submodule.span X.F (Set.range fun i => (b i).1) := by
    refine Submodule.span_le.2 (fun a ha => Submodule.span_subset_span X.k _ _ ?_) h
    have := Submodule.apply_mem_span_image_of_mem_span X.constants.val.toLinearMap
      (b.mem_span ⟨a, ha⟩)
    rwa [← Set.range_comp] at this
  obtain ⟨u, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h
  exact ⟨u.support, u, Finset.sum_congr rfl fun i _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm⟩

variable (X) in
theorem linearDisjoint_constants : X.constants.LinearDisjoint X.F := by
  let b := Basis.ofVectorSpace X.k X.constants
  refine .of_basis_left b (linearIndependent_iff'.2 fun s u h i hi =>
    (map_eq_zero (algebraMap X.F X.Ω)).1 ?_)
  refine mem_of_forall_sum_apply_smul b.linearIndependent ⊥ s (fun i => algebraMap X.F X.Ω (u i))
    (X.restrictConstants_surjective.forall.2 fun σ => ?_) hi
  simpa [Algebra.smul_def, mul_comm] using congrArg σ h

section Constants
variable {M : Type} [Field M] [Algebra X.F M] [Algebra M X.Ω] [IsScalarTower X.F M X.Ω]
  [Algebra X.constants M] [IsScalarTower X.constants M X.Ω] [Algebra X.k M] [IsScalarTower X.k X.F M]
  [IsScalarTower X.k X.constants M] (hC : IsCurve X.constants M)
include hC

theorem le_genus : genus X.k X.F ≤ genus X.constants M := by
  have : Algebra.IsAlgebraic X.F M := .tower_bot X.F M X.Ω
  refine genus_le_of_linearIndependent X.isCurve hC fun _ f h => ?_
  have := (linearDisjoint_constants X).linearIndependent_right' h
  rw [IsScalarTower.algebraMap_eq X.F M X.Ω] at this
  exact .of_comp (IsScalarTower.toAlgHom X.constants M X.Ω).toLinearMap this

theorem genus_le_of_mem_geometric (hM : ∀ f : M, algebraMap M X.Ω f ∈ X.geometric) :
    genus X.constants M ≤ genus X.k X.F := by
  have hF (a : X.F) := (IsScalarTower.algebraMap_apply X.F M X.Ω a).symm
  have hK (a : X.constants) : algebraMap M X.Ω (algebraMap _ M a) = a :=
    (IsScalarTower.algebraMap_apply _ M X.Ω a).symm
  let m := KaehlerDifferential.map X.k X.constants X.F M
  have hm (a t : X.F) : m (a • KaehlerDifferential.D X.k X.F t) =
      algebraMap X.F M a • KaehlerDifferential.D X.constants M (algebraMap X.F M t) := by
    rw [map_smul, KaehlerDifferential.map_D, algebraMap_smul]
  let β := Basis.ofVectorSpace X.k (regular X.k X.F)
  suffices h : regular X.constants M ≤ .span X.constants (Set.range fun j => m (β j)) from
    (Submodule.rank_mono h).trans ((rank_span_le _).trans (Cardinal.mk_range_le.trans β.mk_eq_rank''.le))
  intro ω hω
  obtain ⟨t, ht, -⟩ := X.isCurve.finite
  have ht' : Transcendental X.constants (algebraMap X.F M t) :=
    ((transcendental_algebraMap_iff (algebraMap X.F M).injective).2 ht).extendScalars _
  have := hC.isAlgebraic_adjoin ht'
  obtain ⟨e, he⟩ := Basic.exists_linearEquiv_kaehlerDifferential ht'
  obtain ⟨f, rfl⟩ : ∃ f : M, f • KaehlerDifferential.D X.constants M (algebraMap X.F M t) = ω :=
    ⟨e.symm ω, by rw [← he, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]⟩
  let b := Basis.ofVectorSpace X.k X.constants
  obtain ⟨s, u, hu⟩ := exists_sum_eq_of_mem_geometric b (hM f)
  have hreg (i) (hi : i ∈ s) : u i • KaehlerDifferential.D X.k X.F t ∈ regular X.k X.F := by
    simp only [regular, Submodule.mem_iInf]
    intro w₀ hw
    obtain ⟨w, rfl⟩ := exists_comap_eq (E := X.Ω) w₀
    rw [isPlace_comap_iff] at hw
    obtain ⟨_, hπ, ho⟩ := exists_uniformizer hw
    obtain ⟨π, rfl⟩ := IntermediateField.mem_bot.1 hπ
    have hπ' : Transcendental X.k π := fun h =>
      one_ne_zero (ho.unique (hasOrder_of_isAlgebraic hw h.algebraMap (ho.ne_zero hw)) hw)
    have := X.isCurve.isAlgebraic_adjoin hπ'
    obtain ⟨e, he⟩ := Basic.exists_linearEquiv_kaehlerDifferential hπ'
    obtain ⟨h, hh⟩ : ∃ h : X.F,
        h • KaehlerDifferential.D X.k X.F π = KaehlerDifferential.D X.k X.F t :=
      ⟨e.symm _, by rw [← he, ← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]⟩
    refine Submodule.subset_span
      ⟨u i * h, ?_, π, (ho.mem_iff hw).2 zero_le_one, by rw [mul_smul, hh]⟩
    refine mem_of_forall_sum_apply_smul b.linearIndependent
      ⟨w.toAddSubmonoid, fun c _ hx => w.mul_mem _ _ ((isPlace_constants_iff.2 hw).mem c) hx⟩ s
      (fun i => algebraMap X.F X.Ω (u i * h)) (X.restrictConstants_surjective.forall.2 fun σ => ?_) hi
    have hw' := (isPlace_smul_iff σ⁻¹).2 hw
    have h₁ : algebraMap M X.Ω (f * algebraMap X.F M h) ∈ σ⁻¹ • w :=
      mem_of_smul_mem_regular hC (V := placeEquiv ⟨_, (isPlace_comap (M := M) _).2 hw'⟩)
        ((isUnif_iff (fun f => X.geometric_le_universalCover (hM f)) hw' rfl (algebraMap X.F M π)).2
          (by rwa [hF, ← σ⁻¹.commutes, hasOrder_smul_iff]))
        (by rwa [mul_smul, ← hm, hh, KaehlerDifferential.map_D])
    rw [← apply_mem_smul (σ := σ), smul_inv_smul, map_mul, ← hu, hF, Finset.sum_mul, map_sum] at h₁
    change ∑ i ∈ s, (X.restrictConstants σ (b i)).1 * _ ∈ w
    simpa only [coe_restrictConstants, map_mul, σ.commutes, mul_assoc] using h₁
  obtain rfl : ∑ i ∈ s, algebraMap _ M (b i) * algebraMap X.F M (u i) = f :=
    (algebraMap M X.Ω).injective (by simp only [map_sum, map_mul, hF, hK, hu])
  rw [Finset.sum_smul]
  refine sum_mem fun i hi => ?_
  rw [mul_smul, ← hm, algebraMap_smul]
  refine Submodule.smul_mem _ _ (Submodule.span_subset_span X.k _ _ ?_)
  have := Submodule.apply_mem_span_image_of_mem_span
    (m.restrictScalars X.k ∘ₗ (regular X.k X.F).subtype) (β.mem_span ⟨_, hreg i hi⟩)
  rwa [← Set.range_comp] at this

end Constants

variable (Y : X.Cover)

theorem mem_sup_geometric {a : X.Ω} (h : IsAlgebraic X.k a) : a ∈ Y ⊔ X.geometric :=
  (le_sup_right : X.geometric ≤ Y ⊔ X.geometric) (mem_geometric_of_isAlgebraic h)

scoped instance algebraConstants : Algebra X.constants ↥(Y ⊔ X.geometric) :=
  ((algebraMap X.constants X.Ω).codRestrict (Y ⊔ X.geometric) fun a =>
    mem_sup_geometric Y (mem_algebraicClosure_iff.1 a.2)).toAlgebra

scoped instance towerConstants : IsScalarTower X.constants ↥(Y ⊔ X.geometric) X.Ω :=
  .of_algebraMap_eq' rfl

scoped instance towerBase : IsScalarTower X.k X.constants ↥(Y ⊔ X.geometric) :=
  .of_algebraMap_eq' rfl

theorem mem_fieldRange_constants (f : ↥(Y ⊔ X.geometric)) :
    f ∈ (algebraMap X.constants ↥(Y ⊔ X.geometric)).fieldRange ↔ IsAlgebraic X.k f.1 :=
  ⟨fun ⟨a, h⟩ => h ▸ mem_algebraicClosure_iff.1 a.2, fun h => ⟨⟨f, mem_algebraicClosure_iff.2 h⟩, rfl⟩⟩

variable [FiniteDimensional X.F Y]

theorem essFiniteType_sup_geometric : Algebra.EssFiniteType X.constants ↥(Y ⊔ X.geometric) := by
  obtain ⟨t, -, _⟩ := X.isCurve.finite
  have : Algebra.EssFiniteType X.k X.k⟮t⟯ :=
    IntermediateField.essFiniteType_iff.2 (IntermediateField.fg_adjoin_of_finite (Set.toFinite _))
  have := Algebra.EssFiniteType.comp X.k X.k⟮t⟯ X.F
  have := Algebra.EssFiniteType.comp X.k X.F Y
  obtain ⟨s, hs⟩ := IntermediateField.fg_top X.k Y
  let i := (IntermediateField.inclusion (le_sup_left : Y ≤ Y ⊔ X.geometric)).restrictScalars X.k
  let A := IntermediateField.adjoin X.constants (i '' s)
  have hA : ⊤ ≤ (A.restrictScalars X.k).comap i := hs.ge.trans
    (IntermediateField.adjoin_le_iff.2 fun f hf => IntermediateField.subset_adjoin _ _ ⟨f, hf, rfl⟩)
  have hY (f : Y) : f.1 ∈ A.toSubfield.map (algebraMap _ X.Ω) :=
    ⟨i f, hA IntermediateField.mem_top, rfl⟩
  have h : Y ⊔ X.geometric ≤ Subfield.toIntermediateField _ fun a => hY (algebraMap X.F Y a) :=
    sup_le (fun f hf => hY ⟨f, hf⟩) (IntermediateField.adjoin_le_iff.2 fun a ha =>
      ⟨_, A.algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩, rfl⟩)
  refine IntermediateField.fg_top_iff.1 (IntermediateField.fg_def.2
    ⟨i '' s, s.finite_toSet.image _, eq_top_iff.2 fun f _ => ?_⟩)
  obtain ⟨f', hf', e⟩ := h f.2
  exact (Subtype.ext e : f' = f) ▸ hf'

theorem isCurve_sup_geometric : IsCurve X.constants ↥(Y ⊔ X.geometric) :=
  have := essFiniteType_sup_geometric Y
  isCurve_of_essFiniteType X.isCurve

theorem geometricGenus_eq : geometricGenus X Y = genus X.constants ↥(Y ⊔ X.geometric) := by
  refine (isCurve_and_genus_eq (isCurve_sup_geometric Y) (SetLike.ext fun f => ?_)).2.symm
  have : IsScalarTower X.k ↥(Y ⊔ X.geometric) X.Ω := .of_algebraMap_eq' rfl
  refine (mem_fieldRange_constants Y f).trans ((isAlgebraic_algebraMap_iff
    (algebraMap ↥(Y ⊔ X.geometric) X.Ω).injective).trans (mem_algebraicClosure_iff.symm.trans ?_))
  exact ⟨fun h => ⟨⟨f, h⟩, rfl⟩, fun ⟨a, h⟩ => h ▸ a.2⟩

end GenericFibre

open GenericFibre

theorem geometricGenus_bot {p : ℕ} [Fact p.Prime] (X : Curve p) :
    geometricGenus X ⊥ = genus X.k X.F :=
  have h := isCurve_sup_geometric (⊥ : X.Cover)
  (geometricGenus_eq ⊥).trans
    ((genus_le_of_mem_geometric h fun f => (bot_sup_eq X.geometric).le f.2).antisymm (le_genus h))

section PadicAlgCl
variable {p : ℕ} [Fact p.Prime] {X : Curve p} [Algebra (PadicAlgCl p) X.Ω]
  (h : ∀ a : X.Ω, IsAlgebraic X.k a ↔ ∃ c, algebraMap (PadicAlgCl p) X.Ω c = a)
  (L : IntermediateField (PadicAlgCl p) X.Ω)
include h

theorem isCurve_padicAlgCl (Y : X.Cover) [FiniteDimensional X.F Y]
    (hL : ∀ f, f ∈ L ↔ f ∈ Y ⊔ X.geometric) : IsCurve (PadicAlgCl p) L ∧
    ∃ g : ℕ, geometricGenus X Y = g ∧ genus (PadicAlgCl p) L = g ∧ ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) L g := by
  have hc (c : PadicAlgCl p) := mem_sup_geometric Y ((h _).2 ⟨c, rfl⟩)
  obtain ⟨hC, hg⟩ : IsCurve (PadicAlgCl p) L ∧
      genus X.constants ↥(Y ⊔ X.geometric) = genus (PadicAlgCl p) L := by
    obtain rfl : L = (Y ⊔ X.geometric).toSubfield.toIntermediateField hc := SetLike.ext hL
    let : Algebra (PadicAlgCl p) ↥(Y ⊔ X.geometric) :=
      ((Y ⊔ X.geometric).toSubfield.toIntermediateField hc).algebra'
    exact isCurve_and_genus_eq (K' := PadicAlgCl p) (E := ↥(Y ⊔ X.geometric))
      (isCurve_sup_geometric Y)
      (SetLike.ext fun f => (mem_fieldRange_constants Y f).trans ((h _).trans
        (exists_congr fun _ => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩)))
  rw [geometricGenus_eq, hg]
  exact ⟨hC, (exists_genus_eq hC).imp fun _ h => ⟨h.1, h⟩⟩

theorem exists_genus_padicAlgCl (hL : ∀ f, f ∈ L ↔ f ∈ X.geometric) :
    ∃ g : ℕ, genus X.k X.F = g ∧ ProPGrothendieck.IsFunctionFieldOfGenus (PadicAlgCl p) L g :=
  let ⟨_, g, hg, _, hG⟩ := isCurve_padicAlgCl h L ⊥ (by rwa [bot_sup_eq])
  ⟨g, (geometricGenus_bot X).symm.trans hg, hG⟩

end PadicAlgCl

theorem genericFibreStep : GenericFibreStep := by
  intro p _ X v _ Φ Y hY
  have := hY.finite
  obtain ⟨-, g, hg, -, hG⟩ := isCurve_padicAlgCl Φ.isAlgebraic_iff (Φ.field Y) Y fun _ => .rfl
  refine ⟨(inferInstance : IsGalois ↥(Y ⊔ X.geometric) X.Ω), g, ?_, hg, hG, fun h => ?_⟩
  · exact_mod_cast X.two_le_genus.trans
      ((le_genus (isCurve_sup_geometric Y)).trans ((geometricGenus_eq Y).ge.trans hg.le))
  · rw [← hg, h, geometricGenus_bot]

theorem relfinrank_eq_relIndex {p : ℕ} [Fact p.Prime] {X : Curve p} {B Y : X.Cover} (h : B ≤ Y) :
    (B ⊔ X.geometric).relfinrank (Y ⊔ X.geometric) =
      Y.fixingSubgroup.relIndex (geometricGroup X B) := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le (sup_le_sup_right h _),
    IntermediateField.finrank_eq_fixingSubgroup_index, ← Subgroup.index_comap_of_surjective _
      (f := (B ⊔ X.geometric).fixingSubgroupEquiv.toMonoidHom) (MulEquiv.surjective _)]
  refine congrArg Subgroup.index (SetLike.ext fun σ => ?_)
  exact (mem_fixingSubgroup_sup (σ := σ.1) (Y := Y) (Z := X.geometric)).trans
    (and_iff_left (mem_fixingSubgroup_sup.1 σ.2).2)

theorem hurwitzStep : HurwitzStep := by
  intro p _ X B Y g g' h hY hg hg'
  have := hY.finite
  have := (hY.of_le h).finite
  have h' := sup_le_sup_right h X.geometric
  have hM := sup_le hY.le X.geometric_le_universalCover
  have : Y.fixingSubgroup.FiniteIndex := ⟨Y.finrank_eq_fixingSubgroup_index ▸ finrank_pos.ne'⟩
  rw [geometricGenus_eq] at hg hg'
  let i : ↥(B ⊔ X.geometric) →ₐ[X.constants] ↥(Y ⊔ X.geometric) :=
    ⟨(IntermediateField.inclusion h').toRingHom, fun _ => rfl⟩
  refine genus_sub_one i (isCurve_sup_geometric B) (isCurve_sup_geometric Y) hg hg'
    ((IntermediateField.relfinrank_eq_finrank_of_le h').symm.trans (relfinrank_eq_relIndex h))
    Subgroup.FiniteIndex.index_ne_zero fun V' V t hV ht => ?_
  obtain ⟨w, hV'⟩ := exists_comap_eq (E := X.Ω) V'.1
  have hw := (isPlace_comap (M := ↥(Y ⊔ X.geometric)) w).1 (hV' ▸ ⟨V'.2.2, V'.2.1⟩)
  rw [← hV'] at hV
  exact (isUnif_iff (fun f => hM f.2) hw hV' _).2
    ((isUnif_iff (M := ↥(B ⊔ X.geometric)) (fun f => hM (h' f.2)) hw hV t).1 ht)

end MainClauses.AnabelianReciprocity.PadicSection.Covers
