import Gln.AnabelianGeometry.CoveringTowers.Exact.Operators.Coefficients

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Operators

open Filter MonoidAlgebra Topology

variable {k T H : Type} [Field k] [AddCommGroup H] [Module k H]

def agreeingOn (R : Subalgebra k (Module.End k H)) (V : Set H) : Submodule k (Module.End k H) where
  carrier := {f | ∃ a ∈ R, ∀ t ∈ V, a t = f t}
  zero_mem' := ⟨0, zero_mem R, fun _ _ => rfl⟩
  add_mem' := fun ⟨a, ha, h⟩ ⟨b, hb, h'⟩ => ⟨a + b, add_mem ha hb, fun t ht => by simp [h t ht, h' t ht]⟩
  smul_mem' := fun c _ ⟨a, ha, h⟩ => ⟨c • a, R.smul_mem ha c, fun t ht => by simp [h t ht]⟩

variable [CommGroup T] [TopologicalSpace T] [IsTopologicalGroup T] (τ : Representation k T H)

section Algebra

variable (R : Subalgebra k (Module.End k H))

def entries : Submodule k (Module.End k (LocallyConstant T k)) where
  carrier := {X | ∀ α β, Intertwines τ (regular k) α → Intertwines (regular k) τ β → β ∘ₗ X ∘ₗ α ∈ R}
  zero_mem' := by simp
  add_mem' h h' α β hα hβ := by
    simpa [LinearMap.add_comp, LinearMap.comp_add] using add_mem (h α β hα hβ) (h' α β hα hβ)
  smul_mem' c _ h α β hα hβ := by
    simpa [LinearMap.smul_comp, LinearMap.comp_smul] using R.smul_mem (h α β hα hβ) c

def multipliers : Subalgebra k (Module.End k (LocallyConstant T k)) where
  carrier := {X | ∀ Y ∈ entries τ R, X * Y ∈ entries τ R}
  algebraMap_mem' c _ h := (entries τ R).smul_mem c h
  add_mem' h h' Y hY := (entries τ R).add_mem (h Y hY) (h' Y hY)
  mul_mem' h h' Y hY := h _ (h' Y hY)

theorem convolution_mem_multipliers (a : k[T]) : convolution a ∈ multipliers τ R :=
  fun _ hY α _ hα hβ => hY α _ hα (hβ.comp (intertwines_asAlgebraHom _ a))

variable {τ} in
theorem HasOpenTraceIdeal.eventually_mem_multipliers (h : HasOpenTraceIdeal τ) :
    ∀ᶠ x in 𝓝 1, ∀ R, ∀ X ∈ entries τ R, X * (regular k x - 1) ∈ multipliers τ R := by
  refine Eventually.mono h fun x hx R X hX => ?_
  refine (Submodule.span_le (p := (multipliers τ R).toSubmodule.comap (LinearMap.mulLeft k X))).2 ?_ hx
  rintro _ ⟨α', β', hα', hβ', rfl⟩ Y hY α β hα hβ
  exact R.mul_mem (hX α' β hα' hβ) (hY α β' hα hβ')

end Algebra

variable {E ι : Type} (γ : E → T →* T) (l : Filter ι) (R : ι → Subalgebra k (Module.End k H))
  (L : ι → OpenSubgroup T) (η : ι → H)

structure IsAlmostCofree : Prop where
  injective : ∀ e, Function.Injective (γ e)
  exists_small : ∀ V ∈ 𝓝 1, ∃ u ≠ 1, ∀ e, γ e u ∈ V
  isRigid : IsRigid k γ
  smooth : ∀ t, IsLocallyConstant (τ · t)
  finite : ∀ U, Finite (invariants τ U)
  traceIdeal : HasOpenTraceIdeal τ
  coefficients : HasEnoughCoefficients τ
  codimension : HasBoundedCodimension τ

structure IsDeepFamily : Prop where
  mem_invariants : ∀ i, η i ∈ invariants τ (L i)
  annihilator : ∀ s, ∀ᶠ i in l, ∀ a, τ.asAlgebraHom a (η i) = 0 → τ.asAlgebraHom a s = 0
  stabilizer : ∀ s, ∀ᶠ i in l, ∀ x, τ x (η i) - η i = s → x ∈ L i
  linear : ∀ᶠ u in 𝓝 1, ∀ i f, Intertwines τ τ f → f * (τ u - 1) ∈ R i
  bilinear : ∃ φ : T × T →₀ k, φ ≠ 0 ∧ ∀ᶠ u in 𝓝 1, ∀ i e (B : H →ₗ[k] Module.End k H),
    (∀ x s t, B (τ x s) (τ x t) = τ x (B s t)) →
      (τ u - 1) * (φ.sum fun x a => a • (B (τ (γ e x.1) (η i)) * τ (γ e x.2))) * (τ u - 1) ∈ R i

variable {τ γ l R L η} [UniqueProds T] (h : IsAlmostCofree τ γ) (hη : IsDeepFamily τ γ l R L η)

omit [TopologicalSpace T] [IsTopologicalGroup T] [UniqueProds T] in
private theorem single_sub_one_ne_zero {u : T} (hu : u ≠ 1) : (single u 1 - 1 : k[T]) ≠ 0 :=
  sub_ne_zero.2 ((of_injective (R := k)).ne hu)

include h hη

theorem exists_twoSided_mem_multipliers : ∃ ψ : k[T × T], ψ ≠ 0 ∧ ∀ i e α, Intertwines τ (regular k) α →
    twoSided (γ e) ψ (mulBy (α (η i))) ∈ multipliers τ (R i) := by
  obtain ⟨φ, hφ, hB⟩ := hη.bilinear
  obtain ⟨u, hu, hV⟩ := h.exists_small _ (hB.and h.traceIdeal.eventually_mem_multipliers)
  have hc := single_sub_one_ne_zero (k := k) hu
  let q : T × T ≃ T × T := .prodShear (.refl T) fun x => .mulLeft x⁻¹
  have hq : ofCoeff (Finsupp.domCongr q φ) ≠ 0 := by
    rwa [Ne, ofCoeff_eq_zero, AddEquiv.map_eq_zero_iff]
  refine ⟨_, mul_ne_zero (tensor_ne_zero hc (mul_ne_zero hc hc)) hq, fun i e α' hα' => ?_⟩
  simp only [twoSided_tensor_mul]
  simp only [map_mul, map_sub, map_one, push_single, Representation.asAlgebraHom_single_one, ← mul_assoc]
  refine (hV e).2 _ _ fun α β hα hβ => ?_
  convert (hV e).1 i e (((LinearMap.mul k _).compl₁₂ α' α).compr₂ β) fun x s t => ?_ using 1
  · ext t
    have h₁ (x f) : β ((regular k x - 1) f) = (τ x - 1) (β f) := by simp [hβ x]
    have h₂ (x) : (regular k x - 1) (α t) = α ((τ x - 1) t) := by simp [hα x]
    simp only [LinearMap.comp_apply, Module.End.mul_apply, h₁, h₂]
    generalize (τ (γ e u) - 1) t = t
    congr 1
    simp only [twoSided_apply, Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain,
      LinearMap.finsupp_sum_apply, map_finsuppSum, LinearMap.smul_apply, map_smul]
    refine Finsupp.sum_congr fun x _ => congrArg (_ • β ·) ?_
    ext y
    simp [q, hα _, hα' _]
  · exact (congrArg β (congrArg₂ (· * ·) (hα' x s) (hα x t))).trans (hβ x (α' s * α t))

variable [CompactSpace T] [TotallyDisconnectedSpace T]

theorem exists_eventually_smulRight_mem : ∃ (μ : k[T]) (U : OpenSubgroup T), μ ≠ 0 ∧ ∀ e, ∀ᶠ i in l,
    ∀ β, Intertwines (regular k) τ β → ∀ ℓ ∈ (invariants τ U).dualAnnihilator,
      ℓ.smulRight (β (convolution (push (γ e) μ) (indicator k (L i)))) ∈
        agreeingOn (R i) (invariants τ (L i)) := by
  obtain ⟨ψ, hψ, hN⟩ := exists_twoSided_mem_multipliers h hη
  have hα := intertwines_coefficient h.smooth
  obtain ⟨μ, hμ, hL⟩ := exists_eventually_cut_mem_of_separates h.injective
    (fun i => convolution_mem_multipliers τ (R i)) hψ L (fun i => Set.range (coefficient h.smooth · (η i)))
    (fun i e => Set.forall_mem_range.2 fun ℓ => hN i e _ (hα ℓ))
    (fun i => Set.forall_mem_range.2 fun ℓ => (hα ℓ).mem_invariants (hη.mem_invariants i))
    (h.coefficients.eventually_exists h.smooth hη.annihilator)
    (h.isRigid.exists_eventually_separates h.smooth h.finite hη.stabilizer)
  obtain ⟨c, hc, hR⟩ : ∃ c : k[T], c ≠ 0 ∧ ∀ i e, convolution (push (γ e) c) ∈ entries τ (R i) := by
    obtain ⟨u, hu, hV⟩ := h.exists_small _ hη.linear
    refine ⟨_, single_sub_one_ne_zero hu, fun i e α β hα hβ => ?_⟩
    convert hV e i _ (hβ.comp hα) using 1
    ext t
    simp [hα _]
  obtain ⟨F, U, hU⟩ := h.isRigid.exists_mem_invariants h.smooth (mul_ne_zero hμ hc)
  refine ⟨μ, U, hμ, fun e => (F.eventually_all.2 fun e' _ => hL e e').mono fun i hi β hβ => ?_⟩
  have hle : ⨅ e : F, LinearMap.ker (τ.asAlgebraHom (push (γ e) (μ * c))) ≤ invariants τ U :=
    fun t ht => hU t fun e he => (Submodule.mem_iInf _).1 ht ⟨e, he⟩
  change (invariants τ U).dualAnnihilator ≤ (agreeingOn (R i) (invariants τ (L i))).comap
    ((LinearMap.smulRightₗ (R := k) (M := H) (M₂ := H)).flip _)
  refine (Submodule.dualAnnihilator_anti hle).trans ?_
  simp only [Subspace.dualAnnihilator_iInf_eq, iSup_le_iff,
    ← LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  rintro e' _ ⟨ℓ, rfl⟩
  refine ⟨_, hi e' e'.2 _ (hR i e') _ β (hα ℓ) hβ, fun t ht => ?_⟩
  rw [mul_assoc, ← map_mul, ← map_mul]
  generalize push (γ e') (μ * c) = a
  simp [← (hα ℓ).map_asAlgebraHom,
    indicator_mul_of_mem_invariants ((hα ℓ).mem_invariants ((intertwines_asAlgebraHom τ a).mem_invariants ht))]

theorem exists_eventually_mem_agreeingOn : ∃ (b : ℕ) (U : OpenSubgroup T), ∀ᶠ i in l,
    ∃ A ≤ invariants τ (L i), Module.finrank k (invariants τ (L i)) ≤ Module.finrank k A + b ∧
      ∀ f : Module.End k H, (∀ t ∈ invariants τ U, f t = 0) → (∀ t, f t ∈ A) →
        f ∈ agreeingOn (R i) (invariants τ (L i)) := by
  obtain ⟨μ, U, hμ, hU⟩ := exists_eventually_smulRight_mem h hη
  obtain ⟨F, V, hV⟩ := h.isRigid μ hμ
  obtain ⟨b, hb⟩ := h.codimension V
  refine ⟨b, U, (F.eventually_all.2 fun e _ => hU e).mono fun i hi => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : Submodule k H, ∀ v, v ∈ A ↔ v ∈ invariants τ (L i) ∧
      ∀ ℓ ∈ (invariants τ U).dualAnnihilator, ℓ.smulRight v ∈ agreeingOn (R i) (invariants τ (L i)) :=
    ⟨invariants τ (L i) ⊓ ⨅ ℓ ∈ (invariants τ U).dualAnnihilator,
      (agreeingOn (R i) (invariants τ (L i))).comap (LinearMap.smulRightₗ ℓ), by simp⟩
  have hle : A ≤ invariants τ (L i) := fun v hv => ((hA v).1 hv).1
  refine ⟨A, hle, hb _ A hle fun β hβ x hx => ?_, fun f hf hfA => ?_⟩
  · have hL : indicator k (L i) ∈ invariants (regular k) (L i) := fun x hx => by
      ext y
      by_cases hy : y ∈ L i <;> simp [indicator_apply, mul_mem_cancel_left (inv_mem hx), hy]
    let I : Ideal k[T] :=
      { carrier := {a | ∀ β, Intertwines (regular k) τ β → β (convolution a (indicator k (L i))) ∈ A}
        zero_mem' := by simp
        add_mem' ha ha' β hβ := by simpa using add_mem (ha β hβ) (ha' β hβ)
        smul_mem' c _ ha β hβ := by simpa using ha _ (hβ.comp (intertwines_asAlgebraHom _ c)) }
    have : single x 1 - 1 ∈ I := hV I (fun e he β hβ => (hA _).2
      ⟨hβ.mem_invariants ((intertwines_asAlgebraHom _ _).mem_invariants hL), hi e he β hβ⟩)
      (eventually_of_mem (L i).mem_nhds_one fun x hx β _ => by simp [hL x hx]) x hx
    simpa using this β hβ
  · have := h.finite (L i)
    have := Submodule.finiteDimensional_of_le hle
    let v := Module.finBasis k A
    have : f = ∑ j, (v.coord j ∘ₗ f.codRestrict A hfA).smulRight (v j : H) := by
      ext t
      simpa [-Module.Basis.sum_repr] using congrArg Subtype.val (v.sum_repr (f.codRestrict A hfA t)).symm
    rw [this]
    refine sum_mem fun j _ => ((hA _).1 (v j).2).2 _ ((Submodule.mem_dualAnnihilator _).2 fun t ht => ?_)
    rw [LinearMap.comp_apply, show f.codRestrict A hfA t = 0 from Subtype.ext (hf t ht), map_zero]

end MainClauses.AnabelianReciprocity.Tower.Exact.Operators
