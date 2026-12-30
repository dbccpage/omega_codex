import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Sections.ResidueDimension

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical
section
variable {k : Type} [Field k] (X : NodalCurve k)

def componentNodes (v : X.V) : Finset (X.C v).FunctionFieldPlace :=
  ((Set.finite_range X.nd).preimage (sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) (i := v)).injOn).toFinset

theorem mem_componentNodes (v : X.V) (P : (X.C v).FunctionFieldPlace) : P ∈ componentNodes X v ↔ (⟨v, P⟩ : X.Pt) ∈ Set.range X.nd :=
  Set.Finite.mem_toFinset _

theorem sum_halfEdges_eq_sum_componentNodes {M : Type} [AddCommMonoid M] (g : X.Pt → M) (v : X.V) :
    ∑ η with (X.nd η).1 = v, g (X.nd η) = ∑ P ∈ componentNodes X v, g ⟨v, P⟩ := by
  have h1 := Finset.sum_image (s := Finset.univ.filter fun η => (X.nd η).1 = v) (g := X.nd) (f := g) X.inj.injOn
  have h2 := Finset.sum_image (s := componentNodes X v) (g := fun P => (⟨v, P⟩ : X.Pt)) (f := g)
    (sigma_mk_injective (β := fun v => (X.C v).FunctionFieldPlace) (i := v)).injOn
  rw [← h1, ← h2]
  congr 1
  ext ⟨w, P⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_componentNodes]
  constructor
  · rintro ⟨η, rfl, h⟩
    exact ⟨(X.nd η).2, ⟨η, rfl⟩, h⟩
  · rintro ⟨Q, ⟨η, h⟩, h'⟩
    exact ⟨η, by rw [h], h.trans h'⟩

theorem gen_card (v : X.V) : ({η | X.G.s η = v}.ncard : ℤ) = (componentNodes X v).card := by
  have h := sum_halfEdges_eq_sum_componentNodes X (fun _ => (1 : ℕ)) v
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [← h, ← Set.ncard_coe_finset]
  congr 2
  ext η
  simp [NodalCurve.G]

theorem degree_eq_genus_add_card_componentNodes (v : X.V) : X.G.dg v = 2 * (gen k (X.C v).F : ℤ) - 2 + (componentNodes X v).card := by
  rw [← gen_card]; rfl

theorem euler_eq_sum_genus_sub_card_add_card : X.G.eu = 2 * ((∑ v, gen k (X.C v).F : ℕ) : ℤ) - 2 * Fintype.card X.V + Fintype.card X.H := by
  have h : Fintype.card X.H = ∑ v : X.V, (componentNodes X v).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := fun η => (X.nd η).1) (t := Finset.univ)
      fun _ _ => Finset.mem_univ _]
    refine Finset.sum_congr rfl fun v _ => ?_
    simpa using sum_halfEdges_eq_sum_componentNodes X (fun _ => (1 : ℕ)) v
  have e : X.G.eu = ∑ v : X.V, (2 * (gen k (X.C v).F : ℤ) - 2 + (componentNodes X v).card) :=
    Finset.sum_congr rfl fun v _ => degree_eq_genus_add_card_componentNodes X v
  rw [e, h]
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_comm]

variable [CharZero k] [IsAlgClosed k]

theorem gen_lo (f : X.Fn) : (∀ z : X.Pt, f z.1 = 0 ∨ 0 ≤ NodalCurve.lo f z) ↔ ∀ v, f v ∈ FormSubspaceOfDivisor (negSumPlacesDivisor (componentNodes X v)) := by
  simp only [gen_mem, mem_componentNodes, Sigma.forall, NodalCurve.lo]
  refine forall_congr' fun v => forall_congr' fun P => ⟨fun h => ?_, fun h => Or.inr ?_⟩
  · rcases h with h | h
    · rw [h, ordw_zero_eq_zero]
      split_ifs <;> simp
    · split_ifs at h ⊢ <;> omega
  · split_ifs at h ⊢ <;> omega

def genRe : X.Fn →ₗ[k] X.H → k := LinearMap.pi fun η => genRes (X.nd η).2 ∘ₗ LinearMap.proj (X.nd η).1

omit [IsAlgClosed k] in
theorem gen_re (f : X.Fn) : genRe X f = NodalCurve.re f := rfl

def dualisingSectionSubmodule : Submodule k X.Fn where
  carrier := X.W
  zero_mem' := ⟨fun _ => Or.inl rfl, fun η => by rw [← gen_re, map_zero]; simp⟩
  add_mem' := fun {a b} ha hb => ⟨(gen_lo X _).mpr fun v =>
    Submodule.add_mem _ ((gen_lo X _).mp ha.1 v) ((gen_lo X _).mp hb.1 v), fun η => by
      rw [← gen_re, map_add, Pi.add_apply, Pi.add_apply, gen_re, gen_re, ha.2, hb.2, neg_add]⟩
  smul_mem' := fun c a ha => ⟨(gen_lo X _).mpr fun v =>
    Submodule.smul_mem _ _ ((gen_lo X _).mp ha.1 v), fun η => by
      rw [← gen_re, map_smul, Pi.smul_apply, Pi.smul_apply, gen_re, ha.2, smul_neg]⟩

theorem gen_flow (a : X.H → k) : X.G.HalfEdgeWeightCondition a ↔ ∃ f ∈ X.W, NodalCurve.re f = a := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ v, ∑ P ∈ componentNodes X v, Function.extend X.nd a 0 ⟨v, P⟩ = 0 := fun v => by
      rw [← sum_halfEdges_eq_sum_componentNodes X (Function.extend X.nd a 0)]
      simp only [X.inj.extend_apply]
      exact h2 v
    choose f hf hr using fun v => gen_exists (componentNodes X v) _ (h3 v)
    have h4 : NodalCurve.re f = a := funext fun η =>
      (hr _ _ ((mem_componentNodes X _ _).mpr ⟨η, rfl⟩)).trans (X.inj.extend_apply _ _ η)
    exact ⟨f, ⟨(gen_lo X f).mpr hf, by rw [h4]; exact h1⟩, h4⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf.2, fun v => (sum_halfEdges_eq_sum_componentNodes X (fun z => placeResidue z.2 (f z.1)) v).trans
      (gen_sum_res _ ((gen_lo X f).mp hf.1 v))⟩

theorem gen_node {f : X.Fn} (hf : f ∈ X.W) (η : X.H) : NodalCurve.re f η = 0 ↔ 0 ≤ formOrder₂ (X.nd η).2 (f (X.nd η).1) := by
  refine gen_res_zero _ ?_
  have := (gen_mem _ _).mp ((gen_lo X f).mp hf.1 (X.nd η).1) (X.nd η).2
  split_ifs at this <;> omega

theorem zero_at_node_iff_residue_eq_zero {f : X.Fn} (hf : f ∈ X.W) (η : X.H) : NodalCurve.NodalVanishesAt f (X.nd η) ↔ NodalCurve.re f η = 0 := by
  rw [gen_node X hf, NodalCurve.NodalVanishesAt, NodalCurve.lo, if_pos ⟨η, rfl⟩]
  refine ⟨fun h => h.elim (fun h => ?_) (fun h => by omega), fun h => Or.inr (by omega)⟩
  rw [h, ordw_zero_eq_zero]

theorem gen_deg (f : X.Fn) (v : X.V) (hf : f v ≠ 0) : ∑ᶠ P, NodalCurve.lo f ⟨v, P⟩ = X.G.dg v := by
  have hs : (Function.support fun P : (X.C v).FunctionFieldPlace => if P ∈ componentNodes X v then (1 : ℤ) else 0) ⊆ componentNodes X v :=
    fun P hP => by
      by_contra h
      exact hP (if_neg h)
  simp only [NodalCurve.lo, ← mem_componentNodes]
  rw [finsum_add_distrib (finite_support_ordw _) ((componentNodes X v).finite_toSet.subset hs), ((rr 0).2.2.2 _ hf).2,
    finsum_eq_sum_of_support_subset _ hs, degree_eq_genus_add_card_componentNodes]
  simp

theorem gen_dim : FiniteDimensional k (dualisingSectionSubmodule X) ∧ Module.finrank k (dualisingSectionSubmodule X) =
    Module.finrank k (Submodule.span k {a : X.H → k | X.G.HalfEdgeWeightCondition a}) + ∑ v, gen k (X.C v).F := by
  have := fun v => finiteDimensional_WS (negSumPlacesDivisor (componentNodes X v))
  have := fun v => finiteDimensional_WS (0 : Dv k (X.C v).F)
  have := (gen_pi fun v => FormSubspaceOfDivisor (negSumPlacesDivisor (componentNodes X v))).1
  have hW : FiniteDimensional k (dualisingSectionSubmodule X) := Submodule.finiteDimensional_of_le
    (S₂ := Submodule.pi Set.univ fun v => FormSubspaceOfDivisor (negSumPlacesDivisor (componentNodes X v))) fun f hf v _ => (gen_lo X f).mp hf.1 v
  refine ⟨hW, ?_⟩
  have h1 : LinearMap.range ((genRe X).domRestrict (dualisingSectionSubmodule X)) = Submodule.span k {a : X.H → k | X.G.HalfEdgeWeightCondition a} := by
    rw [← Submodule.span_eq (LinearMap.range _)]
    congr 1
    ext a
    refine Iff.trans ?_ (gen_flow X a).symm
    exact ⟨fun ⟨f, h⟩ => ⟨f.1, f.2, h⟩, fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩⟩
  have h2 : (LinearMap.ker ((genRe X).domRestrict (dualisingSectionSubmodule X))).map (dualisingSectionSubmodule X).subtype =
      Submodule.pi Set.univ fun v => FormSubspaceOfDivisor (0 : Dv k (X.C v).F) := by
    ext f
    constructor
    · rintro ⟨⟨f, hf⟩, h, rfl⟩ v -
      refine (mem_zero_divisor_iff_ordw_nonneg _).mpr fun P => ?_
      by_cases hP : P ∈ componentNodes X v
      · obtain ⟨η, hη⟩ := (mem_componentNodes X v P).mp hP
        have h3 := (gen_node X hf η).mp (congrFun h η)
        rw [hη] at h3
        exact h3
      · have h3 := (gen_mem _ _).mp ((gen_lo X f).mp hf.1 v) P
        rw [if_neg hP] at h3
        exact h3
    · intro h
      have h0 : ∀ z : X.Pt, 0 ≤ formOrder₂ z.2 (f z.1) := fun z => (mem_zero_divisor_iff_ordw_nonneg _).mp (h z.1 trivial) z.2
      have h3 : ∀ η, NodalCurve.re f η = 0 := fun η => resF_eq_zero_of_ordw_nonneg _ (h0 _)
      refine ⟨⟨f, fun z => Or.inr ?_, fun η => by rw [h3, h3, neg_zero]⟩, funext h3, rfl⟩
      have := h0 z
      unfold NodalCurve.lo
      split_ifs <;> omega
  rw [← LinearMap.finrank_range_add_finrank_ker ((genRe X).domRestrict (dualisingSectionSubmodule X)), h1,
    ← Submodule.finrank_map_subtype_eq, h2, (gen_pi _).2]
  rfl

theorem finrank_sections_eq_iff_exists_basis (h : ℕ) : Module.finrank k (dualisingSectionSubmodule X) = h ↔ ∃ ω : Fin h → X.Fn, NodalCurve.FormTupleCondition ω := by
  have := (gen_dim X).1
  constructor
  · intro e
    let b := Module.finBasisOfFinrankEq k (dualisingSectionSubmodule X) e
    refine ⟨(dualisingSectionSubmodule X).subtype ∘ b, b.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top]
    rfl
  · rintro ⟨ω, h1, h2⟩
    have e : Submodule.span k (Set.range ω) = dualisingSectionSubmodule X := SetLike.coe_injective h2
    rw [← e, finrank_span_eq_card h1, Fintype.card_fin]
end

theorem dualisingSheafSections_of_flowExistence : FlowExistence → DualisingSheafSections := by
  intro hF k _ _ _ X
  refine ⟨congrArg _ (Submodule.span_eq (dualisingSectionSubmodule X)), gen_flow X, fun f hf => zero_at_node_iff_residue_eq_zero X hf, gen_deg X, fun hC h => ?_⟩
  have h1 : 2 * Module.finrank k (Submodule.span k {a : X.H → k | X.G.HalfEdgeWeightCondition a}) + 2 * Fintype.card X.V =
    Fintype.card X.H + 2 := (hF X.G k).2.2 hC
  rw [← finrank_sections_eq_iff_exists_basis, (gen_dim X).2, euler_eq_sum_genus_sub_card_add_card]
  omega
end ProPGrothendieck.NodalCurveReduction
