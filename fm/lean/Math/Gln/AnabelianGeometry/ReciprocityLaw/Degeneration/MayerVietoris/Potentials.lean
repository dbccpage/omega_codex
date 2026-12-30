import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.MayerVietoris.CoveringGraph

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
open Module CurveGroupOperations

section Linear
variable {A M N Q : Type} [Field A] [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q] [Module A M]
  [Module A N] [Module A Q]

theorem trace_eq_add [FiniteDimensional A N] {i : M →ₗ[A] N} {p : N →ₗ[A] Q}
    (hi : Function.Injective i) (hp : Function.Surjective p) (h : Function.Exact i p)
    (T : End A N) (T₁ : End A M) (T₂ : End A Q) (h₁ : ∀ x, T (i x) = i (T₁ x))
    (h₂ : ∀ x, p (T x) = T₂ (p x)) :
    LinearMap.trace A N T = LinearMap.trace A M T₁ + LinearMap.trace A Q T₂ := by
  have := FiniteDimensional.of_injective i hi
  have := Module.Finite.of_surjective p hp
  obtain ⟨r, hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hp)
  replace hr x : r (i x) = x := LinearMap.congr_fun hr x
  replace hs x : p (s x) = x := LinearMap.congr_fun hs x
  have hT : T = (T ∘ₗ i) ∘ₗ (r ∘ₗ (1 - s ∘ₗ p)) + (T ∘ₗ s) ∘ₗ p := LinearMap.ext fun x => by
    obtain ⟨y, hy⟩ := (h (x - s (p x))).1 (by simp [hs])
    change T x = T (i (r (x - s (p x)))) + T (s (p x))
    rw [← hy, hr, hy, ← map_add, sub_add_cancel]
  rw [hT, map_add, LinearMap.trace_comp_comm', LinearMap.trace_comp_comm' p]
  congr 2 <;> ext x <;> simp [h₁, h₂, hr, hs, h.apply_apply_eq_zero]

theorem trace_funLeft {X : Type} [Fintype X] (σ : X → X) :
    LinearMap.trace A _ (LinearMap.funLeft A A σ) = Nat.card {x // σ x = x} := by
  classical
  simp [LinearMap.trace_eq_matrix_trace A (Pi.basisFun A X), Matrix.trace, Pi.single_apply,
    Fintype.card_subtype]

end Linear

variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {q : ℕ} [Fact q.Prime]
  {π : G →* LocalGalois q} {P : Subgroup G} {C : L → Subgroup G} {m : ℤ} (S : Skeleton π P C m)
  (U : Subgroup G) (A : Type) [Field A] [TopologicalSpace A] [IsTopologicalRing A]

def potentials : Submodule A ((G → A) × (S.V → P → A)) where
  carrier := {p | p.1 ∈ homs A U (conjugates P S.vertexGroup) ∧ ∀ v (x y : P), ∀ u ∈ U,
    ∀ z ∈ S.vertexGroup v, (y : G) = u * x * z → p.2 v y = p.1 u + p.2 v x}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, fun v x y u hu z hz h => by
    simp [hf.2 v x y u hu z hz h, hg.2 v x y u hu z hz h, add_add_add_comm]⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1, fun v x y u hu z hz h => by
    simp [hf.2 v x y u hu z hz h, mul_add]⟩

def classOf : potentials S U A →ₗ[A] homs A U (conjugates P S.vertexGroup) :=
  (LinearMap.fst A _ _).restrict fun _ h => h.1

def ofVertices : (Vertex S U → A) →ₗ[A] potentials S U A where
  toFun ψ := ⟨(0, fun v x => ψ (coset U _ v x)), zero_mem _, fun _ _ _ u hu z hz h =>
    (congrArg ψ (coset_eq_iff.2 ⟨rfl, u, hu, z, hz, h⟩)).trans (zero_add _).symm⟩
  map_add' _ _ := Subtype.ext (Prod.ext (add_zero _).symm rfl)
  map_smul' _ _ := Subtype.ext (Prod.ext (smul_zero _).symm rfl)

def ofConstant : A →ₗ[A] potentials S U A := ofVertices S U A ∘ₗ LinearMap.pi fun _ => .id

def jump : potentials S U A →ₗ[A] Edge S U → A where
  toFun p c := p.1.2 (S.vertex (.inl (c.1.1, false))) (rep c * (S.t (.inl (c.1.1, false)))⁻¹) -
    p.1.2 (S.vertex (.inl (c.1.1, true))) (rep c * (S.t (.inl (c.1.1, true)))⁻¹)
  map_add' _ _ := funext fun _ => add_sub_add_comm _ _ _ _
  map_smul' _ _ := funext fun _ => (mul_sub _ _ _).symm

theorem jump_coset (p : potentials S U A) (e : S.E) (x : P) : jump S U A p (coset U _ e x) =
    p.1.2 (S.vertex (.inl (e, false))) (x * (S.t (.inl (e, false)))⁻¹) -
      p.1.2 (S.vertex (.inl (e, true))) (x * (S.t (.inl (e, true)))⁻¹) := by
  obtain ⟨u, hu, z, hz, h⟩ := rep_coset U S.edgeGroup e x
  have shift s := p.2.2 _ (x * (S.t (.inl (e, s)))⁻¹)
    (rep (coset U S.edgeGroup e x) * (S.t (.inl (e, s)))⁻¹) u hu _
    (conj_mem_vertexGroup S (.inl (e, s)) hz) (by simp [h, mul_assoc])
  exact (congrArg₂ _ (shift false) (shift true)).trans (add_sub_add_left_eq_sub _ _ _)

theorem ofVertices_injective : Function.Injective (ofVertices S U A) := fun _ _ h => funext fun c => by
  obtain ⟨v, x, rfl⟩ := exists_coset c
  exact congrArg (fun p => p.1.2 v x) h

theorem ofConstant_injective : Function.Injective (ofConstant S U A) := fun _ _ h =>
  congrArg (fun p => p.1.2 S.nonempty.some 1) h

theorem exact_classOf : Function.Exact (ofVertices S U A) (classOf S U A) := fun p => by
  refine ⟨fun h => ?_, fun ⟨_, h⟩ => h ▸ rfl⟩
  replace h : p.1.1 = 0 := congrArg Subtype.val h
  refine ⟨fun c => p.1.2 c.1.1 (rep c), Subtype.ext (Prod.ext h.symm (funext₂ fun v x => ?_))⟩
  obtain ⟨u, hu, z, hz, e⟩ := rep_coset U S.vertexGroup v x
  exact (p.2.2 v x _ u hu z hz e).trans (by simp [h])

theorem classOf_surjective : Function.Surjective (classOf S U A) := by
  rintro ⟨f, hf⟩
  choose a ha d hd h using rep_coset (D := P) U S.vertexGroup
  refine ⟨⟨(f, fun v x => -f (a v x)), hf, fun v x y u hu z hz e => ?_⟩, rfl⟩
  have e' := h v y
  rw [coset_eq_iff.2 ⟨rfl, u, hu, z, hz, e⟩, h, e] at e'
  have : f ((a v y * u)⁻¹ * a v x) = 0 := hf.2.2.2 _ ⟨v, x, x.2, by
    convert mem_conjugate.2 ?_
    convert mul_mem (mul_mem hz (hd v y)) (inv_mem (hd v x)) using 1
    rw [eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq e')]
    group⟩
  rw [hf.2.1 _ (inv_mem (mul_mem (ha v y) hu)) _ (ha v x), apply_inv hf (mul_mem (ha v y) hu),
    hf.2.1 _ (ha v y) _ hu] at this
  linear_combination this

variable [hU : IsGaloisCover U P]

theorem continuous_potential (p : potentials S U A) (v : S.V) : Continuous (p.1.2 v) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine ContinuousOn.continuousAt ?_ (eventually_mul_inv_mem U x)
  exact ((p.2.1.1.comp (f := fun y : P => (y * x⁻¹ : G)) (by fun_prop) fun _ h => h).add
    continuousOn_const).congr fun y hy => p.2.2 v x y _ hy 1 (one_mem _) (by simp)

variable [TotallySeparatedSpace A]

theorem exact_jump : Function.Exact (ofConstant S U A) (jump S U A) := fun p => by
  refine ⟨fun h => ?_, fun ⟨a, h⟩ => h ▸ funext fun _ => sub_self a⟩
  obtain ⟨v⟩ := S.nonempty
  have const w y : p.1.2 v 1 = p.1.2 w y := by_contra fun hne => by
    obtain ⟨O, hO, h₁, h₂⟩ := exists_isClopen_of_totally_separated hne
    refine h₂ (S.connected (fun w y => p.1.2 w y ∈ O) (fun w => ?_) (fun w y d hd => ?_)
      (fun e y => ?_) v w 1 y h₁)
    · have hc := hO.preimage (continuous_potential S U A p w)
      refine (IsLocallyConstant.iff_exists_open _).2 fun y => ?_
      by_cases hy : p.1.2 w y ∈ O
      exacts [⟨_, hc.isOpen, hy, fun _ h => propext (iff_of_true h hy)⟩,
        ⟨_, hc.compl.isOpen, hy, fun _ h => propext (iff_of_false h hy)⟩]
    · rw [p.2.2 w y _ 1 U.one_mem d ⟨hd, S.le_ker d.2⟩ (by simp), apply_one_of_mem_homs p.2.1, zero_add]
    · rw [sub_eq_zero.1 ((jump_coset S U A p e y).symm.trans (congrFun h _))]
  refine ⟨p.1.2 v 1, Subtype.ext (Prod.ext (funext fun u => ?_) (funext₂ const))⟩
  by_cases hu : u ∈ U
  · exact (right_eq_add.1 ((const v ⟨u, hU.isOpenIn.le hu⟩).trans
      (p.2.2 v 1 _ u hu 1 (one_mem _) (by simp)))).symm
  · exact (p.2.1.2.2.1 u hu).symm

instance instFiniteDimensionalSubtypeProdForallForallVForallMemSubgroupSubmodulePotentials : FiniteDimensional A (potentials S U A) :=
  have := isNoetherian_of_range_eq_ker _ _ (exact_jump S U A).linearMap_ker_eq.symm
  inferInstance

theorem finite_graphClasses : FiniteDimensional A (homs A U (conjugates P S.vertexGroup)) :=
  Module.Finite.of_surjective _ (classOf_surjective S U A)

theorem finrank_graphClasses :
    finrank A (homs A U (conjugates P S.vertexGroup)) + Nat.card (Vertex S U) =
      finrank A (LinearMap.range (jump S U A)) + 1 := by
  have := (classOf S U A).finrank_range_add_finrank_ker.trans
    (jump S U A).finrank_range_add_finrank_ker.symm
  rwa [(exact_jump S U A).linearMap_ker_eq, (exact_classOf S U A).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj (ofVertices_injective S U A),
    LinearMap.finrank_range_of_inj (ofConstant_injective S U A),
    LinearMap.range_eq_top.2 (classOf_surjective S U A), finrank_top, finrank_functions,
    finrank_self] at this

theorem finrank_graphClasses_le :
    finrank A (homs A U (conjugates P S.vertexGroup)) + Nat.card (Vertex S U) ≤
      Nat.card (Edge S U) + 1 := by
  rw [finrank_graphClasses, ← finrank_functions A]
  exact Nat.succ_le_succ (Submodule.finrank_le _)

theorem trace_graphClasses
    (h : finrank A (homs A U (conjugates P S.vertexGroup)) + Nat.card (Vertex S U) =
      Nat.card (Edge S U) + 1) (g : P) (T : End A (homs A U (conjugates P S.vertexGroup)))
    (hT : ∀ f x, (T f).1 x = f.1 (g * x * (g : G)⁻¹)) : LinearMap.trace _ _ T =
      1 - ∑ v, (fixedCosets U P (S.vertexGroup v) g : A) +
        ∑ e, (fixedCosets U P (S.edgeGroup e) g : A) := by
  rw [finrank_graphClasses, ← finrank_functions A] at h
  have hs := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (Nat.add_right_cancel h))
  let T' : End A (potentials S U A) :=
    { toFun p := ⟨(fun x => p.1.1 (g * x * (g : G)⁻¹), fun v x => p.1.2 v (g * x)),
        Set.mem_of_eq_of_mem (funext (hT (classOf S U A p))).symm (T _).2,
        fun v x y u hu z hz e => p.2.2 v _ _ _ (hU.conj_mem g g.2 u hu) z hz (by simp [e, mul_assoc])⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have h₁ := trace_eq_add (ofVertices_injective S U A) (classOf_surjective S U A)
    (exact_classOf S U A) T' (LinearMap.funLeft A A (translate g)) T
    (fun ψ => Subtype.ext (Prod.ext rfl (funext₂ fun v x => congrArg ψ (translate_coset g x v).symm)))
    fun p => Subtype.ext (funext (hT (classOf S U A p))).symm
  have h₂ := trace_eq_add (ofConstant_injective S U A) hs (exact_jump S U A) T' 1
    (LinearMap.funLeft A A (translate g)) (fun _ => rfl) fun p => funext fun c => by
      obtain ⟨e, x, rfl⟩ := exists_coset c
      rw [LinearMap.funLeft_apply, translate_coset, jump_coset, jump_coset, mul_assoc, mul_assoc]
      rfl
  rw [trace_funLeft, card_fixed_translate, Nat.cast_sum] at h₁ h₂
  rw [LinearMap.trace_one, finrank_self, Nat.cast_one] at h₂
  linear_combination h₂ - h₁

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Exact
