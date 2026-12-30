import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Wreath
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.CrossedHoms
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Levels
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.PuncturedCurvesAndGraphsOfGroups

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology Function Module Forms.Rigidity

variable {p k : ℕ} [Fact p.Prime] {D I J : Type} [Group D]

namespace Free
variable {X : Type} [MulAction D X] {x : I → D} {b : X} (reach : ∀ g, ∃ γ ∈ Submonoid.closure (Set.range x), γ • b = g)
include reach

open scoped Pointwise in
theorem exists_schreier_graph_distance : ∃ l : X → ℕ, ∀ g : {g // g ≠ b}, ∃ e : I × X, x e.1 • e.2 = g ∧ l e.2 < l g := by
  classical
  have word (g : X) : ∃ n : ℕ, ∃ γ ∈ Set.range x ^ n, γ • b = g := by
    obtain ⟨γ, hγ, rfl⟩ := reach g
    refine Exists.imp (p := fun n : ℕ => γ ∈ Set.range x ^ n) (fun _ h => ⟨γ, h, rfl⟩) ?_
    induction hγ using Submonoid.closure_induction_left with
    | one => exact ⟨0, by simp⟩
    | mul_left y hy g _ ih => exact ih.elim fun n hn => ⟨n + 1, by rw [pow_succ']; exact Set.mul_mem_mul hy hn⟩
  refine ⟨fun g => Nat.find (word g), fun ⟨g, ne⟩ => ?_⟩
  have hg := Nat.find_spec (word g)
  dsimp only
  generalize Nat.find (word g) = n at hg
  obtain _ | n := n
  · exact (ne.symm (by simpa using hg)).elim
  rw [pow_succ'] at hg
  obtain ⟨_, ⟨_, ⟨i, rfl⟩, γ, hγ, rfl⟩, e⟩ := hg
  exact ⟨(i, γ • b), (smul_smul ..).trans e, Nat.lt_succ_of_le (Nat.find_le ⟨γ, hγ, rfl⟩)⟩

theorem exists_tree [Finite X] :
    ∃ (T : Set (I × X)) (s : X → D), T.ncard + 1 = Nat.card X ∧ s b = 1 ∧ (∀ e ∈ T, s (x e.1 • e.2) = x e.1 * s e.2) ∧
      ∀ q : X → Prop, q b → (∀ e ∈ T, q e.2 → q (x e.1 • e.2)) → ∀ g, q g := by
  classical
  obtain ⟨l, hl⟩ := exists_schreier_graph_distance reach
  choose e he lt using hl
  obtain ⟨s, hs⟩ : ∃ s : X → D, ∀ g, s g = if ne : g = b then 1 else x (e ⟨g, ne⟩).1 * s (e ⟨g, ne⟩).2 :=
    ⟨_, (InvImage.wf l wellFounded_lt).fix_eq (C := fun _ => D) fun g s =>
      if ne : g = b then 1 else x (e ⟨g, ne⟩).1 * s _ (lt ⟨g, ne⟩)⟩
  refine ⟨.range e, s, ?_, by rw [hs]; simp, Set.forall_mem_range.2 fun g => by rw [he, hs]; simp [g.2],
    fun q base step g => (InvImage.wf l wellFounded_lt).induction g fun g ih => ?_⟩
  · rw [Set.ncard_range_of_injective fun g g' h => Subtype.ext (by rw [← he, h, he]), ← Finite.card_option]
    exact Nat.card_congr (.optionSubtypeNe b)
  obtain rfl | ne := eq_or_ne g b
  · exact base
  · simpa only [he] using step _ ⟨⟨g, ne⟩, rfl⟩ (ih _ (lt ⟨g, ne⟩))

end Free

variable [TopologicalSpace D]

theorem Free.cohomology_one : cohomology (1 : Character p D) = crossedHoms 1 :=
  le_antisymm (fun _ hf => ⟨hf.1.1, fun x y => by simpa using hf.1.2.2 x rfl y rfl⟩) fun _ hf =>
    ⟨⟨hf.1, by simp, fun x _ y _ => by simpa using hf.2 x y⟩, fun γ x => by simp [hf.2.apply_conj]⟩

namespace IsFreeBasis
section
variable {x : I → D} (h : IsFreeBasis p x) {t : Character p D} {Q : Type} [Group Q] [Finite Q]
include h

theorem hom_ext (hQ : IsPGroup p Q) {f f' : D →* Q} (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f')
    (eq : f ∘ x = f' ∘ x) : f = f' := (h.2 Q _ hQ).unique ⟨hf, eq⟩ ⟨hf', rfl⟩

theorem comp_equiv (e : J ≃ I) : IsFreeBasis p (x ∘ e) :=
  ⟨h.1, fun Q _ _ y hQ => by simpa only [e.eq_comp_symm, comp_assoc] using h.2 Q (y ∘ e.symm) hQ⟩

variable [IsTopologicalGroup D]

theorem exists_lift {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    [TotallyDisconnectedSpace P] (hP : IsProPGroup p P) (y : I → P) : ∃ f : D →ₜ* P, f ∘ x = y := by
  choose f hf hx using fun N : OpenNormalSubgroup P => (h.2 _ (QuotientGroup.mk' N.toSubgroup ∘ y) (hP N)).exists
  obtain ⟨φ, hφ⟩ := exists_hom_of_compatible f hf fun {N N'} hN γ δ e => by
    let q := QuotientGroup.map N.toSubgroup N'.toSubgroup (.id P) hN
    rw [← h.hom_ext (f := q.comp (f N)) (hP N') ((hf N).comp q) (hf N') ((congrArg (q ∘ ·) (hx N)).trans (hx N').symm)]
    exact congrArg q e
  exact ⟨φ, funext fun i => eq_of_forall_mk_eq fun N => (hφ N _).trans (congrFun (hx N) i)⟩

theorem exists_padicCharacter (u : I → Multiplicative ℤ_[p]) : ∃ ε : D →ₜ* Multiplicative ℤ_[p], ε ∘ x = u :=
  h.exists_lift (isProPGroup_of_tendsto fun y => by
    change Tendsto (fun n => p ^ n • y.toAdd) atTop (𝓝 0)
    simpa using (ProP.Generic.tendsto_pow p).mul_const y.toAdd) u

theorem eventually_ne_one [Nonempty I] : ∀ᶠ t in generic p D, t ≠ 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨ε, hε⟩ := h.exists_padicCharacter fun _ => .ofAdd 1
  exact (eventually_apply_ne_one (y := x i) ⟨ε, (congrFun hε i).trans_ne (by simp)⟩).mono fun _ ne =>
    DFunLike.ne_iff.2 ⟨_, ne⟩

variable [CompactSpace D]

theorem closure_mk (N : OpenNormalSubgroup D) : Subgroup.closure (Set.range fun i => (x i : D ⧸ N.toSubgroup)) = ⊤ := by
  set H := Subgroup.closure (Set.range fun i => (x i : D ⧸ N.toSubgroup))
  obtain ⟨f, ⟨hf, hx⟩, -⟩ := h.2 H (fun i => ⟨x i, Subgroup.subset_closure ⟨i, rfl⟩⟩) ((h.1 N).to_subgroup H)
  have := h.hom_ext (f := H.subtype.comp f) (h.1 N) (hf.comp Subtype.val) (isLocallyConstant_mk N)
    (congrArg (Subtype.val ∘ ·) hx)
  exact H.eq_top_iff'.2 (QuotientGroup.forall_mk.2 fun γ => Set.mem_of_eq_of_mem (DFunLike.congr_fun this γ).symm (f γ).2)

variable [TotallyDisconnectedSpace D]

theorem exists_holonomy {U : Subgroup D} (hU : IsOpen (U : Set D)) (hQ : IsPGroup p Q) (w : I × (D ⧸ U) → Q) :
    ∃ c : D → D ⧸ U → Q, IsLocallyConstant c ∧ (∀ i g, c (x i) g = w (i, g)) ∧
      ∀ γ δ g, c (γ * δ) g = c γ (δ • g) * c δ g := by
  have := U.quotient_finite_of_isOpen hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU U.one_mem
  let _ : MulAction (D ⧸ N.toSubgroup) (D ⧸ U) := .compHom _ <| QuotientGroup.lift N.toSubgroup
    (MulAction.toPermHom D (D ⧸ U)) ((Subgroup.normal_le_normalCore.2 hN).trans U.normalCore_eq_ker.le)
  let W := (D ⧸ U → Q) ⋊[mulAutArrow] (D ⧸ N.toSubgroup)
  have : Finite W := .of_equiv _ SemidirectProduct.equivProd.symm
  obtain ⟨m, hm⟩ := hQ.exists_card_eq
  obtain ⟨n, hn⟩ := (h.1 N).exists_card_eq
  obtain ⟨ρ, ⟨hρ, hx⟩, -⟩ := h.2 W (fun i => ⟨fun g => w (i, (x i : D ⧸ N.toSubgroup)⁻¹ • g), x i⟩)
    (.of_card (by rw [SemidirectProduct.card, Nat.card_fun, hm, hn, ← pow_mul, ← pow_add]))
  have right : ∀ γ, (ρ γ).right = γ := DFunLike.congr_fun <| h.hom_ext (f := SemidirectProduct.rightHom.comp ρ) (h.1 N)
    (hρ.comp SemidirectProduct.right) (isLocallyConstant_mk N) (congrArg (SemidirectProduct.right ∘ ·) hx)
  have smul (γ : D) (g : D ⧸ U) : γ • g = (ρ γ).right • g := by rw [right]; rfl
  have mul (a b : W) (g) : (a * b).left g = a.left g * b.left (a.right⁻¹ • g) := rfl
  simp only [funext_iff, comp_apply] at hx
  exact ⟨_, hρ.comp fun a g => a.left (a.right • g), by simp [hx], fun γ δ g => by
    simp only [comp_apply, map_mul, mul, smul, W, SemidirectProduct.mul_right, mul_smul, inv_smul_smul]⟩

theorem dense_submonoid : Dense (Submonoid.closure (Set.range x) : Set D) := dense_of_forall_mk fun N γ =>
  show (γ : D ⧸ N.toSubgroup) ∈ (Submonoid.closure (Set.range x)).map (QuotientGroup.mk' N.toSubgroup) by
    rw [MonoidHom.map_mclosure, ← Set.range_comp, ← Subgroup.closure_toSubmonoid_of_finite]
    exact (h.closure_mk N).ge trivial

theorem dense : Dense (Subgroup.closure (Set.range x) : Set D) := h.dense_submonoid.mono (Subgroup.le_closure_toSubmonoid _)

theorem mem_of_isClosed (H : Subgroup D) (hH : IsClosed (H : Set D)) (hx : ∀ i, x i ∈ H) (γ : D) : γ ∈ H :=
  closure_minimal ((Subgroup.closure_le H).2 (Set.range_subset_iff.2 hx)) hH (h.dense γ)

variable [Finite I] (ht : IsOpen (t.ker : Set D))
include ht

open CrossedHoms in
theorem bijective_values : Bijective fun c : crossedHoms t => c.1 ∘ x := by
  refine ⟨fun ⟨c, cont, hc⟩ ⟨c', cont', hc'⟩ e => Subtype.ext (funext ?_), fun u => ?_⟩
  · exact h.mem_of_isClosed
      { carrier := {γ | c γ = c' γ}
        one_mem' := hc.apply_one.trans hc'.apply_one.symm
        mul_mem' := by simp +contextual [hc _ _, hc' _ _]
        inv_mem' := by simp +contextual [hc.apply_inv, hc'.apply_inv] } (isClosed_eq cont cont') (congrFun e)
  have := Affine.isTopologicalGroup ht
  obtain ⟨H, compact, mem⟩ := Affine.exists_isCompact ht (Set.finite_range u)
  have : CompactSpace H := isCompact_iff_compactSpace.1 compact
  obtain ⟨f, hx⟩ := h.exists_lift (P := H)
    (isProPGroup_of_tendsto fun y => tendsto_subtype_rng.2 (Affine.tendsto_pow h.1 ht y.1))
    fun i => ⟨(u i, x i), mem _ ⟨i, rfl⟩⟩
  have cont : Continuous (Y := PadicAlgCl p × D) fun γ => (f γ).1 := (map_continuous f).subtype_val
  have proj : ∀ γ, (f γ).1.2 = γ := h.mem_of_isClosed ((Affine.proj.comp (H.subtype.comp f.toMonoidHom)).eqLocus (.id D))
    (isClosed_eq cont.snd continuous_id) fun i => congrArg (fun y : H => y.1.2) (congrFun hx i)
  exact ⟨⟨fun γ => (f γ).1.1, cont.fst, fun γ δ => (congrArg (·.1.1) (map_mul f γ δ)).trans
    (congrArg ((f γ).1.1 + t · * (f δ).1.1) (proj γ))⟩, funext fun i => congrArg (·.1.1) (congrFun hx i)⟩

def crossedHomsEquiv : crossedHoms t ≃ₗ[PadicAlgCl p] I → PadicAlgCl p :=
  .ofBijective (LinearMap.funLeft _ _ x ∘ₗ (crossedHoms t).subtype) (h.bijective_values ht)

@[simp] theorem crossedHomsEquiv_apply (c : crossedHoms t) (i : I) : h.crossedHomsEquiv ht c i = c.1 (x i) := rfl

theorem finiteDimensional_cohomology : FiniteDimensional (PadicAlgCl p) (cohomology t) := by
  have := (h.crossedHomsEquiv ht).symm.finiteDimensional
  obtain rfl | ne := eq_or_ne t 1
  · rwa [Free.cohomology_one]
  · exact .of_surjective _ (cohomologyClass_surjective ht ne)

end

variable [IsTopologicalGroup D] [CompactSpace D] [TotallyDisconnectedSpace D] {x : Fin (k + 1) → D} (h : IsFreeBasis p x)
  {t : Character p D}
include h

theorem finrank_cohomology (ht : IsOpen (t.ker : Set D)) (ne : t ≠ 1) : finrank (PadicAlgCl p) (cohomology t) = k := by
  have := (h.crossedHomsEquiv ht).symm.finiteDimensional
  have rank := (cohomologyClass ht).finrank_range_add_finrank_ker
  rwa [LinearMap.range_eq_top.2 (cohomologyClass_surjective ht ne), finrank_top, ker_cohomologyClass ht ne,
    finrank_span_singleton (coboundary_ne_zero ht ne), (h.crossedHomsEquiv ht).finrank_eq, finrank_fin_fun,
    add_left_inj] at rank

theorem finrank_member (ht : IsOpen (t.ker : Set D)) (ne : t ≠ 1) : finrank (PadicAlgCl p) (Member t) = k :=
  Subspace.dual_finrank_eq.trans (h.finrank_cohomology ht ne)

theorem finrank_cohomology_one : finrank (PadicAlgCl p) (cohomology (1 : Character p D)) = k + 1 := by
  rw [Free.cohomology_one, (h.crossedHomsEquiv (by simp)).finrank_eq, finrank_fin_fun]

theorem nielsen_schreier_index_formula {U : Subgroup D} (hU : IsOpen (U : Set D)) : ∃ y : Fin (k * U.index + 1) → U, IsFreeBasis p y := by
  have := U.quotient_finite_of_isOpen hU
  have := QuotientGroup.discreteTopology hU
  obtain ⟨b, hb⟩ : ∃ b : D ⧸ U, ∀ γ : D, γ • b = b ↔ γ ∈ U := ⟨_, Subgroup.ext_iff.1 (MulAction.stabilizer_quotient U)⟩
  have cont (g : D ⧸ U) : Continuous fun γ : D => γ • g := by fun_prop
  obtain ⟨T, s, card, one, step, ind⟩ := Free.exists_tree (x := x) (b := b) fun g =>
    h.dense_submonoid.exists_mem_open ((isOpen_discrete {g}).preimage (cont b)) (MulAction.exists_smul_eq D b g)
  have hs : ∀ g, s g • b = g := ind _ (by simp [one]) fun e he ih => by rw [step e he, mul_smul, ih]
  have fix (u : U) : u.1 • b = b := (hb u).2 u.2
  let κ (γ : D) (g : D ⧸ U) : U := ⟨(s (γ • g))⁻¹ * (γ * s g), by simp [← hb, hs, mul_smul, inv_smul_eq_iff]⟩
  have count : Nat.card ↥Tᶜ = k * U.index + 1 := by
    have := T.ncard_add_ncard_compl
    rw [Nat.card_prod, Nat.card_fin] at this
    rw [Nat.card_coe_set_eq, U.index_eq_card]
    linarith
  refine ⟨_, comp_equiv (x := fun e : ↥Tᶜ => κ (x e.1.1) e.1.2) ⟨Descent.Levels.isProPGroup_subgroup h.1 U,
    fun Q _ _ w hQ => existsUnique_of_exists_of_unique ?_ fun f f' hf hf' => ?_⟩ (Finite.equivFinOfCardEq count).symm⟩
  · obtain ⟨c, const, value, mul⟩ := h.exists_holonomy hU hQ (extend Subtype.val w 1)
    have tree : ∀ g, c (s g) b = 1 := ind _ (by simpa [one] using mul 1 1 b) fun e he ih => by
      rw [step e he, mul, ih, value, mul_one, hs]
      exact extend_apply' _ _ _ fun ⟨a, eq⟩ => a.2 (Set.mem_of_eq_of_mem eq he)
    refine ⟨.mk' (fun u => c u b) fun u v => by rw [Subgroup.coe_mul, mul, fix],
      (const.comp_continuous continuous_subtype_val).comp (· b), funext fun e => ?_⟩
    have : c (s (x e.1.1 • e.1.2) * κ (x e.1.1) e.1.2) b = c (x e.1.1 * s e.1.2) b := by simp only [κ, mul_inv_cancel_left]
    rw [mul, fix, mul (x _)] at this
    simp only [mul_one, tree, one_mul, hs, value] at this
    exact this.trans (Subtype.val_injective.extend_apply w 1 e)
  have mul (γ δ : D) (g) : κ (γ * δ) g = κ γ (δ • g) * κ δ g := Subtype.ext (by simp [κ, mul_assoc, mul_smul])
  have inv (γ : D) (g) : κ γ⁻¹ g = (κ γ (γ⁻¹ • g))⁻¹ := Subtype.ext (by simp [κ, mul_assoc])
  let H : Subgroup D :=
    { carrier := ⋂ g, (κ · g) ⁻¹' f.eqLocus f'
      one_mem' := Set.mem_iInter.2 fun g => Set.mem_of_eq_of_mem (x := κ 1 g) (by simp [κ]) (f.eqLocus f').one_mem
      mul_mem' := by simp +contextual [mul, mul_mem]
      inv_mem' := by simp +contextual [inv] }
  have closed : IsClosed (H : Set D) := isClosed_iInter fun g =>
    IsClosed.preimage ((((continuous_of_discreteTopology (f := s)).comp (cont g)).inv.mul
      (continuous_mul_const _)).subtype_mk _) ⟨hf.1.prodMk hf'.1 {a | a.1 ≠ a.2}⟩
  have mem := h.mem_of_isClosed H closed fun i => Set.mem_iInter.2 fun g => by
    by_cases he : (i, g) ∈ T
    · exact Set.mem_of_eq_of_mem (x := κ (x i) g) (Subtype.ext (inv_mul_eq_one.2 (step _ he))) (f.eqLocus f').one_mem
    · exact congrFun (hf.2.trans hf'.2.symm) ⟨_, he⟩
  ext u
  rw [← show κ u b = u by simp [κ, fix, one]]
  exact Set.mem_iInter.1 (mem u) b

end IsFreeBasis
end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
