import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.MayerVietoris
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Module CurveGroupOperations Exact

namespace Separating

variable {G L : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {P : Subgroup G}

theorem mul_self_mem_squares {x : G} (hx : x ∈ P) : x * x ∈ squares P :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x, hx, pow_two x⟩)

theorem commutator_mem_squares {a b : G} (ha : a ∈ P) (hb : b ∈ P) :
    a * b * (b * a)⁻¹ ∈ squares P := by
  simpa [mul_assoc] using mul_mem (mul_mem (mul_self_mem_squares ha)
    (mul_self_mem_squares (mul_mem (inv_mem ha) hb))) (mul_self_mem_squares (inv_mem hb))

theorem normal_of_squares_le {N : Subgroup G} (h : squares P ≤ N) : (N.subgroupOf P).Normal :=
  ⟨fun n hn g => by
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using
      N.mul_mem (h (commutator_mem_squares g.2 n.2)) (Subgroup.mem_subgroupOf.1 hn)⟩

theorem squares_le_kernel (hP : IsClosed (P : Set G)) {X : Set G} {f : G → ZMod 2}
    (hf : f ∈ homs (ZMod 2) P X) : squares P ≤ Exact.kernel hf := by
  refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
    (hf.1.preimage_isClosed_of_isClosed hP (isClosed_singleton (x := 0)))
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨P.pow_mem hx 2, by simp only [pow_two, hf.2.1 x hx x hx, CharTwo.add_self_eq_zero]⟩

theorem mem_squares_iff [CompactSpace G] [TotallyDisconnectedSpace G] (hP : IsClosed (P : Set G))
    {x : G} (hx : x ∈ P) : x ∈ squares P ↔ ∀ f ∈ homs (ZMod 2) P ∅, f x = 0 := by
  classical
  refine ⟨fun h f hf => (squares_le_kernel hP hf h).2, fun h => ?_⟩
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open
    ⟨squares P, Subgroup.isClosed_topologicalClosure _⟩).ge (Subgroup.mem_sInf.2 ?_)
  rintro N ⟨hN, hle : squares P ≤ N⟩
  have := normal_of_squares_le hle
  have : DiscreteTopology (P ⧸ N.subgroupOf P) :=
    QuotientGroup.discreteTopology (hN.preimage continuous_subtype_val)
  have hsq (a : P ⧸ N.subgroupOf P) : a ^ 2 = 1 := QuotientGroup.induction_on a fun a =>
    (pow_two _).trans ((QuotientGroup.eq_one_iff (a * a)).2 (hle (mul_self_mem_squares a.2)))
  let : CommGroup (P ⧸ N.subgroupOf P) :=
    { mul_comm := Commute.of_orderOf_dvd_two fun a => orderOf_dvd_of_pow_eq_one (hsq a) }
  let : Module (ZMod 2) (Additive (P ⧸ N.subgroupOf P)) := AddCommGroup.zmodModule hsq
  let c (y : P) : Additive (P ⧸ N.subgroupOf P) := .ofMul y
  suffices c ⟨x, hx⟩ = 0 from (QuotientGroup.eq_one_iff (N := N.subgroupOf P) ⟨x, hx⟩).1 this
  refine (forall_dual_apply_eq_zero_iff (ZMod 2) _).1 fun φ => ?_
  refine Eq.trans (by simp [hx]) <| h (fun y => if hy : y ∈ P then φ (c ⟨y, hy⟩) else 0)
    ⟨?_, fun a ha b hb => ?_, fun y hy => by simp [hy], by simp⟩
  · exact continuousOn_iff_continuous_domRestrict.2 <| ((continuous_of_discreteTopology (f := φ)).comp
      (f := c) QuotientGroup.continuous_mk).congr fun y => by simp
  · simp only [ha, hb, mul_mem ha hb, ↓reduceDIte, ← map_add]
    rfl

theorem isGaloisCover_squares [CompactSpace G] [TotallyDisconnectedSpace G]
    (hP : IsClosed (P : Set G)) (h : FiniteDimensional (ZMod 2) (homs (ZMod 2) P ∅)) :
    IsGaloisCover (squares P) P := by
  have := Module.finite_of_finite (ZMod 2) (M := homs (ZMod 2) P ∅)
  refine .of_normal hP ⟨fun x hx => (squares_le_kernel hP (X := ∅) (zero_mem _) hx).1, ?_⟩
    (normal_of_squares_le le_rfl)
  have : ((squares P).subgroupOf P : Set P) = ⋂ f : homs (ZMod 2) P ∅, {x : P | f.1 x = 0} :=
    Set.ext fun x => (mem_squares_iff hP x.2).trans (by simp)
  rw [this]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete {0}).preimage
    (f.2.1.comp_continuous continuous_subtype_val fun x => x.2)

variable {q : ℕ} [Fact q.Prime] {π : G →* LocalGalois q} {C : L → Subgroup G} {m : ℤ}
  (S : Skeleton π P C m)

theorem exists_flag (e : S.E) (v : S.V) : ∃ b, S.vertex b = v := by
  by_contra! h
  exact h (.inl (e, true)) (S.connected (fun w _ => w = v) (fun _ => .const _) (fun _ _ _ _ => .rfl)
    (fun _ _ => iff_of_false (h _) (h _)) v _ 1 1 rfl)

theorem valence_eq_card {U : Subgroup G} {v : S.V} (h : S.vertexGroup v ≤ U) :
    valence S U v = Nat.card {b // S.vertex b = v} := by
  rw [valence, inf_eq_right.2 h, ← Nat.card_coe_set_eq]
  exact Nat.card_congr ⟨fun c => c.1.1, fun b => coset _ _ b 1,
    fun c => (coset_congr _ (1 * (rep c)⁻¹).2).trans (coset_rep c), fun _ => rfl⟩

theorem isBridge_base {e : S.E} (h : IsBridge (ends S P) (coset P _ e 1)) :
    IsBridge (S.vertex ∘ .inl) e := by
  obtain ⟨ψ, hψ⟩ := h
  refine ⟨fun v => ψ (coset P _ v 1), fun e' => ?_⟩
  have hv v (x : P) : coset P S.vertexGroup v (1 * x) = coset P _ v 1 := coset_congr _ (by simp)
  have he : coset P S.edgeGroup e' (1 : P) = coset P _ e 1 ↔ e' = e :=
    ⟨fun h => (coset_eq_iff.1 h).1, fun h => h ▸ rfl⟩
  simpa only [IsLevel, ends_coset, hv, Ne, he, Function.comp] using hψ (coset P _ e' 1)

theorem exists_side {U : Subgroup G} (hU : ∀ a b : P, (a * b * (b * a : G)⁻¹ : G) ∈ U) {e : S.E}
    (he : IsBridge (ends S U) (coset U _ e 1)) (hle : S.edgeGroup e ≤ U) :
    ∃ Z : Set S.V, (∀ v ∈ Z, S.vertexGroup v ≤ U) ∧
      (∀ e' ≠ e, S.vertex (.inl (e', false)) ∈ Z ↔ S.vertex (.inl (e', true)) ∈ Z) ∧
      ∃ s, S.vertex (.inl (e, s)) ∈ Z := by
  obtain ⟨ψ, hψ⟩ := he
  let Z := {v | ∀ a : P, (∀ x, ψ (coset U _ v (a * x)) = ψ (coset U _ v x)) → (a : G) ∈ U}
  let F e' s (x : P) := ψ (ends S U (coset U _ e' x, s))
  have hZ e' s : S.vertex (.inl (e', s)) ∈ Z ↔
      ∀ a : P, (∀ x, F e' s (a * x) = F e' s x) → (a : G) ∈ U := forall_congr' fun a => by
    rw [(mul_right_surjective (S.t (.inl (e', s)))⁻¹).forall]
    simp only [F, ends_coset, mul_assoc]
  refine ⟨Z, fun v hv d hd => hv ⟨d, S.vertex_le v hd⟩ fun x =>
    congrArg ψ ((coset_congr v (y := x * ⟨d, S.vertex_le v hd⟩) (hU _ x)).trans (coset_mul v x hd)),
    fun e' hne => ?_, ?_⟩
  · have : F e' false = F e' true := funext fun x => (hψ _).2 fun h => hne (coset_eq_iff.1 h).1
    rw [hZ, hZ, this]
  have level (x : P) (hx : (x : G) ∉ U) : F e false x = F e true x := (hψ _).2 fun h => by
    obtain ⟨-, u, hu, z, hz, h⟩ := coset_eq_iff.1 h
    exact hx (by simpa [h] using mul_mem hu (hle hz))
  have hF s {x y : P} (h : (x * y⁻¹ : G) ∈ U) : F e s x = F e s y := by
    simp only [F, coset_congr (I := S.edgeGroup) e h]
  simp only [hZ]
  by_contra! hn
  obtain ⟨a, ha, haU⟩ := hn false
  obtain ⟨b, hb, hbU⟩ := hn true
  have h : F e false (a * b) = F e true 1 := by rw [ha, level b hbU, ← hb 1, mul_one]
  refine (hψ _).1 (Eq.trans (a := F e false 1) ?_ h) rfl
  by_cases hab : ((a * b : P) : G) ∈ U
  · exact (hF false (by simpa using hab)).symm
  · rw [level _ hab, hF true (x := a * b) (y := b * a) (hU a b), hb, ← level a haU, ← ha 1, mul_one]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjugates_of_isEmpty [IsEmpty L] (I : L → Subgroup G) : conjugates P I = ∅ := by
  simp [conjugates]

variable [IsEmpty L] [IsGaloisCover (squares P) P]

theorem three_le_valence (h : IsSharp (ZMod 2) P S) (hS : S.IsStable) (e : S.E) (v : S.V) :
    3 ≤ valence S (squares P) v := by
  let D := S.vertexGroup v
  let K := vertexClasses (ZMod 2) P S (coset P _ v 1)
  have hK (f : K) : f.1 ∈ homs (ZMod 2) D (conjugates D (S.flagGroup v)) := by
    have : f.1 ∈ homs (ZMod 2) (P ⊓ D) (conjugates D (S.flagGroup v)) :=
      vertexClasses_le (ZMod 2) P S (coset P S.vertexGroup v 1) f.2
    rwa [inf_eq_right.2 (S.vertex_le v)] at this
  have hrep (f : K) b (x : D) : f.1 (rep (coset (squares P ⊓ D) (S.flagGroup v) b x)) = f.1 x := by
    obtain ⟨u, hu, z, hz, hx⟩ := rep_coset (squares P ⊓ D) (S.flagGroup v) b x
    have hfu : f.1 u = 0 := by
      obtain ⟨_, g, hg, rfl⟩ := f
      exact (restriction_apply _ g hu.2).trans
        ((apply_conj hg (rep _).2 u).trans (squares_le_kernel S.isClosed hg hu.1).2)
    rw [hx, (hK f).2.1 _ (D.mul_mem hu.2 x.2) _ ((isCurveGroup S v).le b hz), (hK f).2.1 _ hu.2 _ x.2,
      hfu, (hK f).2.2.2 z ⟨b, 1, D.one_mem, by rwa [conjugate_one]⟩, zero_add, add_zero]
  let T : K × ({b // S.vertex b = v} → ZMod 2) →ₗ[ZMod 2]
      cusps (squares P ⊓ D) D (S.flagGroup v) → ZMod 2 :=
    (LinearMap.funLeft _ _ (fun c => (rep c : G)) ∘ₗ K.subtype).coprod
      (LinearMap.funLeft _ _ fun c => c.1.1)
  have hT : Function.Injective T := (injective_iff_map_eq_zero T).2 fun ⟨f, a⟩ h0 => by
    replace h0 b (x : D) : f.1 x + a b = 0 := hrep f b x ▸ congrFun h0 (coset _ _ b x)
    have ha b : a b = 0 := by simpa [apply_one_of_mem_homs (hK f)] using h0 b 1
    obtain ⟨b, hb⟩ := exists_flag S e v
    refine Prod.ext (Subtype.ext (funext fun x => ?_)) (funext ha)
    by_cases hx : x ∈ D
    exacts [by simpa [ha] using h0 ⟨b, hb⟩ ⟨x, hx⟩, (hK f).2.2.1 x hx]
  have := FiniteDimensional.of_injective (T ∘ₗ .inl _ _ _) (hT.comp LinearMap.inl_injective)
  have hle : finrank (ZMod 2) K + valence S P v ≤ valence S (squares P) v := by
    have := LinearMap.finrank_le_finrank_of_injective hT
    rwa [finrank_prod, finrank_functions, finrank_functions, ← valence_eq_card S (S.vertex_le v)] at this
  have hgenus : (finrank (ZMod 2) K + valence S P v : ℤ) = 2 + P.relIndex D * S.weight v :=
    h.vertex (coset P _ v 1)
  rw [Subgroup.relIndex_eq_one.2 (S.vertex_le v), Nat.cast_one, one_mul] at hgenus
  have := hS v
  omega

variable [CompactSpace G] (hπ : Continuous π) (hP : HasSurfaceRanks q P (fun l => C l ⊓ π.ker) m)
  (hq : q ≠ 2)
include hπ hP hq

theorem isBridge_of_squares {e : S.E} (he : IsBridge (ends S (squares P)) (coset _ _ e 1)) :
    IsBridge (ends S P) (coset P _ e 1) := by
  rw [(isSharp_padic _ S hP 2 hq.symm hπ).bridge] at he ⊢
  intro f hf y hy
  have hyP : y ∈ P := inertiaGroup_le S (.inl (e, true)) hy
  have hres := indicator_comp_mem_homs (f := .id G) continuous_id (squares P) (Set.mapsTo_id _) hf
  rw [Subgroup.comap_id, inf_eq_right.2 IsGaloisCover.isOpenIn.le] at hres
  simpa [mul_self_mem_squares hyP, hf.2.1 y hyP y hyP] using he _ hres _ (mul_mem hy hy)

theorem not_isBridge [TotallyDisconnectedSpace G] (hS : S.IsStable) (e : S.E) :
    ¬ IsBridge (ends S (squares P)) (coset _ _ e 1) := fun he => by
  have h := isSharp_zmod P S hP 2 hq.symm
  obtain ⟨Z, hZ, hside, s, hs⟩ := exists_side S (fun a b => commutator_mem_squares a.2 b.2) he
    fun y hy => (mem_squares_iff S.isClosed (inertiaGroup_le S (.inl (e, true)) hy)).2 fun f hf =>
      (h.bridge e).1 (isBridge_of_squares S hπ hP hq he) f (by rwa [conjugates_of_isEmpty]) y hy
  obtain ⟨b, hb, -, hleaf⟩ := (isForest_bridges (S.vertex ∘ .inl)).exists_leaf (Z := Z) (X := .univ)
    (b₀ := (e, s)) hside hs trivial fun b hb _ => isBridge_base S <| (h.bridge _).2 fun f hf y hy =>
      (apply_conj hf (S.t (.inl b)).2 y).symm.trans
        (squares_le_kernel S.isClosed hf (hZ _ hb (conj_mem_vertexGroup S (.inl b) hy))).2
  have h₃ := three_le_valence S h hS e (S.vertex (.inl b))
  rw [valence_eq_card S (v := S.vertex (.inl b)) (hZ _ hb),
    Nat.card_eq_one_iff_exists.2 ⟨⟨.inl b, rfl⟩, ?_⟩] at h₃
  · omega
  rintro ⟨b' | l, hb'⟩
  · exact Subtype.ext (congrArg Sum.inl (by_contra fun hne => hleaf b' hne hb' trivial))
  · exact (IsEmpty.false l).elim

theorem two_le_finrank (hS : S.IsStable) (e : S.E) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ q) :
    2 ≤ finrank ℚ_[ℓ] (homs ℚ_[ℓ] (squares P) (conjugates P S.vertexGroup)) := by
  have h := Finset.card_nsmul_le_sum .univ
    (fun c : Vertex S (squares P) => (valence S (squares P) c.1.1 : ℤ)) 3
    fun c _ => mod_cast three_le_valence S (isSharp_zmod P S hP 2 hq.symm) hS e _
  rw [sum_valence, Set.eq_empty_of_isEmpty (cusps (B := L) _ _ _), Set.ncard_empty, Finset.card_univ,
    Fintype.card_eq_nat_card, nsmul_eq_mul] at h
  have : Nonempty (Vertex S (squares P)) := ⟨coset _ _ S.nonempty.some 1⟩
  have := Nat.card_pos (α := Vertex S (squares P))
  have := (isSharp_padic (squares P) S hP ℓ hℓ hπ).graph
  omega

end Separating

open Separating in
theorem skeletonExact : SkeletonExact := by
  intro q _ G L _ _ _ _ _ _ _ π P C m S hπ hP
  have hU [IsEmpty L] (hq : q ≠ 2) : IsGaloisCover (squares P) P := isGaloisCover_squares S.isClosed <|
    conjugates_of_isEmpty (P := P) (fun l => C l ⊓ π.ker) ▸ (isSharp_zmod P S hP 2 hq.symm).finite
  refine ⟨S.lefschetz hπ hP, fun _ hS hq ℓ _ hℓ e => ?_, fun _ hS hq ⟨e⟩ => ?_⟩ <;> have := hU hq
  · exact exists_primitive_of_not_isBridge _ S hP ℓ hℓ (not_isBridge S hπ hP hq hS e)
  · exact two_le_finrank S hπ hP hq hS e

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
