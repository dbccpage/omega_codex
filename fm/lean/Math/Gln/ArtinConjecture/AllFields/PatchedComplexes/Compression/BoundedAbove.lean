import Gln.ArtinConjecture.AllFields.PatchedComplexes.Compression.PolarMaps
import Gln.ArtinConjecture.AllFields.PatchedComplexes.OneModule.ColonIdeals
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Defs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.Compression₂
open CategoryTheory IsLocalRing
open Ideal (span)
variable {A R : Type} [CommRing A] [CommRing R] {E X : Cx A} {𝔟 𝔯 : Ideal A} {j : ℤ} {r p q : ℕ} {u : Fin (r + 1) → A} {σ : Fin (r + 1)}

theorem down {P : ℤ → Prop} (j : ℤ) (top : ∀ i > j, P i) (step : ∀ i ≤ j, P (i + 1) → P i) (i) : P i :=
  if h : i > j then top i h else step i (by omega) (down j top step (i + 1))
termination_by (j + 1 - i).toNat

section
variable {M : Type} [AddCommGroup M] [Module A M] {m : M} {x y : A}

theorem mem_sup_smul {N : Submodule A M} : m ∈ N ⊔ span {x} • ⊤ ↔ ∃ n, m - x • n ∈ N := by
  simp [Submodule.mem_sup, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists, ← eq_sub_iff_add_eq]

theorem ann_free (_ : Module.Free A M) (h : Ann 𝔟 x y) (hm : x • m ∈ 𝔟 • (⊤ : Submodule A M)) : m ∈ (𝔟 ⊔ span {y}) • (⊤ : Submodule A M) := by
  have b := Module.Free.chooseBasis A M
  rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ((h _).1 (by simpa using small_map (b.coord i) hm)) trivial

end

theorem bdy_sup_eq_sup_smul_top (𝔠 : Ideal A) (i) : boundary₂ E (𝔟 ⊔ 𝔠) i = boundary₂ E 𝔟 i ⊔ 𝔠 • ⊤ := by rw [boundary₂, boundary₂, Submodule.sup_smul, sup_assoc]

theorem exactAt_iff (i) : E.ExactAt i ↔ cyc E ⊥ i ≤ boundary₂ E ⊥ i := by
  rw [E.exactAt_iff' (i - 1) i (i + 1) (by simp) (by simp), ShortComplex.moduleCat_exact_iff_ker_sub_range, cyc, boundary₂]
  simp only [Submodule.bot_smul, sup_bot_eq]
  rfl

variable (bd : ∀ i > j, Subsingleton (E.X i))
include bd

theorem all_cyc (v : E.X j) : v ∈ cyc E 𝔟 j := (mem_cyc_iff rfl).2 (mem_eq (zero_mem _) ((bd _ (lt_add_one j)).elim _ _))

theorem isTop_iff : IsTop E 𝔟 j 𝔯 ↔ ∃ ε : E.X j →ₗ[A] A ⧸ 𝔯, Function.Surjective ε ∧ ∀ v, ε v = 0 ↔ v ∈ boundary₂ E 𝔟 j := by
  constructor
  · rintro ⟨-, v, -, a, b⟩
    let f := LinearMap.toSpanSingleton A _ (cl 𝔟 v)
    obtain rfl : LinearMap.ker f = 𝔯 := Ideal.ext fun x => smul_cl_eq_zero.trans (b x)
    let e := (f.quotKerEquivOfSurjective (by rintro ⟨y⟩; exact (a y (all_cyc bd y)).imp fun _ h => (cl_eq_smul.2 h).symm)).symm
    exact ⟨e.toLinearMap ∘ₗ cl 𝔟, e.surjective.comp (Submodule.mkQ_surjective _), fun v => e.map_eq_zero_iff.trans cl_eq_zero⟩
  · rintro ⟨ε, s, k⟩
    obtain ⟨v, hv⟩ := s 1
    have e (a : A) : ε (a • v) = Ideal.Quotient.mk 𝔯 a := by rw [map_smul, hv, ← Algebra.algebraMap_eq_smul_one]; rfl
    exact ⟨fun i l _ _ => mem_eq (zero_mem _) ((bd i l).elim _ _), v, all_cyc bd v,
      fun y _ => (Ideal.Quotient.mk_surjective (ε y)).imp fun a h => by rw [← k, map_sub, e, h, sub_self],
      fun a => by rw [← k, e, Ideal.Quotient.eq_zero_iff_mem]⟩

theorem line_step (h : IsLine E 𝔟 j 𝔯) (ff : IsTermwiseFiniteFree E) {S : Set A} (hS : ∀ x ∈ S, ∃ y ∈ S, Ann 𝔟 x y ∧ Ann 𝔯 x y) {x} (hx : x ∈ S) :
    IsLine E (𝔟 ⊔ span {x}) j (𝔯 ⊔ span {x}) := by
  obtain ⟨v, -, gen, ann⟩ := h.gen
  replace gen (y) := gen y (all_cyc bd y)
  have ann' (x a) : a • v ∈ boundary₂ E (𝔟 ⊔ span {x}) j ↔ a ∈ 𝔯 ⊔ span {x} := by
    rw [bdy_sup_eq_sup_smul_top, mem_sup_smul, OneModule₂.mem_sup]
    exact ⟨fun ⟨n, k⟩ => (gen n).imp fun c l => (ann _).1 (by ent add_mem k (Submodule.smul_mem _ x l)), fun ⟨c, k⟩ => ⟨c • v, by ent (ann _).2 k⟩⟩
  refine ⟨⟨fun i l _ _ => mem_eq (zero_mem _) ((bd i l).elim _ _), v, all_cyc bd v,
    fun y _ => (gen y).imp fun _ k => bdy_le_bdy_of_le le_sup_left k, ann' x⟩, fun i => ?_⟩
  refine down (P := fun i => ∀ x ∈ S, i < j → cyc E (𝔟 ⊔ span {x}) i ≤ boundary₂ E (𝔟 ⊔ span {x}) i) j (fun i _ _ _ _ => by omega)
    (fun i _ ih x hx l a ha => ?_) i x hx
  obtain ⟨y, hy, A₁, A₂⟩ := hS x hx
  rw [mem_cyc_iff rfl, Submodule.sup_smul, mem_sup_smul] at ha
  obtain ⟨w, hw⟩ := ha
  have xw : x • w ∈ boundary₂ E 𝔟 (i + 1) := (mem_boundaries_iff_sub_mem_smul_top rfl).2 ⟨a, by ent neg_mem hw⟩
  have : w ∈ boundary₂ E (𝔟 ⊔ span {y}) (i + 1) := by
    obtain rfl | l := (Int.add_one_le_of_lt l).eq_or_lt
    · obtain ⟨c, k⟩ := gen w
      ent add_mem (bdy_le_bdy_of_le le_sup_left k) ((ann' y c).2 ((A₂ c).1 ((ann _).1 (by ent sub_mem xw (Submodule.smul_mem _ x k)))))
    · exact ih y hy l ((mem_cyc_iff rfl).2 (ann_free (ff _).2 A₁ (by ent (mem_cyc_iff rfl).1 (boundaries_le_cycles₃ xw))))
  rw [bdy_sup_eq_sup_smul_top, mem_sup_smul] at this ⊢
  obtain ⟨n, hn⟩ := this
  obtain ⟨t, ht⟩ := (mem_boundaries_iff_sub_mem_smul_top rfl).1 hn
  exact ⟨t, h.below i l ((mem_cyc_iff rfl).2 (by
    ent add_mem (add_mem hw (Submodule.smul_mem _ x ht)) (Submodule.smul_mem_smul (OneModule₂.ann_mul A₁) (Submodule.mem_top (x := n)))))⟩

theorem null_above (ff : IsTermwiseFiniteFree E) {n k} {f : Mat E X} (ch : IsChainMapMod 𝔟 n f) (ex : ∀ i > k, cyc X 𝔟 i ≤ boundary₂ X 𝔟 i) :
    ∀ l, ∀ i > k, l + n = i → f l i ∈ nulls E X 𝔟 l i := by
  refine down j (fun l h i _ _ => mem_eq (zero_mem _) (LinearMap.ext fun v => by simp [(bd l h).elim v 0])) fun l _ ih i lt e => ?_
  obtain ⟨i, rfl⟩ : ∃ i', i = i' - 1 := ⟨i + 1, by omega⟩
  obtain ⟨a, b, h⟩ := ih i (by omega) (by omega)
  obtain ⟨_, _⟩ := ff l
  have B := Module.Free.chooseBasis A (E.X l)
  have c (v) : f l (i - 1) v - n.negOnePow • a (dif E l _ v) ∈ cyc X 𝔟 (i - 1) := (mem_cyc_iff (sub_add_cancel i 1)).2 (by
    refine mem_eq (Submodule.smul_of_tower_mem _ n.negOnePow (sub_mem (small_apply h (dif E l _ v)) (small_apply (ch.entry l (l + 1) (i - 1) i) v))) ?_
    obtain s | s := Int.units_eq_one_or n.negOnePow <;> simp [s] <;> abel)
  choose t ht using fun s => (mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel (i - 1) 1)).1 (ex _ lt (c (B s)))
  refine ⟨B.constr A t, n.negOnePow • a, mem_eq (Submodule.sum_mem _ (t := .univ) fun s _ => small_map (LinearMap.smulRightₗ (B.coord s)) (ht s))
    (B.ext fun s => ?_)⟩
  classical
  simp only [LinearMap.sum_apply, LinearMap.smulRightₗ_apply_apply]
  simp [Finsupp.single_apply]
  abel

theorem bounded [IsLocalRing A] {Φ : Frame r E X} {g Z dZ} (h : Φ.PreLaws p u g Z dZ) (c : Φ.IsCut p u g) (le : spanPSupIU p u ≤ maximalIdeal A)
    (min : OperatorCalculus.Minimal X) (ex : ∀ i > j - g, cyc X (spanPSupIU p u) i ≤ boundary₂ X (spanPSupIU p u) i) : ∀ i > j - g, Subsingleton (X.X i) := fun i lt => by
  obtain ⟨b, pol⟩ := c.polar
  obtain ⟨ends, k, t⟩ := (polar_iff h).1 pol
  obtain ⟨k', t'⟩ := ends false
  have a := (Submodule.sub_mem_iff_left _ (Submodule.sum_mem _ fun η _ => (t.into η).pre_nulls
    (null_above bd c.ffE (t.out η) ex (i + (g + r - deg η)) i lt (add_neg_cancel_right _ _)) i rfl)).1 (t.eq i)
  have b := t'.eq (i + 1)
  rw [Finset.sum_eq_zero fun η _ => LinearMap.ext fun v => by
    have := bd (i + 1 + (deg η + g)) (by have := deg_nonneg η; omega)
    exact (congrArg (k' η _ _) (this.elim _ 0)).trans (map_zero _), sub_zero] at b
  have := (c.ffX i).1
  refine (Submodule.subsingleton_iff A).1 (subsingleton_of_bot_eq_top (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) ⊤
    Module.Finite.fg_top (fun v _ => ?_) (maximalIdeal_le_jacobson _)).symm)
  obtain ⟨w, hw, e⟩ := (c.tri (maximalIdeal A)).surj i (fun x hx _ => map_cyc (mem_nulls_of_le b le) hx) v (min i (i + 1) ⟨v, rfl⟩)
  exact sup_le (min (i - 1) i) le_rfl ((Submodule.sub_mem_iff_left _ (map_cyc (mem_nulls_of_le a le) hw)).1 e)

omit bd

variable (u σ) in
inductive Next (N : A) : Fin (r + 1) → A → A → Prop
  | root : Next N σ (u σ) N
  | norm : Next N σ N (u σ)
  | reg (a) : a ≠ σ → Next N a (u a) 0
  | zero (a) : Next N a 0 1
  | one (a) : Next N a 1 0

theorem Next.start (N : A) (a) : ∃ y, Next u σ N a (u a) y := by
  obtain rfl | h := eq_or_ne a σ
  exacts [⟨_, .root⟩, ⟨_, .reg a h⟩]

theorem Next.ann [IsLocalRing R] [IsNoetherianRing R] (f : A →+* R) (hu : IsUnits p q (f ∘ u) σ) {w} (hw : u σ * (u σ ^ (q - 1) + p * w) = 0)
    (J : Finset (Fin (r + 1))) {a x y} (ha : a ∉ J) (h : Next u σ (u σ ^ (q - 1) + p * w) a x y) : Ann (span ((f ∘ u) '' J)) (f x) (f y) := by
  have key (J : Set (Fin (r + 1))) {a x y} (ha : a ∉ J) (h : Next u σ (u σ ^ (q - 1) + p * w) a x y) (reg : Reg (span ((f ∘ u) '' J)) (p : R)) :
      Ann (span ((f ∘ u) '' J)) (f x) (f y) ∧ Reg (span ((f ∘ u) '' J) ⊔ span {f x}) (p : R) := by
    have z : x * y = 0 := by cases h; exacts [hw, (mul_comm _ _).trans hw, by simp, by simp, by simp]
    refine OneModule₂.swap hu.p_mem reg (by simp [← map_mul, z]) ?_
    rw [sup_comm]
    have e : Ideal.Quotient.mk (span {(p : R)} ⊔ span ((f ∘ u) '' J)) (f (u σ ^ (q - 1) + p * w)) = Ideal.Quotient.mk _ (f (u σ) ^ (q - 1)) :=
      Ideal.Quotient.eq.2 (Ideal.mem_sup_left (by simp [Ideal.mem_span_singleton]))
    cases h with
    | root => rw [OneModule₂.ann_quot, e, ← OneModule₂.ann_quot]; exact hu.free J ha
    | norm => rw [OneModule₂.ann_quot, e, ← OneModule₂.ann_quot]; exact OneModule₂.ann_symm (hu.free J ha)
    | reg a n => rw [map_zero]; exact OneModule₂.ann_zero.2 (hu.reg J a n ha)
    | zero | one => simp [Ann]
  refine (key J ha h ?_).1
  clear ha
  induction J using Finset.induction with
  | empty => simpa using hu.reg_p
  | insert a J ha ih => rw [Finset.coe_insert, OneModule₂.span_image_insert]; exact (key J ha (Next.start _ a).choose_spec ih).2

include bd in
theorem reduce [IsLocalRing A] [IsNoetherianRing A] (h : IsLine E ⊥ j 𝔯) (ff : IsTermwiseFiniteFree E) (hu : IsUnits p q u σ) [IsLocalRing (A ⧸ 𝔯)]
    (hu' : IsUnits p q (Ideal.Quotient.mk 𝔯 ∘ u) σ) : IsLine E (ParameterIdeal u) j (𝔯 ⊔ ParameterIdeal u) := by
  suffices k : ∀ J : Finset (Fin (r + 1)), IsLine E (span (u '' J)) j (𝔯 ⊔ span (u '' J)) by simpa using k .univ
  obtain ⟨w, hw⟩ := OneModule₂.exists_norm hu.toIsRoot
  intro J
  induction J using Finset.induction with
  | empty => simpa
  | insert a J ha ih =>
    rw [Finset.coe_insert, OneModule₂.span_image_insert, ← sup_assoc]
    refine line_step bd ih ff (S := {x | ∃ y, Next u σ (u σ ^ (q - 1) + p * w) a x y})
      (fun x ⟨y, n⟩ => ⟨y, ?_, n.ann (.id A) hu hw J ha, fun z => ?_⟩) (Next.start _ a)
    · cases n
      exacts [⟨_, .norm⟩, ⟨_, .root⟩, ⟨_, .zero _⟩, ⟨_, .one _⟩, ⟨_, .zero _⟩]
    · rw [sup_assoc, sup_comm 𝔯, sup_comm 𝔯, ← Ideal.mem_quotient_iff_mem_sup, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_sup,
        Ideal.map_span, Ideal.map_span, ← Set.image_comp, Set.image_singleton, map_mul]
      exact n.ann _ hu' hw J ha _

end ArtinAllFields.CyclicPatchedModules.Compression₂
