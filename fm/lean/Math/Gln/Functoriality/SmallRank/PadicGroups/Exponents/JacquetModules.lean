import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.AdjacentChambers
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G2
open AdelicSymplecticBasics G1 G4
open Polynomial
section alg
variable {G Y : Type} [Group G] [AddCommGroup Y] [Module ℂ Y]
def JacquetKernel₂ (S : Set (G → Y)) (U : Subgroup G) : Submodule ℂ (G → Y) :=
  Submodule.span ℂ {x | ∃ u ∈ U, ∃ h ∈ S, x = rt u h - h}
theorem aeval_mem {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {W : Submodule ℂ V}
    (h : ∀ x ∈ W, T x ∈ W) (p : ℂ[X]) : ∀ x ∈ W, aeval T p x ∈ W := by
  induction p using Polynomial.induction_on with
  | C a => intro x hx; simpa using W.smul_mem a hx
  | add p q hp hq => intro x hx; simpa using W.add_mem (hp x hx) (hq x hx)
  | monomial k a ih =>
    intro x hx
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Module.End.mul_apply]; exact ih _ (h x hx)
theorem rtL_mem_JU_of_normalizes {S : Set (G → Y)} {U : Subgroup G} {t : G} (hS : ∀ h ∈ S, rt t h ∈ S)
    (hU : ∀ u ∈ U, t * u * t⁻¹ ∈ U) : ∀ x ∈ JacquetKernel₂ S U, rtL t x ∈ JacquetKernel₂ S U := by
  intro x hx
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_) (Submodule.mem_map_of_mem hx)
  rintro _ ⟨u, hu, h, hh, rfl⟩
  refine Submodule.subset_span ⟨_, hU u hu, _, hS h hh, ?_⟩
  change rt t (rt u h - h) = _
  funext g; simp [rt, mul_assoc]
theorem eig_root {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {W : Submodule ℂ V}
    (h : ∀ x ∈ W, T x ∈ W) {ξ : V} {c : ℂ} (h1 : ξ ∉ W) (h2 : T ξ - c • ξ ∈ W) {p : ℂ[X]}
    (hp : aeval T p ξ ∈ W) : p.eval c = 0 := by
  by_contra hc
  have e := X_sub_C_mul_divByMonic_eq_sub_modByMonic p c
  rw [modByMonic_X_sub_C_eq_C_eval, mul_comm] at e
  have e2 := congrArg (fun q => aeval T q ξ) e
  simp only [map_mul, map_sub, aeval_X, aeval_C, Module.End.mul_apply, LinearMap.sub_apply,
    Module.algebraMap_end_apply] at e2
  have := aeval_mem h (p /ₘ (X - C c)) _ h2
  rw [map_sub, e2] at this
  exact h1 ((W.smul_mem_iff hc).1 (by simpa using W.sub_mem hp this))
theorem jacEig_root {V : Submodule ℂ (G → Y)} (hV : IsRightInvariantSpace V) {U : Subgroup G} {t : G}
    (hU : ∀ u ∈ U, t * u * t⁻¹ ∈ U) {p : ℂ[X]} (hp : ∀ f ∈ V, aeval (rtL t) p f ∈ JacquetKernel₂ V U) {c : ℂ}
    (h : JacEig V U t c) : p.eval c = 0 :=
  let ⟨ξ, a, b, d⟩ := h
  eig_root (rtL_mem_JU_of_normalizes (hV t) hU) b d (hp ξ a)
theorem filt {V : Type} [AddCommGroup V] [Module ℂ V] {T : Module.End ℂ V} {W : Submodule ℂ V}
    (h : ∀ x ∈ W, T x ∈ W) (R : ℂ → Prop) (S : ℕ → Set V) (h0 : ∀ x ∈ S 0, x = 0) (N : ℕ)
    (hs : ∀ j < N, ∃ p : ℂ[X], (∀ x, p.eval x = 0 → R x) ∧
      ∀ f ∈ S (j + 1), aeval T p f ∈ Submodule.span ℂ (S j) ⊔ W) :
    ∃ p : ℂ[X], (∀ x, p.eval x = 0 → R x) ∧ ∀ f ∈ S N, aeval T p f ∈ W := by
  induction N with
  | zero => exact ⟨1, by simp, fun f hf => by simp [h0 f hf]⟩
  | succ N ih =>
    obtain ⟨p, a, b⟩ := ih fun j hj => hs j (by omega)
    obtain ⟨q, c, d⟩ := hs N (by omega)
    refine ⟨p * q, fun x hx => ?_, fun f hf => ?_⟩
    · rw [eval_mul, mul_eq_zero] at hx; exact hx.elim (a x) (c x)
    · obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (d f hf)
      rw [map_mul, Module.End.mul_apply, ← e, map_add]
      exact W.add_mem (Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 b)
        (Submodule.mem_map_of_mem hy)) (aeval_mem h p z hz)
theorem mem_JU_submodule_of_mem_of_smooth [TopologicalSpace G] [IsTopologicalGroup G] {S : Set (G → Y)} {U : Subgroup G}
    (hS : ∀ h ∈ S, FSmooth h)
    (hU : ∀ C, IsCompact C → C ⊆ U → ∃ J : Subgroup G, J ≤ U ∧ IsCompact (J : Set G) ∧ C ⊆ (J : Set G))
    {A : Submodule ℂ (G → Y)} {f : G → Y} (hA : f ∈ A) (hf : FSmooth f)
    (h : f ∈ JacquetKernel₂ S U) : f ∈ JacquetKernel₂ A U := by
  classical
  obtain ⟨m, c, x, e⟩ := Submodule.mem_span_set'.1 h
  choose u hu h hh ex using fun i => (x i).2
  obtain ⟨J, JU', hJ, uJ⟩ := hU (Set.range u) (Set.finite_range u).isCompact (by rintro _ ⟨i, rfl⟩; exact hu i)
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  let B : Subgroup J := (stab f ⊓ ⨅ i, stab (h i)).subgroupOf J
  have hB : IsOpen (B : Set J) := by
    refine IsOpen.preimage continuous_subtype_val (t := ((stab f ⊓ ⨅ i, stab (h i) : Subgroup G) : Set G)) ?_
    rw [Subgroup.coe_inf, Subgroup.coe_iInf]
    exact IsOpen.inter hf (isOpen_iInter_of_finite fun i => hS _ (hh i))
  have : Finite (J ⧸ B) := Subgroup.quotient_finite_of_isOpen B hB
  have : B.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let N := B.normalCore
  have := Fintype.ofFinite (J ⧸ N)
  let av : (G → Y) →ₗ[ℂ] (G → Y) := ∑ q : J ⧸ N, rtL (q.out : J).1
  have k : ∀ i, av (x i).1 = 0 := fun i => by
    have fx : ∀ j : J, rt ((QuotientGroup.mk j : J ⧸ N).out).1 (h i) = rt j.1 (h i) := fun j => by
      obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul N j
      have : y.1.1 ∈ stab (h i) := Subgroup.mem_iInf.1 (B.normalCore_le y.2).2 i
      rw [hy, Subgroup.coe_mul, rightTranslate_mul₂, mem_stab.1 this]
    obtain ⟨u', hu'⟩ : ∃ u' : J, u'.1 = u i := ⟨⟨u i, uJ ⟨i, rfl⟩⟩, rfl⟩
    rw [ex, map_sub, sub_eq_zero, ← hu']
    simp only [av, LinearMap.sum_apply]
    refine Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk u' : J ⧸ N)) _ _ fun q => ?_
    change rt _ (rt _ _) = rt _ _
    have : Equiv.mulRight (QuotientGroup.mk u' : J ⧸ N) q = QuotientGroup.mk (q.out * u') := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl
    rw [this, fx, rightTranslate_rightTranslate]
    rfl
  have k2 : av f = 0 := by rw [← e, map_sum]; simp [k]
  have k3 : (Fintype.card (J ⧸ N) : ℂ) • f = -∑ q : J ⧸ N, (rt (q.out : J).1 f - f) := by
    rw [Finset.sum_sub_distrib]
    simp only [av, LinearMap.sum_apply] at k2
    change ∑ q : J ⧸ N, rt (q.out : J).1 f = 0 at k2
    rw [k2]; simp [Nat.cast_smul_eq_nsmul]
  refine (Submodule.smul_mem_iff _ (s := (Fintype.card (J ⧸ N) : ℂ)) (by simp)).1 ?_
  rw [k3]
  exact neg_mem (sum_mem fun q _ => Submodule.subset_span ⟨_, JU' (q.out).2, f, hA, rfl⟩)
theorem ann_prod' {R ι : Type} [CommRing R] [Algebra ℂ R] [Fintype ι]
    (Φ : R →ₐ[ℂ] Module.End ℂ Y) (x : ι → R) (W : Submodule ℂ Y) (B : ι → ℝ)
    (h : ∀ i, ∃ p : ℂ[X], p.Monic ∧ (∀ a, p.eval a = 0 → ‖a‖ ≤ B i) ∧ ∀ y, aeval (Φ (x i)) p y ∈ W) :
    ∃ p : ℂ[X], (∀ a, p.eval a = 0 → ‖a‖ ≤ ∏ i, B i) ∧ ∀ y, aeval (Φ (∏ i, x i)) p y ∈ W := by
  let I : Ideal R :=
    { carrier := {a | ∀ y, Φ a y ∈ W}
      zero_mem' := fun y => by simp
      add_mem' := fun a b y => by rw [map_add]; exact W.add_mem (a y) (b y)
      smul_mem' := fun c a h y => by rw [smul_eq_mul, mul_comm, map_mul]; exact h _ }
  have k : ∀ (a : R) (p : ℂ[X]), aeval (Ideal.Quotient.mkₐ ℂ I a) p = 0 ↔
      ∀ y, aeval (Φ a) p y ∈ W := fun a p => by
    rw [aeval_algHom_apply, aeval_algHom_apply]
    exact Ideal.Quotient.eq_zero_iff_mem
  choose p hp hr e using h
  set s := Ideal.Quotient.mkₐ ℂ I (∏ i, x i) with hs
  have hi : IsIntegral ℂ s := by
    rw [hs, map_prod]; exact IsIntegral.prod _ fun i _ => ⟨p i, hp i, (k _ _).2 (e i)⟩
  refine ⟨minpoly ℂ s, fun a ha => ?_, (k _ _).1 (minpoly.aeval ℂ s)⟩
  have nu : ¬IsUnit (s - algebraMap ℂ _ a) := fun hu => by
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 ha
    have m := minpoly.monic hi
    have hq' : q.Monic := (monic_X_sub_C a).of_mul_monic_left (hq ▸ m)
    have z := minpoly.aeval ℂ s
    rw [hq, map_mul, map_sub, aeval_X, aeval_C, hu.mul_right_eq_zero] at z
    have := minpoly.min ℂ s hq' z
    rw [hq, degree_mul, degree_X_sub_C, degree_eq_natDegree hq'.ne_zero] at this
    norm_cast at this; omega
  obtain ⟨M, hM, hm⟩ := exists_max_ideal_of_mem_nonunits nu
  let ψ := (Ideal.Quotient.mkₐ ℂ M).comp (Ideal.Quotient.mkₐ ℂ I)
  have r : ∀ i, ∃ b, ‖b‖ ≤ B i ∧ ψ (x i) = algebraMap ℂ _ b := fun i => by
    have z : aeval (ψ (x i)) (p i) = 0 := by
      rw [AlgHom.comp_apply, aeval_algHom_apply, (k _ _).2 (e i), map_zero]
    rw [(IsAlgClosed.splits (p i)).eq_prod_roots_of_monic (hp i), map_multiset_prod,
      Multiset.prod_eq_zero_iff] at z
    simp only [Multiset.mem_map, exists_exists_and_eq_and] at z
    obtain ⟨b, hb, z⟩ := z
    exact ⟨b, hr i b (isRoot_of_mem_roots hb), by simpa [sub_eq_zero] using z⟩
  choose b hb eb using r
  have : a = ∏ i, b i := by
    apply (algebraMap ℂ ((R ⧸ I) ⧸ M)).injective
    have := Ideal.Quotient.eq_zero_iff_mem.2 hm
    rw [map_sub, sub_eq_zero] at this
    rw [map_prod, ← Finset.prod_congr rfl fun i _ => eb i, ← map_prod]
    exact this.symm
  rw [this, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hb i
end alg
end SymplecticTransfer.G2
