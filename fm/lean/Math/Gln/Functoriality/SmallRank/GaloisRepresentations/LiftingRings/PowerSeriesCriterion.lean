import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FlagStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.ImprimitiveImage.Arithmetic
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FrobeniusReciprocity
section

namespace LiftingRingComputation

open MvPolynomial IsLocalRing

universe u

variable {E : Type u} [Field E] {n : ℕ}

theorem approx {A : Type u} [CommRing A] [Algebra E A] (r : Fin n → A) (J : Ideal A)
    (hJ : J = Ideal.span (Set.range r)) (h : ∀ a, ∃ c : E, a - algebraMap E A c ∈ J) (N : ℕ)
    (a : A) : ∃ p : MvPolynomial (Fin n) E, a - aeval r p ∈ J ^ N := by
  have hmap : J = (idealOfVars (Fin n) E).map (aeval r : MvPolynomial (Fin n) E →ₐ[E] A) := by
    rw [hJ, idealOfVars, Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp
  have key : ∀ N, ∀ a ∈ J ^ N, ∃ p : MvPolynomial (Fin n) E, a - aeval r p ∈ J ^ (N + 1) := by
    intro N a ha
    have ha' := ha
    rw [hmap, ← Ideal.map_pow, Ideal.map] at ha'
    have hle : Ideal.span ((aeval r : MvPolynomial (Fin n) E →ₐ[E] A) ''
      ((idealOfVars (Fin n) E) ^ N : Ideal _)) = J ^ N := by rw [hmap, ← Ideal.map_pow, Ideal.map]
    clear ha
    induction ha' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, -, rfl⟩ := hx
      exact ⟨p, by simp⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by convert add_mem hp hq using 1; rw [map_add]; ring⟩
    | smul b x hx' hx =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨c, hc⟩ := h b
      have hx'' : x ∈ J ^ N := hle ▸ hx'
      refine ⟨C c * p, ?_⟩
      have h1 : x * (b - algebraMap E A c) ∈ J ^ (N + 1) := by
        rw [pow_succ]
        exact Ideal.mul_mem_mul hx'' hc
      convert add_mem h1 (Ideal.mul_mem_left _ (algebraMap E A c) hp) using 1
      rw [map_mul, aeval_C, smul_eq_mul]
      ring
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := key N _ hp
    exact ⟨p + q, by convert hq using 1; rw [map_add]; ring⟩

theorem eq_span_of_le_span_sup_sq_via_nakayama {A : Type u} [CommRing A] (r : Fin n → A) (J : Ideal A) (hfg : J.FG)
    (hj : J ≤ (⊥ : Ideal A).jacobson) (hr : ∀ i, r i ∈ J)
    (h : J ≤ Ideal.span (Set.range r) ⊔ J ^ 2) : J = Ideal.span (Set.range r) := by
  refine le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot hfg hj ?_)
    (Ideal.span_le.2 (Set.range_subset_iff.2 hr))
  rwa [smul_eq_mul, ← sq]

theorem X_mem (i : Fin n) : (X i : MvPolynomial (Fin n) E) ∈ idealOfVars (Fin n) E :=
  Ideal.subset_span ⟨i, rfl⟩

theorem taylor (p : MvPolynomial (Fin n) E) : ∃ (c₀ : E) (c : Fin n → E),
    p - C c₀ - ∑ i, c i • X i ∈ idealOfVars (Fin n) E ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, c, h⟩ := hp
    obtain ⟨a', c', h'⟩ := hq
    refine ⟨a + a', c + c', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    ring
  | mul_X p j hp =>
    obtain ⟨a, c, h⟩ := hp
    refine ⟨0, Pi.single j a, ?_⟩
    have h1 : (∑ i, c i • X i) * X j ∈ idealOfVars (Fin n) E ^ 2 := by
      rw [sq]
      exact Ideal.mul_mem_mul (Ideal.sum_mem _ fun i _ => by
        rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (X_mem i)) (X_mem j)
    convert add_mem (Ideal.mul_mem_right (X j) _ h) h1 using 1
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same,
      smul_eq_C_mul, map_zero]
    ring

theorem taylor0 (p : MvPolynomial (Fin n) E) : ∃ c₀ : E, p - C c₀ ∈ idealOfVars (Fin n) E := by
  obtain ⟨a, c, h⟩ := taylor p
  refine ⟨a, ?_⟩
  have h1 : ∑ i, c i • X i ∈ idealOfVars (Fin n) E := Ideal.sum_mem _ fun i _ => by
    rw [smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (X_mem i)
  simpa using add_mem (Ideal.pow_le_self two_ne_zero h) h1

abbrev TruncatedPolynomialRing (E : Type u) [Field E] (n N : ℕ) : Type u :=
  MvPolynomial (Fin n) E ⧸ idealOfVars (Fin n) E ^ N

theorem nil_of_mem {N : ℕ} {p : MvPolynomial (Fin n) E} (h : p ∈ idealOfVars (Fin n) E) :
    IsNilpotent (Ideal.Quotient.mk _ p : TruncatedPolynomialRing E n N) :=
  ⟨N, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_mem_pow h N⟩

theorem exists_isNilpotent_sub_algebraMap {N : ℕ} (a : TruncatedPolynomialRing E n N) : ∃ c : E, IsNilpotent (a - algebraMap E _ c) := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨c, hc⟩ := taylor0 p
  exact ⟨c, nil_of_mem hc⟩

theorem artinian_PN_succ (N : ℕ) : IsArtinLocalAlgebra E (TruncatedPolynomialRing E n (N + 1)) := by
  have aug : TruncatedPolynomialRing E n (N + 1) →ₐ[E] E := Ideal.Quotient.liftₐ _ (aeval fun _ => 0) fun a ha => by
    have : idealOfVars (Fin n) E ≤ RingHom.ker (aeval (R := E) fun _ : Fin n => (0 : E)) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simp)
    exact this (Ideal.pow_le_self (Nat.succ_ne_zero N) ha)
  have : Nontrivial (TruncatedPolynomialRing E n (N + 1)) := aug.toRingHom.domain_nontrivial
  refine ⟨?_, ?_, ⟨aug⟩⟩
  · have : Algebra.IsIntegral E (TruncatedPolynomialRing E n (N + 1)) := ⟨fun a => by
      obtain ⟨c, k, hk⟩ := exists_isNilpotent_sub_algebraMap a
      have h1 : IsIntegral E (a - algebraMap E _ c) := by
        rcases k with _ | k
        · exact absurd (pow_zero (a - algebraMap E _ c) ▸ hk) one_ne_zero
        · exact IsIntegral.of_pow (Nat.succ_pos k) (hk ▸ isIntegral_zero)
      simpa using h1.add (isIntegral_algebraMap (x := c))⟩
    exact Algebra.IsIntegral.finite
  · refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    obtain ⟨c, hc⟩ := exists_isNilpotent_sub_algebraMap a
    by_cases h : c = 0
    · right
      rw [h, map_zero, sub_zero] at hc
      exact hc.isUnit_one_sub
    · left
      simpa using hc.isUnit_add_right_of_commute ((IsUnit.mk0 c h).map (algebraMap E _))
        (Commute.all _ _)

theorem exists_gens {R : Type u} [CommRing R] [IsLocalRing R] [Algebra E R] (x : R →ₐ[E] E)
    (hfg : (maximalIdeal R).FG) : ∃ (n : ℕ) (r : Fin n → R),
      maximalIdeal R = Ideal.span (Set.range r) ∧
      ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0 := by
  have hx : ∀ a, a - algebraMap E R (x a) ∈ maximalIdeal R := fun a h => by
    simpa using h.map x
  have hsm : ∀ (a : R) (v : (maximalIdeal R).Cotangent), a • v = x a • v := fun a v => by
    have := Ideal.Cotangent.smul_eq_zero_of_mem (hx a) v
    rwa [sub_smul, algebraMap_smul, sub_eq_zero] at this
  have h1 : Module.Finite R (maximalIdeal R) := Module.Finite.iff_fg.2 hfg
  have h2 : Module.Finite R (maximalIdeal R).Cotangent :=
    Module.Finite.of_surjective _ (maximalIdeal R).toCotangent_surjective
  have h3 : Module.Finite E (maximalIdeal R).Cotangent := by
    obtain ⟨s, hs⟩ := h2.fg_top
    refine ⟨s, eq_top_iff.2 fun v _ => ?_⟩
    have hv : v ∈ Submodule.span R (s : Set _) := hs ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem (hx trivial) (hy trivial)
    | smul b x _ hx => exact hsm b x ▸ Submodule.smul_mem _ _ (hx trivial)
  let e := Module.finBasis E (maximalIdeal R).Cotangent
  choose r hr using fun i => (maximalIdeal R).toCotangent_surjective (e i)
  have hsum : ∀ c : _ → E, (maximalIdeal R).toCotangent (∑ i, c i • r i) = ∑ i, c i • e i :=
    fun c => by simp only [map_sum, LinearMap.map_smul_of_tower, hr]
  refine ⟨_, fun i => r i, eq_span_of_le_span_sup_sq_via_nakayama _ _ hfg (maximalIdeal_le_jacobson _) (fun i => (r i).2)
    fun a ha => ?_, fun c hc => ?_⟩
  · let c := e.repr ((maximalIdeal R).toCotangent ⟨a, ha⟩)
    have := (Ideal.toCotangent_eq _).1 ((hsum c).trans (e.sum_repr _)).symm
    refine Submodule.mem_sup.2 ⟨∑ i, c i • (r i : R), Ideal.sum_mem _ fun i _ => ?_, _, this, ?_⟩
    · rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · simp
  · have : ∑ i, c i • e i = 0 := by
      rw [← hsum, Ideal.toCotangent_eq_zero]
      simpa using hc
    exact funext (Fintype.linearIndependent_iff.1 e.linearIndependent c this)

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open AlgebraicGeometry TensorProduct TopologicalSpace

universe u

theorem prop72Bar : SameComponentOverAlgebraicClosure.{u} := by
  intro E Ω T _ _ _ _ _ _ x₁ x₂ h
  have hp : ∀ x : T →ₐ[E] E,
      (RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E Ω) x)).IsPrime := fun x => by
    have : IsDomain (Ω ⊗[E] E) := (Algebra.TensorProduct.rid E E Ω).toMulEquiv.isDomain _
    exact RingHom.ker_isPrime _
  have h1 := hp x₁
  have h2 := hp x₂
  set K₁ := RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E Ω) x₁) with hK₁
  set K₂ := RingHom.ker (Algebra.TensorProduct.map (AlgHom.id E Ω) x₂) with hK₂
  have lev : ∀ t : Ω ⊗[E] T, ∃ s : Finset Ω, ∀ E' : IntermediateField E Ω, (s : Set Ω) ⊆ E' →
      ∃ t', Algebra.TensorProduct.map E'.val (AlgHom.id E T) t' = t := by
    classical
    intro t
    induction t with
    | tmul a b => exact ⟨{a}, fun E' h => ⟨(⟨a, h (by simp)⟩ : E') ⊗ₜ b, by simp⟩⟩
    | add a b ha hb =>
      obtain ⟨s, hs⟩ := ha
      obtain ⟨s', hs'⟩ := hb
      refine ⟨s ∪ s', fun E' h => ?_⟩
      rw [Finset.coe_union, Set.union_subset_iff] at h
      obtain ⟨a', rfl⟩ := hs E' h.1
      obtain ⟨b', rfl⟩ := hs' E' h.2
      exact ⟨a' + b', map_add _ _ _⟩
  have key : ∀ a ∉ K₁, ∀ b ∉ K₂, a * b ≠ 0 := by
    classical
    intro a ha b hb hab
    obtain ⟨s, hs⟩ := lev a
    obtain ⟨s', hs'⟩ := lev b
    let E' := IntermediateField.adjoin E ((s ∪ s' : Finset Ω) : Set Ω)
    have hsub : ((s ∪ s' : Finset Ω) : Set Ω) ⊆ E' := IntermediateField.subset_adjoin _ _
    have hfin : FiniteDimensional E E' := IntermediateField.finiteDimensional_adjoin
      fun x _ => Algebra.IsIntegral.isIntegral x
    rw [Finset.coe_union, Set.union_subset_iff] at hsub
    obtain ⟨a', rfl⟩ := hs E' hsub.1
    obtain ⟨b', rfl⟩ := hs' E' hsub.2
    obtain ⟨P, hP, hP1, hP2⟩ := h E' hfin
    have hinj : Function.Injective (Algebra.TensorProduct.map E'.val (AlgHom.id E T)) :=
      Module.Flat.rTensor_preserves_injective_linearMap (M := T) E'.val.toLinearMap
        E'.val.injective
    have h0 : a' * b' ∈ P := by
      rw [← map_mul] at hab
      rw [hinj (hab.trans (map_zero _).symm)]
      exact P.zero_mem
    have comm : ∀ (x : T →ₐ[E] E) t, Algebra.TensorProduct.map (AlgHom.id E E') x t = 0 →
        Algebra.TensorProduct.map (AlgHom.id E Ω) x
          (Algebra.TensorProduct.map E'.val (AlgHom.id E T) t) = 0 := fun x t ht => by
      have : (Algebra.TensorProduct.map (AlgHom.id E Ω) x).comp
          (Algebra.TensorProduct.map E'.val (AlgHom.id E T)) =
          (Algebra.TensorProduct.map E'.val (AlgHom.id E E)).comp
          (Algebra.TensorProduct.map (AlgHom.id E E') x) := by
        ext <;> simp
      have := AlgHom.congr_fun this t
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ht, map_zero] at this
      exact this
    rcases hP.mem_or_mem h0 with h' | h'
    · exact ha (comm x₁ _ (hP1 h'))
    · exact hb (comm x₂ _ (hP2 h'))
  have hdis : Disjoint ((⊥ : Ideal (Ω ⊗[E] T)) : Set (Ω ⊗[E] T))
      (↑(K₁.primeCompl ⊔ K₂.primeCompl) : Set (Ω ⊗[E] T)) := by
    rw [Set.disjoint_left]
    intro t ht ht'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submonoid.mem_sup.1 ht'
    exact key a ha b hb ht
  obtain ⟨Q, hQ, -, hQd⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := Q) bot_le
  rw [Set.disjoint_left] at hQd
  refine ⟨P, hP, fun t ht => by_contra fun h' => hQd (hPQ ht) ?_,
    fun t ht => by_contra fun h' => hQd (hPQ ht) ?_⟩
  · exact Submonoid.mem_sup_left h'
  · exact Submonoid.mem_sup_right h'

theorem exists_closed {Z : Type u} [TopologicalSpace Z] [JacobsonSpace Z] {C : Set Z}
    (hC : IsClosed C) (hne : C.Nonempty) : ∃ x ∈ C, IsClosed ({x} : Set Z) := by
  obtain ⟨x, hx, hx'⟩ := nonempty_inter_closedPoints hne hC.isLocallyClosed
  exact ⟨x, hx, hx'⟩

theorem eq_univ_of_closed {Z : Type u} [TopologicalSpace Z] [JacobsonSpace Z] {C : Set Z}
    (hC : IsClosed C) (h : ∀ x, IsClosed ({x} : Set Z) → x ∈ C) : C = Set.univ := by
  by_contra hne
  obtain ⟨x, hx, hx'⟩ := nonempty_inter_closedPoints (Set.nonempty_compl.2 hne)
    hC.isOpen_compl.isLocallyClosed
  exact hx (h x hx')

theorem prop72cInt : IntegralOfRegularConnected.{u} := by
  intro Z _ _ _ h
  have hred : IsReduced Z := by
    refine ⟨fun U => ⟨fun s hs => ?_⟩⟩
    let V : Set Z := {x | ∃ (W : Z.Opens) (i : W ≤ U), x ∈ W ∧
      Z.presheaf.map (CategoryTheory.homOfLE i).op s = 0}
    have hV : IsOpen V := by
      rw [isOpen_iff_forall_mem_open]
      rintro x ⟨W, i, hx, hW⟩
      exact ⟨W, fun y hy => ⟨W, i, hy, hW⟩, W.2, hx⟩
    have hUV : (U : Set Z) ⊆ V := by
      by_contra hne
      obtain ⟨x, ⟨hxU, hxV⟩, hx⟩ := nonempty_inter_closedPoints
        (Z := (U : Set Z) ∩ Vᶜ) (by
          obtain ⟨x, h1, h2⟩ := Set.not_subset.1 hne
          exact ⟨x, h1, h2⟩) (U.2.isLocallyClosed.inter hV.isClosed_compl.isLocallyClosed)
      have := h x hx
      have h0 : Z.presheaf.germ U x hxU s = Z.presheaf.germ U x hxU 0 := by
        rw [map_zero]
        exact (hs.map (Z.presheaf.germ U x hxU).hom).eq_zero
      obtain ⟨W, hW, i, j, e⟩ := Z.presheaf.germ_eq x hxU hxU s 0 h0
      exact hxV ⟨W, i.le, hW, by rw [map_zero] at e; exact e⟩
    refine TopCat.Presheaf.section_ext Z.sheaf U s 0 fun x hx => ?_
    obtain ⟨W, i, hxW, hW⟩ := hUV hx
    have := Z.presheaf.germ_res_apply (CategoryTheory.homOfLE i) x hxW s
    rw [hW, map_zero] at this
    rw [map_zero]
    exact this.symm
  have huniq : ∀ C ∈ irreducibleComponents Z, ∀ D ∈ irreducibleComponents Z,
      (C ∩ D).Nonempty → C = D := by
    intro C hC D hD hne
    obtain ⟨x, hx, hx'⟩ := exists_closed ((isClosed_of_mem_irreducibleComponents C hC).inter
      (isClosed_of_mem_irreducibleComponents D hD)) hne
    have := h x hx'
    have hirr : IsIrreducible (closure {y | y ⤳ x}) := by
      rw [← Scheme.range_fromSpecStalk, ← Set.image_univ]
      exact ((IrreducibleSpace.isIrreducible_univ _).image _
        (Z.fromSpecStalk x).continuous.continuousOn).closure
    have key : ∀ C ∈ irreducibleComponents Z, x ∈ C → C = closure {y | y ⤳ x} := by
      intro C hC hx
      have hg := hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
      have h1 : C ⊆ closure {y | y ⤳ x} := by
        rw [← hg.def]
        exact closure_mono (Set.singleton_subset_iff.2 (hg.specializes hx))
      exact h1.antisymm (hC.2 hirr h1)
    rw [key C hC hx.1, key D hD hx.2]
  obtain ⟨x⟩ : Nonempty Z := inferInstance
  have hC := irreducibleComponent_mem_irreducibleComponents x
  have hcl : IsClopen (irreducibleComponent x) := by
    refine ⟨isClosed_irreducibleComponent, ?_⟩
    have : (irreducibleComponent x)ᶜ =
        ⋃ D ∈ irreducibleComponents Z \ {irreducibleComponent x}, D := by
      ext y
      simp only [Set.mem_compl_iff, Set.mem_iUnion, exists_prop]
      constructor
      · intro hy
        exact ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents y,
          fun e => hy (e ▸ mem_irreducibleComponent)⟩, mem_irreducibleComponent⟩
      · rintro ⟨D, hD, hy⟩ hy'
        exact hD.2 (huniq D hD.1 _ hC ⟨y, hy, hy'⟩)
    rw [← isClosed_compl_iff, this]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
  have hu := hcl.eq_univ ⟨x, mem_irreducibleComponent⟩
  have : IrreducibleSpace Z := by
    rw [irreducibleSpace_def]
    change IsIrreducible Set.univ
    rw [← hu]
    exact isIrreducible_irreducibleComponent
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Matrix

universe u

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalRing E]

def W (E : Type u) [Field E] [TopologicalSpace E] {X V : Type u} [TopologicalSpace X]
    [AddCommGroup V] [Module E V] (f : X → V) : Prop := ∀ l : V →ₗ[E] E, Continuous fun x => l (f x)

section
variable {X Y V V' : Type u} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup V] [Module E V]
  [AddCommGroup V'] [Module E V']

omit [IsTopologicalRing E] in
theorem W.const (v : V) : W E (fun _ : X => v) := fun _ => continuous_const

theorem W.add {f g : X → V} (hf : W E f) (hg : W E g) : W E (fun x => f x + g x) := fun l => by
  simp only [map_add]
  exact (hf l).add (hg l)

theorem W.sub {f g : X → V} (hf : W E f) (hg : W E g) : W E (fun x => f x - g x) := fun l => by
  simp only [map_sub]
  exact (hf l).sub (hg l)

theorem W.sum {ι : Type*} (s : Finset ι) {f : ι → X → V} (hf : ∀ i, W E (f i)) :
    W E (fun x => ∑ i ∈ s, f i x) := fun l => by
  simpa using continuous_finsetSum s fun i _ => hf i l

theorem W.smul {a : X → E} {f : X → V} (ha : Continuous a) (hf : W E f) :
    W E (fun x => a x • f x) := fun l => by
  simp only [map_smul, smul_eq_mul]
  exact ha.mul (hf l)

omit [IsTopologicalRing E] in
theorem W.comp {f : X → V} (hf : W E f) {g : Y → X} (hg : Continuous g) :
    W E (fun y => f (g y)) := fun l => (hf l).comp hg

omit [IsTopologicalRing E] in
theorem W.lin {f : X → V} (hf : W E f) (φ : V →ₗ[E] V') : W E (fun x => φ (f x)) :=
  fun l => hf (l.comp φ)

theorem W.mul {B : Type u} [CommRing B] [Algebra E B] [Module.Finite E B] {f g : X → B}
    (hf : W E f) (hg : W E g) : W E (fun x => f x * g x) := by
  let e := Module.finBasis E B
  have : (fun x => f x * g x) =
      fun x => ∑ a, e.coord a (f x) • (LinearMap.mulLeft E (e a)) (g x) := by
    funext x
    calc f x * g x = (∑ a, e.repr (f x) a • e a) * g x := by rw [e.sum_repr]
      _ = _ := by rw [Finset.sum_mul]; simp
  rw [this]
  exact W.sum _ fun a => W.smul (hf _) (hg.lin _)
end

variable {G : Type u} [Group G] [TopologicalSpace G]

theorem h2_sub {V : Type u} [AddCommGroup V] [Module E V] [Module.Finite E V] (I : Submodule E V)
    {χ : G →* Eˣ} (h : HTwoVanishes χ) (c : G → G → V) (hI : ∀ s t, c s t ∈ I)
    (hc : W E fun p : G × G => c p.1 p.2)
    (hz : ∀ s t w, (χ s : E) • c t w - c (s * t) w + c s (t * w) - c s t = 0) :
    ∃ b : G → V, W E b ∧ (∀ s, b s ∈ I) ∧ ∀ s t, c s t = (χ s : E) • b t - b (s * t) + b s := by
  obtain ⟨p, hp⟩ := I.subtype.exists_leftInverse_of_injective I.ker_subtype
  let e := Module.finBasis E I
  have H := fun k => h (fun s t => (e.coord k).comp p (c s t)) (hc _) (fun s t w => by
    have := congrArg ((e.coord k).comp p) (hz s t w)
    simpa only [map_sub, map_add, map_smul, smul_eq_mul, map_zero] using this)
  choose b hb hb' using H
  refine ⟨fun s => ∑ k, b k s • (e k : V), W.sum _ fun k => W.smul (hb k) (W.const _),
    fun s => I.sum_mem fun k _ => I.smul_mem _ (e k).2, fun s t => ?_⟩
  have h1 : p (c s t) = ⟨c s t, hI s t⟩ := LinearMap.congr_fun hp ⟨c s t, hI s t⟩
  have h2 : c s t = ∑ k, (e.coord k).comp p (c s t) • (e k : V) := by
    have := congrArg I.subtype (e.sum_repr ⟨c s t, hI s t⟩)
    simp only [map_sum, map_smul, Submodule.subtype_apply] at this
    simp only [LinearMap.comp_apply, h1, Module.Basis.coord_apply, this]
  rw [h2]
  simp only [hb', Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, smul_smul,
    add_smul, sub_smul]

theorem Tate.h2 {ε : G →* Eˣ} (h : Tate ε) (d : ℕ) (hd : 2 ≤ d) : HTwoVanishes (ε ^ d) := by
  refine h.2.2 d fun a ha => by_contra fun h0 => h.2.1 ?_
  have : ε ^ (1 - (d : ℤ)) = 1 := by
    ext s
    simpa using mul_right_cancel₀ h0 ((ha s).trans (one_mul a).symm)
  exact (isOfFinOrder_iff_zpow_eq_one (x := ε)).2 ⟨1 - (d : ℤ), by omega, by exact this⟩

section Up
variable {A : Type u} [CommRing A] {m : ℕ}

theorem Upper.mul {M N : Matrix (Fin m) (Fin m) A} (hM : Upper M) (hN : Upper N) :
    Upper (M * N) := fun i j hij => by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k < i
  · rw [hM i k h, zero_mul]
  · rw [hN k j (by omega), mul_zero]

theorem Upper.mul_diag {M N : Matrix (Fin m) (Fin m) A} (hM : Upper M) (hN : Upper N) (i) :
    (M * N) i i = M i i * N i i := by
  rw [mul_apply]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
  by_cases h : k < i
  · rw [hM i k h, zero_mul]
  · rw [hN k i (by omega), mul_zero]

theorem Upper.inv {g : GL (Fin m) A} (h : Upper g.val) : Upper (g⁻¹).val := by
  have : Invertible g.val := g.invertible
  have h1 : g.val.BlockTriangular id := fun i j hij => h i j hij
  have h2 := Matrix.blockTriangular_inv_of_blockTriangular h1
  intro i j hij
  have := h2 (i := i) (j := j) hij
  rwa [← Matrix.coe_units_inv] at this

end Up

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Matrix IsLocalRing

universe u

variable {m : ℕ}

theorem exists_row_operation {O E : Type u} [CommRing O] [CommRing E] (φ : O →+* E) (c : Fin m) (a : Fin m → O)
    (ha : a c = 0) : ∃ k : GL (Fin m) O, ∀ (h : GL (Fin m) E) i j,
      (GeneralLinearGroup.map φ k * h).val i j = h.val i j + φ (a i) * h.val c j := by
  let N : Matrix (Fin m) (Fin m) O := Matrix.of fun i j => if j = c then a i else 0
  have hN : N * N = 0 := by
    ext i j
    simp [N, mul_apply, ha]
  refine ⟨⟨1 + N, 1 - N, by simp [add_mul, mul_sub, hN], by simp [mul_add, sub_mul, hN]⟩,
    fun h i j => ?_⟩
  change ((1 + N).map φ * h.val) i j = _
  rw [Matrix.map_add _ (map_add φ), Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.add_mul,
    Matrix.one_mul, Matrix.add_apply]
  simp [N, mul_apply, apply_ite φ]

theorem iwasawa {O E : Type u} [CommRing O] [IsDomain O] [ValuationRing O] [Field E]
    [Algebra O E] [IsFractionRing O E] (g : GL (Fin m) E) :
    ∃ g₀ : GL (Fin m) O, SameFlag (GeneralLinearGroup.map (algebraMap O E) g₀) g := by
  have key : ∀ c : ℕ, ∃ k : GL (Fin m) O, ∀ i j : Fin m, j.val < c → j < i →
      (GeneralLinearGroup.map (algebraMap O E) k * g).val i j = 0 := by
    intro c
    induction c with
    | zero => exact ⟨1, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ c ih =>
      obtain ⟨k, hk⟩ := ih
      by_cases hc : c < m
      swap
      · exact ⟨k, fun i j _ h => hk i j (by omega) h⟩
      set h := GeneralLinearGroup.map (algebraMap O E) k * g with hh
      let c' : Fin m := ⟨c, hc⟩
      obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image (Finset.Ici c')
        (fun i => ValuationRing.valuation O E (h.val i c')) ⟨c', by simp⟩
      simp only [Finset.mem_Ici] at hr hmax
      have hdiv : ∀ i, ∃ a : O, c' ≤ i → h.val i c' = algebraMap O E a * h.val r c' := by
        intro i
        by_cases hi : c' ≤ i
        swap
        · exact ⟨0, fun h => absurd h hi⟩
        by_cases h0 : h.val r c' = 0
        · have := hmax i hi
          rw [h0, map_zero, le_zero_iff, map_eq_zero] at this
          exact ⟨0, fun _ => by simp [this]⟩
        · obtain ⟨a, ha⟩ := (ValuationRing.mem_integer_iff O E (h.val i c' / h.val r c')).1 (by
            rw [Valuation.mem_integer_iff, map_div₀]
            exact div_le_one_of_le₀ (hmax i hi) zero_le)
          exact ⟨a, fun _ => by rw [ha, div_mul_cancel₀ _ h0]⟩
      choose a ha using hdiv
      obtain ⟨k₁, hk₁⟩ := exists_row_operation (algebraMap O E) r
        (fun i => if i = c' ∧ i ≠ r then 1 - a c' else 0) (by simp)
      obtain ⟨k₂, hk₂⟩ := exists_row_operation (algebraMap O E) c'
        (fun i => if c' < i then - a i else 0) (by simp)
      refine ⟨k₂ * k₁ * k, fun i j hj hij => ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_assoc, ← hh, hk₂, hk₁, hk₁]
      have hr' : c ≤ r.val := hr
      by_cases hjc : j = c'
      · subst hjc
        have h1 := ha i hij.le
        have h2 := ha c' le_rfl
        by_cases hcr : c' = r
        · simp [hij, hij.ne', h1, hcr.symm]
        · simp only [hij, hij.ne', hcr, false_and, if_false, if_true, map_zero, ne_eq,
            not_false_eq_true, and_self, map_neg, map_sub, map_one]
          rw [h1]
          linear_combination (-algebraMap O E (a i)) * h2
      · have hj' : j.val < c := by
          have : j.val ≠ c := fun e => hjc (Fin.ext e)
          omega
        rw [hk i j hj' hij, hk r j hj' (by rw [Fin.lt_def]; omega), hk c' j hj' hj']
        simp
  obtain ⟨k, hk⟩ := key m
  exact ⟨k⁻¹, fun i j hij => by simpa using hk i j j.2 hij⟩

theorem factor_adicCompletion_eval {B : Type u} [CommRing B] (I : Ideal B) {a b : ℕ} (h : a ≤ b)
    (y : AdicCompletion I B) : Ideal.Quotient.factor (Ideal.pow_le_pow_right h)
      (AdicCompletion.evalₐ I b y) = AdicCompletion.evalₐ I a y := by
  induction y using AdicCompletion.induction_on with
  | h y => simpa using AdicCompletion.Ideal.mk_eq_mk _ h y

theorem noZeroDivisors_adicCompletion_span_prime {B : Type u} [CommRing B] [IsDomain B] {p : B} (hp : Prime p) :
    NoZeroDivisors (AdicCompletion (Ideal.span {p}) B) := by
  refine ⟨fun {x y} hxy => by_contra fun hne => ?_⟩
  have ex : ∀ x : AdicCompletion (Ideal.span {p}) B, x ≠ 0 → ∃ n, ∀ k, ∀ a : B,
      Ideal.Quotient.mk _ a = AdicCompletion.evalₐ _ (n + k) x → ¬ p ^ n ∣ a := by
    intro x hx
    obtain ⟨n, hn⟩ : ∃ n, AdicCompletion.evalₐ _ n x ≠ 0 := by
      by_contra! h
      exact hx (AdicCompletion.ext_evalₐ fun n => by rw [h, map_zero])
    refine ⟨n, fun k a ha hd => hn ?_⟩
    rw [← factor_adicCompletion_eval _ (Nat.le_add_right n k), ← ha, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact hd
  obtain ⟨n, hn⟩ := ex x fun h => hne (Or.inl h)
  obtain ⟨k, hk⟩ := ex y fun h => hne (Or.inr h)
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (n + k) x)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ (n + k) y)
  have h1 := hn k a ha
  have h2 := hk n b (by rw [add_comm k n]; exact hb)
  have h3 : p ^ (n + k) ∣ a * b := by
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, ← Ideal.Quotient.eq_zero_iff_mem,
      map_mul, ha, hb, ← map_mul, hxy, map_zero]
  rw [pow_dvd_iff_le_emultiplicity] at h1 h2 h3
  rw [emultiplicity_mul hp] at h3
  rw [not_le] at h1 h2
  lift emultiplicity p a to ℕ using h1.ne_top with s
  lift emultiplicity p b to ℕ using h2.ne_top with t
  norm_cast at h1 h2 h3
  omega

theorem exists_family (m : ℕ) {O : Type u} [CommRing O] [IsDomain O] {ϖ : O} (hϖ : Prime ϖ)
    [IsAdicComplete (Ideal.span {ϖ}) O] :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra O A) (g : GL (Fin m) A) (y : A),
      IsAdicComplete (Ideal.span {algebraMap O A ϖ}) A ∧
      ∀ (g₀ : GL (Fin m) O) (y₀ : O), ∃ φ : A →ₐ[O] O, g.val.map φ = g₀.val ∧ φ y = y₀ := by
  let P := MvPolynomial (Option (Fin m × Fin m)) O
  let M : Matrix (Fin m) (Fin m) P := Matrix.of fun i j => MvPolynomial.X (some (i, j))
  let ev : GL (Fin m) O → O → P →ₐ[O] O := fun g₀ y₀ =>
    MvPolynomial.aeval fun o => o.elim y₀ fun q => g₀.val q.1 q.2
  have hev : ∀ g₀ y₀, IsUnit (ev g₀ y₀ M.det) := fun g₀ y₀ => by
    have : (ev g₀ y₀).mapMatrix M = g₀.val := by ext i j; exact MvPolynomial.aeval_X _ _
    rw [AlgHom.map_det, this]
    exact (Matrix.isUnit_iff_isUnit_det _).1 g₀.isUnit
  have hd : M.det ≠ 0 := fun h => by simpa [h] using hev 1 0
  let B := Localization.Away M.det
  have : IsDomain B := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hd)
  let ev' : GL (Fin m) O → O → B →ₐ[O] O := fun g₀ y₀ =>
    IsLocalization.liftAlgHom (M := Submonoid.powers M.det) (f := ev g₀ y₀) (by
      rintro ⟨_, n, rfl⟩
      simpa using (hev g₀ y₀).pow n)
  have hev' : ∀ g₀ y₀ q, ev' g₀ y₀ (algebraMap P B q) = ev g₀ y₀ q := fun g₀ y₀ q => by
    simp [ev']
  have hP : Prime (algebraMap O P ϖ) := (MvPolynomial.prime_C_iff _).2 hϖ
  have hB : Prime (algebraMap O B ϖ) := by
    have h1 := (Ideal.span_singleton_prime hP.ne_zero).2 hP
    have h2 := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers M.det) B _ h1 (by
      rw [Set.disjoint_left]
      rintro _ ⟨n, rfl⟩ h
      have := map_dvd (ev 1 0) (Ideal.mem_span_singleton.1 h)
      rw [AlgHom.commutes, map_pow] at this
      exact hϖ.not_isUnit (isUnit_of_dvd_unit this ((hev 1 0).pow n)))
    rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply] at h2
    refine (Ideal.span_singleton_prime fun h => hϖ.ne_zero ?_).1 h2
    simpa using congrArg (ev' 1 0) h
  let A := AdicCompletion (Ideal.span {algebraMap O B ϖ}) B
  have hpt : ∀ f : B →ₐ[O] O, ∃ φ : A →ₐ[O] O, ∀ b, φ (algebraMap B A b) = f b := fun f => by
    have hle : ∀ n, Ideal.span {algebraMap O B ϖ} ^ n ≤ (Ideal.span {ϖ} ^ n).comap f := fun n =>
      le_trans (Ideal.pow_right_mono (by simp [Ideal.span_le]) n) (Ideal.le_comap_pow _ n)
    refine ⟨IsAdicComplete.liftAlgHom _ (fun n => (Ideal.quotientMapₐ _ f (hle n)).comp
      ((AdicCompletion.evalₐ _ n).restrictScalars O)) fun {a b} h => AlgHom.ext fun y => ?_,
      fun b => ?_⟩
    · obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ _ b y)
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← factor_adicCompletion_eval _ h y, ← hq]
      rfl
    · refine IsHausdorff.eq_iff_smodEq (I := Ideal.span {ϖ}).2 fun n => ?_
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq,
        IsAdicComplete.mk_liftAlgHom]
      simp [A, AdicCompletion.algebraMap_apply]
  have := noZeroDivisors_adicCompletion_span_prime hB
  have : Nontrivial A := (hpt (ev' 1 0)).choose.toRingHom.domain_nontrivial
  have hu : IsUnit (M.map ((algebraMap B A).comp (algebraMap P B))) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (IsLocalization.Away.algebraMap_isUnit M.det).map (algebraMap B A)
  refine ⟨A, inferInstance, NoZeroDivisors.to_isDomain _, inferInstance, hu.unit,
    algebraMap B A (algebraMap P B (MvPolynomial.X none)), ?_, fun g₀ y₀ => ?_⟩
  · have := AdicCompletion.isAdicComplete_self (Ideal.span {algebraMap O B ϖ})
      (Submodule.fg_span_singleton _)
    rwa [Ideal.map_span, Set.image_singleton] at this
  · obtain ⟨φ, hφ⟩ := hpt (ev' g₀ y₀)
    refine ⟨φ, ?_, by rw [hφ, hev']; exact MvPolynomial.aeval_X _ _⟩
    ext i j
    exact ((hφ _).trans (hev' _ _ _)).trans (MvPolynomial.aeval_X _ _)

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Matrix

universe u

variable {G E : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field E]
  [TopologicalSpace E] [IsTopologicalRing E] {m : ℕ} {B A : Type u} [CommRing B] [Algebra E B]
  [CommRing A] [Algebra E A]

def dl (ε : G →* Eˣ) (s : G) (i : Fin m) : E := (((ε s)⁻¹ ^ i.val : Eˣ) : E)

def Lev (ε : G →* Eˣ) (φ : B →ₐ[E] A) (τ : G → Matrix (Fin m) (Fin m) A) (d : ℕ)
    (T : G → Matrix (Fin m) (Fin m) B) : Prop :=
  (∀ s, Upper (T s)) ∧ (∀ s i, T s i i = algebraMap E B (dl ε s i)) ∧
    (∀ s i j, φ (T s i j) = τ s i j) ∧ (∀ i j, W E fun s => T s i j) ∧
    ∀ s t (i j : Fin m), j.val < i.val + d → (T s * T t) i j = T (s * t) i j

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [IsTopologicalRing E] in
theorem componentOfCharacter_mul (ε : G →* Eˣ) (s t : G) (i : Fin m) : dl ε (s * t) i = dl ε s i * dl ε t i := by
  simp [dl, mul_pow, mul_comm]

omit [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace E] [IsTopologicalRing E] in
theorem dl_mul_pow_eq_one (ε : G →* Eˣ) (s : G) (i : Fin m) : dl ε s i * (ε s : E) ^ i.val = 1 := by
  simp [dl]

theorem continuous_dl₂ {ε : G →* Eˣ} (h : Continuous fun s => (ε s : E)) (i : Fin m) :
    Continuous fun s => dl ε s i := by
  have : (fun s => dl ε s i) = fun s => (ε s⁻¹ : E) ^ i.val := by funext s; simp [dl]
  rw [this]
  exact (h.comp continuous_inv).pow _

theorem mul_left_eq {P Q T : Matrix (Fin m) (Fin m) B} (hT : Upper T) {i j : Fin m}
    (h : ∀ k, k < j → P i k = Q i k) : (P * T) i j = (Q * T) i j + (P i j - Q i j) * T j j := by
  rw [← sub_eq_iff_eq_add', ← Matrix.sub_apply, ← Matrix.sub_mul, mul_apply, ← Matrix.sub_apply P Q]
  refine Finset.sum_eq_single j (fun k _ hk => ?_) (by simp)
  by_cases h' : k < j
  · rw [Matrix.sub_apply, h k h', sub_self, zero_mul]
  · rw [hT k j (by omega), mul_zero]

theorem mul_right_eq {P Q T : Matrix (Fin m) (Fin m) B} (hT : Upper T) {i j : Fin m}
    (h : ∀ k, i < k → P k j = Q k j) : (T * P) i j = (T * Q) i j + T i i * (P i j - Q i j) := by
  rw [← sub_eq_iff_eq_add', ← Matrix.sub_apply, ← Matrix.mul_sub, mul_apply, ← Matrix.sub_apply P Q]
  refine Finset.sum_eq_single i (fun k _ hk => ?_) (by simp)
  by_cases h' : i < k
  · rw [Matrix.sub_apply, h k h', sub_self, mul_zero]
  · rw [hT i k (by omega), zero_mul]

theorem lev_cob [Module.Finite E B] {ε : G →* Eˣ} (hε : Tate ε) {φ : B →ₐ[E] A}
    (σ : A →ₗ[E] B) (hσ : ∀ a, φ (σ a) = a) {τ : G → Matrix (Fin m) (Fin m) A}
    (hτ : ∀ s t, τ s * τ t = τ (s * t)) {d : ℕ} (hd : 1 ≤ d) {T} (h : Lev ε φ τ d T)
    (i j : Fin m) (hij : j.val = i.val + d) :
    ∃ b : G → B, W E b ∧ (∀ s, φ (b s) = 0) ∧ ∀ s t, (T s * T t) i j - T (s * t) i j =
      dl ε s i • b t - b (s * t) + dl ε t j • b s := by
  obtain ⟨hU, hD, hφ, hW, hM⟩ := h
  have hker : ∀ s t, φ ((T s * T t) i j - T (s * t) i j) = 0 := fun s t => by
    simp only [map_sub, mul_apply, map_sum, map_mul, hφ, ← hτ, sub_self]
  rcases hd.eq_or_lt with rfl | hd
  · have hc : ∀ s t, (T s * T t) i j = dl ε s i • T t i j + dl ε t j • T s i j := fun s t => by
      rw [mul_apply, Finset.sum_eq_add i j (fun e => by subst e; omega)
        (fun k _ hk => ?_) (by simp) (by simp), hD, hD, Algebra.smul_def, Algebra.smul_def]
      · ring
      · by_cases h' : k < i
        · rw [hU s i k h', zero_mul]
        · rw [hU t k j (by omega), mul_zero]
    refine ⟨fun s => T s i j - σ (φ (T s i j)),
      (hW i j).sub ((hW i j).lin (σ.comp φ.toLinearMap)), fun s => by simp [hσ], fun s t => ?_⟩
    have := congrArg σ (hker s t)
    rw [hc] at this ⊢
    simp only [map_sub, map_add, map_smul, map_zero] at this
    simp only [smul_sub]
    linear_combination this
  · have hWc : W E fun p : G × G => (T p.1 * T p.2) i j - T (p.1 * p.2) i j := by
      simp only [mul_apply]
      exact (W.sum _ fun k => ((hW i k).comp continuous_fst).mul
        ((hW k j).comp continuous_snd)).sub ((hW i j).comp continuous_mul)
    have hcoc : ∀ s t w, dl ε s i • ((T t * T w) i j - T (t * w) i j) -
        ((T (s * t) * T w) i j - T (s * t * w) i j) +
        ((T s * T (t * w)) i j - T (s * (t * w)) i j) -
        dl ε w j • ((T s * T t) i j - T (s * t) i j) = 0 := fun s t w => by
      have h1 := mul_left_eq (P := T s * T t) (Q := T (s * t)) (hU w) (i := i) (j := j)
        fun k hk => hM s t i k (by omega)
      have h2 := mul_right_eq (P := T t * T w) (Q := T (t * w)) (hU s) (i := i) (j := j)
        fun k hk => hM t w k j (by omega)
      rw [Matrix.mul_assoc, h2, hD, hD] at h1
      rw [mul_assoc s, Algebra.smul_def, Algebra.smul_def]
      linear_combination h1
    have hde : ∀ s, dl ε s i * (ε s : E) ^ j.val = (ε s : E) ^ d := fun s => by
      rw [hij, pow_add, ← mul_assoc, dl_mul_pow_eq_one, one_mul]
    obtain ⟨b, hb, hbI, hbc⟩ := h2_sub (LinearMap.ker φ.toLinearMap) (hε.h2 d hd)
      (fun s t => (ε (s * t) : E) ^ j.val • ((T s * T t) i j - T (s * t) i j))
      (fun s t => Submodule.smul_mem _ _ (hker s t))
      (W.smul ((hε.1.comp continuous_mul).pow _) hWc) (fun s t w => by
        have := congrArg ((ε (s * t * w) : E) ^ j.val • ·) (hcoc s t w)
        simp only [smul_sub _ (_ + _), smul_add, smul_sub _ (_ • _), smul_zero, smul_smul] at this
        rw [← this, smul_smul, mul_assoc s]
        congr 3
        · simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← hde, map_mul,
            Units.val_mul, mul_pow]
          congr 1
          ring
        · simp only [map_mul, Units.val_mul, mul_pow]
          linear_combination (-(ε s : E) ^ j.val * (ε t : E) ^ j.val) * dl_mul_pow_eq_one ε w j)
    refine ⟨fun s => dl ε s j • b s, W.smul (continuous_dl₂ hε.1 j) hb, fun s => by
      rw [map_smul, show φ (b s) = 0 from hbI s, smul_zero], fun s t => ?_⟩
    have := congrArg (dl ε (s * t) j • ·) (hbc s t)
    simp only [smul_smul, dl_mul_pow_eq_one, one_smul, smul_add, smul_sub _ (_ • _)] at this
    have e1 : dl ε (s * t) j * ((ε ^ d) s : E) = dl ε s i * dl ε t j := by
      simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, ← hde, componentOfCharacter_mul]
      linear_combination (dl ε s i * dl ε t j) * dl_mul_pow_eq_one ε s j
    rw [this, smul_smul, smul_smul, e1, mul_comm (dl ε t j) (dl ε s j), ← componentOfCharacter_mul]

theorem lev_step [Module.Finite E B] {ε : G →* Eˣ} (hε : Tate ε) {φ : B →ₐ[E] A}
    (σ : A →ₗ[E] B) (hσ : ∀ a, φ (σ a) = a) {τ : G → Matrix (Fin m) (Fin m) A}
    (hτ : ∀ s t, τ s * τ t = τ (s * t)) {d : ℕ} (hd : 1 ≤ d) {T} (h : Lev ε φ τ d T) :
    ∃ T', Lev ε φ τ (d + 1) T' := by
  choose b hbW hbφ hbc using lev_cob hε σ hσ hτ hd h
  obtain ⟨hU, hD, hφ, hW, hM⟩ := h
  let N : G → Matrix (Fin m) (Fin m) B := fun s =>
    Matrix.of fun i j => if h : j.val = i.val + d then b i j h s else 0
  have hN : ∀ s (i j : Fin m), j.val ≠ i.val + d → N s i j = 0 := fun s i j h => by simp [N, h]
  have hN' : ∀ s (i j : Fin m) (h : j.val = i.val + d), N s i j = b i j h s :=
    fun s i j h => by simp [N, h]
  have hU' : ∀ s, Upper (T s - N s) := fun s i j hij => by
    rw [Matrix.sub_apply, hU s i j hij, hN s i j (by omega), sub_zero]
  have hD' : ∀ s i, (T s - N s) i i = algebraMap E B (dl ε s i) := fun s i => by
    rw [Matrix.sub_apply, hD, hN s i i (by omega), sub_zero]
  refine ⟨fun s => T s - N s, hU', hD', fun s i j => ?_, fun i j => ?_, fun s t i j hij => ?_⟩
  · simp only [Matrix.sub_apply, map_sub, hφ]
    by_cases h : j.val = i.val + d
    · rw [hN' s i j h, hbφ, sub_zero]
    · rw [hN s i j h, map_zero, sub_zero]
  · simp only [Matrix.sub_apply]
    refine (hW i j).sub ?_
    by_cases h : j.val = i.val + d
    · simp only [hN' _ i j h]
      exact hbW i j h
    · simp only [hN _ i j h]
      exact W.const _
  · have h1 := mul_left_eq (P := T s - N s) (Q := T s) (hU' t) (i := i) (j := j) fun k hk => by
      rw [Matrix.sub_apply, hN s i k (by omega), sub_zero]
    have h2 := mul_right_eq (P := T t - N t) (Q := T t) (hU s) (i := i) (j := j) fun k hk => by
      rw [Matrix.sub_apply, hN t k j (by omega), sub_zero]
    rw [h1, h2, hD', hD]
    simp only [Matrix.sub_apply]
    by_cases h : j.val = i.val + d
    · have := hbc i j h s t
      rw [Algebra.smul_def, Algebra.smul_def] at this
      simp only [hN' _ i j h]
      linear_combination this
    · simp only [hN _ i j h, hM s t i j (by omega)]
      ring

theorem lev_all [Module.Finite E B] {ε : G →* Eˣ} (hε : Tate ε) {φ : B →ₐ[E] A}
    (hφ : Function.Surjective φ) {τ : G → Matrix (Fin m) (Fin m) A}
    (hτ : ∀ s t, τ s * τ t = τ (s * t)) (hU : ∀ s, Upper (τ s))
    (hD : ∀ s i, τ s i i = algebraMap E A (dl ε s i)) (hW : ∀ i j, W E fun s => τ s i j) (d : ℕ) :
    ∃ T, Lev ε φ τ (d + 1) T := by
  obtain ⟨σ, hσ⟩ := φ.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hφ)
  have hσ' : ∀ a, φ (σ a) = a := LinearMap.congr_fun hσ
  induction d with
  | succ d ih =>
    obtain ⟨T, hT⟩ := ih
    exact lev_step hε σ hσ' hτ (by omega) hT
  | zero =>
    let T : G → Matrix (Fin m) (Fin m) B := fun s =>
      Matrix.of fun i j => if i = j then algebraMap E B (dl ε s i) else σ (τ s i j)
    have hU' : ∀ s, Upper (T s) := fun s i j hij => by simp [T, hij.ne', hU s i j hij]
    have hD' : ∀ s i, T s i i = algebraMap E B (dl ε s i) := fun s i => by simp [T]
    refine ⟨T, hU', hD', fun s i j => ?_, fun i j => ?_, fun s t i j hij => ?_⟩
    · by_cases h : i = j
      · subst h
        rw [hD', hD, AlgHom.commutes]
      · simp [T, h, hσ']
    · by_cases h : i = j
      · subst h
        simp only [hD', Algebra.algebraMap_eq_smul_one]
        exact W.smul (continuous_dl₂ hε.1 i) (W.const _)
      · simp only [T, Matrix.of_apply, h, if_false]
        exact (hW i j).lin σ
    · by_cases h : i = j
      · subst h
        rw [(hU' s).mul_diag (hU' t), hD', hD', hD', componentOfCharacter_mul, map_mul]
      · rw [(hU' s).mul (hU' t) i j (by omega), hU' _ i j (by omega)]

omit [Group G] [IsTopologicalGroup G] in
theorem W.conj [Module.Finite E B] {T : G → Matrix (Fin m) (Fin m) B}
    (h : ∀ i j, W E fun s => T s i j) (P Q : Matrix (Fin m) (Fin m) B) (i j) :
    W E fun s => (P * T s * Q) i j := by
  simp only [mul_apply]
  exact W.sum _ fun k => (W.sum _ fun l => (W.const _).mul (h l k)).mul (W.const _)

theorem unit_of_map {B A : Type u} [CommRing B] [CommRing A] [IsLocalRing B] [Nontrivial A]
    (φ : B →+* A) (hφ : Function.Surjective φ) (M : Matrix (Fin m) (Fin m) B)
    (h : IsUnit (M.map φ)) : IsUnit M := by
  have := IsLocalHom.of_surjective φ hφ
  rw [Matrix.isUnit_iff_isUnit_det] at h ⊢
  exact (isUnit_map_iff φ _).1 (by rw [RingHom.map_det]; exact h)

theorem prop72aLift : UpperTriangularLiftUnobstructed.{u} := by
  intro G E _ _ _ _ _ _ m ε B A _ _ _ _ φ g ρ hε ⟨_, _, _⟩ ⟨_, _, _⟩ hφ hp hc
  obtain ⟨T, hU, hD, hT, hW, hM⟩ := lev_all hε hφ (τ := fun s => (g⁻¹ * ρ s * g).val)
    (fun s t => by rw [← Units.val_mul, map_mul]; congr 1; group) (fun s => (hp s).1)
    (fun s => (hp s).2) (fun i j => W.conj (fun i j l => hc l i j) _ _ i j) m
  have hM' : ∀ s t, T (s * t) = T s * T t := fun s t => by
    ext i j
    exact (hM s t i j (by omega)).symm
  have hT' : ∀ s, (T s).map φ = (g⁻¹ * ρ s * g).val := fun s => by ext i j; exact hT s i j
  have h1 : T 1 = 1 := by
    have hu : IsUnit (T 1) := unit_of_map (φ : B →+* A) hφ _ (hT' 1 ▸ Units.isUnit _)
    exact hu.mul_left_cancel (by rw [← hM', mul_one, Matrix.mul_one])
  let τ : G →* GL (Fin m) B := MonoidHom.toHomUnits ⟨⟨T, h1⟩, hM'⟩
  choose sec hsec using hφ
  have hg : (g.val.map sec).map φ = g.val := by ext i j; exact hsec _
  obtain ⟨g', hg'⟩ := unit_of_map (φ : B →+* A) (fun a => ⟨_, hsec a⟩) (g.val.map sec)
    (hg.symm ▸ Units.isUnit g)
  have hgg : GeneralLinearGroup.map (φ : B →+* A) g' = g := by
    ext i j
    simp [hg', hsec]
  have hτ : ∀ s, GeneralLinearGroup.map (φ : B →+* A) (τ s) = g⁻¹ * ρ s * g := fun s => by
    ext i j
    exact hT s i j
  refine ⟨g', (MulAut.conj g').toMonoidHom.comp τ, fun s => ?_, fun l i j => ?_, hgg, ?_⟩
  · have : g'⁻¹ * ((MulAut.conj g').toMonoidHom.comp τ) s * g' = τ s := by simp [mul_assoc]
    rw [this]
    exact ⟨hU s, hD s⟩
  · exact W.conj hW _ _ i j l
  · refine MonoidHom.ext fun s => ?_
    simp only [push, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
      map_inv, hτ, hgg]
    group

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open Matrix IsLocalRing

universe u

variable {m : ℕ} {G : Type u} [Group G]

theorem sub_one_mem_iff_map_quotient_eq_one {A : Type u} [CommRing A] (J : Ideal A) (k : GL (Fin m) A) :
    (∀ i j, (k.val - 1) i j ∈ J) ↔ GeneralLinearGroup.map (Ideal.Quotient.mk J) k = 1 := by
  rw [Units.ext_iff, ← Matrix.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [Matrix.sub_apply, ← Ideal.Quotient.eq]
  simp [Matrix.one_apply, apply_ite (Ideal.Quotient.mk J)]

theorem conj_sub_one_mem_ideal_iff {A : Type u} [CommRing A] (J : Ideal A) (k g : GL (Fin m) A) :
    (∀ i j, ((g⁻¹ * k * g).val - 1) i j ∈ J) ↔ ∀ i j, (k.val - 1) i j ∈ J := by
  rw [sub_one_mem_iff_map_quotient_eq_one, sub_one_mem_iff_map_quotient_eq_one, map_mul, map_mul, map_inv, mul_assoc, inv_mul_eq_one, eq_comm,
    mul_eq_right]

theorem open_mono [TopologicalSpace G] [IsTopologicalGroup G] {A : Type u} [CommRing A]
    (J : Ideal A) (ρ : G →* GL (Fin m) A) {U : Set G} (hU : IsOpen U) (h1 : (1 : G) ∈ U)
    (h : ∀ s ∈ U, ∀ i j, ((ρ s).val - 1) i j ∈ J) :
    IsOpen {s | ∀ i j, ((ρ s).val - 1) i j ∈ J} := by
  have : {s | ∀ i j, ((ρ s).val - 1) i j ∈ J} = (push (Ideal.Quotient.mk J) ρ).ker := by
    ext s
    exact sub_one_mem_iff_map_quotient_eq_one J (ρ s)
  rw [this]
  exact Subgroup.isOpen_of_mem_nhds _ (Filter.mem_of_superset (hU.mem_nhds h1)
    fun s hs => (sub_one_mem_iff_map_quotient_eq_one J (ρ s)).1 (h s hs))

theorem IsPt.push {O A B : Type u} [CommRing O] [CommRing A] [CommRing B] [Algebra O A]
    [Algebra O B] {ε : G →* Oˣ} {g : GL (Fin m) A} {ρ : G →* GL (Fin m) A} (h : IsPt ε g ρ)
    (φ : A →ₐ[O] B) :
    IsPt ε (GeneralLinearGroup.map (φ : A →+* B) g) (push (φ : A →+* B) ρ) := fun s => by
  have e : (GeneralLinearGroup.map (φ : A →+* B) g)⁻¹ * LiftingRingComputation.push (φ : A →+* B) ρ s *
      GeneralLinearGroup.map (φ : A →+* B) g =
      GeneralLinearGroup.map (φ : A →+* B) (g⁻¹ * ρ s * g) := by simp [LiftingRingComputation.push]
  rw [e]
  exact ⟨fun i j hij => (congrArg φ ((h s).1 i j hij)).trans (map_zero φ),
    fun i => (congrArg φ ((h s).2 i)).trans (φ.commutes _)⟩

theorem isPt_descend {O O' E : Type u} [CommRing O] [CommRing O'] [CommRing E] [Algebra O O']
    [Algebra O' E] [Algebra O E] [IsScalarTower O O' E] (hinj : Function.Injective (algebraMap O' E))
    {ε : G →* Oˣ} {g : GL (Fin m) E} {g₀ : GL (Fin m) O'} {ρ : G →* GL (Fin m) O'}
    (h : IsPt ε g (push (algebraMap O' E) ρ))
    (hg : SameFlag (GeneralLinearGroup.map (algebraMap O' E) g₀) g) : IsPt ε g₀ ρ := fun s => by
  set b := (GeneralLinearGroup.map (algebraMap O' E) g₀)⁻¹ * g with hb
  have hb1 : Upper b.val := hg
  have e : GeneralLinearGroup.map (algebraMap O' E) (g₀⁻¹ * ρ s * g₀) =
      b * (g⁻¹ * push (algebraMap O' E) ρ s * g) * b⁻¹ := by
    simp only [hb, push, map_mul, map_inv, MonoidHom.comp_apply]
    group
  have e' : ∀ i j, algebraMap O' E ((g₀⁻¹ * ρ s * g₀).val i j) =
      (b.val * (g⁻¹ * push (algebraMap O' E) ρ s * g).val * (b⁻¹).val) i j :=
    fun i j => congrArg (fun k : GL (Fin m) E => k.val i j) e
  refine ⟨fun i j hij => hinj ?_, fun i => hinj ?_⟩
  · rw [e', (hb1.mul (h s).1).mul hb1.inv i j hij, map_zero]
  · have h1 := hb1.mul_diag hb1.inv i
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at h1
    rw [e', (hb1.mul (h s).1).mul_diag hb1.inv, hb1.mul_diag (h s).1, (h s).2,
      ← IsScalarTower.algebraMap_apply, mul_right_comm, ← h1, one_mul]

noncomputable def delta {O : Type u} [CommRing O] (m : ℕ) (ε : G →* Oˣ) : G →* GL (Fin m) O :=
  MonoidHom.toHomUnits
    { toFun := fun s => diagonal fun i => (((ε s)⁻¹ ^ i.val : Oˣ) : O)
      map_one' := by simp
      map_mul' := fun s t => by simp [diagonal_mul_diagonal, mul_pow, mul_comm] }

theorem delta_mem {O : Type u} [CommRing O] (ε : G →* Oˣ) (J : Ideal O) (s : G)
    (h : (ε s : O) - 1 ∈ J) (i j : Fin m) : ((delta m ε s).val - 1) i j ∈ J := by
  have h1 : Units.map (Ideal.Quotient.mk J : O →* O ⧸ J) (ε s) = 1 :=
    Units.ext (Ideal.Quotient.eq.2 h)
  by_cases hij : i = j
  · subst hij
    have h2 : Units.map (Ideal.Quotient.mk J : O →* O ⧸ J) ((ε s)⁻¹ ^ i.val) = 1 := by
      rw [map_pow, map_inv, h1, inv_one, one_pow]
    have h3 := Ideal.Quotient.eq.1 (congrArg Units.val h2)
    simpa [delta] using h3
  · simp [delta, hij]

variable [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem admissible_of_isOpen_congruence {O O' : Type u} [CommRing O] [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra O O'] {l : O} {ε : G →* Oˣ} {g : GL (Fin m) O'}
    {ρ : G →* GL (Fin m) O'} (hc : IsAdicComplete (maximalIdeal O') O') (h0 : algebraMap O O' l ≠ 0)
    (hl : algebraMap O O' l ∈ maximalIdeal O') (h1 : ∀ s i j, ((ρ s).val - 1) i j ∈ maximalIdeal O')
    (ho : ∀ n : ℕ, IsOpen {s | ∀ i j, ((ρ s).val - 1) i j ∈ maximalIdeal O' ^ n})
    (hp : IsPt ε g ρ) : Adm l ε g ρ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.associated_pow_irreducible h0 hϖ
  simp only [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hc hl h1 ho
  exact ⟨ϖ, hc, hl, ⟨a, ha.dvd⟩, h1, ho, hp⟩

theorem prop72bConn : FlagSchemeConnected.{u} := by
  intro G O _ _ _ _ _ _ m l ε Z _ _ ⟨b1, b2, b3, b4, b5⟩ ⟨z, hz1, hz2, hz3⟩
  have hδ : IsPt (A := O) ε 1 (delta m ε) := fun s =>
    ⟨fun i j hij => by simp [delta, hij.ne'], fun i => by simp [delta]⟩
  have aδ : Adm (A := O) l ε 1 (delta m ε) := admissible_of_isOpen_congruence b1 b2 b3
    (fun s => delta_mem ε _ s (b4 s))
    (fun n => open_mono _ _ (b5 n) (by simp) fun s hs => delta_mem ε _ s hs) hδ
  have key : ∀ x : Z, IsClosed ({x} : Set Z) → x ∈ connectedComponent (z O 1 (delta m ε) ⊥) := by
    intro x hx
    obtain ⟨O', E', _, _, _, _, _, _, _, _, _, ρ, g, hc, h0, hl, h1, ho, hp, hx⟩ := hz3 x hx
    obtain ⟨g₀, hg₀⟩ := iwasawa (O := O') g
    have hp' := isPt_descend (IsFractionRing.injective O' E') hp hg₀
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O'
    have hm := hϖ.maximalIdeal_eq
    have : IsAdicComplete (Ideal.span {ϖ}) O' := hm ▸ hc
    obtain ⟨A, _, _, _, γ, y, hA, hpt⟩ := exists_family m hϖ.prime
    let _ : Algebra O A := ((algebraMap O' A).comp (algebraMap O O')).toAlgebra
    have : IsScalarTower O O' A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let ρ' : G →* GL (Fin m) O' := (MulAut.conj g₀⁻¹).toMonoidHom.comp ρ
    have hρ' : ∀ s, ρ' s = g₀⁻¹ * ρ s * g₀ := fun s => by simp [ρ']
    obtain ⟨ρt, t1, t2, t3, t4, t5, t6⟩ := ImprimitiveImage.prop72b G O' A m (maximalIdeal O') ρ' γ y
      (fun s => hρ' s ▸ (hp' s).1) (fun s => hρ' s ▸ (conj_sub_one_mem_ideal_iff _ _ _).2 (h1 s))
    obtain ⟨φ₁, f1, f2⟩ := hpt g₀ 1
    obtain ⟨φ₀, f3, f4⟩ := hpt 1 0
    have hy : y ≠ 0 := fun h => by simp [h] at f2
    have hpt' : IsPt ε γ ρt := fun s => ⟨t2 s, fun i => by
      rw [t3, hρ', (hp' s).2, ← IsScalarTower.algebraMap_apply]⟩
    have hmap : ∀ n, (maximalIdeal O' ^ n).map (algebraMap O' A) =
        Ideal.span {algebraMap O' A ϖ ^ n} := fun n => by
      rw [hm, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, map_pow]
    have hopen : ∀ n : ℕ, IsOpen {s | ∀ i j, ((ρt s).val - 1) i j ∈
        (maximalIdeal O' ^ n).map (algebraMap O' A)} := fun n => by
      refine open_mono _ _ (ho n) (by simp) fun s hs => (conj_sub_one_mem_ideal_iff _ _ γ).1 fun i j => ?_
      have h2 := Ideal.mem_map_of_mem (algebraMap O' A) (hρ' s ▸ (conj_sub_one_mem_ideal_iff _ _ g₀).2 hs i j)
      rcases lt_trichotomy i j with hij | rfl | hij
      · have h3 := congrFun (congrFun (t1 s) i) j
        rw [mul_diagonal, diagonal_mul, map_apply,
          show m - 1 - i.val = (m - 1 - j.val) + (j.val - i.val) by omega, pow_add,
          mul_comm, mul_assoc (y ^ _)] at h3
        rw [Matrix.sub_apply, Matrix.one_apply_ne hij.ne, sub_zero] at h2 ⊢
        rw [mul_left_cancel₀ (pow_ne_zero _ hy) h3]
        exact Ideal.mul_mem_left _ _ h2
      · rw [Matrix.sub_apply, Matrix.one_apply_eq] at h2 ⊢
        rwa [t3, ← map_one (algebraMap O' A), ← map_sub]
      · rw [Matrix.sub_apply, Matrix.one_apply_ne hij.ne', t2 s i j hij, sub_zero]
        exact zero_mem _
    have aA : Adm l ε γ ρt := by
      obtain ⟨a, ha⟩ := IsDiscreteValuationRing.associated_pow_irreducible h0 hϖ
      refine ⟨algebraMap O' A ϖ, hA, map_dvd _ (Ideal.mem_span_singleton.1 (hm ▸ hl)),
        ⟨a, map_pow (algebraMap O' A) ϖ a ▸ map_dvd _ ha.dvd⟩, fun s i j => ?_, fun n => ?_, hpt'⟩
      · have := t4 s i j
        rwa [← pow_one (maximalIdeal O'), hmap, pow_one, Ideal.mem_span_singleton] at this
      · simpa only [hmap, Ideal.mem_span_singleton] using hopen n
    have hconn : IsPreconnected (z A γ ρt '' {p | algebraMap O A l ∉ p.asIdeal}) :=
      IsPreconnected.image (IsPreirreducible.isPreconnected
        (PreirreducibleSpace.isPreirreducible_univ.open_subset
          (PrimeSpectrum.basicOpen (algebraMap O A l)).2 (Set.subset_univ _))) _
        (hz1 A γ ρt aA)
    have hin : ∀ (φ : A →ₐ[O'] O') (k : GL (Fin m) O') (r : G →* GL (Fin m) O'),
        γ.val.map φ = k.val → (∀ s, (ρt s).val.map φ = (r s).val) → Adm l ε k r →
        z O' k r ⊥ ∈ z A γ ρt '' {p | algebraMap O A l ∉ p.asIdeal} := fun φ k r hk hr ha => by
      have e1 : GeneralLinearGroup.map (φ.restrictScalars O : A →+* O') γ = k := Units.ext hk
      have e2 : push (φ.restrictScalars O : A →+* O') ρt = r :=
        MonoidHom.ext fun s => Units.ext (hr s)
      have := hz2 A O' (φ.restrictScalars O) γ ρt aA (by rw [e1, e2]; exact ha) ⊥ h0
      rw [e1, e2] at this
      refine ⟨_, fun h => h0 ?_, this⟩
      exact ((φ.restrictScalars O).commutes l).symm.trans h
    have hx1 := hin φ₁ g₀ ρ f1 (fun s => by rw [t5 φ₁ g₀ f2 f1 s, hρ']; simp [mul_assoc])
      (admissible_of_isOpen_congruence hc h0 hl h1 ho hp')
    rw [hx g₀ hg₀] at hx1
    have hinj : Function.Injective (algebraMap O O') := by
      rw [RingHom.injective_iff_ker_eq_bot]
      by_contra hne
      have hmax := Ring.DimensionLEOne.maximalOfPrime hne (RingHom.ker_isPrime _)
      exact h0 (RingHom.mem_ker.1 (eq_maximalIdeal hmax ▸ b3))
    have hdiag : ∀ (J : Ideal O') s, (∀ i j, ((ρ s).val - 1) i j ∈ J) → ∀ i j,
        ((push (Algebra.ofId O O' : O →+* O') (delta m ε) s).val - 1) i j ∈ J := by
      intro J s hs i j
      by_cases hij : i = j
      · subst hij
        have := (conj_sub_one_mem_ideal_iff _ _ g₀).2 hs i i
        rw [Matrix.sub_apply, (hp' s).2] at this
        simpa [push, delta] using this
      · simp [push, delta, hij]
    have aδ' : Adm l ε (GeneralLinearGroup.map (Algebra.ofId O O' : O →+* O') 1)
        (push (Algebra.ofId O O' : O →+* O') (delta m ε)) :=
      admissible_of_isOpen_congruence hc h0 hl (fun s => hdiag _ s (h1 s))
        (fun n => open_mono _ _ (ho n) (by simp) (hdiag _)) (hδ.push _)
    have hx0 := hin φ₀ _ _ (by rw [f3, map_one]) (fun s => by
      rw [t6 φ₀ f4 f3 s, hρ']
      ext i j
      by_cases hij : i = j
      · subst hij
        rw [diagonal_apply_eq, (hp' s).2]
        simp [push, delta]
      · simp [push, delta, hij]) aδ'
    rw [← hz2 O O' (Algebra.ofId O O') 1 _ aδ aδ' ⊥ h0] at hx0
    have hb : PrimeSpectrum.comap (Algebra.ofId O O' : O →+* O') ⊥ = ⊥ :=
      PrimeSpectrum.ext ((RingHom.injective_iff_ker_eq_bot _).1 hinj)
    rw [hb] at hx0
    exact hconn.subset_connectedComponent hx0 hx1
  have := eq_univ_of_closed isClosed_connectedComponent key
  exact connectedSpace_iff_connectedComponent.2 ⟨_, this⟩

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open IsLocalRing

theorem h2_int {E : Type} [Field E] [TopologicalSpace E] (χ : Multiplicative ℤ →* Eˣ) :
    HTwoVanishes χ := by
  intro c _ hc
  let σ : Multiplicative ℤ := Multiplicative.ofAdd 1
  obtain ⟨b, b0, hb⟩ : ∃ b : ℤ → E, b 0 = c 1 1 ∧
      ∀ n, b (n + 1) = χ σ * b n - c σ (Multiplicative.ofAdd n) := by
    let f : ℕ → E := Nat.rec (c 1 1) fun n x => χ σ * x - c σ (Multiplicative.ofAdd (n : ℤ))
    let f' : ℕ → E := Nat.rec (c 1 1) fun n x =>
      (χ σ : E)⁻¹ * (x + c σ (Multiplicative.ofAdd (Int.negSucc n)))
    refine ⟨fun n => match n with
      | Int.ofNat n => f n
      | Int.negSucc n => f' (n + 1), rfl, fun n => ?_⟩
    rcases n with n | _ | n
    · rfl
    · change c 1 1 = χ σ * ((χ σ : E)⁻¹ * (c 1 1 + _)) - _
      rw [mul_inv_cancel_left₀ (χ σ).ne_zero, add_sub_cancel_right]
    · change f' (n + 1) = χ σ * ((χ σ : E)⁻¹ * (f' (n + 1) + _)) - _
      rw [mul_inv_cancel_left₀ (χ σ).ne_zero, add_sub_cancel_right]
  have b1 : b 1 = 0 := by
    have h1 := hb 0
    have h2 := hc σ 1 1
    simp only [zero_add, ofAdd_zero, mul_one, b0] at h1 h2
    linear_combination h1 + h2
  refine ⟨fun s => b s.toAdd, continuous_of_discreteTopology, fun s t => ?_⟩
  have step : ∀ s : Multiplicative ℤ,
      c (σ * s) t - (χ (σ * s) * b t.toAdd - b (σ * s * t).toAdd + b (σ * s).toAdd) =
        χ σ * (c s t - (χ s * b t.toAdd - b (s * t).toAdd + b s.toAdd)) := fun s => by
    have h1 := hc σ s t
    have h2 := hb s.toAdd
    have h3 := hb (s * t).toAdd
    rw [ofAdd_toAdd, add_comm] at h2 h3
    simp only [σ, toAdd_mul, toAdd_ofAdd, map_mul, Units.val_mul, add_assoc] at h1 h2 h3 ⊢
    linear_combination -h1 - h2 + h3
  rw [← sub_eq_zero]
  obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective s
  induction n using Int.induction_on with
  | zero =>
    have := hc 1 1 t
    simp only [ofAdd_zero, map_one, Units.val_one, one_mul, toAdd_one, b0] at this ⊢
    linear_combination this
  | succ n ih =>
    have := step (Multiplicative.ofAdd (n : ℤ))
    rwa [ih, mul_zero, ← ofAdd_add, add_comm] at this
  | pred n ih =>
    have := step (Multiplicative.ofAdd (-(n : ℤ) - 1))
    rw [← ofAdd_add, show 1 + (-(n : ℤ) - 1) = -n by ring, ih] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (χ σ).ne_zero

theorem instance72 (p : ℕ) [Fact p.Prime] (m : ℕ) : ∃ ε : Multiplicative ℤ →* ℤ_[p]ˣ,
    CompleteDvrTrivialResidualCharacter (p : ℤ_[p]) ε ∧ Moduli m (p : ℤ_[p]) ε PUnit ∧
    Tate ((Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p])).comp ε) ∧
    ProRep 1 ((Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p])).comp ε) ℚ_[p] := by
  have hp : (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨u, hu⟩ : IsUnit (1 + (p : ℤ_[p])) := by
    simpa using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem hp)
  have h1 : ∀ s, (zpowersHom _ u s : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] := fun s => by
    have h1 : Units.map (Ideal.Quotient.mk (maximalIdeal ℤ_[p]) : ℤ_[p] →* ℤ_[p] ⧸ maximalIdeal ℤ_[p])
        u = 1 :=
      Units.ext (Ideal.Quotient.eq.2 (by simpa [hu] using hp))
    have h2 : Units.map (Ideal.Quotient.mk (maximalIdeal ℤ_[p]) : ℤ_[p] →* ℤ_[p] ⧸ maximalIdeal ℤ_[p])
        (zpowersHom _ u s) = 1 := by rw [zpowersHom_apply, map_zpow, h1, one_zpow]
    exact Ideal.Quotient.eq.1 (congrArg Units.val h2)
  refine ⟨zpowersHom _ u, ⟨inferInstance, hp0, hp, h1, fun _ => isOpen_discrete _⟩,
    ⟨fun _ _ _ _ _ _ => PUnit.unit, fun _ _ _ _ _ _ => continuousOn_const,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, fun x _ => ⟨ℤ_[p], ℚ_[p], inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, delta m (zpowersHom _ u), 1, inferInstance, hp0, hp,
      fun s => delta_mem _ _ s (h1 s), fun _ => isOpen_discrete _, fun s => ⟨fun i j hij => ?_,
      fun i => ?_⟩, fun _ _ => rfl⟩⟩,
    ⟨continuous_of_discreteTopology, fun h => ?_, fun _ _ => h2_int _⟩,
    ⟨AlgHom.id _ _, fun _ _ _ _ => (1, 1), fun A _ _ _ f => ⟨fun s => ⟨fun i j hij => ?_,
      fun i => ?_⟩, fun _ _ _ => continuous_of_discreteTopology⟩,
      fun B A _ _ _ _ _ _ φ f => ⟨?_, fun i j hij => ?_⟩, fun A _ _ _ f f' _ _ => ?_,
      fun A _ _ _ a g ρ hρ _ _ _ => ⟨Algebra.ofId _ _, ?_, fun i j hij => ?_⟩⟩⟩
  · simp [push, delta, hij.ne']
  · simp [push, delta]
  · obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have h2 := congrArg Units.val (DFunLike.congr_fun h (Multiplicative.ofAdd 1))
    have h3 : ((1 + p : ℕ) : ℚ_[p]) ^ n = 1 := by simpa [hu] using h2
    have h4 : (1 + p) ^ n = 1 := by exact_mod_cast h3
    have := (Fact.out : p.Prime).pos
    rw [pow_eq_one_iff] at h4
    omega
  · omega
  · simp [Subsingleton.elim i 0]
  · exact MonoidHom.ext fun s => map_one (Matrix.GeneralLinearGroup.map _)
  · omega
  · exact Subsingleton.elim _ _
  · refine MonoidHom.ext fun s => ?_
    have : g⁻¹ * ρ s * g = 1 := by
      ext i j
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0, (hρ s).2]
      simp
    rw [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at this
    exact this.symm
  · omega

end LiftingRingComputation
end
section

namespace LiftingRingComputation

open MvPolynomial IsLocalRing

universe u

variable {E : Type u} [Field E] {n : ℕ}

def Lifts (E R : Type u) [Field E] [CommRing R] [Algebra E R] : Prop :=
  ∀ (B A : Type u) [CommRing B] [Algebra E B] [CommRing A] [Algebra E A], IsArtinLocalAlgebra E B → IsArtinLocalAlgebra E A →
    ∀ (φ : B →ₐ[E] A), Function.Surjective φ → ∀ f : R →ₐ[E] A, ∃ f' : R →ₐ[E] B, φ.comp f' = f

section
variable {R : Type u} [CommRing R] [IsLocalRing R] [Algebra E R] {r : Fin n → R}

theorem pow_le_comap (hr : maximalIdeal R = Ideal.span (Set.range r)) (N : ℕ) :
    idealOfVars (Fin n) E ^ N ≤
      (maximalIdeal R ^ N).comap (aeval r : MvPolynomial (Fin n) E →ₐ[E] R) := by
  refine le_trans (Ideal.pow_right_mono ?_ N) (Ideal.le_comap_pow _ N)
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
  simpa [hr] using Ideal.subset_span (Set.mem_range_self i)

theorem psi_surj (x : R →ₐ[E] E) (hr : maximalIdeal R = Ideal.span (Set.range r)) (N : ℕ) :
    Function.Surjective (Ideal.quotientMapₐ _ _ (pow_le_comap (E := E) hr N)) := by
  intro a
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨p, hp⟩ := approx (E := E) r _ hr
    (fun a => ⟨x a, fun h => by simpa using h.map x⟩) N a
  exact ⟨Ideal.Quotient.mk _ p, (Ideal.Quotient.eq.2 hp).symm⟩

theorem comap_two (hr : maximalIdeal R = Ideal.span (Set.range r))
    (hi : ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0)
    (p : MvPolynomial (Fin n) E) (hp : aeval r p ∈ maximalIdeal R ^ 2) :
    p ∈ idealOfVars (Fin n) E ^ 2 := by
  obtain ⟨a, c, h⟩ := taylor p
  have h1 : algebraMap E R a + ∑ i, c i • r i ∈ maximalIdeal R ^ 2 := by
    have := sub_mem hp (Ideal.mem_comap.1 (pow_le_comap hr 2 h))
    simpa [sub_sub] using this
  have h2 : ∑ i, c i • r i ∈ maximalIdeal R := Ideal.sum_mem _ fun i _ => by
    rw [Algebra.smul_def, hr]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  have h3 : a = 0 := by_contra fun h0 =>
    (by simpa using sub_mem (Ideal.pow_le_self two_ne_zero h1) h2 :
      algebraMap E R a ∈ maximalIdeal R) ((IsUnit.mk0 a h0).map _)
  rw [h3, map_zero, zero_add] at h1
  simpa [h3, hi c h1] using h

theorem comap_pow (x : R →ₐ[E] E) (hL : Lifts E R) (hr : maximalIdeal R = Ideal.span (Set.range r))
    (hi : ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0) (N : ℕ)
    (p : MvPolynomial (Fin n) E) (hp : aeval r p ∈ maximalIdeal R ^ (N + 2)) :
    p ∈ idealOfVars (Fin n) E ^ (N + 2) := by
  let e₂ := AlgEquiv.ofBijective (Ideal.quotientMapₐ _ _ (pow_le_comap (E := E) hr 2))
    ⟨Ideal.quotientMap_injective' (H := pow_le_comap (E := E) hr 2) (comap_two hr hi), psi_surj x hr 2⟩
  have hle : idealOfVars (Fin n) E ^ (N + 2) ≤ idealOfVars (Fin n) E ^ 2 :=
    Ideal.pow_le_pow_right (by omega)
  obtain ⟨f, hf⟩ := hL (TruncatedPolynomialRing E n (N + 2)) (TruncatedPolynomialRing E n 2) (artinian_PN_succ (N + 1)) (artinian_PN_succ 1)
    (Ideal.Quotient.factorₐ E hle) (Ideal.Quotient.factor_surjective hle)
    (e₂.symm.toAlgHom.comp (Ideal.Quotient.mkₐ E _))
  let J : Ideal (TruncatedPolynomialRing E n (N + 2)) := (idealOfVars (Fin n) E).map (Ideal.Quotient.mk _)
  have hJ : ∀ i, Ideal.Quotient.mk _ (X i) ∈ J := fun i => Ideal.mem_map_of_mem _ (X_mem i)
  have h1 : ∀ i, f (r i) - Ideal.Quotient.mk _ (X i) ∈ J ^ 2 := fun i => by
    obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective (f (r i))
    have h2 := AlgHom.congr_fun hf (r i)
    have h3 : e₂ (Ideal.Quotient.mk _ (X i)) = Ideal.Quotient.mk _ (r i) :=
      congrArg (Ideal.Quotient.mk _) (aeval_X r i)
    rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hq, Ideal.Quotient.mkₐ_eq_mk, ← h3] at h2
    have h4 : (Ideal.Quotient.mk _ q : TruncatedPolynomialRing E n 2) = Ideal.Quotient.mk _ (X i) := by simpa using h2
    rw [← hq, ← map_sub, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.1 h4)
  have h2 : ∀ i, f (r i) ∈ J := fun i => by
    simpa using add_mem (Ideal.pow_le_self two_ne_zero (h1 i)) (hJ i)
  have hJ0 : J ^ (N + 2) = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  have hspan : J = Ideal.span (Set.range fun i => f (r i)) := by
    refine eq_span_of_le_span_sup_sq_via_nakayama _ _ ((idealOfVars_fg _ _).map _) ?_ h2 ?_
    · refine le_trans ?_ (Ideal.radical_le_jacobson (I := ⊥))
      exact fun a ha => ⟨N + 2, hJ0 ▸ Ideal.pow_mem_pow ha _⟩
    · rw [Ideal.map_le_iff_le_comap]
      refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
      exact Submodule.mem_sup.2 ⟨_, Ideal.subset_span ⟨i, rfl⟩, _, neg_mem (h1 i), by simp⟩
  have hg : ∀ q, f (aeval r q) = aeval (fun i => f (r i)) q := fun q =>
    AlgHom.congr_fun (comp_aeval r f) q
  have hk : ∀ a ∈ maximalIdeal R ^ (N + 2), f a = 0 := fun a ha => by
    have : maximalIdeal R ≤ J.comap f := by
      rw [hr]
      exact Ideal.span_le.2 (Set.range_subset_iff.2 h2)
    have := Ideal.le_comap_pow _ _ (Ideal.pow_right_mono this _ ha)
    rwa [hJ0, Ideal.mem_comap, Ideal.mem_bot] at this
  let θ : TruncatedPolynomialRing E n (N + 2) →ₐ[E] TruncatedPolynomialRing E n (N + 2) := Ideal.Quotient.liftₐ _ (f.comp (aeval r))
    fun q hq => hk _ (pow_le_comap hr _ hq)
  have hs : Function.Surjective θ := fun a => by
    obtain ⟨q, hq⟩ := approx (E := E) _ J hspan (fun a => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨c, hc⟩ := taylor0 a
      exact ⟨c, Ideal.mem_map_of_mem (Ideal.Quotient.mk _) hc⟩) (N + 2) a
    rw [hJ0, Ideal.mem_bot, sub_eq_zero, ← hg] at hq
    exact ⟨Ideal.Quotient.mk _ q, hq.symm⟩
  have := (artinian_PN_succ (E := E) (n := n) (N + 1)).1
  have hinj : Function.Injective θ :=
    (LinearMap.injective_iff_surjective (f := θ.toLinearMap)).2 hs
  exact Ideal.Quotient.eq_zero_iff_mem.1 (hinj ((hk _ hp).trans (map_zero θ).symm))

theorem comap_pow' (x : R →ₐ[E] E) (hL : Lifts E R) (hr : maximalIdeal R = Ideal.span (Set.range r))
    (hi : ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0) (N : ℕ)
    (p : MvPolynomial (Fin n) E) (hp : aeval r p ∈ maximalIdeal R ^ N) :
    p ∈ idealOfVars (Fin n) E ^ N := by
  rcases N with _ | _ | N
  · simp
  · obtain ⟨a, h⟩ := taylor0 p
    rw [← pow_one (idealOfVars _ _)] at h
    have h3 : a = 0 := by_contra fun h0 =>
      (by simpa using sub_mem hp (Ideal.mem_comap.1 (pow_le_comap hr 1 h)) :
        algebraMap E R a ∈ maximalIdeal R) ((IsUnit.mk0 a h0).map _)
    simpa [h3] using h
  · exact comap_pow x hL hr hi N p hp

theorem iso_ps [IsAdicComplete (maximalIdeal R) R] (x : R →ₐ[E] E) (hL : Lifts E R)
    (hr : maximalIdeal R = Ideal.span (Set.range r))
    (hi : ∀ c : Fin n → E, ∑ i, c i • r i ∈ maximalIdeal R ^ 2 → c = 0) :
    Nonempty (R ≃ₐ[E] MvPowerSeries (Fin n) E) := by
  let e := fun N => AlgEquiv.ofBijective (Ideal.quotientMapₐ _ _ (pow_le_comap (E := E) hr N))
    ⟨Ideal.quotientMap_injective' (H := pow_le_comap (E := E) hr N) (comap_pow' x hL hr hi N),
      psi_surj x hr N⟩
  have he : ∀ {a b : ℕ} (h : a ≤ b) (q : TruncatedPolynomialRing E n b),
      Ideal.Quotient.factorₐ E (Ideal.pow_le_pow_right h) (e b q) =
        e a (Ideal.Quotient.factorₐ E (Ideal.pow_le_pow_right h) q) := fun h q => by
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    rfl
  let F : R →ₐ[E] AdicCompletion (idealOfVars (Fin n) E) (MvPolynomial (Fin n) E) :=
    AdicCompletion.liftAlgHom _ (fun N => (e N).symm.toAlgHom.comp (Ideal.Quotient.mkₐ E _))
      fun {a b} h => AlgHom.ext fun y => (e a).injective (by
        rw [AlgHom.comp_apply, ← he h]
        simp)
  let F' : AdicCompletion (idealOfVars (Fin n) E) (MvPolynomial (Fin n) E) →ₐ[E] R :=
    IsAdicComplete.liftAlgHom _
      (fun N => (e N).toAlgHom.comp ((AdicCompletion.evalₐ _ N).restrictScalars E))
      fun {a b} h => AlgHom.ext fun y => by
        refine (he h _).trans (congrArg (e a) ?_)
        induction y using AdicCompletion.induction_on with
        | h y => simpa using AdicCompletion.Ideal.mk_eq_mk _ h y
  have hF : ∀ N y, AdicCompletion.evalₐ _ N (F y) = (e N).symm (Ideal.Quotient.mk _ y) :=
    fun N y => AdicCompletion.evalₐ_liftAlgHom _ _ _ N y
  have hF' : ∀ N y, Ideal.Quotient.mk _ (F' y) = e N (AdicCompletion.evalₐ _ N y) :=
    fun N y => IsAdicComplete.mk_liftAlgHom _ _ _ N y
  refine ⟨(AlgEquiv.ofAlgHom F F' (AlgHom.ext fun y => AdicCompletion.ext_evalₐ fun N => ?_)
    (IsAdicComplete.algHom_ext (maximalIdeal R) fun N => AlgHom.ext fun y => ?_)).trans
    ((MvPowerSeries.toAdicCompletionAlgEquiv (Fin n) E).symm.restrictScalars E)⟩
  · simp [hF, hF']
  · simp [hF, hF']

theorem aug_unique (x x' : R →ₐ[E] E) : x = x' := by
  ext a
  have h : ¬ IsUnit (a - algebraMap E R (x a)) := fun h => by simpa using h.map x
  have := IsLocalHom.of_surjective (x' : R →+* E) fun c => ⟨algebraMap E R c, by simp⟩
  have h' : ¬ IsUnit (x' (a - algebraMap E R (x a))) := fun h' =>
    h ((isUnit_map_iff (x' : R →+* E) _).1 h')
  have h2 : x' a - x a = 0 := by simpa using h'
  exact (sub_eq_zero.1 h2).symm

end

theorem SameFlag.symm {A : Type u} [CommRing A] {m : ℕ} {g g' : GL (Fin m) A}
    (h : SameFlag g g') : SameFlag g' g := by
  simpa [SameFlag] using Upper.inv h

theorem SameFlag.trans {A : Type u} [CommRing A] {m : ℕ} {g g' g'' : GL (Fin m) A}
    (h : SameFlag g g') (h' : SameFlag g' g'') : SameFlag g g'' := by
  have := Upper.mul h h'
  rw [← Units.val_mul] at this
  simpa [SameFlag, mul_assoc] using this

theorem SameFlag.map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) {m : ℕ}
    {g g' : GL (Fin m) A} (h : SameFlag g g') :
    SameFlag (Matrix.GeneralLinearGroup.map φ g) (Matrix.GeneralLinearGroup.map φ g') := by
  intro i j hij
  rw [← map_inv, ← map_mul]
  exact (congrArg φ (h i j hij)).trans (map_zero φ)

theorem lifts_of_proRep {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace E] [IsTopologicalRing E] {m : ℕ} {ε : G →* Eˣ} {R : Type u} [CommRing R]
    [IsLocalRing R] [Algebra E R] (hε : Tate ε) (h : ProRep m ε R) : Lifts E R := by
  obtain ⟨x, Φ, h1, h2, h3, h4⟩ := h
  intro B A _ _ _ _ hB hA φ hφ f
  obtain ⟨g, ρ, hp, hc, hg, hρ⟩ := prop72aLift G E m ε B A φ _ _ hε hB hA hφ
    (h1 A hA f).1 (h1 A hA f).2
  obtain ⟨a⟩ := hA.2.2
  have hE : IsArtinLocalAlgebra E E := ⟨inferInstance, inferInstance, ⟨AlgHom.id E E⟩⟩
  have h5 := h2 A E hA hE a f
  rw [aug_unique (a.comp f) x, ← hg, ← hρ] at h5
  obtain ⟨f', hf', hf''⟩ := h4 B hB (a.comp φ) g ρ hp hc h5.1 h5.2
  have h6 := h2 B A hB hA φ f'
  refine ⟨f', h3 A hA _ _ (by rw [← h6.1, hf', hρ]) (h6.2.symm.trans ?_)⟩
  exact hg ▸ hf''.map _

theorem prop72a : FlagSchemeRegular.{u} := by
  intro G E _ _ _ _ _ _ m ε S _ _ _ _ hε h
  have hL := lifts_of_proRep hε h
  obtain ⟨x, -⟩ := h
  have hm := AdicCompletion.maximalIdeal_eq_map (R := S)
  obtain ⟨n, r, hr, hi⟩ := exists_gens x (hm ▸ (maximalIdeal S).fg_of_isNoetherianRing.map _)
  obtain ⟨e⟩ := iso_ps x hL hr hi
  have hN : IsNoetherianRing (AdicCompletion (maximalIdeal S) S) :=
    isNoetherianRing_of_ringEquiv _ e.symm.toRingEquiv
  refine ⟨⟨n, ⟨e⟩⟩, IsRegularLocalRing.of_spanFinrank_maximalIdeal_le S ?_, ?_⟩
  · have h1 : (maximalIdeal S).spanFinrank ≤ n := by
      rw [← AdicCompletion.spanFinrank_maximalIdeal_eq, hr]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range r)).trans ?_
      rw [← Set.image_univ]
      simpa using Set.ncard_image_le (f := r) (s := Set.univ)
    have h2 := ImprimitiveImage.dim_ps_ge E n
    rw [ringKrullDim_eq_zero_of_field, zero_add, ← ringKrullDim_eq_of_ringEquiv e.toRingEquiv,
      ← maximalIdeal_height_eq_ringKrullDim] at h2
    have h3 := Ideal.height_le_height_add_of_liesOver (maximalIdeal S)
      (maximalIdeal (AdicCompletion (maximalIdeal S) S))
    rw [← hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at h3
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact le_trans (by exact_mod_cast h1) (h2.trans (by exact_mod_cast h3))
  · have : IsDomain (MvPowerSeries (Fin n) E) := NoZeroDivisors.to_isDomain _
    have : IsDomain (AdicCompletion (maximalIdeal S) S) := e.toMulEquiv.isDomain _
    exact Function.Injective.isDomain (algebraMap S (AdicCompletion (maximalIdeal S) S))
      (AdicCompletion.of_injective (maximalIdeal S) S)

end LiftingRingComputation
end
section

namespace LiftingRingComputation

universe u

theorem prop72 : FlagSchemeIntegral.{u} := by
  intro G O _ _ _ _ _ _ m l ε Z _ _ S _ J f hB hM hx hf hJ
  have h1 : ∀ x : Z, IsClosed ({x} : Set Z) →
      IsRegularLocalRing (Z.presheaf.stalk x) ∧ IsDomain (Z.presheaf.stalk x) := fun x h => by
    obtain ⟨E', _, _, _, _, _, hT, hP⟩ := hx x h
    exact (prop72a G E' m _ _ hT hP).2
  have := prop72bConn G O m l ε Z hB hM
  have hI := prop72cInt Z fun x h => (h1 x h).2
  have hJ' : ∀ x, J ≤ (f x).asIdeal := fun x => by
    have := eq_univ_of_closed ((PrimeSpectrum.isClosed_zeroLocus (J : Set S)).preimage hf) hJ
    exact (this ▸ Set.mem_univ x : x ∈ f ⁻¹' PrimeSpectrum.zeroLocus (J : Set S))
  refine ⟨hI, fun x h => (h1 x h).1, _, (f (genericPoint Z)).2, hJ' _, fun x => ?_⟩
  exact (PrimeSpectrum.le_iff_specializes _ _).2 ((genericPoint_specializes x).map hf)

end LiftingRingComputation
end
section

namespace LiftingRingComputation

universe u

theorem all : UnitSquare.{u} ∧ Mackey.{u} ∧ InducedTwistIrreducibleOrthogonal.{u} ∧ Clifford.{u} ∧ SelfDualPrimeRankStrongIrreducibility.{u} ∧
    UpperTriangularLiftUnobstructed.{u} ∧ FlagSchemeRegular.{u} ∧ FlagSchemeConnected.{u} ∧ IntegralOfRegularConnected.{u} ∧ FlagSchemeIntegral.{u} ∧
    SameComponentOverAlgebraicClosure.{u} :=
  ⟨unitSquare, mackey, lemma11, clifford, lemma12, prop72aLift, prop72a, prop72bConn, prop72cInt,
    prop72, prop72Bar⟩

end LiftingRingComputation

end
