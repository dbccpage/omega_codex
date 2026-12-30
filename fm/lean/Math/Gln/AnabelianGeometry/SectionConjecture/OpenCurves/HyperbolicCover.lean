import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.FunctionFieldDefs
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.CuspsAndCentre
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.MaximalUnramified
import Gln.AnabelianGeometry.SectionConjecture.ConstantExtensions.ExtensionOfPlaces

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
namespace HyperbolicCover
open scoped Classical
open Cardinal Module SurfaceGroups₃

theorem comm_of_generators {G : Type} [Group G] [TopologicalSpace G] [Pf G] {g r : ℕ} {a b : Fin g → G} {c : Fin r → G}
    (h : IsType a b c) (T : Set G) (ha : ∀ i, a i ∈ T) (hb : ∀ i, b i ∈ T) (hc : ∀ j, c j ∈ T)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x) (x y : G) : x * y = y * x := by
  have key (A : Set G) (H : ∀ x ∈ T, ∀ y ∈ A, y * x = x * y) (x : G) : ∀ y ∈ A, y * x = x * y :=
    (eq_top h (Subgroup.centralizer A) (Set.isClosed_centralizer A) (fun i => H _ (ha i)) (fun i => H _ (hb i))
      fun j => H _ (hc j)).ge (Subgroup.mem_top x)
  exact key {x} (fun t ht z _ => (key T (fun x hx y hy => hT y hy x hx) z t ht).symm) y x rfl

theorem comm_of_le {G : Type} [Group G] [TopologicalSpace G] [Pf G] {g r : ℕ} {a b : Fin g → G} {c : Fin r → G}
    (h : IsType a b c) (hr : 2 * g + r ≤ 2) (x y : G) : x * y = y * x := by
  have h1 := h.1
  obtain ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩ : (g = 0 ∧ (r = 0 ∨ r = 1 ∨ r = 2)) ∨ (g = 1 ∧ r = 0) := by omega
  · exact comm_of_generators h ∅ (·.elim0) (·.elim0) (·.elim0) (by simp) x y
  · exact comm_of_generators h {c 0} (·.elim0) (·.elim0) (by simp) (by simp) x y
  · have e : c 0 * c 1 = 1 := by simpa [rel] using h1
    have e' : c 1 * c 0 = 1 := mul_eq_one_comm.1 e
    exact comm_of_generators h {c 0, c 1} (·.elim0) (·.elim0) (by simp) (by simp [e, e']) x y
  · have e : a 0 * b 0 = b 0 * a 0 := by simpa [rel, mul_inv_eq_iff_eq_mul] using h1
    exact comm_of_generators h {a 0, b 0} (by simp) (by simp) (·.elim0) (by simp [e]) x y

variable {k F L : Type} [Field k] [CharZero k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]

theorem exists_image {M : Type} [Field M] [Algebra k M] [Algebra F M] [IsScalarTower k F M] [FiniteDimensional F M]
    (hM : IsCurve k M) (hg : 2 ≤ genus k M) (u : M →ₐ[F] L) :
    ∃ M' : IntermediateField F L, FiniteDimensional F M' ∧ 2 ≤ genus k M' := by
  let e : M ≃ₐ[F] u.fieldRange := AlgEquiv.ofInjectiveField u
  refine ⟨u.fieldRange, e.toLinearEquiv.finiteDimensional, hg.trans (constExt.curve k M k _ (e : M →+* u.fieldRange) hM ?_).2.1⟩
  obtain ⟨t, ht, -⟩ := hM.finite
  refine ⟨(e.restrictScalars k).commutes, ⟨t, fun H => ht ?_⟩, eq_top_iff.2 fun x _ => IntermediateField.subset_adjoin _ _ (e.surjective x)⟩
  exact (isAlgebraic_algHom_iff (e.restrictScalars k).toAlgHom e.injective).1 H

variable [IsAlgClosed k]

theorem exists_cover (rr : RiemannRochStatement) (hu : Hurwitz) (ba : Basics) [IsGalois F L] (hF : IsCurve k F) {g r : ℕ} (hg : genus k F = g)
    {s : Fin r → Place k F} (hs : Function.Injective s) {c : Fin r → L ≃ₐ[F] L}
    (hc : ∀ j, (Subgroup.zpowers (c j)).topologicalClosure ∈ cusps {(s j).1}) {P : Type} [Group P] [Finite P]
    {t : (L ≃ₐ[F] L) →* P} (ht : IsLocallyConstant t) :
    ∃ (M : IntermediateField F L) (h : ℕ), FiniteDimensional F M ∧ genus k M = h ∧ finrank F M ≤ Nat.card P ∧
      finrank F M * (2 * (g : ℤ) - 2) + ∑ j, ((orderOf (t (c j)) : ℤ) - 1) ≤ 2 * h - 2 := by
  let M := IntermediateField.fixedField t.ker
  have hM : M.fixingSubgroup = t.ker := InfiniteGalois.fixingSubgroup_fixedField ⟨t.ker, ht.isClosed_fiber 1⟩
  obtain ⟨_, _⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois M).1
    (by rw [hM]; exact ⟨ht.isOpen_fiber 1, inferInstance⟩)
  obtain ⟨hc₁, hi⟩ := ba.index k F M hF
  obtain ⟨h, hh, -⟩ := (rr k M hc₁).riemannRoch
  obtain ⟨R, hR, hle, -⟩ := hu k F M g h hF hg hh
  refine ⟨M, h, inferInstance, hh, ?_, le_trans (add_le_add_right ?_ _) hle⟩
  · rw [IntermediateField.finrank_eq_fixingSubgroup_index, hM, Subgroup.index_ker]
    exact Subgroup.card_le_card_group _
  choose w hw hw' using hc
  have e (j) : ((w j).comap (algebraMap M L)).comap (algebraMap F M) = (s j).1 := hw j
  let W (j) : Place k M := ⟨(w j).comap (algebraMap M L), (isPlace_comap_iff (F := F) _).1 (e j ▸ (s j).2)⟩
  have hW : Function.Injective W := fun i j H => hs (Subtype.ext (by
    rw [← e, ← e]; exact congrArg (fun v : Place k M => v.1.comap (algebraMap F M)) H))
  have h0 (v) : 0 ≤ R v := by have := (hi v).1; rw [hR]; omega
  calc ∑ j, ((orderOf (t (c j)) : ℤ) - 1) ≤ ∑ j, R (W j) := Finset.sum_le_sum fun j _ => ?_
    _ = ∑ v ∈ Finset.univ.image W, R v := (Finset.sum_image fun _ _ _ _ H => hW H).symm
    _ ≤ ∑ v ∈ R.support ∪ Finset.univ.image W, R v :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun v _ _ => h0 v
    _ = R.sum fun _ n => n := (Finsupp.sum_of_support_subset R Finset.subset_union_left (fun _ n => n) fun _ _ => rfl).symm
  have h1 : c j ∈ stab F (w j) := hw' j ▸ Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  have h2 : AlgEquiv.restrictNormalHom M (c j) ∈ stab F (W j).1 := fun x => by
    change algebraMap M L ((c j).restrictNormal M x) ∈ w j ↔ _
    rw [AlgEquiv.restrictNormal_commutes]
    exact h1 _
  have h3 : AlgEquiv.restrictNormalHom M (c j) ^ ram F (W j).1 = 1 := by
    rw [← (ba.galois k F M hF (W j)).1]
    exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h2⟩ : stab F (W j).1)))
  rw [← map_pow, ← MonoidHom.mem_ker, IntermediateField.restrictNormalHom_ker, hM, MonoidHom.mem_ker, map_pow] at h3
  have := orderOf_le_of_pow_eq_one (hi (W j)).1 h3
  rw [hR]
  omega

theorem of_solution (rr : RiemannRochStatement) (hu : Hurwitz) (ba : Basics) (re : RiemannExistenceStatement) {S : Set (ValuationSubring F)} (hk : #k ≤ 𝔠) (hF : IsCurve k F)
    (hL : IsUnr k F S L) {g r : ℕ} (hg : genus k F = g) (hr : r ≤ #{v : Place k F // v.1 ∈ S}) (P : Type) [Group P] [Finite P]
    (a' b' : Fin g → P) (c' : Fin r → P) (h1 : rel a' b' c' = 1)
    (H : ∀ n ≤ Nat.card P, 0 < n * (2 * (g : ℤ) - 2) + ∑ j, ((orderOf (c' j) : ℤ) - 1)) :
    ∃ M : IntermediateField F L, FiniteDimensional F M ∧ 2 ≤ genus k M := by
  rw [← mk_fin r] at hr
  obtain ⟨s⟩ := hr
  have hs : Function.Injective fun j => (s j).1 := Subtype.val_injective.comp s.injective
  obtain ⟨a, b, c, ht, hc⟩ := re k F g r _ hk hF hg hs
  obtain ⟨t, ⟨t0, -, -, rfl⟩, -⟩ := ht.2 P a' b' c' h1
  obtain ⟨M, h, _, hh, hn, hle⟩ := exists_cover rr hu ba hF hg hs hc t0
  obtain ⟨u, hu⟩ := maximal_unramified_outside_properties.map k F _ k F L (Set.range fun j => (s j).1.1) S (RingHom.id F) ⟨AlgEquiv.refl⟩ hL
    fun w hw hS => .inr ⟨hw, fun ⟨j, hj⟩ => hS ((show _ = w from hj) ▸ (s j).2)⟩
  refine exists_image (ba.index k F M hF).1 ?_ (AlgHom.comp ⟨u, fun x => congr($hu x)⟩ M.val)
  have := (H _ hn).trans_le hle
  rw [hh]
  exact_mod_cast (by omega : 2 ≤ h)

omit [Algebra k L] [IsScalarTower k F L] in
theorem hyperbolic_of_ne (rr : RiemannRochStatement) (re : RiemannExistenceStatement) {S : Set (ValuationSubring F)} (hk : #k ≤ 𝔠) (hF : IsCurve k F) (hL : IsUnr k F S L)
    {x y : L ≃ₐ[F] L} (h : x * y ≠ y * x) : 2 < 2 * genus k F + #{v : Place k F // v.1 ∈ S} := by
  obtain ⟨g, hg, -⟩ := (rr k F hF).riemannRoch
  by_contra! H
  obtain ⟨r, hr⟩ := lt_aleph0.1 ((le_add_self.trans H).trans_lt (by exact_mod_cast natCast_lt_aleph0 (n := 2)))
  obtain ⟨s⟩ := mk_eq_nat_iff.1 hr
  obtain ⟨a, b, c, ht, -⟩ := re k F g r _ hk hF hg (Subtype.val_injective.comp s.symm.injective)
  have e : unr k F S = unr k F (Set.range fun j => (s.symm j).1.1) := by
    ext z
    simp only [mem_unr_iff]
    refine forall₃_congr fun w σ hw => imp_congr_left (not_congr ⟨fun hS => ?_, fun ⟨j, hj⟩ => hj ▸ (s.symm j).2⟩)
    exact ⟨s ⟨⟨_, (isPlace_comap_iff w).2 hw⟩, hS⟩, by simp⟩
  obtain ⟨i⟩ := hL
  let u := (i.trans (IntermediateField.equivOfEq e)).autCongr
  rw [hg, hr] at H
  exact h (u.injective (by rw [map_mul, map_mul]; exact comm_of_le ht (by exact_mod_cast H) _ _))

end HyperbolicCover
open Cardinal HyperbolicCover

theorem bigCover (rr : RiemannRochStatement) (hu : Hurwitz) (ba : Basics) (re : RiemannExistenceStatement) : BigCover := fun k F L _ _ _ _ _ _ _ _ _ S hk hF hL h => by
  replace h := h.elim id fun ⟨_, _, h⟩ => hyperbolic_of_ne rr re hk hF hL h
  obtain ⟨g, hg, -⟩ := (rr k F hF).riemannRoch
  rw [hg] at h
  obtain rfl | rfl | h2 : g = 0 ∨ g = 1 ∨ 2 ≤ g := by omega
  · have ho (x : Multiplicative (ZMod 5)) (hx : x ≠ 1) : orderOf x = 5 :=
      orderOf_eq_prime (hp := ⟨by norm_num⟩) (by revert x; decide) hx
    refine of_solution rr hu ba re hk hF hL hg (r := 3) ?_ (Multiplicative (ZMod 5)) 1 1 ![.ofAdd 1, .ofAdd 1, .ofAdd 3]
      (by decide) fun n hn => ?_
    · exact_mod_cast natCast_add_one_le_iff.2 (show ((2 : ℕ) : Cardinal) < _ by simpa using h)
    · rw [Fin.sum_univ_three, ho _ (by decide), ho _ (by decide), ho _ (by decide)]
      have : n ≤ 5 := by simpa using hn
      omega
  · refine of_solution rr hu ba re hk hF hL hg (r := 1) ?_ (Equiv.Perm (Fin 3)) ![Equiv.swap 0 1] ![Equiv.swap 0 2]
      ![Equiv.swap 0 1 * Equiv.swap 0 2] (by decide) fun n _ => ?_
    · rw [Nat.cast_one, Cardinal.one_le_iff_ne_zero]
      intro h0
      simp [h0] at h
    · have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [Fin.sum_univ_one, orderOf_eq_prime (p := 3) (by decide) (by decide)]
      simp
  · exact exists_image hF (by rw [hg]; exact_mod_cast h2) (Algebra.ofId F L)

end SectionsAndComplements.FunctionField₂
