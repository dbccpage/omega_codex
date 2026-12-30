import Mathlib

open Polynomial

namespace Hironaka

variable {R : Type*} [CommRing R]

private theorem mem_pow_one (I : Ideal R) {a : R} (ha : a ∈ I) : a ∈ I ^ 1 := by
  rwa [pow_one]

private theorem mem_pow_zero (I : Ideal R) (r : R) : r ∈ I ^ 0 := by
  rw [pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

noncomputable def reesGrading (I : Ideal R) (n : ℕ) : Submodule R ↥(reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap
    (LinearMap.range (Polynomial.monomial (R := R) n))

theorem mem_reesGrading_iff_monomial (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ reesGrading I n ↔ ∃ r ∈ I ^ n, (p : R[X]) = Polynomial.monomial n r := by
  have hmem : p ∈ reesGrading I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨r, hr⟩
    have hp : (p : R[X]).coeff n ∈ I ^ n := (mem_reesAlgebra_iff I _).mp p.2 n
    have hcoef : (Polynomial.monomial n r : R[X]).coeff n = r := by simp
    rw [← hr, hcoef] at hp
    exact ⟨r, hp, hr.symm⟩
  · rintro ⟨r, -, hpr⟩
    exact ⟨r, hpr.symm⟩

theorem mem_reesGrading_iff_coeff (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ reesGrading I n ↔ ∀ i, i ≠ n → (p : R[X]).coeff i = 0 := by
  have key : p ∈ reesGrading I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [key]
  constructor
  · rintro ⟨r, hr⟩ i hi
    rw [← hr, Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
  · intro h
    refine ⟨(p : R[X]).coeff n, ?_⟩
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simp
    · simp [Polynomial.coeff_monomial, Ne.symm hi, h i hi]

theorem reesGrading_one_mem (I : Ideal R) : (1 : ↥(reesAlgebra I)) ∈ reesGrading I 0 := by
  show ((1 : ↥(reesAlgebra I)) : R[X]) ∈ LinearMap.range (Polynomial.monomial (R := R) 0)
  refine LinearMap.mem_range.2 ⟨1, ?_⟩
  simp

theorem reesGrading_mul_mem (I : Ideal R) {m n : ℕ} {p q : ↥(reesAlgebra I)}
    (hp : p ∈ reesGrading I m) (hq : q ∈ reesGrading I n) :
    p * q ∈ reesGrading I (m + n) := by
  have key : ∀ (k : ℕ) (x : ↥(reesAlgebra I)),
      x ∈ reesGrading I k ↔ ∃ r : R, Polynomial.monomial k r = (x : R[X]) :=
    fun _ _ => Iff.rfl
  obtain ⟨a, ha⟩ := (key m p).1 hp
  obtain ⟨b, hb⟩ := (key n q).1 hq
  refine (key (m + n) (p * q)).2 ⟨a * b, ?_⟩
  have hpq : ((p * q : ↥(reesAlgebra I)) : R[X]) = (p : R[X]) * (q : R[X]) := rfl
  rw [hpq, ← ha, ← hb, Polynomial.monomial_mul_monomial]

instance instGradedMonoidReesGrading (I : Ideal R) : SetLike.GradedMonoid (reesGrading I) where
  one_mem := reesGrading_one_mem I
  mul_mem := @fun _ _ _ _ hp hq => reesGrading_mul_mem I hp hq

theorem reesGrading_iSupIndep (I : Ideal R) : iSupIndep (reesGrading I) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have hcoeff : ∀ i, i ≠ n → (p : R[X]).coeff i = 0 :=
    (mem_reesGrading_iff_coeff I n p).1 hp
  have hker : (⨆ (j : ℕ) (_ : j ≠ n), reesGrading I j) ≤
      LinearMap.ker ((Polynomial.lcoeff R n).comp ((reesAlgebra I).val.toLinearMap)) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    have hx' := (mem_reesGrading_iff_coeff I j x).1 hx n (Ne.symm hj)
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using hx'
  have hpn : (p : R[X]).coeff n = 0 := by
    have h := hker hp'
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using h
  have hp0 : (p : R[X]) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using hcoeff i hi
  exact Subtype.ext (by simpa using hp0)

private theorem coeff_mem_pow (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((p : R[X])).coeff i ∈ I ^ i := p.2 i

private theorem monomial_mk_mem_reesGrading (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    (⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : ↥(reesAlgebra I))
      ∈ reesGrading I n := by
  refine (mem_reesGrading_iff_coeff I n _).2 fun i hi => ?_
  show (Polynomial.monomial n r : R[X]).coeff i = 0
  rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]

theorem reesGrading_iSup_eq_top (I : Ideal R) : (⨆ n : ℕ, reesGrading I n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have hval : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (coeff_mem_pow I p i)⟩ : ↥(reesAlgebra I)) :=
    hval _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i
    (monomial_mk_mem_reesGrading I (coeff_mem_pow I p i))

theorem reesGrading_isInternal (I : Ideal R) : DirectSum.IsInternal (reesGrading I) := by
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (reesGrading I)).2
    ⟨reesGrading_iSupIndep I, reesGrading_iSup_eq_top I⟩

private noncomputable def reesDecomposeEquiv (I : Ideal R) :
    DirectSum ℕ (fun n => ↥(reesGrading I n)) ≃ ↥(reesAlgebra I) :=
  Equiv.ofBijective (DirectSum.coeAddMonoidHom (reesGrading I)) (reesGrading_isInternal I)

private theorem reesDecompose_left_inv (I : Ideal R) :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (reesGrading I))
      ⇑(reesDecomposeEquiv I).symm :=
  fun x => (reesDecomposeEquiv I).apply_symm_apply x

private theorem reesDecompose_right_inv (I : Ideal R) :
    Function.RightInverse (DirectSum.coeAddMonoidHom (reesGrading I))
      ⇑(reesDecomposeEquiv I).symm :=
  fun x => (reesDecomposeEquiv I).symm_apply_apply x

noncomputable instance instGradedAlgebraReesGrading (I : Ideal R) :
    GradedAlgebra (reesGrading I) where
  __ := instGradedMonoidReesGrading I
  decompose' := ⇑(reesDecomposeEquiv I).symm
  left_inv := reesDecompose_left_inv I
  right_inv := reesDecompose_right_inv I

theorem algebraMap_mem_reesGrading_zero (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r ∈ reesGrading I 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (reesGrading_one_mem I)

noncomputable def reesMonomialElt (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ↥(reesAlgebra I) :=
  ⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩

@[simp] theorem reesMonomialElt_coe (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ((reesMonomialElt I n r hr : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial n r := rfl

theorem reesMonomialElt_mem_reesGrading (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    reesMonomialElt I n r hr ∈ reesGrading I n := by
  rw [mem_reesGrading_iff_monomial]
  exact ⟨r, hr, reesMonomialElt_coe I n r hr⟩

noncomputable def reesDegOneElt (I : Ideal R) (a : R) (ha : a ∈ I) : ↥(reesAlgebra I) :=
  reesMonomialElt I 1 a (mem_pow_one I ha)

@[simp] theorem reesDegOneElt_coe (I : Ideal R) (a : R) (ha : a ∈ I) :
    ((reesDegOneElt I a ha : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 a := rfl

theorem reesDegOneElt_mem_reesGrading (I : Ideal R) {a : R} (ha : a ∈ I) :
    reesDegOneElt I a ha ∈ reesGrading I 1 :=
  reesMonomialElt_mem_reesGrading I (mem_pow_one I ha)

noncomputable def reesGen (I : Ideal R) (a : ↥I) : ↥(reesAlgebra I) :=
  reesDegOneElt I (a : R) a.2

@[simp] theorem reesGen_coe (I : Ideal R) (a : ↥I) :
    ((reesGen I a : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 (a : R) := rfl

theorem reesGen_mem_reesGrading (I : Ideal R) (a : ↥I) : reesGen I a ∈ reesGrading I 1 :=
  reesDegOneElt_mem_reesGrading I a.2

private noncomputable def reesComponent (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ↥(reesAlgebra I) :=
  reesMonomialElt I i ((p : R[X]).coeff i) (coeff_mem_pow I p i)

private theorem reesComponent_coe (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((reesComponent I p i : ↥(reesAlgebra I)) : R[X])
      = Polynomial.monomial i ((p : R[X]).coeff i) := rfl

private theorem reesComponent_mem (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    reesComponent I p i ∈ reesGrading I i := by
  refine (mem_reesGrading_iff_coeff I i _).2 fun j hj => ?_
  rw [reesComponent_coe, Polynomial.coeff_monomial, if_neg (Ne.symm hj)]

private theorem reesComponent_sum (I : Ideal R) (p : ↥(reesAlgebra I)) :
    p = ∑ i ∈ (p : R[X]).support, reesComponent I p i := by
  have hval : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  exact hval _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)

private theorem mem_span_reesGen_of_eq_monomial_succ (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ (n + 1) →
      ∀ x : ↥(reesAlgebra I), (x : R[X]) = Polynomial.monomial (n + 1) r →
        x ∈ Ideal.span (Set.range (reesGen I)) := by
  intro n
  induction n with
  | zero =>
    intro r hr x hx
    have hr' : r ∈ I := by simpa using hr
    have hxe : x = reesGen I ⟨r, hr'⟩ := Subtype.ext (hx.trans rfl)
    rw [hxe]
    exact Ideal.subset_span (Set.mem_range_self _)
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on'
      (C := fun s _ => ∀ x : ↥(reesAlgebra I),
        (x : R[X]) = Polynomial.monomial (n + 1 + 1) s →
          x ∈ Ideal.span (Set.range (reesGen I))) ?_ ?_ hr
    · intro m hm a ha x hx
      have hy : reesMonomialElt I (n + 1) m hm ∈ Ideal.span (Set.range (reesGen I)) :=
        ih m hm (reesMonomialElt I (n + 1) m hm) rfl
      have hco : ((reesMonomialElt I (n + 1) m hm * reesGen I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
          = Polynomial.monomial (n + 1 + 1) (m * a) := by
        show (Polynomial.monomial (n + 1) m : R[X]) * Polynomial.monomial 1 a
            = Polynomial.monomial (n + 1 + 1) (m * a)
        rw [Polynomial.monomial_mul_monomial]
      have hxe : x = reesMonomialElt I (n + 1) m hm * reesGen I ⟨a, ha⟩ :=
        Subtype.ext (hx.trans hco.symm)
      rw [hxe]
      exact Ideal.mul_mem_right _ _ hy
    · intro s hs t ht hs' ht' x hx
      have hsm : s ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact hs
      have htm : t ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact ht
      have hxe : x = reesMonomialElt I (n + 1 + 1) s hsm
          + reesMonomialElt I (n + 1 + 1) t htm := by
        refine Subtype.ext ?_
        show (x : R[X]) = Polynomial.monomial (n + 1 + 1) s + Polynomial.monomial (n + 1 + 1) t
        rw [hx]
        exact map_add (Polynomial.monomial (R := R) (n + 1 + 1)) s t
      rw [hxe]
      exact add_mem (hs' _ rfl) (ht' _ rfl)

theorem reesGrading_irrelevant_le_span (I : Ideal R) :
    (HomogeneousIdeal.irrelevant (reesGrading I)).toIdeal ≤
      Ideal.span (Set.range (reesGen I)) := by
  intro p hp
  have hp1 : p ∈ HomogeneousIdeal.irrelevant (reesGrading I) := hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp1
  have hsum : p = ∑ i ∈ (p : R[X]).support, reesComponent I p i := reesComponent_sum I p
  have hmapsum : (GradedRing.proj (reesGrading I) 0)
        (∑ i ∈ (p : R[X]).support, reesComponent I p i)
      = ∑ i ∈ (p : R[X]).support, (GradedRing.proj (reesGrading I) 0) (reesComponent I p i) :=
    map_sum (GradedRing.proj (reesGrading I) 0) (fun i => reesComponent I p i)
      ((p : R[X]).support)
  have hprojsum : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (reesGrading I) 0) (reesComponent I p i) = 0 := by
    rw [← hmapsum, ← hsum]
    exact hp1
  have hsingle : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (reesGrading I) 0) (reesComponent I p i)
      = (GradedRing.proj (reesGrading I) 0) (reesComponent I p 0) := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h0 => ?_)
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne (reesGrading I) (reesComponent_mem I p i) hi
    · have hc : (p : R[X]).coeff 0 = 0 :=
        not_not.mp (fun h => h0 (Polynomial.mem_support_iff.mpr h))
      have hz : reesComponent I p 0 = 0 := by
        refine Subtype.ext ?_
        show Polynomial.monomial 0 ((p : R[X]).coeff 0) = (0 : R[X])
        rw [hc, map_zero]
      rw [hz, map_zero]
  have hz0 : reesComponent I p 0 = 0 := by
    have h1 : (GradedRing.proj (reesGrading I) 0) (reesComponent I p 0) = 0 := by
      rw [← hsingle]
      exact hprojsum
    rw [GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same (reesGrading I) (reesComponent_mem I p 0)] at h1
    exact h1
  rw [hsum]
  refine sum_mem fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hz0]
    exact zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact mem_span_reesGen_of_eq_monomial_succ I k ((p : R[X]).coeff (k + 1))
      (coeff_mem_pow I p (k + 1)) (reesComponent I p (k + 1))
      (reesComponent_coe I p (k + 1))

private theorem exists_mem_adjoin_reesGen_eq_monomial (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ n →
      ∃ x : ↥(reesAlgebra I), x ∈ Algebra.adjoin R (Set.range (reesGen I)) ∧
        (x : R[X]) = Polynomial.monomial n r := by
  intro n
  induction n with
  | zero =>
    intro r _
    refine ⟨algebraMap R ↥(reesAlgebra I) r, Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [Polynomial.monomial_zero_left, Polynomial.C_eq_algebraMap]
    rfl
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      obtain ⟨x, hx, hxv⟩ := ih a ha
      refine ⟨x * reesGen I ⟨b, hb⟩,
        mul_mem hx (Algebra.subset_adjoin ⟨⟨b, hb⟩, rfl⟩), ?_⟩
      have hcoe : ((x * reesGen I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X])
          = (x : R[X]) * ((reesGen I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) := rfl
      have hg : ((reesGen I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 b := rfl
      rw [hcoe, hxv, hg, Polynomial.monomial_mul_monomial]
    · rintro u v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
      refine ⟨x + y, add_mem hx hy, ?_⟩
      have hcoe2 : ((x + y : ↥(reesAlgebra I)) : R[X]) = (x : R[X]) + (y : R[X]) := rfl
      rw [hcoe2, hxv, hyv, map_add]

theorem reesGen_adjoin_eq_top (I : Ideal R) :
    Algebra.adjoin R (Set.range (reesGen I)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p => ?_
  have hval : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (coeff_mem_pow I p i)⟩ : ↥(reesAlgebra I)) :=
    hval _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  refine sum_mem fun i _ => ?_
  obtain ⟨x, hx, hxv⟩ :=
    exists_mem_adjoin_reesGen_eq_monomial I i ((p : R[X]).coeff i)
      (coeff_mem_pow I p i)
  have hxe : x = (⟨Polynomial.monomial i ((p : R[X]).coeff i),
      reesAlgebra.monomial_mem.mpr (coeff_mem_pow I p i)⟩ : ↥(reesAlgebra I)) :=
    Subtype.ext hxv
  subst hxe
  exact hx

private theorem exists_mem_span_reesGen_eq_monomial_succ (I : Ideal R) (m : ℕ) (r : R)
    (hr : r ∈ I ^ (m + 1)) :
    ∃ q ∈ Ideal.span (Set.range (reesGen I)), (q : R[X]) = Polynomial.monomial (m + 1) r := by
  rw [pow_succ] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro x hx a ha
    refine ⟨reesMonomialElt I m x hx * reesGen I ⟨a, ha⟩,
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)), ?_⟩
    show ((reesMonomialElt I m x hx : ↥(reesAlgebra I)) : R[X])
        * ((reesGen I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x * ((⟨a, ha⟩ : ↥I) : R))
    rw [reesMonomialElt_coe, reesGen_coe, Polynomial.monomial_mul_monomial]
  · rintro x y ⟨qx, hqx, hx⟩ ⟨qy, hqy, hy⟩
    refine ⟨qx + qy, Ideal.add_mem _ hqx hqy, ?_⟩
    show ((qx : ↥(reesAlgebra I)) : R[X]) + ((qy : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x + y)
    rw [hx, hy, map_add]

theorem reesMonomialElt_mem_span_reesGen (I : Ideal R) {n : ℕ} (hn : 0 < n) {r : R}
    (hr : r ∈ I ^ n) :
    reesMonomialElt I n r hr ∈ Ideal.span (Set.range (reesGen I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨q, hq, hcoe⟩ := exists_mem_span_reesGen_eq_monomial_succ I m r hr
  have hqe : reesMonomialElt I (m + 1) r hr = q :=
    Subtype.ext (by
      show Polynomial.monomial (m + 1) r = (q : R[X])
      exact hcoe.symm)
  rw [hqe]
  exact hq

noncomputable def reesGenMem (I : Ideal R) (a : ↥I) : ↥(reesGrading I 1) :=
  ⟨reesGen I a, reesGen_mem_reesGrading I a⟩

private theorem reesGenMem_add (I : Ideal R) (a b : ↥I) :
    reesGenMem I (a + b) = reesGenMem I a + reesGenMem I b := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 1 ((a : R) + (b : R)) : R[X])
      = Polynomial.monomial 1 (a : R) + Polynomial.monomial 1 (b : R)
  rw [map_add]

private theorem reesGenMem_smul (I : Ideal R) (r : R) (a : ↥I) :
    reesGenMem I (r • a) = r • reesGenMem I a := by
  have key : (Polynomial.monomial 1 ((r • a : ↥I) : R) : R[X])
      = r • (Polynomial.monomial 1 ((a : ↥I) : R) : R[X]) := by
    simp [Polynomial.smul_monomial]
  exact Subtype.ext (Subtype.ext key)

noncomputable def reesDegOneLinearMap (I : Ideal R) : ↥I →ₗ[R] ↥(reesGrading I 1) where
  toFun := reesGenMem I
  map_add' := reesGenMem_add I
  map_smul' := fun r a => reesGenMem_smul I r a

noncomputable def reesDegZeroElt (I : Ideal R) (r : R) : ↥(reesGrading I 0) :=
  ⟨reesMonomialElt I 0 r (mem_pow_zero I r),
    reesMonomialElt_mem_reesGrading I (mem_pow_zero I r)⟩

private theorem reesDegZeroElt_one (I : Ideal R) : reesDegZeroElt I 1 = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (1 : R) : R[X]) = _
  exact Polynomial.monomial_zero_one

private theorem reesDegZeroElt_mul (I : Ideal R) (r s : R) :
    reesDegZeroElt I (r * s) = reesDegZeroElt I r * reesDegZeroElt I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r * s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) * (Polynomial.monomial 0 s : R[X])
  exact (Polynomial.monomial_mul_monomial 0 0 r s).symm

private theorem reesDegZeroElt_zero (I : Ideal R) : reesDegZeroElt I 0 = 0 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (0 : R) : R[X]) = 0
  rw [map_zero]

private theorem reesDegZeroElt_add (I : Ideal R) (r s : R) :
    reesDegZeroElt I (r + s) = reesDegZeroElt I r + reesDegZeroElt I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r + s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) + (Polynomial.monomial 0 s : R[X])
  exact map_add (Polynomial.monomial (R := R) 0) r s

noncomputable def reesDegZeroRingHom (I : Ideal R) : R →+* ↥(reesGrading I 0) where
  toFun := reesDegZeroElt I
  map_one' := reesDegZeroElt_one I
  map_mul' := reesDegZeroElt_mul I
  map_zero' := reesDegZeroElt_zero I
  map_add' := reesDegZeroElt_add I

@[simp] theorem reesDegZeroRingHom_coe_coe (I : Ideal R) (r : R) :
    ((reesDegZeroRingHom I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  show (Polynomial.monomial 0 r : R[X]) = Polynomial.C r
  simp

theorem reesDegZeroRingHom_injective (I : Ideal R) :
    Function.Injective (reesDegZeroRingHom I) := by
  intro r s h
  have h1 := congrArg (fun x : ↥(reesGrading I 0) => ((x : ↥(reesAlgebra I)) : R[X])) h
  have h2 : (Polynomial.monomial 0 r : R[X]) = Polynomial.monomial 0 s := h1
  have h3 : (Polynomial.monomial 0 r : R[X]).coeff 0 = (Polynomial.monomial 0 s : R[X]).coeff 0 :=
    congrArg (fun p : R[X] => p.coeff 0) h2
  simpa using h3

theorem reesDegZeroRingHom_surjective (I : Ideal R) :
    Function.Surjective (reesDegZeroRingHom I) := by
  rintro ⟨x, hx⟩
  have hco : ∀ i, i ≠ 0 → ((x : ↥(reesAlgebra I)) : R[X]).coeff i = 0 :=
    (mem_reesGrading_iff_coeff I 0 x).1 hx
  refine ⟨((x : ↥(reesAlgebra I)) : R[X]).coeff 0, Subtype.ext (Subtype.ext ?_)⟩
  show (Polynomial.monomial 0 (((x : ↥(reesAlgebra I)) : R[X]).coeff 0) : R[X])
      = ((x : ↥(reesAlgebra I)) : R[X])
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
    exact (hco i hi).symm

theorem reesDegZeroRingHom_bijective (I : Ideal R) :
    Function.Bijective (reesDegZeroRingHom I) :=
  ⟨reesDegZeroRingHom_injective I, reesDegZeroRingHom_surjective I⟩

noncomputable def reesDegZeroEquiv (I : Ideal R) : R ≃+* ↥(reesGrading I 0) :=
  RingEquiv.ofBijective (reesDegZeroRingHom I) (reesDegZeroRingHom_bijective I)

@[simp] theorem reesDegZeroEquiv_apply (I : Ideal R) (r : R) :
    reesDegZeroEquiv I r = reesDegZeroRingHom I r := rfl

theorem reesDegZeroEquiv_coe_coe (I : Ideal R) (r : R) :
    ((reesDegZeroEquiv I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  simp only [reesDegZeroEquiv_apply, reesDegZeroRingHom_coe_coe]

end Hironaka
