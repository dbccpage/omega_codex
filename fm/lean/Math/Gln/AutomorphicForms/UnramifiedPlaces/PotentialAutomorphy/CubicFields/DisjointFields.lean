import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.CubicFields.EisensteinCubics

open NumberField IsDedekindDomain Polynomial Filter

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.DisjointCubicFields

theorem irr {F : Type} [Field F] {g : ℤ[X]} (mo : g.Monic) (d : g.natDegree ∈ Finset.Icc 1 3) (h : ∀ x : F, aeval x g ≠ 0) :
    Irreducible (g.map (Int.castRingHom F)) :=
  irreducible_of_degree_le_three_of_not_isRoot (by rwa [mo.natDegree_map]) fun x e => h x ((ev_map (RingHom.id F) x g).symm.trans e)

theorem adj (F : Type) [Field F] [NumberField F] {g : ℤ[X]} (mo : g.Monic) (d : g.natDegree ∈ Finset.Icc 1 3) (h : ∀ x : F, aeval x g ≠ 0) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra F M) (α : M), aeval α g = 0 ∧ Algebra.adjoin F {α} = ⊤ ∧ Module.finrank F M = g.natDegree ∧
      (∀ᶠ w in cofinite, cnt M w = cnt F w * nr g (Res w)) ∧ ∀ (L : Type) [Field L] (_ : F →+* L) (β : L), aeval β g = 0 → Nonempty (M →+* L) := by
  have i := irr mo d h
  have : Fact (Irreducible (g.map (Int.castRingHom F))) := ⟨i⟩
  have := (mo.map (Int.castRingHom F)).finite_adjoinRoot
  have := NumberField.of_module_finite F (AdjoinRoot (g.map (Int.castRingHom F)))
  have r : aeval (AdjoinRoot.root (g.map (Int.castRingHom F))) g = 0 := (ev_map _ _ g).symm.trans (AdjoinRoot.eval₂_root _)
  refine ⟨AdjoinRoot (g.map (Int.castRingHom F)), inferInstance, this, inferInstance, AdjoinRoot.root _, r, AdjoinRoot.adjoinRoot_eq_top, ?_,
    step mo r AdjoinRoot.adjoinRoot_eq_top i, fun L _ f β hβ => ⟨AdjoinRoot.lift f β ((ev_map f β g).trans hβ)⟩⟩
  rw [(AdjoinRoot.powerBasis i.ne_zero).finrank, AdjoinRoot.powerBasis_dim, mo.natDegree_map]

def na (n : ℤ) (w : RationalFinitePlace) : ℂ := nr (cu n) (Res w)
def nc (n : ℤ) (w : RationalFinitePlace) : ℂ := nr (cu n) (Res w) * nr (qd (3 * (n - 1))) (Res w)

structure Tower (F : Type) [Field F] (n : ℤ) : Type 1 where
  (A B : Type)
  [fA : Field A]
  [nA : NumberField A]
  [fB : Field B]
  [nB : NumberField B]
  [aB : Algebra F B]
  j : A →+* B
  (x s : B)
  hx : aeval x (cu n) = 0
  hs : aeval s (qd (3 * (n - 1))) = 0
  gen : Algebra.adjoin F {x, s} = ⊤
  six : Module.finrank F B = 6
  cA : ∀ᶠ w in cofinite, (cnt A w : ℂ) = cnt F w * na n w
  cB : ∀ᶠ w in cofinite, (cnt B w : ℂ) = cnt F w * nc n w
attribute [instance] Tower.fA Tower.nA Tower.fB Tower.nB Tower.aB

theorem d3 (n : ℤ) : (cu n).natDegree ∈ Finset.Icc 1 3 := by simp [eisensteinCubic_natDegree]
theorem d2 (n : ℤ) : (qd n).natDegree ∈ Finset.Icc 1 3 := by simp [pureQuadratic_natDegree]

theorem Free.tower {F : Type} [Field F] [NumberField F] {n : ℤ} (h : Free F n) : Nonempty (Tower F n) := by
  obtain ⟨A, _, _, _, x, hx, gA, rA, cA, -⟩ := adj F (eisensteinCubic_monic n) (d3 n) h.1
  rw [eisensteinCubic_natDegree] at rA
  have : Module.Finite F A := Module.finite_of_finrank_pos (by omega)
  have ns : ∀ s : A, aeval s (qd (3 * (n - 1))) ≠ 0 := fun s hs => by
    have mp := minpoly.eq_of_irreducible_of_monic (irr (pureQuadratic_monic _) (d2 _) h.2) (x := s) (by rw [aeval_def, ev_map, hs]) ((pureQuadratic_monic _).map _)
    have d := minpoly.degree_dvd (K := F) (x := s) (Algebra.IsIntegral.isIntegral s)
    rw [← mp, (pureQuadratic_monic _).natDegree_map, pureQuadratic_natDegree, rA] at d
    omega
  obtain ⟨B, _, _, _, s, hs, gB, rB, cB, -⟩ := adj A (pureQuadratic_monic _) (d2 _) ns
  let : Algebra F B := ((algebraMap A B).comp (algebraMap F A)).toAlgebra
  have : IsScalarTower F A B := .of_algebraMap_eq' rfl
  refine ⟨⟨A, B, algebraMap A B, algebraMap A B x, s, by rw [aeval_algebraMap_apply, hx, map_zero], hs, top_le_iff.1 fun z _ => ?_, ?_, ?_, ?_⟩⟩
  · have le : Algebra.adjoin F {x} ≤ (Algebra.adjoin F {algebraMap A B x, s}).comap (IsScalarTower.toAlgHom F A B) :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (Algebra.subset_adjoin (.inl rfl)))
    have hz : z ∈ Algebra.adjoin A {s} := gB ▸ Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact Algebra.subset_adjoin (.inr hy)
    | algebraMap r => exact le (gA ▸ Algebra.mem_top)
    | add a b _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
    | mul a b _ _ ha hb => exact mul_mem (ha trivial) (hb trivial)
  · rw [← Module.finrank_mul_finrank F A B, rA, rB, pureQuadratic_natDegree]
  · exact cA.mono fun w hw => by rw [hw, Nat.cast_mul, na]
  · filter_upwards [cA, cB] with w h1 h2
    rw [h2, h1, Nat.cast_mul, Nat.cast_mul, nc, mul_assoc]

theorem Tower.galois {F : Type} [Field F] [NumberField F] [IsGalois ℚ F] {n : ℤ} (T : Tower F n) (h : Free F n) : IsGalois ℚ T.B := by
  obtain ⟨p, sp, _⟩ := IsGalois.is_separable_splitting_field ℚ F
  have mo := (eisensteinCubic_monic n).mul (pureQuadratic_monic (3 * (n - 1)))
  have hx := T.hx
  have hs := T.hs
  rw [aeval_cubic] at hx
  rw [aeval_pureQuadratic_eq_sq_sub] at hs
  push_cast at hs
  obtain ⟨-, t, -, ht⟩ := exists_t (κ := T.B) two_ne_zero (Int.cast_ne_zero.2 h.ne.1) (by exact_mod_cast h.ne.2) hx
  have e : ((cu n * qd (3 * (n - 1))).map (Int.castRingHom ℚ)).map (algebraMap ℚ F) = (cu n * qd (3 * (n - 1))).map (Int.castRingHom F) := by
    rw [Polynomial.map_map]
    exact congrArg (fun f => Polynomial.map f _) (RingHom.ext_int _ _)
  have : IsSplittingField F T.B (((cu n * qd (3 * (n - 1))).map (Int.castRingHom ℚ)).map (algebraMap ℚ F)) := by
    rw [e]
    constructor
    · have f : ((cu n * qd (3 * (n - 1))).map (Int.castRingHom F)).map (algebraMap F T.B) =
          (X - C T.x) * (X - C ((t * T.s - T.x) / 2)) * (X - C ((-(t * T.s) - T.x) / 2)) * ((X - C T.s) * (X - C (-T.s))) := Polynomial.funext fun y => by
        rw [eval_map, ev_map, map_mul, aeval_cubic, aeval_pureQuadratic_eq_sq_sub]
        simp only [eval_mul, eval_sub, eval_X, eval_C]
        push_cast
        congr 1
        · linear_combination hx + (y - T.x) / 4 * (t ^ 2 * hs + 3 * ht)
        · linear_combination hs
      rw [f]
      exact (((Splits.X_sub_C _).mul (.X_sub_C _)).mul (.X_sub_C _)).mul ((Splits.X_sub_C _).mul (.X_sub_C _))
    · refine top_le_iff.1 (T.gen.ge.trans (Algebra.adjoin_mono ?_))
      rintro y (rfl | rfl)
      · exact mem_rootSet.2 ⟨(mo.map _).ne_zero, by rw [aeval_def, ev_map, map_mul, T.hx, zero_mul]⟩
      · exact mem_rootSet.2 ⟨(mo.map _).ne_zero, by rw [aeval_def, ev_map, map_mul, T.hs, mul_zero]⟩
  have := IsSplittingField.mul T.B p _ sp.ne_zero (mo.map (Int.castRingHom ℚ)).ne_zero (K := F)
  have := Normal.of_isSplittingField (E := T.B) (p * (cu n * qd (3 * (n - 1))).map (Int.castRingHom ℚ))
  exact IsGalois.mk

structure Cub (k : Type) [Field k] : Type 1 where
  (K E : Type)
  [fK : Field K]
  [nK : NumberField K]
  [fE : Field E]
  [nE : NumberField E]
  [aK : Algebra K E]
  [aI : Algebra k E]
  gal : IsGalois ℚ E
  three : Module.finrank ℚ K = 3
  le : Module.finrank ℚ E ≤ 12
attribute [instance] Cub.fK Cub.nK Cub.fE Cub.nE Cub.aK Cub.aI

section
variable {k : Type} [Field k] [NumberField k] [IsCyclotomicExtension {4} ℚ k]

theorem exists_cubic_field_with_counts {n : ℤ} (T : Tower k n) (h : Free k n) :
    ∃ X : Cub k, (∀ᶠ w in cofinite, (cnt X.K w : ℂ) ^ 2 = na n w + nc n w) ∧ ∀ᶠ w in cofinite, (cnt X.E w : ℂ) = cnt k w * nc n w := by
  have : IsGalois ℚ k := IsCyclotomicExtension.isGalois {4} ℚ k
  obtain ⟨K, _, _, I, x, -, -, r, c, l⟩ := adj ℚ (eisensteinCubic_monic n) (d3 n) (h.of (algebraMap ℚ k)).1
  obtain rfl : I = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨f⟩ := l T.B (algebraMap ℚ T.B) T.x T.hx
  let : Algebra K T.B := f.toAlgebra
  refine ⟨⟨K, T.B, T.galois h, r.trans (eisensteinCubic_natDegree n), ?_⟩, ?_, T.cB⟩
  · rw [← Module.finrank_mul_finrank ℚ k T.B, T.six, IsCyclotomicExtension.Rat.finrank 4 k]
    decide
  · filter_upwards [c, ev_ne (N := 2) two_ne_zero, ev_ne (N := 3) three_ne_zero, ev_ne h.ne.1, ev_ne h.ne.2] with w h1 h2 h3 h4 h5
    have e := numRoots_cubic_sq (κ := Res w) (n := n) (by exact_mod_cast h2) (by exact_mod_cast h3) h4 (by exact_mod_cast h5)
    show (cnt K w : ℂ) ^ 2 = _
    rw [h1, cnt_rat, one_mul, na, nc]
    exact_mod_cast e

theorem cnt_sq : ∀ᶠ w in cofinite, (cnt k w : ℂ) ^ 2 = 2 * cnt k w := by
  have z := IsCyclotomicExtension.zeta_spec 4 ℚ k
  have e : IsCyclotomicExtension.zeta 4 ℚ k ^ 2 = -1 := (z.pow (a := 2) (b := 2) four_pos rfl).eq_neg_one_of_two_right
  have s := step (F := ℚ) (pureQuadratic_monic (-1)) (α := IsCyclotomicExtension.zeta 4 ℚ k) (by rw [aeval_pureQuadratic_eq_sq_sub, e]; simp)
    (IsCyclotomicExtension.adjoin_primitive_root_eq_top z) (irr (pureQuadratic_monic _) (d2 _) fun x => by
      rw [aeval_pureQuadratic_eq_sq_sub]
      push_cast
      nlinarith [sq_nonneg x])
  filter_upwards [s, ev_ne (N := 2) two_ne_zero] with w h1 h2
  rw [h1, cnt_rat, one_mul]
  exact_mod_cast numRoots_quadratic_sq (κ := Res w) (d := -1) (by exact_mod_cast h2) (by simp)

variable (N : Submodule ℂ (RationalFinitePlace → ℂ)) (ae : ∀ φ ∈ N, ∀ ψ, φ =ᶠ[cofinite] ψ → ψ ∈ N)
  (one : ∀ (F : Type) [Field F] [NumberField F], (fun w => (cnt F w : ℂ) - 1) ∈ N)
include ae one

theorem Free.null {F : Type} [Field F] [NumberField F] {n : ℤ} (h : Free F n) :
    (fun w => cnt F w * (nc n w - 1)) ∈ N ∧ (fun w => cnt F w * (na n w + nc n w - 2)) ∈ N := by
  obtain ⟨T⟩ := h.tower
  refine ⟨ae _ (N.sub_mem (one T.B) (one F)) _ (T.cB.mono fun w hw => ?_),
    ae _ (N.sub_mem (N.add_mem (one T.A) (one T.B)) (N.smul_mem 2 (one F))) _ ((T.cA.and T.cB).mono fun w hw => ?_)⟩
  · simp only [Pi.sub_apply, hw]
    ring
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw.1, hw.2]
    ring

variable (k) in
theorem family : ∃ X : ℕ → Cub k, ∀ i j, i ≠ j → (fun w => ((cnt (X i).E w : ℂ) - cnt k w) * ((cnt (X j).E w : ℂ) - cnt k w)) ∈ N ∧
    (fun w => cnt k w * (((cnt (X i).K w : ℂ) ^ 2 - 2) * ((cnt (X j).K w : ℂ) ^ 2 - 2))) ∈ N := by
  have T : ∀ n : {n // Free k n}, Tower k n.1 := fun n => n.2.tower.some
  obtain ⟨n, -, hn⟩ := exists_seq_of_forall_finset_exists (fun _ : {n // Free k n} => True) (fun a b => Free (T a).B b.1) fun s _ => by
    obtain ⟨m, hm⟩ := exists_free (D := discr k * ∏ a ∈ s, discr (T a).B)
      (mul_ne_zero (discr_ne_zero k) (Finset.prod_ne_zero_iff.2 fun a _ => discr_ne_zero _))
    exact ⟨⟨m, hm k (dvd_mul_right _ _)⟩, trivial, fun a ha => hm _ ((Finset.dvd_prod_of_mem (fun a => discr (T a).B) ha).mul_left _)⟩
  choose X hK hE using fun i => exists_cubic_field_with_counts (T (n i)) (n i).2
  refine ⟨X, fun i j ne => ?_⟩
  wlog lt : i < j generalizing i j
  · obtain ⟨a, b⟩ := this j i ne.symm (by omega)
    exact ⟨ae _ a _ (.of_forall fun w => mul_comm _ _), ae _ b _ (.of_forall fun w => congrArg _ (mul_comm _ _))⟩
  have hB := (hn i j lt).null N ae one
  have hA := ((hn i j lt).of (T (n i)).j).null N ae one
  have hk := (n j).2.null N ae one
  refine ⟨ae _ (N.smul_mem 2 (N.sub_mem hB.1 hk.1)) _ ?_, ae _ (N.sub_mem (N.add_mem hA.2 hB.2) (N.smul_mem 2 hk.2)) _ ?_⟩
  · filter_upwards [hE i, hE j, (T (n i)).cB, cnt_sq (k := k)] with w h1 h2 h3 h4
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3]
    linear_combination -(nc (n i).1 w - 1) * (nc (n j).1 w - 1) * h4
  · filter_upwards [hK i, hK j, (T (n i)).cA, (T (n i)).cB] with w h1 h2 h3 h4
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3, h4]
    ring
end

theorem deg_le (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) : v.asIdeal.inertiaDeg (𝓞 ℚ) ≤ Module.finrank ℚ K := by
  have := v.isMaximal
  have := (v.under (𝓞 ℚ)).isMaximal
  have : v.asIdeal.LiesOver (v.under (𝓞 ℚ)).asIdeal := ⟨rfl⟩
  have : NoZeroSMulDivisors (𝓞 ℚ) (𝓞 K) := ⟨fun h => smul_eq_zero.1 h⟩
  rw [← Ideal.inertiaDeg'_eq_inertiaDeg (v.under (𝓞 ℚ)).asIdeal]
  exact Ideal.inertiaDeg_le_finrank (𝓞 K) ℚ K v.asIdeal (v.under (𝓞 ℚ)).ne_bot

section
variable {K : Type} [Field K] [NumberField K] {T : Finset (HeightOneSpectrum (𝓞 K))} {w : RationalFinitePlace} (hT : ∀ v, v ∈ T ↔ v.under (𝓞 ℚ) = w)
include hT

theorem cnt_card (p : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred p] (hp : ∀ v, p v ↔ v.asIdeal.inertiaDeg (𝓞 ℚ) = 1) : cnt K w = (T.filter p).card := by
  rw [cnt_eq]
  exact Nat.subtype_card _ fun v => by rw [Finset.mem_filter, hT, hp]

theorem cnt_norm {D : ℕ} (h : T.card ≤ D) : ‖(cnt K w : ℂ)‖ ≤ D := by
  rw [Complex.norm_natCast, cnt_card hT _ fun _ => Iff.rfl]
  exact_mod_cast (Finset.card_filter_le _ _).trans h

theorem sum_cnt (p : HeightOneSpectrum (𝓞 K) → Prop) [DecidablePred p] (hp : ∀ v, p v ↔ v.asIdeal.inertiaDeg (𝓞 ℚ) = 1) {φ : HeightOneSpectrum (𝓞 K) → ℂ} {c : ℂ}
    (h : ∀ v, v.under (𝓞 ℚ) = w → v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 → φ v = c) : (∑ v ∈ T, if p v then φ v else 0) = cnt K w * c := by
  rw [cnt_card hT p hp, ← Finset.sum_filter, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun v hv => h v ((hT v).1 (Finset.mem_filter.1 hv).1) ((hp v).1 (Finset.mem_filter.1 hv).2)

omit hT in
theorem sum_roots (h : T.card ≤ Module.finrank ℚ K) (h3 : Module.finrank ℚ K = 3) (m : ℕ) :
    ‖((∑ v ∈ T, ({1} : Multiset ℂ).bind (nthRoots (v.asIdeal.inertiaDeg (𝓞 ℚ)))).map (· ^ m)).sum ^ 2 - 2‖ ≤ 83 := by
  generalize e : (∑ v ∈ T, ({1} : Multiset ℂ).bind (nthRoots (v.asIdeal.inertiaDeg (𝓞 ℚ)))) = a
  have c : a.card ≤ 9 := by
    rw [← e, Multiset.card_sum]
    refine (Finset.sum_le_card_nsmul _ _ 3 fun v _ => ?_).trans (by rw [smul_eq_mul]; omega)
    rw [Multiset.singleton_bind]
    exact (card_nthRoots _ _).trans ((deg_le K v).trans h3.le)
  have u : ∀ z ∈ a, ‖z ^ m‖ = 1 := fun z hz => by
    rw [← e, Multiset.mem_sum] at hz
    obtain ⟨v, -, hz⟩ := hz
    have := v.isPrime
    have f0 := Ideal.inertiaDeg_pos v.asIdeal (𝓞 ℚ)
    rw [Multiset.singleton_bind, mem_nthRoots f0] at hz
    rw [norm_pow, Complex.norm_eq_one_of_pow_eq_one hz f0.ne', one_pow]
  have l := norm_multiset_sum_le (a.map (· ^ m))
  rw [Multiset.map_map, Function.comp_def, Multiset.map_congr rfl (g := fun _ => (1 : ℝ)) u] at l
  simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at l
  have c' : (a.card : ℝ) ≤ 9 := by exact_mod_cast c
  have s := pow_le_pow_left₀ (norm_nonneg _) (l.trans c') 2
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, Complex.norm_ofNat]
  linarith
end

theorem conj_a (a b c d : ℕ) : ((a : ℂ) - b) * ((c : ℂ) - d) = ((a : ℂ) - b) * (starRingEnd ℂ) ((c : ℂ) - d) := by simp
theorem conj_b (a c : ℕ) : ((a : ℂ) ^ 2 - 2) * (starRingEnd ℂ) ((c : ℂ) ^ 2 - 2) = ((a : ℂ) ^ 2 - 2) * ((c : ℂ) ^ 2 - 2) := by simp [map_ofNat]

end UnramifiedPlaces.PotentialAutomorphy.DisjointCubicFields
