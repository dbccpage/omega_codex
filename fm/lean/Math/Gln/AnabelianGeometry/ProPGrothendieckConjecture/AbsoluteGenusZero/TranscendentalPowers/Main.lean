import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.InertiaSteps

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open IntermediateField

theorem tr_dvd {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] {v : ι → Ω} (hv : AlgebraicIndependent k v) (i : ι) {w : Ω}
    (hw : w ∈ adjoin k (Set.range v)) {N d : ℕ} (hN : N ≠ 0) (h : w ^ N = v i ^ d) : N ∣ d := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_range_iff k v w).1 hw
  have h0 : v i ^ d ≠ 0 := pow_ne_zero _ (hv.ne_zero i)
  have hr : r ≠ 0 := by rintro rfl; simp [hN] at h; exact h0 h.symm
  have hs : s ≠ 0 := by rintro rfl; simp [hN] at h; exact h0 h.symm
  have hinj : Function.Injective (MvPolynomial.aeval v : MvPolynomial ι k →ₐ[k] Ω) := hv
  have hs' : MvPolynomial.aeval v s ≠ 0 := fun e => hs (hinj (by simpa using e))
  have e : r ^ N = MvPolynomial.X i ^ d * s ^ N := by
    apply hinj
    rw [div_pow, div_eq_iff (pow_ne_zero _ hs')] at h
    simpa using h
  have e2 := congrArg (MvPolynomial.degreeOf i) e
  rw [MvPolynomial.degreeOf_mul_eq (pow_ne_zero _ (MvPolynomial.X_ne_zero i)) (pow_ne_zero _ hs), MvPolynomial.degreeOf_pow_eq _ _ _ hr,
    MvPolynomial.degreeOf_pow_eq _ _ _ hs, MvPolynomial.degreeOf_X_self_pow] at e2
  exact (Nat.dvd_add_left (Dvd.intro _ rfl)).1 (e2 ▸ Dvd.intro _ rfl)

theorem tr_holds : RootsInFinitelyGeneratedField := by
  intro p k Ω _ _ _ _ _ ι B x y hp hB hy
  letI : Algebra k Ω := ι.toAlgebra
  by_cases hx : IsAlgebraic k x
  · exact minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible hx.isIntegral))
  exfalso
  have h1 : AlgebraicIndepOn k id ({x} : Set Ω) := (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set Ω))).2 hx
  obtain ⟨T, hT, hb⟩ := exists_isTranscendenceBasis_superset h1
  have hxT : x ∈ T := hT rfl
  let K := adjoin k (Set.range ((↑) : T → Ω))
  haveI : Algebra.IsAlgebraic K Ω := hb.isAlgebraic_field
  haveI : IsAlgClosure K Ω := ⟨inferInstance, inferInstance⟩
  haveI : IsGalois K Ω := {}
  haveI : Finite B := hB
  let E := adjoin K B
  haveI : FiniteDimensional K E := finiteDimensional_adjoin fun b _ => (Algebra.IsAlgebraic.isAlgebraic b).isIntegral
  have hE : ∀ n, y n ∈ E := by
    intro n
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro g hg
    refine (hy n).2 g.toRingEquiv ?_
    rintro z (hz | ⟨c, rfl⟩)
    · exact (mem_fixingSubgroup_iff E g).1 hg z (subset_adjoin _ _ hz)
    · exact g.commutes (algebraMap k K c)
  let d := Module.finrank K E
  have hd : 0 < d := Module.finrank_pos
  let x' : K := ⟨x, subset_adjoin _ _ ⟨⟨x, hxT⟩, rfl⟩⟩
  have e1 : (⟨y d, hE d⟩ : E) ^ p ^ d = algebraMap K E x' := Subtype.ext (hy d).1
  have e2 := congrArg (Algebra.norm K) e1
  rw [map_pow, Algebra.norm_algebraMap] at e2
  have e3 := tr_dvd hb.1 ⟨x, hxT⟩ (Algebra.norm K (⟨y d, hE d⟩ : E)).2 (N := p ^ d) (d := d) (by positivity) (congrArg Subtype.val e2)
  exact absurd (Nat.le_of_dvd hd e3) (not_le.2 (Nat.lt_pow_self hp))

theorem tr_member : ∃ y : ℕ → ℂ, 1 < 3 ∧ ({Complex.I} : Set ℂ).Finite ∧
    ∀ n, y n ^ 3 ^ n = 2 ∧ ∀ g : RingAut ℂ, (∀ z ∈ ({Complex.I} : Set ℂ) ∪ Set.range (RingHom.id ℂ), g z = z) → g (y n) = y n := by
  choose y hy using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (2 : ℂ) (n := 3 ^ n) (by positivity)
  exact ⟨y, by norm_num, Set.finite_singleton _, fun n => ⟨hy n, fun g hg => hg _ (Or.inr ⟨_, rfl⟩)⟩⟩
end ProPGrothendieck.AbsoluteGenusZero
