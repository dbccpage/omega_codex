import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Steinberg
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison

namespace LocalLiftingRing.B
variable {P : Ideal Zb} {k : Fld}

lemma mem_loc_of_mem_inertia {σ : G} (h : σ ∈ Ine P ⊓ Gal k) : σ ∈ loc k P := ⟨Ine_le_Dec P h.1, h.2⟩
lemma frob_loc (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {φ : G} (h : IsFrob k P φ) :
    φ ∈ loc k P := have := nf k; ⟨frob_Dec h, h.1⟩

lemma exists_eq_inertia_mul_pow_mul (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {φ : G} (hφ : IsFrob k P φ) (N : Fld)
    (hN : FiniteDimensional ℚ N) (g : G) (hg : g ∈ loc k P) : ∃ (a : ℕ) (σ u : G),
    σ ∈ Ine P ⊓ Gal k ∧ u ∈ loc k P ∧ u ∈ Gal N ∧ g = σ * φ ^ a * u := by
  have := nf k
  have := fd_sup hk hN
  obtain ⟨j, i, hi, n, hn, e⟩ := CharactersWithLocalConditions.cyc (k ⊔ N) le_sup_left hφ hg.2 hg.1
  have hj := pow_mem (frob_loc hk hP hφ) j
  refine ⟨j, φ ^ j * i * (φ ^ j)⁻¹, n, ⟨conj_mem_inertia₅ hj.1 hi.1,
    (Gal k).mul_mem (mul_mem hj.2 hi.2) (inv_mem hj.2)⟩, ?_, Gal_sup_le_right hn, by rw [e]; group⟩
  have : n = (φ ^ j * i)⁻¹ * g := by rw [e]; group
  rw [this]; exact mul_mem (inv_mem (mul_mem hj (mem_loc_of_mem_inertia hi))) hg

lemma pow_uniq {q d : ℕ} (hq : 2 ≤ q) (hd : 0 < d) {ζ : Qb} (hζ : IsPrimitiveRoot ζ (q ^ d - 1))
    {i j : ℕ} (h : ζ ^ q ^ i = ζ ^ q ^ j) : (i : ZMod d) = j := by
  wlog hij : i ≤ j generalizing i j
  · exact (this h.symm (by omega)).symm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hij
  have h1 : 1 < q ^ d := Nat.one_lt_pow hd.ne' hq
  have z0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have h2 : ζ ^ (q ^ i * (q ^ r - 1)) = 1 := by
    have : q ^ (i + r) = q ^ i + q ^ i * (q ^ r - 1) := by
      rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' (Nat.pow_le_pow_right (by omega) hij)]
    rw [this, pow_add] at h
    exact (mul_right_eq_self₀.1 h.symm).resolve_right (pow_ne_zero _ z0)
  have cop : (q ^ d - 1).Coprime (q ^ i) := by
    refine Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right (dvd_pow_self q hd.ne') ?_)
    exact (Nat.coprime_self_sub_left h1.le).2 (by simp)
  have h3 := cop.dvd_of_dvd_mul_left (hζ.dvd_of_pow_eq_one _ h2)
  have h4 := Nat.pow_sub_one_mod_pow_sub_one q d r
  rw [Nat.mod_eq_zero_of_dvd h3] at h4
  have h5 : r % d = 0 := by
    by_contra c
    have := Nat.one_lt_pow c hq
    omega
  rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff r d).2 (Nat.dvd_of_mod_eq_zero h5), add_zero]

theorem _root_.LocalLiftingRing.unr : T.Unr := by
  classical
  intro k P φ hk hP hφ
  refine ⟨exists_eq_inertia_mul_pow_mul hk hP hφ, fun d hd => ?_⟩
  obtain ⟨p, hp, h⟩ := exists_prime_under P
  obtain ⟨f, f1, hf⟩ := card_pow hk hP hp h
  have hq : 2 ≤ qq k P := TensorProductLifting.ST.two_le_residueCard_of_isMaximal hk hP
  set q := qq k P with hqq
  have h1 : 1 < q ^ d := Nat.one_lt_pow hd.ne' hq
  have : NeZero (q ^ d - 1) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (q ^ d - 1)
  have cop : (q ^ d - 1).Coprime p := by
    refine Nat.Coprime.coprime_dvd_right (k := q ^ d - 1) (m := q ^ d) ?_ ((Nat.coprime_self_sub_left h1.le).2 (by simp))
    exact dvd_pow (by rw [hqq, qq, hf]; exact dvd_pow_self p (by omega)) hd.ne'
  have hφζ : φ ζ = ζ ^ q := pow_fix hP hp h cop hζ.pow_eq_one hφ.2
  have hpw : ∀ a : ℕ, (φ ^ a) ζ = ζ ^ q ^ a := fun a => by
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hφζ, ← pow_mul, pow_succ']
  have ex : ∀ g ∈ loc k P, ∃ a : ℕ, g ζ = ζ ^ q ^ a := fun g hg => by
    obtain ⟨a, σ, u, h1, -, h3, rfl⟩ := exists_eq_inertia_mul_pow_mul hk hP hφ _ (fd_adjoin ζ) g hg
    refine ⟨a, ?_⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, mem_Gal_adjoin.1 h3, hpw, map_pow,
      inertia_fixes_rootOfUnity₃ hP hp h cop hζ.pow_eq_one h1.1]
  let ξ : G → Multiplicative (ZMod d) := fun g =>
    if h : ∃ a : ℕ, g ζ = ζ ^ q ^ a then Multiplicative.ofAdd (h.choose : ZMod d) else 1
  have sp : ∀ (g : G) (a : ℕ), g ζ = ζ ^ q ^ a → ξ g = Multiplicative.ofAdd (a : ZMod d) :=
    fun g a e => by
      have h : ∃ a : ℕ, g ζ = ζ ^ q ^ a := ⟨a, e⟩
      simp only [ξ, dif_pos h]
      rw [pow_uniq hq hd hζ (h.choose_spec.symm.trans e)]
  refine ⟨ξ, fun a ha b hb => ?_, ⟨_, fd_adjoin ζ, fun g _ hg => ?_⟩, ?_, fun σ hσ => ?_⟩
  · obtain ⟨i, hi⟩ := ex a ha
    obtain ⟨j, hj⟩ := ex b hb
    rw [sp a i hi, sp b j hj, sp _ (i + j) (by
      rw [AlgEquiv.mul_apply, hj, map_pow, hi, ← pow_mul, pow_add]), Nat.cast_add, ofAdd_add]
  · simpa using sp g 0 (by simpa using mem_Gal_adjoin.1 hg)
  · simpa using sp φ 1 (by simpa using hφζ)
  · simpa using sp σ 0 (by simpa using inertia_fixes_rootOfUnity₃ hP hp h cop hζ.pow_eq_one hσ.1)

theorem _root_.LocalLiftingRing.largeEx : T.LargeEx := by
  intro l _ k P hk
  let b := Module.finBasis ℚ k
  let S : Set (Ql l) := ⋃ i, (minpoly ℚ (b i)).rootSet (Ql l)
  have : Finite S := Set.finite_iUnion fun i => Polynomial.rootSet_finite _ _
  refine ⟨IntermediateField.adjoin ℚ_[l] S, IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x, fun j _ a ha => ?_⟩
  let f : k →ₐ[ℚ] Ql l := (j.comp k.val.toRingHom).toRatAlgHom
  change f ⟨a, ha⟩ ∈ _
  rw [← b.sum_repr ⟨a, ha⟩, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_rat_smul, Rat.smul_def]
  refine mul_mem (SubfieldClass.ratCast_mem _ _) (IntermediateField.subset_adjoin _ _
    (Set.mem_iUnion.2 ⟨i, ?_⟩))
  rw [Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), by
    rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩

end LocalLiftingRing.B
end
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison

namespace LocalLiftingRing.B
variable {P : Ideal Zb} {k : Fld} {p : ℕ} [Fact p.Prime]

lemma norm_p : ‖(p : Ql p)‖ < 1 := by
  have : (p : Ql p) = ((p : ℚ_[p]) : Ql p) := by simp
  rw [this, PadicAlgCl.norm_extends]; exact Padic.norm_p_lt_one
lemma p_ne : (p : Ql p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

lemma norm_int (j : Qb →+* Ql p) (x : Zb) : ‖j x‖ ≤ 1 := by
  have h : IsIntegral ℤ (j x) := map_isIntegral_int j x.2
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := Ol p) (K := Ql p)
    (IsIntegral.tower_top h)
  exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (ha ▸ a.2)

lemma exists_j (hP : P.IsMaximal) (h : (p : Zb) ∈ P) : ∃ j : Qb →+* Ql p, Induces j P := by
  let j₀ : Qb →ₐ[ℚ] Ql p := IsAlgClosed.lift
  let j : Qb →+* Ql p := j₀
  let P₀ : Ideal Zb :=
    { carrier := {x | ‖j x‖ < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, norm_mul] at *
        exact mul_lt_one_of_nonneg_of_lt_one_right (norm_int j c) (norm_nonneg _) hx }
  have m : ∀ x, x ∈ P₀ ↔ ‖j x‖ < 1 := fun _ => Iff.rfl
  have pr : P₀.IsPrime := ⟨by rw [Ne, Ideal.eq_top_iff_one, m]; simp, fun {a b} hab => by
    by_contra! c
    simp only [m, map_mul, norm_mul, not_lt] at hab c
    exact absurd hab (not_lt.2 (one_le_mul_of_one_le_of_one_le c.1 c.2))⟩
  have hp : (p : Zb) ∈ P₀ := by rw [m]; simpa using norm_p
  have mx : P₀.IsMaximal := by
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := ℤ) _ ?_
    refine (Ideal.IsPrime.comap _).isMaximal fun c => ?_
    have : (p : ℤ) ∈ P₀.comap (algebraMap ℤ Zb) := by simpa using hp
    rw [c] at this
    exact (Fact.out : p.Prime).ne_zero (by simpa using this)
  obtain ⟨g, rfl⟩ := same_bot Fact.out mx hP hp h
  exact ⟨j.comp (g⁻¹ : G), fun x => by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, m]; rfl⟩

variable {j : Qb →+* Ql p}

lemma norm_unit (hj : Induces j P) {x : Zb} (hx : x ∉ P) : ‖j x‖ = 1 :=
  le_antisymm (norm_int j x) (not_lt.1 fun c => hx ((hj x).2 c))

lemma norm_dec (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (hj : Induces j P) {g : G} (hg : g ∈ Dec P)
    (y : Qb) : ‖j (g y)‖ = ‖j y‖ := by
  by_cases y0 : y = 0
  · simp [y0]
  have := fd_adjoin y
  obtain ⟨e, e0, H⟩ := unit_form hP Fact.out h (IntermediateField.adjoin ℚ {y})
  obtain ⟨m, A, B, hA, hB, e1⟩ := H y (IntermediateField.mem_adjoin_simple_self ℚ y) y0
  have e2 := congrArg (fun x => ‖j (g x)‖) e1
  have e3 := congrArg (fun x => ‖j x‖) e1
  have a := norm_unit hj (mt (smul_mem_iff_of_Dec hg A).1 hA)
  have b := norm_unit hj (mt (smul_mem_iff_of_Dec hg B).1 hB)
  rw [coe_smul] at a b
  simp only [map_mul, map_div₀, map_pow, map_zpow₀, map_natCast, norm_mul, norm_div, norm_pow,
    norm_zpow, a, b, norm_unit hj hA, norm_unit hj hB, mul_one] at e2 e3
  have : ‖(p : Ql p)‖ ^ m ≠ 0 := zpow_ne_zero _ (norm_ne_zero_iff.2 p_ne)
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) e0).1
    ((div_left_inj' this).1 (e2.trans e3.symm))

lemma norm_gal (g : Ql p ≃ₐ[ℚ_[p]] Ql p) (x : Ql p) : ‖g x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv g x).symm

lemma mem_large (hj : Induces j P) {E : Cf p} (hE : ∀ a ∈ k, j a ∈ E) {x : Qb}
    (hx : ∀ g ∈ loc k P, g x = x) : j x ∈ E := by
  have : IsGalois ℚ_[p] (Ql p) := IsAlgClosure.isGalois _ _
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro γ hγ
  let _ := j.toAlgebra
  let g : G := (γ.restrictScalars ℚ).restrictNormal Qb
  have hg : ∀ x, j (g x) = γ (j x) := AlgEquiv.restrictNormal_commutes (γ.restrictScalars ℚ) Qb
  rw [← hg, hx g ⟨mem_Dec_of fun y => by rw [hj, hj, coe_smul, hg, norm_gal],
    mem_Gal.2 fun a ha => j.injective (by
      rw [hg]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hγ _ (hE a ha))⟩]

lemma root_gap (j : Qb →+* Ql p) {l : ℕ} (hl : 0 < l) : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
    ∀ μ : Qb, μ ^ l = 1 → ‖j μ - 1‖ < r → μ = 1 := by
  classical
  have hf : {z : Qb | z ^ l = 1 ∧ z ≠ 1}.Finite :=
    (Polynomial.nthRoots l (1 : Qb)).toFinset.finite_toSet.subset fun z hz => by
      simpa [Polynomial.mem_nthRoots hl] using hz.1
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (hf.image j).isClosed.isOpen_compl 1 (by
    rintro ⟨z, hz, e⟩; exact hz.2 (j.injective (by simpa using e)))
  refine ⟨min r 1, by positivity, min_le_right _ _, fun μ h1 h2 => by_contra fun c => ?_⟩
  exact hr (a := j μ) (by rw [mem_ball_iff_norm]; exact h2.trans_le (min_le_left _ _))
    ⟨μ, ⟨h1, c⟩, rfl⟩

lemma near_pow (hP : P.IsMaximal) (h : (p : Zb) ∈ P) (hj : Induces j P) {l : ℕ} (hl : 0 < l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Qb, ‖j w - 1‖ < δ →
      ∃ y : Qb, y ^ l = w ∧ ∀ g ∈ Dec P, g w = w → g y = y := by
  obtain ⟨r, r0, r1, hr⟩ := root_gap j hl
  refine ⟨r ^ l, by positivity, fun w hw => ?_⟩
  have : NeZero l := ⟨hl.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_pow_nat_eq w hl
  have e := congrArg (fun f => ‖j (Polynomial.eval 1 f)‖) (X_pow_sub_C_eq_prod hζ hl hy₀)
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, one_pow,
    Polynomial.eval_prod, map_prod, norm_prod, map_sub, map_one] at e
  obtain ⟨i, hi⟩ : ∃ i, ‖1 - j (ζ ^ i * y₀)‖ < r := by
    by_contra! c
    have := Finset.prod_le_prod₀ (s := Finset.range l) (f := fun _ => r) (fun _ _ => r0.le)
      fun i _ => c i
    rw [← e, norm_sub_rev, Finset.prod_const, Finset.card_range] at this
    exact absurd hw (not_lt.2 this)
  have hy : (ζ ^ i * y₀) ^ l = w := by rw [mul_pow, pow_right_comm, hζ.pow_eq_one, hy₀]; simp
  generalize ζ ^ i * y₀ = y at hi hy
  refine ⟨y, hy, fun g hg hw' => ?_⟩
  have n1 : ‖j y‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (1 : Ql p)) (y := -(1 - j y))
      (by rw [norm_neg, norm_one]; exact (hi.trans_le r1).ne')
    rw [norm_neg, norm_one, max_eq_left (hi.trans_le r1).le] at this
    simpa using this
  have y0 : y ≠ 0 := by rintro rfl; simp at n1
  have w0 : w ≠ 0 := hy ▸ pow_ne_zero _ y0
  have h2 : ‖1 - j (g y)‖ < r := by
    have := norm_dec hP h hj hg (1 - y)
    simp only [map_sub, map_one] at this
    exact this ▸ hi
  have := hr (g y / y) (by rw [div_pow, ← map_pow, hy, hw', div_self w0]) (by
    have j0 : j y ≠ 0 := by simpa using y0
    rw [map_div₀, div_sub_one j0, norm_div, n1, div_one,
      show j (g y) - j y = (1 - j y) + -(1 - j (g y)) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hi (by rwa [norm_neg])))
  exact (div_eq_one_iff_eq y0).1 this

end LocalLiftingRing.B
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Filter Topology

namespace LocalLiftingRing.B
variable {l : ℕ} [Fact l.Prime]

lemma nle (y : Ol l) : ‖(y : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 y.2
lemma norm_sum_le {ι K : Type} [NormedField K] [IsUltrametricDist K] (s : Finset ι) (f : ι → K)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc h
lemma add_le {K : Type} [NormedField K] [IsUltrametricDist K] {a b : K} {c : ℝ} (h : ‖a‖ ≤ c)
    (h' : ‖b‖ ≤ c) : ‖a + b‖ ≤ c := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')
lemma sub_le {K : Type} [NormedField K] [IsUltrametricDist K] {a b : K} {c : ℝ} (h : ‖a‖ ≤ c)
    (h' : ‖b‖ ≤ c) : ‖a - b‖ ≤ c := by
  rw [sub_eq_add_neg]; exact add_le h (by rwa [norm_neg])
lemma norm_one_add {K : Type} [NormedField K] [IsUltrametricDist K] {a b : K} (h : ‖b‖ < ‖a‖) :
    ‖a + b‖ = ‖a‖ := by
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

lemma coeff_le (p : (Ql l)[X]) {ε : ℝ} (h : ∀ y : Ol l, ‖p.eval (y : Ql l)‖ ≤ ε) (i : ℕ) :
    ‖p.coeff i‖ ≤ ε := by
  have l1 := (Fact.out : l.Prime).one_lt
  obtain ⟨m, m1, m2, m3⟩ : ∃ m : ℕ, p.natDegree < m ∧ i < m ∧ ‖(m : Ql l)‖ = 1 := by
    refine ⟨1 + l * (p.natDegree + i), by nlinarith, by nlinarith, ?_⟩
    rw [Nat.cast_add, norm_one_add] <;> simp only [Nat.cast_one, norm_one]
    rw [Nat.cast_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) norm_p (IsUltrametricDist.norm_natCast_le_one _ _)
  have : NeZero m := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Ql l) m
  have nz : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) this.ne).1 (by
    rw [← norm_pow, hζ.pow_eq_one, norm_one])
  have e : ∑ j ∈ Finset.range m, (ζ ^ j) ^ (m - i) * p.eval (ζ ^ j) = m * p.coeff i := by
    simp only [eval_eq_sum_range' m1, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single i]
    · rw [Finset.sum_congr rfl (g := fun _ => p.coeff i)]
      · simp
      · intro j _
        rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel m2.le, pow_right_comm, hζ.pow_eq_one]; simp
    · intro t ht h0
      have ht := Finset.mem_range.1 ht
      have h1 : ζ ^ (m - i + t) ≠ 1 := fun c => by
        obtain ⟨d, hd⟩ := hζ.dvd_of_pow_eq_one _ c
        rcases d with _ | _ | d
        · omega
        · omega
        · have : m * (d + 1 + 1) = m * d + m + m := by ring
          omega
      have h2 := mul_geom_sum (ζ ^ (m - i + t)) m
      rw [pow_right_comm, hζ.pow_eq_one, one_pow, sub_self, mul_eq_zero,
        or_iff_right (sub_ne_zero.2 h1)] at h2
      rw [← mul_zero (p.coeff t), ← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [pow_right_comm ζ _ j, pow_add]; ring
    · intro h; exact absurd (Finset.mem_range.2 m2) h
  have := norm_sum_le (Finset.range m) (fun j => (ζ ^ j) ^ (m - i) * p.eval (ζ ^ j))
    ((norm_nonneg _).trans (h 0)) fun j _ => by
      simpa [nz] using h ⟨ζ ^ j, mem_padicClosureIntegers_iff_norm_le_one₂.2 (by simp [nz])⟩
  rwa [e, norm_mul, m3, one_mul] at this

lemma eval_le (p : (Ql l)[X]) {ε : ℝ} (h : ∀ i, ‖p.coeff i‖ ≤ ε) {y : Ql l} (hy : ‖y‖ ≤ 1) :
    ‖p.eval y‖ ≤ ε := by
  rw [eval_eq_sum_range]
  refine norm_sum_le _ _ ((norm_nonneg _).trans (h 0)) fun i _ => ?_
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans (h i)

lemma cC (x : Ql l) : (x : ℂ_[l]) = algebraMap _ _ x := rfl
lemma nC (x : Ql l) : ‖algebraMap (Ql l) ℂ_[l] x‖ = ‖x‖ := PadicComplex.norm_extends l x

lemma IsUniformLimitOfPolynomials₂.bdd {f : Ol l → ℂ_[l]} (h : IsUniformLimitOfPolynomials f) : ∃ C, 0 < C ∧ ∀ y, ‖f y‖ ≤ C := by
  obtain ⟨p, hp⟩ := h 1 one_pos
  obtain ⟨C, hC⟩ := (p.support.finite_toSet.image fun i => ‖p.coeff i‖).bddAbove
  refine ⟨max 1 C, by positivity, fun y => ?_⟩
  rw [← sub_add_cancel (f y) ((p.eval (y : Ql l) : Ql l) : ℂ_[l])]
  refine add_le ((hp y).trans (le_max_left _ _)) ?_
  rw [cC, nC]
  refine eval_le p (fun i => ?_) (nle y)
  by_cases hi : i ∈ p.support
  · exact (hC ⟨i, hi, rfl⟩).trans (le_max_right _ _)
  · simp [notMem_support_iff.1 hi]

lemma IsUniformLimitOfPolynomials₂.poly (p : (Ql l)[X]) : IsUniformLimitOfPolynomials fun y : Ol l => ((p.eval (y : Ql l) : Ql l) : ℂ_[l]) :=
  fun ε he => ⟨p, fun y => by simpa using he.le⟩
lemma IsUniformLimitOfPolynomials₂.lim {f : Ol l → ℂ_[l]} (h : ∀ ε > 0, ∃ a, IsUniformLimitOfPolynomials a ∧ ∀ x, ‖f x - a x‖ ≤ ε) : IsUniformLimitOfPolynomials f :=
  fun ε he => by
    obtain ⟨a, ha, h1⟩ := h ε he
    obtain ⟨p, hp⟩ := ha ε he
    exact ⟨p, fun y => by simpa using add_le (h1 y) (hp y)⟩

def AnalyticFunctionAlgebra (l : ℕ) [Fact l.Prime] : Subalgebra (Ql l) (Ol l → ℂ_[l]) where
  carrier := {f | IsUniformLimitOfPolynomials f}
  add_mem' := fun {f g} hf hg ε he => by
    obtain ⟨p, hp⟩ := hf ε he
    obtain ⟨q, hq⟩ := hg ε he
    refine ⟨p + q, fun y => ?_⟩
    refine le_of_eq_of_le (congrArg norm ?_) (add_le (hp y) (hq y))
    simp only [cC, eval_add, map_add, Pi.add_apply]; ring
  mul_mem' := fun {f g} hf hg ε he => by
    obtain ⟨C, C0, hC⟩ := IsUniformLimitOfPolynomials₂.bdd hf
    obtain ⟨q, hq⟩ := hg (ε / C) (by positivity)
    obtain ⟨D, D0, hD⟩ := IsUniformLimitOfPolynomials₂.bdd (IsUniformLimitOfPolynomials₂.poly q)
    obtain ⟨p, hp⟩ := hf (ε / D) (by positivity)
    refine ⟨p * q, fun y => ?_⟩
    have h1 := mul_le_mul (hC y) (hq y) (norm_nonneg _) C0.le
    have h2 := mul_le_mul (hp y) (hD y) (norm_nonneg _) (by positivity)
    rw [← norm_mul] at h1 h2
    rw [mul_div_cancel₀ _ C0.ne'] at h1
    rw [div_mul_cancel₀ _ D0.ne'] at h2
    refine le_of_eq_of_le (congrArg norm ?_) (add_le h1 h2)
    simp only [cC, eval_mul, map_mul, Pi.mul_apply]; ring
  algebraMap_mem' c := by
    have := IsUniformLimitOfPolynomials₂.poly (C c)
    simp only [eval_C] at this
    exact this

lemma tail_le (p : (Ql l)[X]) {D : ℝ} (h : ∀ i, ‖p.coeff i‖ ≤ D) {y : Ql l} (hy : ‖y‖ ≤ 1) (N : ℕ) :
    ‖p.eval y - ∑ i ∈ Finset.range N, p.coeff i * y ^ i‖ ≤ D * ‖y‖ ^ N := by
  rw [eval_eq_sum_range' (n := N + (p.natDegree + 1)) (by omega), Finset.sum_range_add,
    add_sub_cancel_left]
  have := (norm_nonneg _).trans (h 0)
  refine norm_sum_le _ _ (by positivity) fun i _ => ?_
  rw [norm_mul, norm_pow, pow_add]
  exact mul_le_mul (h _) (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hy))
    (by positivity) this

lemma eventually_apply_pow_ne_zero_of_uniformLimit {f : Ol l → ℂ_[l]} (hf : IsUniformLimitOfPolynomials f) (f0 : f ≠ 0) :
    ∀ᶠ k : ℕ in atTop, f ((l : Ol l) ^ k) ≠ 0 := by
  classical
  obtain ⟨D, D0, hD⟩ := IsUniformLimitOfPolynomials₂.bdd hf
  have ex : ∃ N : ℕ, ¬ ∀ ε > 0, ∀ p : (Ql l)[X],
      (∀ y : Ol l, ‖f y - ((p.eval (y : Ql l) : Ql l) : ℂ_[l])‖ ≤ ε) → ‖p.coeff N‖ ≤ ε := by
    by_contra! H
    refine f0 (funext fun y => norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε he => ?_))
    obtain ⟨p, hp⟩ := hf ε he
    have := add_le (hp y) ((nC _).trans_le (eval_le p (fun i => H i ε he p hp) (nle y)))
    simpa [cC] using this
  have h1 := Nat.find_spec ex
  have h2 := fun i (hi : i < Nat.find ex) => not_not.1 (Nat.find_min ex hi)
  generalize Nat.find ex = N at h1 h2
  push Not at h1
  obtain ⟨ε, he, p, hp, hN⟩ := h1
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p (p := l))).const_mul D
  rw [mul_zero] at t
  filter_upwards [t.eventually (eventually_lt_nhds he)] with k hk c
  have ny : ‖(((l : Ol l) ^ k : Ol l) : Ql l)‖ = ‖(l : Ql l)‖ ^ k := by simp
  have y0 : 0 < ‖(((l : Ol l) ^ k : Ol l) : Ql l)‖ := by
    rw [ny]; exact pow_pos (norm_pos_iff.2 p_ne) _
  rw [← ny] at hk
  generalize (l : Ol l) ^ k = y at *
  set δ := min (min ε D) (ε * ‖(y : Ql l)‖ ^ N)
  obtain ⟨q, hq⟩ := hf δ (by positivity)
  have d1 : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have a1 : ‖(p - q).coeff N‖ ≤ ε := coeff_le _ (fun z => by
    have := sub_le ((hq z).trans d1) (hp z)
    rwa [sub_sub_sub_cancel_left, cC, cC, ← map_sub, nC, ← eval_sub] at this) N
  have a2 : ∀ i, ‖q.coeff i‖ ≤ D := coeff_le _ fun z => by
    have := sub_le (hD z) ((hq z).trans ((min_le_left _ _).trans (min_le_right _ _)))
    rwa [sub_sub_cancel, cC, nC] at this
  have a3 := tail_le q a2 (nle y) (N + 1)
  have a4 : ‖q.eval (y : Ql l)‖ ≤ ε * ‖(y : Ql l)‖ ^ N := by
    have := hq y
    rw [c, zero_sub, norm_neg, cC, nC] at this
    exact this.trans (min_le_right _ _)
  have a5 := norm_sum_le (Finset.range N) (fun i => q.coeff i * (y : Ql l) ^ i)
    (c := ε * ‖(y : Ql l)‖ ^ N) (by positivity) fun i hi => by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (nle y))).trans
        ((h2 i (Finset.mem_range.1 hi) δ (by positivity) q hq).trans (min_le_right _ _))
  have a6 := sub_le (sub_le a4 (a3.trans (b := _) (c := ε * ‖(y : Ql l)‖ ^ N) (by
    rw [pow_succ', ← mul_assoc]; gcongr))) a5
  rw [sub_sub_cancel, Finset.sum_range_succ, add_sub_cancel_left, norm_mul, norm_pow,
    mul_le_mul_iff_left₀ (by positivity)] at a6
  have := add_le a1 a6
  rw [coeff_sub, sub_add_cancel] at this
  exact absurd hN (not_lt.2 this)

theorem _root_.LocalLiftingRing.analyticIdentityTheorem_holds : T.AnalyticIdentityTheorem := fun l _ =>
  ⟨AnalyticFunctionAlgebra l, fun _ => Iff.rfl, fun _ h => IsUniformLimitOfPolynomials₂.lim h, fun _ hf => eventually_apply_pow_ne_zero_of_uniformLimit hf⟩

end LocalLiftingRing.B
end
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison

namespace LocalLiftingRing.B
variable {P : Ideal Zb} {k : Fld}

lemma kummer_fin (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {l : ℕ} (hl : 0 < l)
    (hz : loc k P ≤ Gal (AutomorphyLiftingStatement.cyc l)) : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ a : Qb,
      (∀ g ∈ loc k P, g (a ^ l) = a ^ l) → ∀ g ∈ loc k P, g ∈ Gal N → g a = a := by
  obtain ⟨p, hp, h⟩ := exists_prime_under P
  have := Fact.mk hp
  obtain ⟨j, hj⟩ := exists_j hP h
  obtain ⟨E, fE, hE⟩ := largeEx p k P hk
  obtain ⟨δ, δ0, hδ⟩ := near_pow hP h hj hl
  have p0 : 0 < ‖(p : Ql p)‖ ^ l := pow_pos (norm_pos_iff.2 p_ne) l
  have p1 : ‖(p : Ql p)‖ ^ l < 1 := pow_lt_one₀ (norm_nonneg _) norm_p hl.ne'
  let A : Set Qb := {x | (∀ g ∈ loc k P, g x = x) ∧ ‖(p : Ql p)‖ ^ l ≤ ‖j x‖ ∧ ‖j x‖ ≤ 1}
  have tb : TotallyBounded (j '' A) := by
    have : FiniteDimensional ℚ_[p] E.toSubmodule := fE
    have := FiniteDimensional.proper ℚ_[p] E.toSubmodule
    refine ((isCompact_closedBall (0 : E.toSubmodule) 1).image
      continuous_subtype_val).totallyBounded.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨j x, mem_large hj (hE j hj) hx.1⟩, by simpa using hx.2.2, rfl⟩
  obtain ⟨t, ht, ft, hc⟩ := Metric.finite_approx_of_totallyBounded tb (δ * ‖(p : Ql p)‖ ^ l)
    (by positivity)
  have fs : {b : Qb | j (b ^ l) ∈ t}.Finite := by
    classical
    refine ((ft.preimage j.injective.injOn).biUnion fun x _ =>
      (Polynomial.nthRoots l x).toFinset.finite_toSet).subset fun b hb => ?_
    exact Set.mem_biUnion (x := b ^ l) hb (by simp [Polynomial.mem_nthRoots hl])
  have := fs.to_subtype
  refine ⟨IntermediateField.adjoin ℚ {b : Qb | j (b ^ l) ∈ t},
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    fun a ha g hg hN => ?_⟩
  by_cases a0 : a = 0
  · simp [a0]
  have pq : (p : Qb) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨m, m1, m2⟩ := exists_mem_Ioc_zpow (x := ‖j (a ^ l)‖) (y := (‖(p : Ql p)‖ ^ l)⁻¹)
    (by simpa using pow_pos (norm_pos_iff.2 (by simpa using a0)) l) ((one_lt_inv₀ p0).2 p1)
  suffices H : g (a * p ^ (m + 1)) = a * p ^ (m + 1) by
    rw [map_mul, map_zpow₀, map_natCast] at H
    exact mul_right_cancel₀ (zpow_ne_zero _ pq) H
  have e : ‖j ((a * p ^ (m + 1)) ^ l)‖ = ‖j (a ^ l)‖ * (‖(p : Ql p)‖ ^ l) ^ (m + 1) := by
    rw [mul_pow, map_mul, norm_mul, ← zpow_natCast (_ ^ _), ← zpow_mul, mul_comm (m + 1), zpow_mul]
    simp
  have hA : (a * p ^ (m + 1)) ^ l ∈ A := by
    refine ⟨fun g hg => by rw [mul_pow, map_mul, ha g hg]; simp, ?_, ?_⟩
    · rw [e]; rw [inv_zpow] at m1
      rw [zpow_add₀ p0.ne', zpow_one, ← mul_assoc]
      refine le_mul_of_one_le_left p0.le ?_
      have := zpow_pos p0 m
      exact ((inv_lt_iff_one_lt_mul₀ this).1 m1).le
    · rw [e]; rw [inv_zpow] at m2
      exact (mul_le_mul_of_nonneg_right m2 (zpow_pos p0 _).le).trans_eq
        (inv_mul_cancel₀ (zpow_pos p0 _).ne')
  generalize a * p ^ (m + 1) = c at hA
  obtain ⟨z, hz1, hz2⟩ := Set.mem_iUnion₂.1 (hc ⟨_, hA, rfl⟩)
  obtain ⟨x, hx, rfl⟩ := ht hz1
  have jx : 0 < ‖j x‖ := p0.trans_le hx.2.1
  have x0 : j x ≠ 0 := norm_pos_iff.1 jx
  obtain ⟨y, hy, hy'⟩ := hδ (c ^ l / x) (by
    rw [map_div₀, div_sub_one x0, norm_div, div_lt_iff₀ jx]
    exact (mem_ball_iff_norm.1 hz2).trans_le (by gcongr; exact hx.2.1))
  have x0' : x ≠ 0 := by simpa using x0
  by_cases y0 : y = 0
  · have : c = 0 := by
      rw [y0, zero_pow hl.ne', eq_comm, div_eq_zero_iff] at hy
      exact pow_eq_zero_iff hl.ne' |>.1 (hy.resolve_right x0')
    simp [this]
  have h1 : g y = y := hy' g hg.1 (by rw [map_div₀, hA.1 g hg, hx.1 g hg])
  have h2 : g (c / y) = c / y := mem_Gal.1 hN _ (IntermediateField.subset_adjoin _ _ (by
    have c0 : c ^ l ≠ 0 := fun c0 => pow_ne_zero l y0 (by rw [hy, c0, zero_div])
    show j _ ∈ t
    rw [div_pow, hy, div_div_cancel₀ c0]; exact hz1))
  rw [map_div₀, h1] at h2
  exact (div_left_inj' y0).1 h2

lemma index_fin (hk : FiniteDimensional ℚ k) (hP : P.IsMaximal) {l : ℕ} (hl : l.Prime) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ (U : Subgroup G) (s : G), IsClosed (U : Set G) →
      U ≤ loc k P → s ∈ loc k P → s ^ l ∈ U → (∀ u ∈ U, s⁻¹ * u * s ∈ U) →
      (∀ g ∈ loc k P, ∃ i : ℕ, ∃ u ∈ U, g = s ^ i * u) → loc k P ≤ Gal (AutomorphyLiftingStatement.cyc l) →
      ∀ g ∈ loc k P, g ∈ Gal N → g ∈ U := by
  by_cases hz : loc k P ≤ Gal (AutomorphyLiftingStatement.cyc l)
  swap
  · exact ⟨k, hk, fun _ _ _ _ _ _ _ _ h => absurd h hz⟩
  obtain ⟨N, fN, hN⟩ := kummer_fin hk hP hl.pos hz
  refine ⟨N, fN, fun U s c hU hs hsl hn hg _ g g1 g2 => ?_⟩
  by_cases sU : s ∈ U
  · obtain ⟨i, u, hu, rfl⟩ := hg g g1; exact mul_mem (pow_mem sU _) hu
  have e := InfiniteGalois.fixingSubgroup_fixedField (k := ℚ) (K := Qb) ⟨U, c⟩
  obtain ⟨y, y1, y2⟩ : ∃ y, (∀ u ∈ U, u y = y) ∧ s y ≠ y := by
    by_contra! H
    exact sU (e.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun y hy =>
      H y ((IntermediateField.mem_fixedField_iff _ _).1 hy)))
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  have fz : ∀ g ∈ loc k P, ∀ z : Qb, z ^ l = 1 → g z = z := fun g hg => mem_Gal_cyc.1 (hz hg)
  have fu : ∀ i, ∀ u ∈ U, u ((s ^ i) y) = (s ^ i) y := fun i => by
    induction i with
    | zero => simpa using y1
    | succ i ih =>
      intro u hu
      have := congrArg s (ih _ (hn u hu))
      simpa [pow_succ', AlgEquiv.mul_apply] using this
  let R : ℕ → Qb := fun j => ∑ i ∈ Finset.range l, (ζ ^ j) ^ i • (s ^ i) y
  have z1 : ∀ j : ℕ, (ζ ^ j) ^ l = 1 := fun j => by rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  have eig : ∀ j, ζ ^ j * s (R j) = R j := fun j =>
    resolv_eig (K := Qb) (fun i => (s ^ i) y) (s : Qb →+* Qb).toAddMonoidHom (z1 j)
      (by simpa using y1 _ hsl) fun i => by
        simp [pow_succ', AlgEquiv.mul_apply, fz s hs ζ hζ.pow_eq_one]
  have fR : ∀ j, ∀ u ∈ U, u (R j) = R j := fun j u hu => by
    simp only [R, map_sum, smul_eq_mul, map_mul, map_pow, fu _ u hu, fz u (hU hu) ζ hζ.pow_eq_one]
  obtain ⟨j, j1, j0, hj⟩ : ∃ j < l, j ≠ 0 ∧ R j ≠ 0 := by
    by_contra! H
    have h1 := resolv_sum (K := Qb) (fun i => (s ^ i) y) hζ hl.pos
    rw [Finset.sum_eq_single 0 (fun j hj j0 => H j (Finset.mem_range.1 hj) j0)
      (by simp [hl.ne_zero])] at h1
    have h2 := eig 0
    change R 0 = _ at h1
    rw [h1] at h2
    exact y2 (by simpa [hl.ne_zero] using h2)
  have pw : ∀ i : ℕ, (ζ ^ j) ^ i * (s ^ i) (R j) = R j := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := congrArg s ih
      rw [map_mul, map_pow, fz s hs _ (z1 j)] at this
      rw [pow_succ', pow_succ' s, AlgEquiv.mul_apply, mul_assoc, this, eig]
  have h3 := hN (R j) (fun g hg' => by
    obtain ⟨i, u, hu, rfl⟩ := hg g hg'
    have := congrArg (· ^ l) (pw i)
    simp only [mul_pow, pow_right_comm _ i l, z1, one_pow, one_mul] at this
    rw [map_pow, AlgEquiv.mul_apply, fR j u hu, this]) g g1 g2
  obtain ⟨i, u, hu, rfl⟩ := hg g g1
  have h4 := pw i
  rw [AlgEquiv.mul_apply, fR j u hu] at h3
  rw [h3, mul_eq_right₀ hj, ← pow_mul] at h4
  obtain ⟨m, rfl⟩ := ((Nat.Prime.dvd_mul hl).1 (hζ.dvd_of_pow_eq_one _ h4)).resolve_left
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero j0) j1)
  rw [pow_mul]; exact mul_mem (pow_mem hsl _) hu

end LocalLiftingRing.B
end
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison

namespace LocalLiftingRing.B
variable {P : Ideal Zb} {k : Fld}

lemma closed_of_open {S : Set G} {H : Subgroup G} (hH : IsClosed (H : Set G)) (hS : S ⊆ H)
    (N : G → Fld) (hN : ∀ g, FiniteDimensional ℚ (N g))
    (h : ∀ g ∈ H, ∀ u ∈ H, u ∈ Gal (N g) → g * u ∈ S → g ∈ S) : IsClosed S := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  by_cases gH : g ∈ H
  · have := hN g
    have o := (isOpen_Gal (N g)).preimage (continuous_const_mul g⁻¹)
    refine Filter.mem_of_superset (o.mem_nhds (by simp)) fun a ha hq =>
      hg (h g gH (g⁻¹ * a) (mul_mem (inv_mem gH) (hS hq)) ha (by simpa using hq))
  · exact Filter.mem_of_superset (hH.isOpen_compl.mem_nhds gH) fun a ha hq => ha (hS hq)

lemma closed_loc (k : Fld) (P : Ideal Zb) : IsClosed (loc k P : Set G) := by
  refine IsClosed.inter ?_ (isClosed_Gal k)
  have : (Dec P : Set G) = ⋂ x : Zb, {g : G | g • x ∈ P ↔ x ∈ P} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h => smul_mem_iff_of_Dec h, mem_Dec_of⟩
  change IsClosed (Dec P : Set G)
  rw [this]
  refine isClosed_iInter fun x => closed_of_open (H := ⊤) (by simp) (by simp)
    (fun _ => IntermediateField.adjoin ℚ {(x : Qb)}) (fun _ => fd_adjoin _) fun g _ u _ hu h => ?_
  have : u • x = x := NumberField.RingOfIntegers.ext (mem_Gal_adjoin.1 hu)
  simpa [mul_smul, this] using h

lemma coset_reps (H : Subgroup G) (M : Fld) (hM : FiniteDimensional ℚ M) :
    ∃ Γ : Finset G, (∀ γ ∈ Γ, γ ∈ H) ∧ ∀ g ∈ H, ∃ γ ∈ Γ, γ⁻¹ * g ∈ Gal M := by
  classical
  have : Finite (G ⧸ Gal M) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal M)
  have := Fintype.ofFinite (G ⧸ Gal M)
  have ex : ∀ c : G ⧸ Gal M, ∃ γ ∈ H, ∀ g ∈ H, (g : G ⧸ Gal M) = c → γ⁻¹ * g ∈ Gal M := fun c => by
    by_cases h : ∃ γ ∈ H, (γ : G ⧸ Gal M) = c
    · obtain ⟨γ, a, b⟩ := h
      exact ⟨γ, a, fun g _ e => QuotientGroup.eq.1 (b.trans e.symm)⟩
    · exact ⟨1, one_mem _, fun g a e => absurd ⟨g, a, e⟩ h⟩
  choose c c1 c2 using ex
  exact ⟨Finset.univ.image c, by simpa using c1, fun g hg => ⟨c g, by simp, c2 _ g hg rfl⟩⟩

lemma burnside {L : Type} [Group L] [Finite L] {l : ℕ} (hl : l.Prime) (h : IsPGroup l L)
    (M : Subgroup L) (hM : M ≠ ⊤) : ∃ (M' : Subgroup L) (s : L), M ≤ M' ∧ M' ≠ ⊤ ∧ M'.Normal ∧
      s ^ l ∈ M' ∧ ∀ g, ∃ i : ℕ, ∃ u ∈ M', g = s ^ i * u := by
  classical
  have := Fact.mk hl
  have := h.isNilpotent
  obtain ⟨M', c, le⟩ := (eq_top_or_exists_le_coatom M).resolve_left hM
  have nm := Subgroup.NormalizerCondition.normal_of_coatom M' Group.normalizerCondition_of_isNilpotent c
  obtain ⟨t, ht⟩ : ∃ t, t ∉ M' := by
    by_contra! H; exact c.1 (eq_top_iff.2 fun x _ => H x)
  have ex : ∃ a : ℕ, t ^ l ^ a ∈ M' := (h t).imp fun a e => by rw [e]; exact one_mem _
  have a0 : Nat.find ex ≠ 0 := fun e => ht (by simpa [e] using Nat.find_spec ex)
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero a0
  have h1 : t ^ l ^ a ∉ M' := Nat.find_min ex (by omega)
  have h2 : (t ^ l ^ a) ^ l ∈ M' := by
    rw [← pow_mul, ← pow_succ]; have := Nat.find_spec ex; rwa [ha] at this
  refine ⟨M', _, le, c.1, nm, h2, fun g => ?_⟩
  generalize t ^ l ^ a = s at h1 h2
  have : Subgroup.zpowers s ⊔ M' = ⊤ := c.2 _ (right_lt_sup.2 (by simpa using h1))
  have hg : g ∈ ((Subgroup.zpowers s ⊔ M' : Subgroup L) : Set L) := by simp [this]
  rw [Subgroup.mul_normal] at hg
  obtain ⟨x, hx, u, hu, rfl⟩ := hg
  obtain ⟨i, rfl⟩ := (mem_powers_iff_mem_zpowers).2 hx
  exact ⟨i, u, hu, rfl⟩

lemma burnside_exists_normal_subgroup_prime_cyclic_quotient {H Q : Type} [Group H] [Group Q] {l : ℕ} (hl : l.Prime) (φ : H →* Q) [Finite φ.range]
    (pg : IsPGroup l φ.range) (S : Subgroup Q) (hS : ∃ u, φ u ∉ S) : ∃ (U : Subgroup H) (s : H),
    U ≠ ⊤ ∧ U.Normal ∧ s ^ l ∈ U ∧ (∀ g, ∃ i : ℕ, ∃ u ∈ U, g = s ^ i * u) ∧
    ∀ g, φ g ∈ S → g ∈ U := by
  obtain ⟨M', s, m1, m2, m3, m4, m5⟩ := burnside hl pg (S.subgroupOf φ.range) fun e => by
      obtain ⟨u, b⟩ := hS
      exact b (Subgroup.subgroupOf_eq_top.1 e ⟨u, rfl⟩)
  obtain ⟨s, rfl⟩ := φ.rangeRestrict_surjective s
  refine ⟨M'.comap φ.rangeRestrict, s, fun e => m2 (eq_top_iff.2 fun x _ => ?_), inferInstance,
    by rwa [Subgroup.mem_comap, map_pow], fun g => ?_, fun g hg => m1 hg⟩
  · obtain ⟨x, rfl⟩ := φ.rangeRestrict_surjective x
    exact e.ge (Subgroup.mem_top x)
  · obtain ⟨i, u, hu, e⟩ := m5 (φ.rangeRestrict g)
    refine ⟨i, (s ^ i)⁻¹ * g, ?_, by simp⟩
    rw [Subgroup.mem_comap, map_mul, map_inv, map_pow, e]; simpa using hu

theorem _root_.LocalLiftingRing.goodLoc : T.GoodLoc := by
  intro l k P hl hk hP
  refine ⟨closed_loc k P, fun N hN => ?_⟩
  obtain ⟨k', hk', le, l2, l3⟩ : ∃ k' : Fld, FiniteDimensional ℚ k' ∧ loc k' P ≤ loc k P ∧
      Gal k' ≤ Gal N ∧ Gal k' ≤ Gal (AutomorphyLiftingStatement.cyc l) :=
    ⟨k ⊔ (N ⊔ AutomorphyLiftingStatement.cyc l), fd_sup hk (fd_sup hN (fd_cyc hl.pos)), loc_mono le_sup_left,
      Gal_sup_le_right.trans Gal_sup_le_left, Gal_sup_le_right.trans Gal_sup_le_right⟩
  obtain ⟨N₁, f₁, h₁⟩ := index_fin hk' hP hl
  obtain ⟨Γ, g1, g2⟩ := coset_reps (loc k P) (k' ⊔ N₁) (fd_sup hk' f₁)
  refine ⟨Γ, g1, fun Q _ f hf ⟨N₂, f₂, h₂⟩ hp => ?_⟩
  have dec : ∀ g ∈ loc k P, ∃ γ ∈ Γ, ∃ u ∈ loc k' P, u ∈ Gal N₁ ∧ g = γ * u := fun g hg => by
    obtain ⟨γ, a, b⟩ := g2 g hg
    exact ⟨γ, a, _, ⟨((loc k P).mul_mem (inv_mem (g1 γ a)) hg).1, Gal_sup_le_left b⟩,
      Gal_sup_le_right b, by group⟩
  suffices H : ∀ u ∈ loc k' P, f u ∈ Subgroup.closure (f '' Γ) by
    intro g hg
    obtain ⟨γ, a, u, b, -, rfl⟩ := dec g hg
    rw [hf _ (g1 γ a) _ (le b)]
    exact mul_mem (Subgroup.subset_closure ⟨γ, a, rfl⟩) (H u b)
  obtain ⟨φ, hφ⟩ : ∃ φ : loc k' P →* Q, ∀ g, φ g = f g :=
    ⟨MonoidHom.mk' (fun g => f g) fun a b => hf _ (le a.2) _ (le b.2), fun _ => rfl⟩
  have : Finite φ.range := by
    obtain ⟨Γ₂, a, b⟩ := coset_reps (loc k' P) N₂ f₂
    refine Set.Finite.to_subtype (s := (φ.range : Set Q)) ((Γ₂.finite_toSet.image f).subset ?_)
    rintro _ ⟨g, rfl⟩
    obtain ⟨γ, c, d⟩ := b g g.2
    have m := le (mul_mem (inv_mem (a γ c)) g.2)
    refine ⟨γ, c, ?_⟩
    have := hf _ (le (a γ c)) _ m
    rw [h₂ _ m d] at this
    simpa [hφ] using this.symm
  have pg : IsPGroup l φ.range := by
    rintro ⟨_, g, rfl⟩
    exact (hp g (le g.2) (l2 g.2.2)).imp fun a e => Subtype.ext (by simpa [hφ] using e)
  by_contra! c
  obtain ⟨V, s, m2, m3, m4, m5, m1⟩ := burnside_exists_normal_subgroup_prime_cyclic_quotient hl φ pg (Subgroup.closure (f '' Γ)) (by
    obtain ⟨u, a, b⟩ := c
    exact ⟨⟨u, a⟩, by rwa [hφ]⟩)
  obtain ⟨U, mU, Ule⟩ : ∃ U : Subgroup G, (∀ g : loc k' P, (g : G) ∈ U ↔ g ∈ V) ∧ U ≤ loc k' P :=
    ⟨V.map (loc k' P).subtype, fun g =>
      Subgroup.mem_map_iff_mem (loc k' P).subtype_injective, Subgroup.map_subtype_le _⟩
  have cl : IsClosed (U : Set G) := closed_of_open (closed_loc k' P) Ule (fun _ => N₂) (fun _ => f₂)
      fun g hg u hu hu' h => by
        have h1 := (mU (⟨g, hg⟩ * ⟨u, hu⟩)).1 h
        have h2 := m1 ⟨u, hu⟩ (by rw [hφ, h₂ u (le hu) hu']; exact one_mem _)
        exact (mU ⟨g, hg⟩).2 ((mul_mem_cancel_right h2).1 h1)
  have k1 : (s : G) ^ l ∈ U := by rw [← Subgroup.coe_pow, mU]; exact m4
  have k2 : ∀ u ∈ U, (s : G)⁻¹ * u * s ∈ U := fun u hu => by
    have := (mU _).2 (m3.conj_mem' _ ((mU ⟨u, Ule hu⟩).1 hu) s)
    rwa [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at this
  have key := h₁ U s cl Ule s.2 k1 k2
    (fun g hg => by
      obtain ⟨i, u, hu, e⟩ := m5 ⟨g, hg⟩
      exact ⟨i, u, (mU u).2 hu, by
        have := congrArg Subtype.val e
        rwa [Subgroup.coe_mul, Subgroup.coe_pow] at this⟩)
    fun g hg => l3 hg.2
  refine m2 (eq_top_iff.2 fun x _ => (mU x).1 ?_)
  obtain ⟨g, hg⟩ := x
  obtain ⟨γ, a, u, b, d, rfl⟩ := dec g (le hg)
  have hγ : γ ∈ loc k' P := (mul_mem_cancel_right b).1 hg
  exact U.mul_mem ((mU ⟨γ, hγ⟩).2 (m1 _ (by
    rw [hφ]; exact Subgroup.subset_closure ⟨γ, a, rfl⟩))) (key u b d)

end LocalLiftingRing.B
end
