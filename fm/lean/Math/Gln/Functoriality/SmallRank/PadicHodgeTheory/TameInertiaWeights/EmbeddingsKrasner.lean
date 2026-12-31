import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.Statements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.TameGenerator
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.SemistableToCrystalline
section

open scoped NumberField Pointwise TensorProduct IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace LarsenPink
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j j' : Qb →+* Qp p}

lemma norm_int {x : Qp p} (h : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have hv : (Valued.v : Valuation (Qp p) NNReal).Integers (Ol p) :=
    Valuation.valuationSubring.integers _
  exact mem_padicClosureIntegers_iff_norm_le_one₂.1 (hv.mem_of_integral h.tower_top)

lemma norm_j (j : Qb →+* Qp p) (x : Zb) : ‖j x‖ ≤ 1 :=
  norm_int (map_isIntegral_int j x.2)

lemma norm_unit (h : Ind j P) {x : Zb} (hx : x ∉ P) : ‖j x‖ = 1 :=
  le_antisymm (norm_j j x) (not_lt.1 fun a => hx ((h x).2 a))

lemma normp_lt : ‖(p : Qp p)‖ < 1 := by
  rw [← PadicComplex.norm_extends, PadicComplex.coe_natCast]; exact norm_p_lt
lemma normp_pos : 0 < ‖(p : Qp p)‖ :=
  norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

lemma Ind.mem (h : Ind j P) : (p : Zb) ∈ P := (h _).2 (by simpa using normp_lt)

lemma exists_pow_eq_unit_mul_prime_pow (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) {y : Qb} (y0 : y ≠ 0) :
    ∃ e : ℕ, e ≠ 0 ∧ ∃ (k : ℤ) (A B : Zb), A ∉ P ∧ B ∉ P ∧ y ^ e / (p : Qb) ^ k * B = A ∧
      ∀ j : Qb →+* Qp p, Ind j P → ‖j y‖ ^ e = ‖(p : Qp p)‖ ^ k := by
  have := fd_adjoin y
  obtain ⟨e, he, H⟩ := unit_form hP Fact.out hp ℚ⟮y⟯
  obtain ⟨k, A, B, hA, hB, E⟩ := H y (IntermediateField.mem_adjoin_simple_self ℚ y) y0
  refine ⟨e, he, k, A, B, hA, hB, E, fun j h => ?_⟩
  have := congrArg (fun x => ‖j x‖) E
  simp only [map_mul, norm_mul, norm_unit h hA, norm_unit h hB, map_div₀, map_pow, map_zpow₀,
    map_natCast, norm_div, norm_pow, norm_zpow, mul_one] at this
  rwa [div_eq_one_iff_eq (zpow_pos normp_pos k).ne'] at this

lemma norm_eq (hP : P.IsMaximal) (h : Ind j P) (h' : Ind j' P) (y : Qb) : ‖j y‖ = ‖j' y‖ := by
  by_cases y0 : y = 0
  · simp [y0]
  obtain ⟨e, he, k, -, -, -, -, -, H⟩ := exists_pow_eq_unit_mul_prime_pow hP (Ind.mem h) y0
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) he).1 ((H j h).trans (H j' h').symm)

lemma frac (hP : P.IsMaximal) (h : Ind j P) {y : Qb} (hy : ‖j y‖ = 1) :
    ∃ B C : Zb, B ∉ P ∧ y * B = C := by
  have y0 : y ≠ 0 := by rintro rfl; simp at hy
  obtain ⟨e, he, k, A, B, hA, hB, E, H⟩ := exists_pow_eq_unit_mul_prime_pow hP (Ind.mem h) y0
  have h1 := H j h
  rw [hy, one_pow, eq_comm, zpow_eq_one_iff_right₀ normp_pos.le normp_lt.ne] at h1
  rw [h1, zpow_zero, div_one] at E
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  refine ⟨B, ⟨y * B, IsIntegral.of_pow e.succ_pos ?_⟩, hB, rfl⟩
  have : (y * B) ^ e.succ = ((A * B ^ e : Zb) : Qb) := by
    change _ = algebraMap Zb Qb (A * B ^ e)
    rw [map_mul, map_pow]
    change _ = (A : Qb) * (B : Qb) ^ e
    rw [← E, mul_pow, pow_succ (B : Qb)]; ring
  rw [this]; exact (A * B ^ e).2

lemma dense0 (j : Qb →+* Qp p) (x : Qp p) {ε : ℝ} (hε : 0 < ε) : ∃ y : Qb, ‖x - j y‖ < ε ∧
    (minpoly ℚ_[p] (j y)).natDegree ≤ (minpoly ℚ_[p] x).natDegree := by
  set f := minpoly ℚ_[p] x
  have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have fm : f.Monic := minpoly.monic hi
  have d0 : 0 < f.natDegree := minpoly.natDegree_pos hi
  have M0 : 0 < max ‖x‖ 1 := by positivity
  obtain ⟨g, gm, hd, hg⟩ := Polynomial.exists_monic_and_natDegree_eq_and_norm_map_algebraMap_coeff_sub_lt
    (K := ℚ) (Padic.denseRange_ratCast p) fm
    (ε := (ε / max ‖x‖ 1) ^ f.natDegree / (f.natDegree + 1)) (by positivity)
  obtain ⟨b, hb, h1⟩ := Polynomial.exists_aroots_norm_sub_lt_of_norm_coeff_sub_lt (by positivity)
    (minpoly.aeval ℚ_[p] x) fm (gm.map _) (by simp [hd, f]) hg (IsAlgClosed.splits _)
  rw [mul_div_cancel₀ _ (by positivity), Real.pow_rpow_inv_natCast (by positivity) d0.ne',
    div_mul_cancel₀ _ M0.ne'] at h1
  have hb' := hb
  have e : ((g.map (algebraMap ℚ ℚ_[p])).map (algebraMap _ (Qp p))) =
      (g.map (algebraMap ℚ Qb)).map j := by
    rw [Polynomial.map_map, Polynomial.map_map]; congr 1; exact RingHom.ext_rat _ _
  rw [Polynomial.aroots_def, e, (IsAlgClosed.splits _).roots_map, Multiset.mem_map] at hb'
  obtain ⟨y, -, rfl⟩ := hb'
  refine ⟨y, h1, ?_⟩
  rw [hd, ← gm.natDegree_map (algebraMap ℚ ℚ_[p])]
  exact Polynomial.natDegree_le_natDegree
    (minpoly.min _ _ (gm.map _) (Polynomial.mem_aroots.1 hb).2)

lemma dense (j : Qb →+* Qp p) (x : Qp p) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Qb, ‖x - j y‖ < ε ∧ ℚ_[p]⟮x⟯ = ℚ_[p]⟮j y⟯ := by
  have hi : ∀ x : Qp p, IsIntegral ℚ_[p] x := fun x => Algebra.IsIntegral.isIntegral x
  obtain ⟨δ, d0, hδ⟩ : ∃ δ > 0, ∀ x' ∈ (minpoly ℚ_[p] x).rootSet (Qp p), x ≠ x' → δ ≤ ‖x - x'‖ := by
    have hf := Polynomial.rootSet_finite (minpoly ℚ_[p] x) (Qp p)
    have ho : IsOpen ((minpoly ℚ_[p] x).rootSet (Qp p) \ {x})ᶜ :=
      (hf.subset Set.sdiff_subset).isClosed.isOpen_compl
    obtain ⟨δ, d0, h⟩ := Metric.isOpen_iff.1 ho x (by simp)
    refine ⟨δ, d0, fun x' a b => not_lt.1 fun c => h (?_ : x' ∈ _) ⟨a, b.symm⟩⟩
    rwa [Metric.mem_ball, dist_comm, dist_eq_norm]
  obtain ⟨y, h1, h2⟩ := dense0 j x (lt_min hε d0)
  refine ⟨y, h1.trans_le (min_le_left _ _), ?_⟩
  have hx : x ∈ ℚ_[p]⟮j y⟯ := IsKrasner.krasner (Algebra.IsSeparable.isSeparable _ x)
    (IsAlgClosed.splits _) (hi _) fun x' a b => (h1.trans_le (min_le_right _ _)).trans_le
      (hδ x' ((isConjRoot_iff_mem_minpoly_rootSet (hi _)).1 a) b)
  have := IntermediateField.adjoin.finiteDimensional (hi (j y))
  refine IntermediateField.eq_of_le_of_finrank_le (IntermediateField.adjoin_simple_le_iff.2 hx) ?_
  rwa [IntermediateField.adjoin.finrank (hi _), IntermediateField.adjoin.finrank (hi _)]

lemma cofinal (j : Qb →+* Qp p) (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] :
    ∃ y : Qb, E = ℚ_[p]⟮j y⟯ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ_[p] E
  obtain ⟨y, -, h⟩ := dense j (a : Qp p) one_pos
  refine ⟨y, ?_⟩
  rw [← h, ← IntermediateField.lift_adjoin_simple, ha, IntermediateField.lift_top]

end LarsenPink
end
section

open scoped NumberField Pointwise TensorProduct IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace LarsenPink
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j j' : Qb →+* Qp p}

noncomputable def phi (j : Qb →+* Qp p) : ℚ_[p] ⊗[ℚ] Qb →ₐ[ℚ_[p]] Qp p :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _) j.toRatAlgHom fun _ _ => .all _ _

lemma phi_tmul (j : Qb →+* Qp p) (a : ℚ_[p]) (x : Qb) :
    phi j (a ⊗ₜ x) = algebraMap _ _ a * j x := Algebra.TensorProduct.lift_tmul ..

lemma phi_surj (j : Qb →+* Qp p) : Function.Surjective (phi j) := fun x => by
  obtain ⟨y, -, h⟩ := dense j x one_pos
  have hx : x ∈ ℚ_[p]⟮j y⟯ := h ▸ IntermediateField.mem_adjoin_simple_self _ x
  rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    (Algebra.IsAlgebraic.isAlgebraic _)] at hx
  refine (Algebra.adjoin_le (S := (phi j).range) ?_) hx
  rintro _ rfl
  exact ⟨1 ⊗ₜ y, by simp [phi_tmul]⟩

lemma phi_approx (j j' : Qb →+* Qp p) (t : ℚ_[p] ⊗[ℚ] Qb) :
    ∀ ε > 0, ∃ x, ‖phi j t - j x‖ < ε ∧ ‖phi j' t - j' x‖ < ε := by
  induction t using TensorProduct.induction_on with
  | zero => exact fun ε h => ⟨0, by simpa using h, by simpa using h⟩
  | add s t hs ht =>
    intro ε h
    obtain ⟨x, a, b⟩ := hs ε h
    obtain ⟨y, c, d⟩ := ht ε h
    refine ⟨x + y, ?_, ?_⟩ <;> rw [map_add, map_add, add_sub_add_comm]
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a c)
    · exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt b d)
  | tmul a x =>
    intro ε h
    obtain ⟨q, hq⟩ := Padic.rat_dense p a (ε := ε / (‖j x‖ + ‖j' x‖ + 1)) (by positivity)
    have key : ∀ i : Qb →+* Qp p, ‖i x‖ ≤ ‖j x‖ + ‖j' x‖ + 1 →
        ‖phi i (a ⊗ₜ x) - i (q * x)‖ < ε := fun i hi => by
      rw [phi_tmul, map_mul, ← sub_mul, map_ratCast, ← map_ratCast (algebraMap ℚ_[p] (Qp p)),
        ← map_sub, norm_mul, norm_algebraMap']
      rw [lt_div_iff₀ (by positivity)] at hq
      exact (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_lt hq
    exact ⟨q * x, key j (by linarith [norm_nonneg (j' x)]), key j' (by linarith [norm_nonneg (j x)])⟩

lemma exists_gal (hP : P.IsMaximal) (h : Ind j P) (h' : Ind j' P) :
    ∃ γ : Γ p, ∀ x, γ (j x) = j' x := by
  have hk : RingHom.ker (phi j).toRingHom ≤ RingHom.ker (phi j').toRingHom := fun t ht => by
    have ht : phi j t = 0 := ht
    refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε e => ?_)
    obtain ⟨x, a, b⟩ := phi_approx j j' t ε e
    rw [ht, zero_sub, norm_neg, norm_eq hP h h'] at a
    have := (IsUltrametricDist.norm_add_le_max (phi j' t - j' x) (j' x)).trans_lt (max_lt b a)
    simpa using this.le
  let f := AlgHom.liftOfSurjective _ (phi_surj j) _ hk
  refine ⟨AlgEquiv.ofBijective f (Algebra.IsAlgebraic.algHom_bijective f), fun x => ?_⟩
  simpa [phi_tmul] using AlgHom.liftOfSurjective_apply _ (phi_surj j) _ hk (1 ⊗ₜ x)

lemma res_inj (j : Qb →+* Qp p) : Function.Injective (res j) := fun a b h => by
  ext x
  obtain ⟨t, rfl⟩ := phi_surj j x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul c x => rw [phi_tmul, map_mul, map_mul, a.commutes, b.commutes, ← res_spec, ← res_spec, h]

lemma Ind.comp (h : Ind j P) (g : G) : Ind (j.comp (g : Qb →+* Qb)) (g⁻¹ • P) := fun x => by
  rw [Ideal.mem_inv_pointwise_smul_iff, h]; rfl

lemma Ind.gal (h : Ind j P) (γ : Γ p) : Ind ((γ : Qp p →+* Qp p).comp j) P := fun x => by
  rw [h, ← norm_gal γ]; rfl

lemma exists_ind (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : ∃ j : Qb →+* Qp p, Ind j P := by
  let j₀ : Qb →+* Qp p := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := Qp p)).toRingHom
  let f : Zb →+* Ol p := (j₀.comp (algebraMap Zb Qb)).codRestrict _ fun x => mem_padicClosureIntegers_iff_norm_le_one₂.2 (norm_j j₀ x)
  let Q := (IsLocalRing.maximalIdeal (Ol p)).comap f
  have hQ : Ind j₀ Q := fun x => by
    rw [Ideal.mem_comap, Valuation.mem_maximalIdeal_iff]
    exact_mod_cast Iff.rfl
  have : Ring.DimensionLEOne Zb := Ring.DimensionLEOne.of_isIntegral ℤ Zb
  have mQ : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime
    (fun e => (Fact.out : p.Prime).ne_zero (by simpa [e] using Ind.mem hQ)) inferInstance
  obtain ⟨g, rfl⟩ := same_bot Fact.out mQ hP (Ind.mem hQ) hp
  exact ⟨_, by simpa using Ind.comp hQ g⁻¹⟩

lemma res_dec (h : Ind j P) (γ : Γ p) : res j γ ∈ Dec P := mem_Dec_of fun x => by
  rw [h, h, coe_smul, res_spec, norm_gal]

lemma res_surj (hP : P.IsMaximal) (h : Ind j P) {g : G} (hg : g ∈ Dec P) : ∃ γ, res j γ = g := by
  have h' := Ind.comp h g
  rw [mem_Dec.1 (inv_mem hg)] at h'
  obtain ⟨γ, e⟩ := exists_gal hP h h'
  exact ⟨γ, AlgEquiv.ext fun x => j.injective ((res_spec ..).trans (e x))⟩

lemma res_conj {γ : Γ p} (h : ∀ x, γ (j x) = j' x) (δ : Γ p) : res j' δ = res j (γ⁻¹ * δ * γ) :=
  AlgEquiv.ext fun x => j'.injective (by
    rw [res_spec, ← h, ← h, res_spec]; simp)

lemma norm_sub_lt_one_of_res_mem_inertia (hP : P.IsMaximal) (h : Ind j P) {γ : Γ p} (hg : res j γ ∈ Ine P) (x : Qp p)
    (hx : ‖x‖ ≤ 1) : ‖γ x - x‖ < 1 := by
  have U := fun {a b : Qp p} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
  rcases hx.lt_or_eq with hx | hx
  · simpa [sub_eq_add_neg] using U ((norm_gal γ x).trans_lt hx) ((norm_neg x).trans_lt hx)
  obtain ⟨y, hy, -⟩ := dense j x one_pos
  have h1 : ‖j y‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x) (y := -(x - j y))
      (by rw [norm_neg, hx]; exact hy.ne')
    rw [norm_neg, hx, max_eq_left hy.le] at this
    simpa using this
  obtain ⟨B, C, hB, e⟩ := frac hP h h1
  have b1 := norm_unit h hB
  have I : ∀ z : Zb, ‖γ (j z) - j z‖ < 1 := fun z => by
    rw [← res_spec, ← map_sub]
    have := (h (res j γ • z - z)).1 (mem_Ine.1 hg z)
    rwa [show ((res j γ • z - z : Zb) : Qb) = res j γ z - z from map_sub (algebraMap Zb Qb) _ _] at this
  have h2 : ‖γ (j y) - j y‖ < 1 := by
    have e2 : (γ (j y) - j y) * γ (j B) = (γ (j C) - j C) + -(j y * (γ (j B) - j B)) := by
      rw [← e]; simp only [map_mul]; ring
    have := U (I C) (b := -(j y * (γ (j B) - j B))) (by simpa [h1] using I B)
    rwa [← e2, norm_mul, norm_gal, b1, mul_one] at this
  have := U (U ((norm_gal γ _).trans_lt hy) h2) ((norm_neg _).trans_lt hy)
  rwa [map_sub, show γ x - γ (j y) + (γ (j y) - j y) + -(x - j y) = γ x - x by ring] at this

lemma prim {K L : Type} [Field K] [Field L] [Algebra K L] [CharZero K] (N : IntermediateField K L)
    [FiniteDimensional K N] : ∃ a, N = K⟮a⟯ := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element K N
  exact ⟨a, by rw [← IntermediateField.lift_adjoin_simple, ha, IntermediateField.lift_top]⟩

lemma res_cont (j : Qb →+* Qp p) : Continuous (res j) := by
  refine continuous_of_continuousAt_one _ fun s hs => ?_
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨N, fd, hN⟩ := hs
  obtain ⟨a, e⟩ := prim N
  refine (krullTopology_mem_nhds_one_iff _ _ _).2 ⟨ℚ_[p]⟮j a⟯,
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _), fun γ hγ => hN ?_⟩
  change res j γ ∈ Gal N
  rw [e, mem_Gal_adjoin]
  exact j.injective ((res_spec ..).trans
    (hγ ⟨_, IntermediateField.mem_adjoin_simple_self _ _⟩))

lemma res_open (j : Qb →+* Qp p) {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ γ, res j γ ∈ Gal N → γ ∈ H := by
  obtain ⟨E, fd, hE⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 (hH.mem_nhds H.one_mem)
  obtain ⟨y, rfl⟩ := cofinal j E
  refine ⟨_, fd_adjoin y, fun γ h => hE ?_⟩
  have : γ (j y) = j y := by rw [← res_spec, mem_Gal_adjoin.1 h]
  have hle : ℚ_[p]⟮j y⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers γ) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    rintro _ ⟨n, rfl⟩
    exact MulAction.fixedBy_subset_fixedBy_zpow _ γ n this
  exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers γ)

end LarsenPink
end
section

open scoped NumberField Pointwise TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace LarsenPink
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j j' : Qb →+* Qp p} {m : ℕ}

lemma mem_localGaloisSubgroup_iff (h : Ind j P) {k : Fld} {γ : Γ p} : γ ∈ localGaloisComap j k P ↔ res j γ ∈ Gal k :=
  ⟨fun a => a.2, fun a => ⟨res_dec h γ, a⟩⟩

lemma isOpen_localGaloisSubgroup (h : Ind j P) (k : Fld) [FiniteDimensional ℚ k] :
    IsOpen (localGaloisComap j k P : Set (Γ p)) := by
  have : (localGaloisComap j k P : Set (Γ p)) = res j ⁻¹' Gal k := Set.ext fun _ => mem_localGaloisSubgroup_iff h
  rw [this]; exact (isOpen_Gal k).preimage (res_cont j)

lemma pull_mul {k : Fld} {ρ : Rep m (Ol p)} (hρ : IsRep (loc k P) ρ) :
    ∀ a ∈ localGaloisComap j k P, ∀ b ∈ localGaloisComap j k P, localPullbackRep j ρ (a * b) = localPullbackRep j ρ a * localPullbackRep j ρ b :=
  fun a ha b hb => by simp only [localPullbackRep, gen, map_mul, hρ.1 _ ha _ hb]

lemma isRepL (h : Ind j P) {k : Fld} [FiniteDimensional ℚ k] {ρ : Rep m (Ol p)}
    (hρ : IsRep (loc k P) ρ) : IsRepL (localGaloisComap j k P) (localPullbackRep j ρ) :=
  ⟨isOpen_localGaloisSubgroup h k, pull_mul hρ, hρ.2.comp (res_cont j).continuousOn fun _ a => a⟩

lemma mem_WW_of_mem_inertia (hP : P.IsMaximal) {k : Fld} [FiniteDimensional ℚ k] {g : G} (hg : g ∈ Ine P)
    (hk : g ∈ Gal k) : g ∈ WeilDeligneTheory.WW k P := by
  have := nf k
  obtain ⟨φ, hφ⟩ := exists_frob k P
  have h2 : IsFrob k P (g * φ) := ⟨mul_mem hk hφ.1, fun x => by
    have := P.add_mem (mem_Ine.1 hg (φ • x)) (hφ.2 x)
    rwa [sub_add_sub_cancel, ← mul_smul] at this⟩
  simpa [WeilDeligneTheory.WW] using mul_mem (Subgroup.subset_closure h2 : _ ∈ WeilDeligneTheory.WW k P)
    (inv_mem (Subgroup.subset_closure hφ : _ ∈ WeilDeligneTheory.WW k P))

lemma open_fix {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
    {U : Subgroup (L ≃ₐ[K] L)} (hU : IsOpen (U : Set (L ≃ₐ[K] L))) :
    (IntermediateField.fixedField U).fixingSubgroup = U ∧
      FiniteDimensional K (IntermediateField.fixedField U) := by
  have e := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen hU⟩
  exact ⟨e, (InfiniteGalois.isOpen_iff_finite _).1 (by rw [e]; exact hU)⟩

theorem potCrystallineOfPeriodRings_holds : PotCrystallineOfPeriodRings := by
  intro m W hc hp l _ k P ρ q t θ fd hP hl hρ hD hT h
  rw [hp] at h
  rw [hc]
  obtain ⟨-, -, V, X, ⟨-, hV⟩, hN, hX⟩ := h
  obtain ⟨j, hj⟩ := exists_ind hP hl
  obtain ⟨-, H', W, oH, -, hW, dW, rW⟩ := hV j hj
  obtain ⟨hθ, -, -, N, fN, hN'⟩ := hT
  obtain ⟨N', fN', hH⟩ := res_open j oH
  obtain ⟨L, fL, hL, nL⟩ := exists_normal (k ⊔ N ⊔ N')
  have θ1 : θ 1 = 1 := by simpa using hθ 1 (one_mem _) 1 (one_mem _)
  let U : Subgroup G :=
    { carrier := {g | ∃ a ∈ Ine P, θ a = 1 ∧ ∃ b ∈ Gal L, g = a * b}
      one_mem' := ⟨1, one_mem _, θ1, 1, one_mem _, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, ta, b, hb, rfl⟩ ⟨c, hc, tc, d, hd, rfl⟩
        exact ⟨a * c, mul_mem ha hc, by rw [hθ a ha c hc, ta, tc, mul_one], _,
          mul_mem (nL c⁻¹ b hb) hd, by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, ta, b, hb, rfl⟩
        refine ⟨a⁻¹, inv_mem ha, ?_, _, nL a _ (inv_mem hb), by group⟩
        simpa [θ1, ta] using (hθ a ha _ (inv_mem ha)).symm }
  have oU : IsOpen (U : Set G) := Subgroup.isOpen_mono (H₁ := Gal L)
    (fun b hb => ⟨1, one_mem _, θ1, b, hb, by simp⟩) (isOpen_Gal L)
  obtain ⟨eU, fU⟩ := open_fix oU
  set k' : Fld := IntermediateField.fixedField U
  have eU : Gal k' = U := eU
  have hk : k ≤ k' := by
    refine (IntermediateField.le_iff_le _ _).2 ?_
    rintro _ ⟨a, ha, -, b, hb, rfl⟩
    exact mul_mem (hD (Ine_le_Dec P ha)) (Gal_anti ((le_sup_left.trans le_sup_left).trans hL) hb)
  have hρ' : IsRep (loc k' P) ρ :=
    ⟨fun a ha b hb => hρ.1 a (loc_mono hk ha) b (loc_mono hk hb), hρ.2.mono (loc_mono hk)⟩
  refine ⟨k', fU, hk, fun g hg => ?_, ⟨fU, hP, hl, hρ'⟩, fun j' hj' => ⟨isRepL hj' hρ', ?_⟩⟩
  · rw [eU]
    refine ⟨?_, fun a => ⟨g, hg, a, 1, one_mem _, by simp⟩⟩
    rintro ⟨a, ha, ta, b, hb, rfl⟩
    have hb' : b ∈ Ine P := by simpa using mul_mem (inv_mem ha) hg
    rw [hθ a ha b hb', ta, hN' b ⟨hb', Gal_anti ((le_sup_right.trans le_sup_left).trans hL) hb⟩,
      mul_one]
  obtain ⟨γ, hγ⟩ := exists_gal hP hj hj'
  refine adm_conj σB_mul (H := localGaloisComap j k' P) (ρ := localPullbackRep j ρ) γ
    (fun δ hδ => ⟨?_, by rw [localPullbackRep, localPullbackRep, res_conj hγ]⟩) ?_
  · rwa [mem_localGaloisSubgroup_iff hj, ← res_conj hγ, ← mem_localGaloisSubgroup_iff hj']
  let W₀ := Matrix.GeneralLinearGroup.map (ev0 (p := l) (R := ℤ_[l]) (B := Bcris l)).toRingHom W
  have eW : W.val = W₀.val.map cst := by
    ext a b
    refine (const_of_der ?_).symm
    have := congrFun (congrFun dW a) b
    rw [hN] at this
    simpa [BstMonodromy] using this
  refine ⟨W₀, fun δ hδ => ?_⟩
  have h1 := (mem_localGaloisSubgroup_iff hj).1 hδ
  rw [eU] at h1
  obtain ⟨a, ha, ta, b, hb, e⟩ := h1
  obtain ⟨α, rfl⟩ := res_surj hP hj (Ine_le_Dec P ha)
  have hbD : b ∈ Dec P := by
    have h1 := res_dec hj δ
    rw [e] at h1
    exact (mul_mem_cancel_left (res_dec hj α)).1 h1
  obtain ⟨β, rfl⟩ := res_surj hP hj hbD
  obtain rfl : δ = α * β := res_inj j (by rw [map_mul, e])
  have hα : α ∈ localGaloisComap j k P := (mem_localGaloisSubgroup_iff hj).2 (hD (res_dec hj α))
  have hβ : β ∈ localGaloisComap j k P := (mem_localGaloisSubgroup_iff hj).2 (hD (res_dec hj β))
  rw [act_mul σB_mul (pull_mul hρ α hα β hβ),
    act_cst _ β _ (eW ▸ hW β (hH β (Gal_anti (le_sup_right.trans hL) hb)))]
  refine act_cst _ α _ ?_
  have hw := mem_WW_of_mem_inertia hP ha hα.2
  have h2 := rW α hα 0 0 (fun x hx => by simpa using norm_sub_lt_one_of_res_mem_inertia hP hj ha x hx)
  have h3 : V.ρ ⟨_, hw⟩ = 1 := by
    have := hX ⟨_, hw⟩ ha
    simp only [ta, one_pow, Units.val_one, Matrix.diagonal_one] at this
    have h4 := congrArg (fun M => X⁻¹.val * M * X.val) this
    simpa [mul_assoc] using h4
  simp only [WeilDeligneTheory.subgroupExtendByZero₃, dif_pos hw, h3] at h2
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at h2
  rw [← eW]
  simpa using h2

end LarsenPink
end
section

open scoped NumberField Pointwise TensorProduct Matrix IntermediateField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace LarsenPink
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j j' : Qb →+* Qp p} {m : ℕ}

lemma ram_idx (K N : Type) [Field K] [Field N] [NumberField K] [NumberField N] [Algebra K N]
    [Algebra K Qb] [Algebra N Qb] [IsScalarTower K N Qb] (P : Ideal Zb) [P.IsMaximal] :
    (P.under (𝓞 N)).ramificationIdx (𝓞 K) = (GaloisFixingSubgroupOfAlgebra N).relIndex (Ine P ⊓ GaloisFixingSubgroupOfAlgebra K) := by
  have : IsGalois K Qb := IsGalois.tower_top_of_isGalois ℚ K Qb
  let M := IntermediateField.normalClosure K N Qb
  have : FiniteDimensional ℚ M := Module.Finite.trans K M
  have : NumberField M := NumberField.mk
  have : IsGalois K M :=
    { to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
      to_normal := normalClosure.normal K N Qb }
  have : IsGalois N M := IsGalois.tower_top_of_isGalois K N M
  obtain ⟨a1, -⟩ := cards K M P
  obtain ⟨b1, -⟩ := cards N M P
  have : (P.under (𝓞 M)).LiesOver (P.under (𝓞 N)) := ⟨by simp only [Ideal.under_under]⟩
  have : (P.under (𝓞 M)).IsMaximal := Ideal.IsMaximal.under _ P
  have t1 := Ideal.ramificationIdx_tower (R := 𝓞 K) (P.under (𝓞 N)) (P.under (𝓞 M))
  have p1 := Ideal.ramificationIdx_pos (R := 𝓞 N) (P.under (𝓞 M))
  have k1 := Subgroup.relIndex_inf_mul_relIndex (GaloisFixingSubgroupOfAlgebra M) (GaloisFixingSubgroupOfAlgebra N) (Ine P ⊓ GaloisFixingSubgroupOfAlgebra K)
  rw [inf_eq_left.2 (galoisFixingSubgroupOfAlgebra_le N M), inf_left_comm, inf_eq_left.2 (galoisFixingSubgroupOfAlgebra_le K N),
    ← a1, ← b1, t1, mul_comm] at k1
  exact (Nat.eq_of_mul_eq_mul_right p1 k1).symm

lemma val_p (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) (k : Fld) [NumberField k] :
    (placeUnderMaximalIdeal₃ k P).valuation k p = WithZero.exp (-((Gal k).relIndex (Ine P) : ℤ)) := by
  have := nf ⊥
  let N : IntermediateField (⊥ : Fld) Qb := IntermediateField.extendScalars (bot_le : ⊥ ≤ k)
  have : NumberField N := ‹NumberField k›
  have h1 := ram_idx (⊥ : Fld) N P
  have e0 : GaloisFixingSubgroupOfAlgebra (⊥ : Fld) = ⊤ := by rw [galoisFixingSubgroupOfAlgebra_eq_gal]; exact eq_top_iff.2 fun g _ => Gal_bot g
  rw [e0, inf_top_eq, show GaloisFixingSubgroupOfAlgebra N = Gal k from galoisFixingSubgroupOfAlgebra_eq_gal k] at h1
  have : (P.under (𝓞 N)).LiesOver (P.under (𝓞 (⊥ : Fld))) := ⟨by simp only [Ideal.under_under]⟩
  have : (P.under (𝓞 N)).IsMaximal := Ideal.IsMaximal.under _ P
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (P.under (𝓞 (⊥ : Fld))) _ (under_ne_bot ⊥ P)] at h1
  let w : HeightOneSpectrum (𝓞 N) := placeUnderMaximalIdeal₃ k P
  have : w.asIdeal.LiesOver (placeUnderMaximalIdeal₃ ⊥ P).asIdeal := ‹(P.under (𝓞 N)).LiesOver _›
  have p0 : (p : (⊥ : Fld)) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hv := HeightOneSpectrum.valuation_liesOver N (placeUnderMaximalIdeal₃ ⊥ P) w (p : (⊥ : Fld))
  have h2 := ord_bot hP Fact.out hp (Units.mk0 _ p0) rfl
  rw [ord, neg_eq_iff_eq_neg] at h2
  have h3 : (placeUnderMaximalIdeal₃ ⊥ P).valuation (⊥ : Fld) p = WithZero.exp (-1) := by
    rw [← h2, WithZero.exp_log (by simpa using p0)]; rfl
  change _ ^ (P.under (𝓞 (⊥ : Fld))).ramificationIdx' (P.under (𝓞 N)) = _ at hv
  rw [h1, h3, map_natCast, ← WithZero.exp_nsmul] at hv
  refine Eq.trans hv.symm ?_
  simp

lemma norm_of_val (hP : P.IsMaximal) (h : Ind j P) (k : Fld) [NumberField k] {y : k}
    (h1 : (placeUnderMaximalIdeal₃ k P).valuation k y = 1) : ‖j y‖ = 1 := by
  set v := placeUnderMaximalIdeal₃ k P
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := k) _ h1.le
  have hb : (b : 𝓞 k) ∉ v.asIdeal := b.2
  have ha : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := k), ← hab, map_mul, h1,
      (v.valuation_eq_one_iff_notMem (K := k)).2 hb, mul_one]
  have h2 := norm_unit h (x := algebraMap _ Zb a) ha
  have h3 := norm_unit h (x := algebraMap _ Zb (b : 𝓞 k)) hb
  have : (y : Qb) * (algebraMap _ Zb (b : 𝓞 k) : Zb) = (algebraMap _ Zb a : Zb) :=
    congrArg (fun x : k => (x : Qb)) hab
  rwa [← this, map_mul, norm_mul, h3, mul_one] at h2

lemma unif (hP : P.IsMaximal) (h : Ind j P) (k : Fld) [FiniteDimensional ℚ k] :
    ∃ ϖ ∈ k, ‖j ϖ‖ ^ (Gal k).relIndex (Ine P) = ‖(p : Qp p)‖ ∧
      ∀ y ∈ k, y ≠ 0 → ∃ n : ℤ, ‖j y‖ = ‖j ϖ‖ ^ n := by
  have := nf k
  obtain ⟨ϖ, hϖ⟩ := (placeUnderMaximalIdeal₃ k P).valuation_exists_uniformizer k
  have w0 : ϖ ≠ 0 := by rintro rfl; simp at hϖ; exact WithZero.exp_ne_zero hϖ.symm
  have key : ∀ (y : k) (n : ℤ), (placeUnderMaximalIdeal₃ k P).valuation k y = WithZero.exp (-n) →
      ‖j y‖ = ‖j ϖ‖ ^ n := fun y n hy => by
    have := norm_of_val hP h k (y := y / ϖ ^ n) (by
      rw [map_div₀, map_zpow₀, hy, hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_sub]; simp)
    have e : ((y / ϖ ^ n : k) : Qb) = (y : Qb) / (ϖ : Qb) ^ n :=
      (map_div₀ k.val _ _).trans (congrArg _ (map_zpow₀ k.val _ _))
    rwa [e, map_div₀, map_zpow₀, norm_div, norm_zpow,
      div_eq_one_iff_eq (zpow_ne_zero _ (by simpa using w0))] at this
  refine ⟨ϖ, ϖ.2, ?_, fun y hy y0 => 
    ⟨_, key ⟨y, hy⟩ (-WithZero.log ((placeUnderMaximalIdeal₃ k P).valuation k ⟨y, hy⟩)) ?_⟩⟩
  · simpa using (key p _ (val_p hP (Ind.mem h) k)).symm
  · rw [neg_neg, WithZero.exp_log]
    rw [Valuation.ne_zero_iff]; exact fun a => y0 (congrArg Subtype.val a)

lemma unif_loc (hP : P.IsMaximal) (h : Ind j P) (k : Fld) [FiniteDimensional ℚ k] :
    0 < (Gal k).relIndex (Ine P) ∧ ∃ π, IsUnif (IntermediateField.fixedField (localGaloisComap j k P)) π ∧
      ‖π‖ ^ (Gal k).relIndex (Ine P) = ‖(p : Qp p)‖ := by
  obtain ⟨ϖ, hk, h1, -⟩ := unif hP h k
  have e0 : (Gal k).relIndex (Ine P) ≠ 0 := fun e => normp_lt.ne (by rw [← h1, e, pow_zero])
  have lt : ‖j ϖ‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) e0).1 (h1 ▸ normp_lt)
  have pos : 0 < ‖j ϖ‖ := (norm_nonneg _).lt_of_ne fun e =>
    normp_pos.ne (by rw [← h1, ← e, zero_pow e0])
  refine ⟨Nat.pos_of_ne_zero e0, j ϖ, ⟨(IntermediateField.mem_fixedField_iff ..).2 fun γ hγ => ?_,
    norm_pos_iff.1 pos, lt, fun a ha a1 => ?_⟩, h1⟩
  · rw [← res_spec, mem_Gal.1 hγ.2 _ hk]
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨y, hy, e⟩ := dense j a (norm_pos_iff.2 a0)
  have hn : ‖j y‖ = ‖a‖ := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a) (y := -(a - j y))
      (by rw [norm_neg]; exact hy.ne')
    rw [norm_neg, max_eq_left hy.le] at this
    simpa using this
  have hK : j y ∈ IntermediateField.fixedField (localGaloisComap j k P) :=
    (e ▸ IntermediateField.adjoin_simple_le_iff.2 ha) (IntermediateField.mem_adjoin_simple_self _ _)
  have := fd_adjoin y
  obtain ⟨ϖ', -, h2, h3⟩ := unif hP h (k ⊔ ℚ⟮y⟯)
  have ei : (Gal (k ⊔ ℚ⟮y⟯)).relIndex (Ine P) = (Gal k).relIndex (Ine P) := by
    rw [← Subgroup.inf_relIndex_right, ← Subgroup.inf_relIndex_right (Gal k)]
    congr 1
    ext g
    refine ⟨fun c => ⟨Gal_sup_le_left c.1, c.2⟩, fun c => ⟨mem_Gal_sup.2 ⟨c.1, ?_⟩, c.2⟩⟩
    obtain ⟨γ, rfl⟩ := res_surj hP h (Ine_le_Dec P c.2)
    exact mem_Gal_adjoin.2 (j.injective ((res_spec ..).trans
      ((IntermediateField.mem_fixedField_iff ..).1 hK γ ((mem_localGaloisSubgroup_iff h).2 c.1))))
  rw [ei, ← h1, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) e0] at h2
  obtain ⟨n, h4⟩ := h3 y ((le_sup_right : _ ≤ k ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ y))
    (by rintro rfl; exact a0 (by simpa using hn.symm))
  rw [hn, h2] at h4
  rw [h4] at a1 ⊢
  have : 0 < n := (zpow_lt_one_iff_right_of_lt_one₀ pos lt).1 a1
  simpa using zpow_le_zpow_right_of_le_one₀ pos lt.le (show 1 ≤ n from this)

end LarsenPink
end
section

open scoped NumberField Pointwise TensorProduct Matrix IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace LarsenPink
variable {p : ℕ} [Fact p.Prime] {P : Ideal Zb} {j : Qb →+* Qp p} {m : ℕ}

lemma root_one {η : Qp p} {N : ℕ} (hN : N.Coprime p) (h : η ^ N = 1) (h1 : ‖η - 1‖ < 1) :
    η = 1 := by
  by_contra ne
  have h2 : ∑ i ∈ Finset.range N, η ^ i = 0 := by
    have := mul_geom_sum η N
    rw [h, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ne)
  have U := fun {a b : Qp p} (c : ‖a‖ < 1) (d : ‖b‖ < 1) =>
    (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt c d)
  have n1 : ‖η‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (cop_pos Fact.out hN).ne').1
    (by rw [← norm_pow, h, norm_one])
  have h3 : ∀ i : ℕ, ‖η ^ i - 1‖ < 1 := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      have := U (a := η * (η ^ i - 1)) (by rwa [norm_mul, n1, one_mul]) h1
      rwa [show η * (η ^ i - 1) + (η - 1) = η ^ (i + 1) - 1 by ring] at this
  have h4 : ∀ n : ℕ, ‖∑ i ∈ Finset.range n, η ^ i - n‖ < 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have := U ih (h3 n)
      rwa [show ∑ i ∈ Finset.range n, η ^ i - n + (η ^ n - 1) =
        ∑ i ∈ Finset.range (n + 1), η ^ i - (n + 1 : ℕ) by
          rw [Finset.sum_range_succ]; push_cast; ring] at this
  have h5 := h4 N
  rw [h2, zero_sub, norm_neg, ← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap',
    Padic.norm_natCast_eq_one_iff.2 hN.symm] at h5
  exact h5.false

lemma tame_gen (hP : P.IsMaximal) (h : Ind j P) {s : G} (hs : Gen P p s) {e : ℕ} (he : e.Coprime p)
    {g : Γ p} (hg : res j g = s ^ e) {π : Qp p} (hπ : ‖π‖ ^ e = ‖(p : Qp p)‖) (gπ : g π = π)
    (N : ℕ) (hN : N.Coprime p) (z : Qp p) (hz : z ^ N = π) : IsPrimitiveRoot (g z / z) N := by
  have hp : p.Prime := Fact.out
  have c := Nat.Coprime.mul_left he hN
  have c0 := cop_pos hp c
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb) c0
  have w0 : j w ≠ 0 := by simpa using root_ne hp c0 hw
  have h1 := ((hs.2 _ c w hw).pow c0 rfl).map_of_injective j.injective
  have h2 : g (j w) / j w = j ((s w / w) ^ e) := by
    rw [← res_spec, hg, pow_root hP hp (Ind.mem h) c hw hs.1, map_mul, mul_div_cancel_right₀ _ w0]
  have h3 : ‖z‖ = ‖j w‖ := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) c0.ne').1 (by
    rw [← norm_pow (j w), ← map_pow, hw, map_natCast, ← hπ, ← hz, norm_pow, ← pow_mul, mul_comm])
  have z0 : z ≠ 0 := fun a => w0 (norm_eq_zero.1 (by rw [← h3, a, norm_zero]))
  have h4 : ‖z / j w‖ = 1 := by rw [norm_div, h3, div_self (norm_ne_zero_iff.2 w0)]
  have h5 := norm_sub_lt_one_of_res_mem_inertia hP h (γ := g) (by rw [hg]; exact pow_mem hs.1 e) _ h4.le
  have g0 : g (j w) ≠ 0 := by simpa using w0
  have h6 : g z / z / (g (j w) / j w) = 1 := root_one hN (by
    rw [div_pow, h2, h1.pow_eq_one, div_pow, ← map_pow, hz, gπ, div_one,
      div_self (hz ▸ pow_ne_zero _ z0)]) (by
    rw [show g z / z / (g (j w) / j w) - 1 = (g (z / j w) - z / j w) / (z / j w) by
      rw [map_div₀]; field_simp, norm_div, h4, div_one]
    exact h5)
  rwa [(div_eq_one_iff_eq (div_ne_zero g0 w0)).1 h6, h2]

lemma fin_fld {ι : Type} [Finite ι] (x : ι → Qp p) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ i, x i ∈ E := by
  have : Finite (Set.range x) := Set.finite_range _
  exact ⟨IntermediateField.adjoin _ (Set.range x),
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x,
    fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

lemma def_fld (j : Qb →+* Qp p) {H : Subgroup (Γ p)} {ρ : LRep p m} (h : IsRepL H ρ) :
    ∃ E : PadicCoeffField p, FiniteDimensional ℚ_[p] E ∧ ∀ g ∈ H, ∀ a b, (ρ g).val a b ∈ E := by
  have : CompactSpace H := isCompact_iff_compactSpace.1 (H.isClosed_of_isOpen h.1).isCompact
  have : Countable Qb := Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ Qb).trans (by simp))
  have hc : Continuous fun g : H => (ρ g).val := h.2.2.domRestrict
  obtain ⟨y, h0, hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun y : Qb => {g : H | ∀ a b, (ρ g).val a b ∈ ℚ_[p]⟮j y⟯}) (fun y => by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      have hcl : IsClosed (ℚ_[p]⟮j y⟯ : Set (Qp p)) :=
        @Submodule.closed_of_finiteDimensional _ _ _ _ _ _ _ _ _ _ ℚ_[p]⟮j y⟯.toSubalgebra.toSubmodule
          (IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _))
      exact hcl.preimage (hc.matrix_elem a b)) (Set.eq_univ_of_forall fun g => by
      obtain ⟨E, fd, hE⟩ := fin_fld fun c : Fin m × Fin m => (ρ g).val c.1 c.2
      obtain ⟨y, rfl⟩ := cofinal j E
      exact Set.mem_iUnion.2 ⟨y, fun a b => hE (a, b)⟩)
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x : H => (fun g => x⁻¹ * g) ⁻¹' interior _)
    (fun x => isOpen_interior.preimage (by fun_prop))
    (fun g _ => Set.mem_iUnion.2 ⟨g * h0⁻¹, by simpa using hy⟩)
  obtain ⟨E, fd, hE⟩ := fin_fld fun c : T × Fin m × Fin m => (ρ c.1).val c.2.1 c.2.2
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (j y))
  refine ⟨E ⊔ ℚ_[p]⟮j y⟯, inferInstance, fun g hg a b => ?_⟩
  obtain ⟨x, hx, h1⟩ := Set.mem_iUnion₂.1 (hT (Set.mem_univ ⟨g, hg⟩))
  have h2 := interior_subset h1
  have e : ρ g = ρ x * ρ (x⁻¹ * ⟨g, hg⟩ : H) := by
    rw [← h.2.1 _ x.2 _ (Subtype.prop _)]; simp
  rw [e, Units.val_mul, Matrix.mul_apply]
  exact sum_mem fun c _ => mul_mem ((le_sup_left : E ≤ _) (hE (⟨x, hx⟩, a, c)))
    ((le_sup_right : _ ≤ E ⊔ _) (h2 c b))

lemma epsL_mul (a b : Γ p) : epsL (a * b) = epsL a * epsL b := by
  rw [epsL, epsL, epsL, ← map_mul, ← map_mul]; rfl

lemma rank_le {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p m} (γ τ τ' : Γ p) (i : ℤ) (e : τ' * γ = τ)
    (h : ∀ δ ∈ H', γ⁻¹ * δ * γ ∈ H ∧ ρ' δ = ρ (γ⁻¹ * δ * γ)) (h' : ∀ δ ∈ H, γ * δ * γ⁻¹ ∈ H') :
    Module.rank (Qp p) (HodgeTateSpace H ρ τ i) ≤ Module.rank (Qp p) (HodgeTateSpace H' ρ' τ' i) := by
  have M := fun a b : Γ p => tensorMap_comp₂ (p := p) (f := σCa a) (g := σCa b) (h := σCa (a * b)) (σC_mul a b)
  let f := (algClosureTensorMap (p := p) (σCa γ)).toLinearMap.compLeft (Fin m)
  have hf : ∀ x ∈ HodgeTateSpace H ρ τ i, f x ∈ HodgeTateSpace H' ρ' τ' i := fun x hx => ⟨fun δ hδ => by
    have h1 := congrArg f (hx.1 _ (h δ hδ).1)
    have e1 : epsL (γ⁻¹ * δ * γ) = epsL δ := by
      rw [epsL_mul, mul_comm, ← epsL_mul, mul_inv_cancel_left]
    rw [map_smul, e1] at h1
    rw [(h δ hδ).2]
    refine Eq.trans (congrArg _ (funext fun l => ?_)) h1
    change _ = algClosureTensorMap (σCa γ) _
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, AlgHom.commutes, ← M,
      ← mul_assoc, mul_inv_cancel, one_mul]
    exact Finset.sum_congr rfl fun c _ => congrArg _ (M _ _ _).symm, fun a ha l => by
    have h1 := congrArg (algClosureTensorMap (σCa γ)) (hx.2 (γ⁻¹ a) (fun δ hδ => by
      simpa using congrArg (γ⁻¹ : Γ p) (ha _ (h' δ hδ))) l)
    rw [map_smul, map_mul, ← e] at h1
    have e2 : algClosureTensorMap (σCa γ) ((1 : Qp p) ⊗ₜ ((γ⁻¹ a : Qp p) : ℂ_[p])) = 1 ⊗ₜ (a : ℂ_[p]) := by
      change _ ⊗ₜ σC γ _ = _
      rw [σC_coe]; simp
    rw [e2] at h1
    rw [AlgEquiv.mul_apply, ← AlgEquiv.mul_apply γ, mul_inv_cancel] at h1
    exact h1⟩
  refine LinearMap.rank_le_of_injective (f.restrict hf) fun x y hxy => Subtype.ext (funext fun l => ?_)
  have h1 := congrArg (algClosureTensorMap (σCa γ⁻¹)) (congrFun (congrArg Subtype.val hxy) l)
  change algClosureTensorMap _ (algClosureTensorMap _ _) = algClosureTensorMap _ (algClosureTensorMap _ _) at h1
  have h2 : ∀ t, algClosureTensorMap (p := p) (σCa (1 : Γ p)) t = t := fun t => by
    rw [show σCa (1 : Γ p) = AlgHom.id _ _ from AlgHom.ext σC_one]; simp [algClosureTensorMap]
  rwa [← M, ← M, inv_mul_cancel, h2, h2] at h1

end LarsenPink
end
section

open scoped NumberField Pointwise TensorProduct Matrix IntermediateField
open CharactersWithLocalConditions AutomorphyLiftingStatement PadicHodge

namespace LarsenPink
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

lemma finrank_conj {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p m} (γ : Γ p) (i : ℤ)
    (h : ∀ δ, δ ∈ H' ↔ γ⁻¹ * δ * γ ∈ H) (h' : ∀ δ ∈ H', ρ' δ = ρ (γ⁻¹ * δ * γ)) :
    Module.finrank (Qp p) (HodgeTateSpace H ρ γ i) = Module.finrank (Qp p) (HodgeTateSpace H' ρ' 1 i) := by
  have h2 : ∀ δ ∈ H, γ * δ * γ⁻¹ ∈ H' := fun δ a => (h _).2 (by simpa [mul_assoc] using a)
  refine congrArg Cardinal.toNat (le_antisymm
    (rank_le γ γ 1 i (one_mul _) (fun δ a => ⟨(h δ).1 a, h' δ a⟩) h2)
    (rank_le γ⁻¹ 1 γ i (mul_inv_cancel _) (fun δ a => ⟨?_, ?_⟩) fun δ a => ?_))
  · rw [inv_inv]; exact h2 δ a
  · rw [inv_inv, h' _ (h2 δ a)]; simp [mul_assoc]
  · rw [inv_inv]; exact (h δ).1 a

lemma lift_GL (E : PadicCoeffField p) (u : GL (Fin m) (Ol p)) (h : ∀ a b, (u.val a b : Qp p) ∈ E)
    (h' : ∀ a b, (u⁻¹.val a b : Qp p) ∈ E) : ∃ v : GL (Fin m) (OE E),
      Matrix.GeneralLinearGroup.map (OE E).val.toRingHom v =
        Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) u := by
  let A : Matrix (Fin m) (Fin m) (OE E) := fun a b => ⟨_, h a b, mem_padicClosureIntegers_iff_norm_le_one₂.1 (u.val a b).2⟩
  let B : Matrix (Fin m) (Fin m) (OE E) := fun a b => ⟨_, h' a b, mem_padicClosureIntegers_iff_norm_le_one₂.1 (u⁻¹.val a b).2⟩
  have inj : Function.Injective ((OE E).val.toRingHom.mapMatrix (m := Fin m)) :=
    Matrix.map_injective Subtype.val_injective
  have eA : (OE E).val.toRingHom.mapMatrix A = (algebraMap (Ol p) (Ql p)).mapMatrix u.val := rfl
  have eB : (OE E).val.toRingHom.mapMatrix B = (algebraMap (Ol p) (Ql p)).mapMatrix u⁻¹.val := rfl
  refine ⟨⟨A, B, inj ?_, inj ?_⟩, Units.ext eA⟩
  · rw [map_mul, eA, eB, ← map_mul, Units.mul_inv, map_one, map_one]
  · rw [map_mul, eA, eB, ← map_mul, Units.inv_mul, map_one, map_one]

theorem transport : Transport := by
  intro m hL l _ k P ρ e s fd hP hl hρ hc he ee hb hs hk μ μ' hμ hμ' c c0 cm hcc
  have hp : l.Prime := Fact.out
  rcases (show c = 1 ∨ 2 ≤ m by omega) with rfl | m2
  · simpa using hcc
  obtain ⟨j, hj⟩ := exists_ind hP hl
  obtain ⟨eH, fK⟩ := open_fix (isOpen_localGaloisSubgroup hj k)
  obtain ⟨e0, π, hπ, nπ⟩ := unif_loc hP hj k
  rw [← ee] at e0 nπ
  set K : PadicCoeffField l := IntermediateField.fixedField (localGaloisComap j k P)
  obtain ⟨E₀, f0, hE₀⟩ := def_fld j (isRepL hj hρ)
  let E : PadicCoeffField l := E₀ ⊔ IntermediateField.normalClosure ℚ_[l] K (Qp l)
  have ex : ∀ γ ∈ localGaloisComap j k P, ∃ v : GL (Fin m) (OE E),
      Matrix.GeneralLinearGroup.map (OE E).val.toRingHom v = localPullbackRep j ρ γ := fun γ hγ => by
    refine lift_GL E _ (fun a b => (le_sup_left : E₀ ≤ E) (hE₀ γ hγ a b)) fun a b => ?_
    have h1 : ρ 1 = 1 := by simpa using hρ.1 1 (one_mem _) 1 (one_mem _)
    have h2 : (ρ (res j γ))⁻¹ = ρ (res j γ⁻¹) := by
      rw [inv_eq_iff_mul_eq_one, ← hρ.1 _ hγ _ (inv_mem hγ : γ⁻¹ ∈ localGaloisComap j k P), ← map_mul,
        mul_inv_cancel, map_one, h1]
    rw [h2]
    exact (le_sup_left : E₀ ≤ E) (hE₀ _ (inv_mem hγ) a b)
  choose! τ hτ using ex
  obtain ⟨g, hg⟩ := res_surj hP hj (Ine_le_Dec P (pow_mem hs.1 e))
  have gH : g ∈ localGaloisComap j k P := (mem_localGaloisSubgroup_iff hj).2 (hg ▸ hk)
  have el : e < l := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' m2
    simp only [show n + 2 - 1 = n + 1 from rfl] at hb
    nlinarith [Nat.zero_le (n * e), Nat.zero_le (n * n * e)]
  have er : (τ g).val.map (integersToResidueClosure E) = (red ρ (s ^ e)).val := by
    ext a b
    refine congrArg (IsLocalRing.residue (Ol l)) (Subtype.ext ?_)
    have := congrArg (fun u : GL _ _ => u.val a b) (hτ g gH)
    rw [localPullbackRep, hg] at this
    exact this
  obtain ⟨r1, a1⟩ := hc.2 j hj
  refine hL l m (m - 1) e K E τ π g fK inferInstance (fun γ a ha => ?_) ?_ (fun γ i hi => ?_) hπ nπ hb
    (eH.symm ▸ gH) (norm_sub_lt_one_of_res_mem_inertia hP hj (hg ▸ pow_mem hs.1 e))
    (tame_gen hP hj hs ((Nat.coprime_of_lt_prime e0.ne' el hp).symm) hg nπ
      ((IntermediateField.mem_fixedField_iff ..).1 hπ.1 g gH)) μ μ' (er ▸ hμ) (er ▸ hμ') c c0 cm hcc
  · exact (le_sup_right : _ ≤ E) (AlgHom.fieldRange_le_normalClosure
      (γ.toAlgHom.comp K.val) ⟨⟨a, ha⟩, rfl⟩)
  · rw [eH]
    refine ⟨⟨r1.1, fun a ha b hb => ?_, r1.2.2.congr fun a ha => ?_⟩,
      adm_conj σB_mul 1 (fun δ a => ?_) a1⟩
    · simp only [hτ _ ha, hτ _ hb, hτ _ (mul_mem ha hb), r1.2.1 a ha b hb]
    · simp only [hτ _ ha]
    · simpa [a] using hτ _ a
  · have hj' := Ind.gal hj γ
    have rc := res_conj (j := j) (j' := (γ : Qp l →+* Qp l).comp j) (γ := γ) (fun _ => rfl)
    have hH : ∀ δ, δ ∈ localGaloisComap ((γ : Qp l →+* Qp l).comp j) k P ↔ γ⁻¹ * δ * γ ∈ localGaloisComap j k P :=
      fun δ => by rw [mem_localGaloisSubgroup_iff hj, mem_localGaloisSubgroup_iff hj', rc]
    rw [eH, finrank_conj γ i hH (ρ' := localPullbackRep ((γ : Qp l →+* Qp l).comp j) ρ) fun δ a => by
      simp only [hτ _ ((hH δ).1 a), localPullbackRep, rc], ← (he.2 _ hj').2 i, Multiset.count_ne_zero,
      Multiset.mem_map] at hi
    obtain ⟨a, -, rfl⟩ := hi
    have := a.2
    omega

end LarsenPink
end
