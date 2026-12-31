import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SpecializationOfRank.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.BoundedFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.Evaluation

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts Polynomial IntermediateField
open scoped Matrix

theorem prime_le_natDegree_of_root_binomial {F L : Type} [Field F] [Field L] [Algebra F L] {q : ℕ} (hq : q.Prime) {a : F} (ha : ∀ b : F, b ^ q ≠ a) {z : L} (hz : z ^ q = algebraMap F L a)
    {P : F[X]} (n : P ≠ 0) (h : aeval z P = 0) : q ≤ P.natDegree := by
  have e := minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hq ha) (x := z) (by simp [hz]) (monic_X_pow_sub_C a hq.ne_zero)
  have := natDegree_le_of_dvd (minpoly.dvd F z h) n
  rwa [← e, natDegree_X_pow_sub_C] at this

theorem not_pow_in_finitely_generated_extension (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    ∃ d : ℕ, ∀ q : ℕ, q.Prime → d < q → ∀ a : k, (∀ b : k, b ^ q ≠ a) → ∀ b : K, b ^ q ≠ algebraMap k K a := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k K
  have := hs.isAlgebraic_field
  have : Algebra.EssFiniteType (adjoin k (Set.range ((↑) : s → K))) K := .of_comp k _ _
  have : Module.Finite (adjoin k (Set.range ((↑) : s → K))) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine ⟨Module.finrank (adjoin k (Set.range ((↑) : s → K))) K, fun q hq l a ha b hb => ?_⟩
  have h1 : ∀ c : adjoin k (Set.range ((↑) : s → K)), c ^ q ≠ algebraMap k _ a := fun c hc => by
    obtain ⟨c, rfl⟩ := hs.1.aevalEquivField.surjective c
    rw [← map_pow, ← hs.1.aevalEquivField.commutes, hs.1.aevalEquivField.injective.eq_iff, IsScalarTower.algebraMap_apply k (MvPolynomial s k)] at hc
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := MvPolynomial s k) hq.pos (hc ▸ isIntegral_algebraMap)
    rw [← map_pow, (IsFractionRing.injective _ _).eq_iff] at hc
    exact ha (MvPolynomial.aeval (0 : s → k) y) (by rw [← map_pow, hc]; simp)
  exact absurd ((prime_le_natDegree_of_root_binomial hq h1 (z := b) (by rw [hb]; rfl) (minpoly.ne_zero (Algebra.IsIntegral.isIntegral b)) (minpoly.aeval _ _)).trans (minpoly.natDegree_le b)) (not_le.2 l)

theorem infinite_algebraic_of_large_degree (p : ℕ) [Fact p.Prime] (T : Finset ℂ_[p]) (D : ℕ) :
    {z : Qb p | ∀ P : (adjoin ℚ_[p] (T : Set ℂ_[p]))[X], P ≠ 0 → P.natDegree ≤ D → aeval (z : ℂ_[p]) P ≠ 0}.Infinite := by
  have : Algebra.EssFiniteType ℚ_[p] (adjoin ℚ_[p] (T : Set ℂ_[p])) := essFiniteType_iff.2 ⟨T, rfl⟩
  obtain ⟨d, hd⟩ := not_pow_in_finitely_generated_extension ℚ_[p] (adjoin ℚ_[p] (T : Set ℂ_[p]))
  obtain ⟨q, l, hq⟩ := Nat.exists_infinite_primes (max d D + 1)
  choose z hz using fun m : ℕ => IsAlgClosed.exists_pow_nat_eq ((p : Qb p) ^ (1 + q * m)) hq.pos
  refine Set.infinite_of_injective_forall_mem (f := z) (fun m m' e => ?_) fun m P n dg h => ?_
  · have := (hz m).symm.trans (e ▸ hz m')
    have := Nat.pow_right_injective (Fact.out : p.Prime).two_le (show p ^ (1 + q * m) = p ^ (1 + q * m') by exact_mod_cast this)
    exact Nat.eq_of_mul_eq_mul_left hq.pos (by omega)
  · have h1 := hd q hq (by omega) ((p : ℚ_[p]) ^ (1 + q * m)) fun b hb => by
      have := congrArg Padic.valuation hb
      rw [Padic.valuation_pow, Padic.valuation_pow, Padic.valuation_p] at this
      have : (q : ℤ) ∣ 1 := ⟨b.valuation - m, by push_cast at this; linear_combination -this⟩
      exact hq.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)
    have := prime_le_natDegree_of_root_binomial hq h1 (z := (z m : ℂ_[p])) (by rw [PadicComplex.coe_eq, ← map_pow, hz]; simp) n h
    omega

theorem exists_common_denominator_adjoin {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω] [Fintype ι] {t : Ω} (ht : Transcendental k t) (r : ι → k⟮t⟯) :
    ∃ d : k[X], d ≠ 0 ∧ ∃ N : ι → k[X], ∀ i, aeval t d * (r i).1 = aeval t (N i) := by
  have h : ∀ i, ∃ u v : k[X], v ≠ 0 ∧ aeval t v * (r i).1 = aeval t u := fun i => by
    obtain ⟨u, v, e⟩ := (mem_adjoin_simple_iff k _).1 (r i).2
    by_cases z : v = 0
    · exact ⟨0, 1, one_ne_zero, by simp [e, z]⟩
    · exact ⟨u, v, z, by rw [e, mul_div_cancel₀ _ fun o => ht ⟨v, z, o⟩]⟩
  choose u v n e using h
  choose w hw using fun i => Finset.dvd_prod_of_mem v (Finset.mem_univ i)
  exact ⟨∏ i, v i, Finset.prod_ne_zero_iff.2 fun i _ => n i, fun i => w i * u i, fun i => by rw [hw i, map_mul, map_mul, ← e i]; ring⟩

theorem exists_mul_matrix_without_denominators {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} (ht : Transcendental k t) [Algebra.IsAlgebraic k⟮t⟯ Ω] {n : ℕ} (G : Fin n → Ω) :
    ∃ (m : ℕ) (b : Fin (m + 1) → Ω) (d : k[X]) (N : Fin n → Matrix (Fin (m + 1)) (Fin (m + 1)) k[X]), d ≠ 0 ∧ (∀ j, b j ≠ 0) ∧
      (∀ v : Fin (m + 1) → k[X], ∑ j, aeval t (v j) * b j = 0 → v = 0) ∧ ∀ i j, aeval t d * (G i * b j) = ∑ l, aeval t (N i l j) * b l := by
  have : FiniteDimensional k⟮t⟯ (adjoin k⟮t⟯ (Set.range G)) := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := k⟮t⟯) (M := adjoin k⟮t⟯ (Set.range G))).ne'
  let b := Module.finBasisOfFinrankEq _ _ hm
  let g : Fin n → adjoin k⟮t⟯ (Set.range G) := fun i => ⟨G i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  obtain ⟨d, n0, N, hN⟩ := exists_common_denominator_adjoin ht fun x : Fin n × Fin (m + 1) × Fin (m + 1) => b.repr (g x.1 * b x.2.2) x.2.1
  refine ⟨m, fun j => b j, d, fun i => .of fun l j => N (i, l, j), n0, fun j o => b.ne_zero j (Subtype.ext o), fun v hv => funext fun j => ?_, fun i j => ?_⟩
  · have h := Fintype.linearIndependent_iff.1 b.linearIndependent (fun j => aeval (AdjoinSimple.gen k t) (v j)) (Subtype.ext (by
      rw [IntermediateField.coe_sum]
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hv
      rw [← AdjoinSimple.coe_aeval_gen_apply k t]; rfl)) j
    by_contra o
    exact ht ⟨v j, o, by rw [← AdjoinSimple.coe_aeval_gen_apply, h]; rfl⟩
  · have h := congrArg Subtype.val (b.sum_repr (g i * b j))
    rw [IntermediateField.coe_sum] at h
    rw [show G i * (b j : Ω) = _ from h.symm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = aeval t (N (i, l, j)) * _
    rw [← hN, mul_assoc]; rfl

def dgP {k ι : Type} [Field k] [Fintype ι] [DecidableEq ι] {n : ℕ} (N : Fin n → Matrix ι ι k[X]) : (MvPolynomial (Fin n) k)[X] :=
  Matrix.det (.of fun l j => ∑ i, C (MvPolynomial.X i) * (N i l j).map (algebraMap _ _))
theorem map_genericDeterminant_eq_det {k ι R : Type} [Field k] [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra k R] {n : ℕ} (N : Fin n → Matrix ι ι k[X]) (a : Fin n → R) :
    (dgP N).map (MvPolynomial.aeval a : _ →ₐ[k] R).toRingHom = Matrix.det (.of fun l j => ∑ i, C (a i) * (N i l j).map (algebraMap _ _)) := by
  rw [dgP, ← coe_mapRingHom, RingHom.map_det]
  congr 1
  ext1 l j
  have : ((MvPolynomial.aeval a : _ →ₐ[k] R) : MvPolynomial (Fin n) k →+* R).comp MvPolynomial.C = algebraMap k R := RingHom.ext fun x => by simp
  simp [Polynomial.map_sum, Polynomial.map_map, this]

theorem map_aeval_ne_zero_descends {k L : Type} [Field k] [IsAlgClosed k] [Uncountable k] [Field L] [Algebra k L] {n : ℕ} (P : (MvPolynomial (Fin n) k)[X])
    (h : ∀ a : Fin n → k, a ≠ 0 → P.map (MvPolynomial.aeval a : _ →ₐ[k] k).toRingHom ≠ 0) (a : Fin n → L) (j : Fin n) (o : a j ≠ 0) : P.map (MvPolynomial.aeval a : _ →ₐ[k] L).toRingHom ≠ 0 := by
  intro z
  obtain ⟨φ⟩ := countableConstantsSpecialise_holds k L (insert (a j)⁻¹ (Set.range a)) ((Set.finite_range a).insert _).countable
  let a' : Fin n → Algebra.adjoin k (insert (a j)⁻¹ (Set.range a)) := fun i => ⟨a i, Algebra.subset_adjoin (.inr ⟨i, rfl⟩)⟩
  refine h (fun i => φ (a' i)) (fun e => ?_) (Polynomial.ext fun i => ?_)
  · have : a' j * ⟨(a j)⁻¹, Algebra.subset_adjoin (.inl rfl)⟩ = 1 := Subtype.ext (mul_inv_cancel₀ o)
    have := congrArg φ this
    rw [map_mul, show φ (a' j) = 0 from congrFun e j, zero_mul, map_one] at this
    exact zero_ne_one this
  · have e := congrArg (coeff · i) z
    simp only [coeff_map, coeff_zero, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at e ⊢
    have : MvPolynomial.aeval a' (P.coeff i) = 0 := Subtype.ext (by
      rw [← Subalgebra.val_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]; exact e)
    rw [← MvPolynomial.comp_aeval, AlgHom.comp_apply, this, map_zero]

theorem placesOfLargeDegree_holds : PlacesOfLargeDegree := by
  classical
  intro p _ X hp t B n G T ht hB li
  obtain ⟨-, ne, fin⟩ := (ev_holds₂ p X hp).2 t ht
  have : Algebra.IsAlgebraic (Qb p)⟮t⟯ X.Ω := isAlgebraic_of_trdeg_eq_one_of_trdeg_ne_zero X.dim _ (trdeg_ne_zero_iff.2 ⟨⟨⟨t, mem_adjoin_simple_self _ t⟩, fun h => ht (IntermediateField.isAlgebraic_iff.1 h)⟩⟩)
  have : Uncountable (Qb p) := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℚ_[p] _))
  obtain ⟨m, b, d, N, d0, b0, bi, hN⟩ := exists_mul_matrix_without_denominators ht G
  have nz := map_aeval_ne_zero_descends (L := ℂ_[p]) (dgP N) fun a a0 z => by
    rw [map_genericDeterminant_eq_det] at z
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 z
    have e : aeval t d * ((∑ i, a i • G i) * ∑ j, aeval t (v j) * b j) = ∑ l, aeval t (∑ j, (∑ i, C (a i) * N i l j) * v j) * b l := by
      have : ∀ i j, aeval t d * (a i • G i * (aeval t (v j) * b j)) = ∑ l, algebraMap _ _ (a i) * aeval t (N i l j) * aeval t (v j) * b l := fun i j => by
        rw [show aeval t d * (a i • G i * (aeval t (v j) * b j)) = algebraMap _ _ (a i) * aeval t (v j) * (aeval t d * (G i * b j)) by rw [Algebra.smul_def]; ring, hN, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by ring
      simp only [Finset.sum_mul, Finset.mul_sum, this, map_sum, map_mul, aeval_C]
      exact (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm
    have e2 : ∀ l, ∑ j, (∑ i, C (a i) * N i l j) * v j = 0 := fun l => by simpa [Matrix.mulVec, dotProduct] using congrFun hv l
    simp only [e2, map_zero, zero_mul, Finset.sum_const_zero, mul_eq_zero] at e
    rcases e with e | e | e
    · exact ht ⟨d, d0, e⟩
    · exact a0 (funext (Fintype.linearIndependent_iff.1 li a e))
    · exact v0 (bi v e)
  let T' : Finset ℂ_[p] := T ∪ ((dgP N).coeffs.biUnion MvPolynomial.coeffs).image (algebraMap (Qb p) ℂ_[p])
  have ev : ∀ᶠ z in cofinite, z ∉ B ∧ (∀ i, ∀ V ∈ X.PP t {z}, V.valuation (G i) = 1) ∧ ∀ j, ∀ V ∈ X.PP t {z}, V.valuation (b j) = 1 :=
    hB.eventually_cofinite_notMem.and ((eventually_all.2 fun i => fin _ (li.ne_zero i)).and (eventually_all.2 fun j => fin _ (b0 j)))
  refine ((infinite_algebraic_of_large_degree p T' (dgP N).natDegree).sdiff ev).mono ?_
  rintro z ⟨hz, h⟩
  obtain ⟨zB, hG, hb⟩ := not_not.1 h
  obtain ⟨V, v⟩ := (ne z).1
  have mG := fun i => ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (hG i V v)).1
  have mb := fun j => (valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (hb j V v)
  have et : X.ev V t = z := v.2.2
  refine ⟨⟨V, PP_mono (Set.singleton_subset_iff.2 zB) v⟩, ⟨mG, Fintype.linearIndependent_iff.2 fun a ha j => by_contra fun o => ?_⟩, et⟩
  have n0 := nz (fun i => a i) j fun e => o (Subtype.ext e)
  obtain ⟨P, e⟩ : (dgP N).map (MvPolynomial.aeval (fun i => (a i : ℂ_[p])) : _ →ₐ[Qb p] ℂ_[p]).toRingHom ∈ lifts (algebraMap (adjoin ℚ_[p] (T' : Set ℂ_[p])) ℂ_[p]) := by
    refine (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨MvPolynomial.aeval (fun i => (a i : ℂ_[p])) ((dgP N).coeff i), ?_⟩, by rw [coeff_map]; rfl⟩
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    refine sum_mem fun s hs => mul_mem (subset_adjoin _ _ ?_) (prod_mem fun i _ => pow_mem (adjoin.mono _ _ _ (Finset.coe_subset.2 Finset.subset_union_left) (a i).2) _)
    have s0 := MvPolynomial.mem_support_iff.1 hs
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2 ⟨_, coeff_mem_coeffs (fun o => s0 (by rw [o]; rfl)), MvPolynomial.coeff_mem_coeffs _ s0⟩))
  rw [coe_mapRingHom] at e
  refine hz P (fun o => n0 (by rw [← e, o, Polynomial.map_zero])) ?_ ?_
  · rw [← natDegree_map_eq_of_injective (algebraMap _ ℂ_[p]).injective, e]
    exact natDegree_map_le
  · rw [← eval_map_algebraMap, e, map_genericDeterminant_eq_det, ← coe_evalRingHom, RingHom.map_det]
    refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun j => algebraMap _ _ (X.ev V (b j)), fun o => (mb 0).2 ((map_eq_zero _).1 (congrFun o 0)), funext fun j => ?_⟩
    have r : ∀ i, d.eval z * (X.ev V (G i) * X.ev V (b j)) = ∑ l, (N i l j).eval z * X.ev V (b l) := fun i => by
      have := congrArg (X.ev V) (hN i j)
      rw [place_ev_mul v.1 (aeval_mem_and_ev_aeval v.1 v.2.1 _).1 (mul_mem (mG i) (mb j).1), place_ev_mul v.1 (mG i) (mb j).1, (aeval_mem_and_ev_aeval v.1 v.2.1 _).2,
        place_ev_sum v.1 _ _ fun l _ => mul_mem (aeval_mem_and_ev_aeval v.1 v.2.1 _).1 (mb l).1, et] at this
      rw [this]
      exact Finset.sum_congr rfl fun l _ => by rw [place_ev_mul v.1 (aeval_mem_and_ev_aeval v.1 v.2.1 _).1 (mb l).1, (aeval_mem_and_ev_aeval v.1 v.2.1 _).2, et]
    have ha' : ∑ i, (a i : ℂ_[p]) * algebraMap _ _ (X.ev V (G i)) = 0 := ha
    have f : ∑ l, algebraMap (Qb p) ℂ_[p] (X.ev V (b l)) * ∑ i, (a i : ℂ_[p]) * algebraMap _ _ ((N i l j).eval z) =
        algebraMap _ _ (d.eval z * X.ev V (b j)) * ∑ i, (a i : ℂ_[p]) * algebraMap _ _ (X.ev V (G i)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := congrArg (fun x => (a i : ℂ_[p]) * algebraMap (Qb p) ℂ_[p] x) (r i)
      simp only [map_mul, map_sum, Finset.mul_sum] at this ⊢
      refine ((Finset.sum_congr rfl fun l _ => ?_).trans this.symm).trans ?_ <;> ring
    rw [ha', mul_zero] at f
    rw [Pi.zero_apply, ← f]
    simp [Matrix.vecMul, dotProduct, eval_finsetSum, PadicComplex.coe_eq, aeval_algebraMap_apply]

theorem placesOfLargeDegree_of (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers) : ProPGrothendieck.HyperbolicCurves.PlacesOfLargeDegree :=
  (fun _ => placesOfLargeDegree_holds) hP
end ProPGrothendieck.HyperbolicCurves
