import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts Polynomial IntermediateField
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]
theorem exists_large_degree_derivation_eq_one (T : Finset ℂ_[p]) (D : ℕ) {S : Set (Qb p)} (f : S.Finite) : ∃ z : Qb p, (∀ P : (adjoin ℚ_[p] (T : Set ℂ_[p]))[X], P ≠ 0 → P.natDegree ≤ D → aeval (z : ℂ_[p]) P ≠ 0) ∧
    ∃ δ : intDerivation (Qb p), (∀ c ∈ S, δ c = 0) ∧ δ z = 1 := by
  obtain ⟨z, hz⟩ := (infinite_algebraic_of_large_degree p T D).nonempty
  have : Uncountable ℚ_[p] := Cardinal.aleph0_lt_mk_iff.1 (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_nontriviallyNormedField _))
  obtain ⟨v, hv⟩ := exists_derivationValuesFree (algebraMap ℚ_[p] (Qb p)) 1 _ (f.insert z)
  obtain ⟨δ, d1, d2⟩ := hv 1
  refine ⟨z + algebraMap _ _ (v 0), fun P n d e => hz (taylor (algebraMap _ _ (v 0)) P) (by simpa using n) (by simpa using d) ?_, δ, fun c m => d1 c (.inr m), by
    rw [map_add, d1 z (.inl rfl), zero_add]; exact d2 0⟩
  rw [taylor_apply, aeval_comp, ← e, map_add, aeval_X, aeval_C, PadicComplex.coe_eq, PadicComplex.coe_eq, map_add]
  rfl
theorem exists_place_large_degree_derivation {X : ClosedCurveField p} (hp : p ≠ 2) {t : X.Ω} {n : ℕ} {G : Fin n → X.Ω} (T : Finset ℂ_[p]) {B : Set (Qb p)} (ht : Transcendental (Qb p) t) (hB : B.Finite) (li : LinearIndependent (Qb p) G) :
    ∃ V ∈ X.PP t Bᶜ, (∀ i, G i ∈ V) ∧ (LinearIndependent (adjoin ℚ_[p] (T : Set ℂ_[p])) fun i => (X.ev V (G i) : ℂ_[p])) ∧ ∃ δ : intDerivation (Qb p), (∀ c ∈ B, δ c = 0) ∧ δ (X.ev V t) = 1 := by
  classical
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
  obtain ⟨z, hz, δ, d1, d2⟩ := exists_large_degree_derivation_eq_one T' (dgP N).natDegree (mem_cofinite.1 ev)
  obtain ⟨zB, hG, hb⟩ := not_not.1 fun h => zero_ne_one ((d1 z h).symm.trans d2)
  obtain ⟨V, v⟩ := (ne z).1
  have mG := fun i => ((valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (hG i V v)).1
  have mb := fun j => (valuation_eq_one_iff_mem_and_ev_ne_zero v.1).1 (hb j V v)
  have et : X.ev V t = z := v.2.2
  refine ⟨V, PP_mono (Set.singleton_subset_iff.2 zB) v, mG, Fintype.linearIndependent_iff.2 fun a ha j => by_contra fun o => ?_, δ, fun c m => d1 c fun h => h.1 m, et ▸ d2⟩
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

end ProPGrothendieck.HyperbolicCurves
