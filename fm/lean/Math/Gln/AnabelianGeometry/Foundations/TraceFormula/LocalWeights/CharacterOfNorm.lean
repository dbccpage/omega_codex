import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.TensorNorm
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE

theorem R0_prod_sum_teichmuller_pow {K : Type} [Field K] (C : CoordinateChart K) [Fact C.p.Prime] {σ : Type} {m j : ℕ} (Ψ : Fin m → AddChar (WittVector C.p (Cl K)) HR.Qb)
    (hΨ : ∀ v w, Ψ v ((C.p ^ j) • w) = 1) : R0 C (σ ⊕ Fin m) fun n x =>
      ∏ v, Ψ v (∑ i ∈ Finset.range (C.f * n), WittVector.teichmuller C.p (x (Sum.inr v) ^ C.p ^ i)) := by
  refine ⟨[⟨1, 1, 0, List.ofFn fun v => (Ψ v, MvPolynomial.X (Sum.inl (Sum.inr v))), one_mem (Subring.closure _), fun y hy => ?_⟩], fun n _ x _ => ?_⟩
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hy
    refine ⟨⟨j, hΨ v⟩, fun u => ?_⟩
    simp only [Fx, MvPolynomial.coeff_X]
    split_ifs
    · exact one_pow _
    · exact zero_pow (pow_ne_zero _ (Fact.out : C.p.Prime).ne_zero)
  · simp [Term.val, finsum_unique, List.prod_ofFn, -map_pow]

theorem aeval_pow_prime_pow_eq_one_of_pow_eq_zero {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (ZMod p) R] {E : (ZMod p)[X]} (h0 : E.coeff 0 = 1) {ε : R} {N : ℕ} (h : ε ^ N = 0) :
    aeval ε E ^ p ^ N = 1 := by
  rw [← map_pow, ← E.divX_mul_X_add, h0, add_pow_char_pow, mul_pow]
  simp [pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le h]

theorem localWeightCharacterOfNorm_of_premises : FreeVariableSumClosure → K1 → PointsAreDegreeOnePlaces → OnePlusRadicalCoordinates → TruncatedExponentialModP → WittCharacterProperty → FiniteRingCharacterChartFact := by
  intro hK _ hP hA hB hC ka K _ _ _ C _ S T hO hT R _ _ _ J Θ r b hJ hb
  have hp : C.p.Prime := Fact.out
  have : Finite ka := hO.2.2.1
  have := Fintype.ofFinite ka
  have hq : Fintype.card ka = C.p ^ C.f := by rw [← Nat.card_eq_fintype_card]; exact hO.2.1
  have hf : 1 ≤ C.f := Nat.pos_of_ne_zero fun h => by
    have := Fintype.one_lt_card (α := ka)
    simp [hq, h] at this
  have : CharP ka C.p := charP_of_card_eq_prime_pow hq
  let j : ka →+* Cl K := (algebraMap K (Cl K)).comp (algebraMap ka K)
  have : CharP (Cl K) C.p := charP_of_injective_ringHom j.injective _
  let _ := ZMod.algebra ka C.p
  let _ := ZMod.algebra (Cl K) C.p
  let _ : Algebra (ZMod C.p) R := ((algebraMap ka R).comp (algebraMap (ZMod C.p) ka)).toAlgebra
  obtain ⟨N, hN⟩ := id hJ
  obtain ⟨E, h0, h1, hE⟩ := hB C.p N
  obtain ⟨m, ε, hε, hW⟩ := hA (ZMod C.p) R J E hJ h0 h1
  have hn : ∀ v, ε v ^ N = 0 := fun v => by
    have := Ideal.pow_mem_pow (hε v) N
    rwa [hN] at this
  have hu : ∀ v, IsUnit (aeval (ε v) E) := fun v => IsUnit.of_pow_eq_one (aeval_pow_prime_pow_eq_one_of_pow_eq_zero h0 (hn v)) (pow_ne_zero _ hp.ne_zero)
  obtain ⟨hC1, hC2⟩ := hC C.p N (Cl K) HR.Qb
  choose Ψ hΨ hΨ1 using fun v => hC1 (Θ (hu v).unit) (by
    rw [← map_pow, show (hu v).unit ^ C.p ^ N = 1 from Units.ext (by simpa using aeval_pow_prime_pow_eq_one_of_pow_eq_zero h0 (hn v)), map_one])
  obtain ⟨d, fs, hfs⟩ := exists_mvPolynomial_eq_zero_iff_prod_aeval_tmul_eq j (algebraMap ka R) b ε E
  have kit := (hK ka K C S T hO hT).2
  have r1 := ((kit (Fin r ⊕ Fin m) (Fin d)).2.2.1 (fun i => MvPolynomial.map j (fs i)) fun i u => by
    simp only [Fx, MvPolynomial.coeff_map, mul_one, ← hq, ← map_pow, FiniteField.pow_card]).1
  refine ⟨_, (kit (Fin r) (Fin m)).2.2.2 _ ((kit _ Unit).1 _ _ r1 (R0_prod_sum_teichmuller_pow C Ψ hΨ)).2, fun X ι a s γ hX hs hγ => ?_⟩
  have := hX.1
  have hx : ∀ u, Fx C X.n ((cv X ι ∘ a) u) := fun u => ((hP ka K C S T hO hT).2.2 X ι hX).1.le ⟨a u, rfl⟩
  obtain ⟨z, hz, hzu⟩ := hW (Cl K) _ (tensorAgreementIdempotent_mul_sum_mem_baseChange j (algebraMap ka R) J (cv X ι ∘ a) hb)
  have hzf : ∀ v, Fx C X.n (z v) := congrFun (hzu _ (prod_aeval_pow_tmul_eq_one_add_idempotent_mul hq j _ hx hz))
  simp only [Pi.mul_apply, hfs, Sum.elim_inr]
  rw [finsum_eq_single _ z fun z' hz' => by rw [if_neg fun h => hz' (hzu z' h), zero_mul, finsum_zero], finsum_eq_if, if_pos hzf, if_pos hz, one_mul]
  choose t ht using fun v => hC2 (z v) _ (hzf v)
  have hj : j = ((ι : X.L →+* Cl K).comp (algebraMap X.kb X.L)).comp (algebraMap ka X.kb) := RingHom.ext fun c => by
    simp [j, hX.2.2.2.2.1]
  rw [hj] at hz
  have h2 := prod_prod_aeval_pow_tmul_eq_one_tmul hq hf _ (s : X.kb →ₐ[ka] X.kb) (fun c => by rw [← hO.2.1]; exact hs c) hγ hz
  have hn1 : 1 ≤ C.f * X.n := Nat.mul_pos hf (hX.2.2.2.1 ▸ Module.finrank_pos)
  rw [Finset.prod_congr rfl fun v _ => hE (Cl K) R (ε v) (z v) _ N (t v) (hn v) (aeval_pow_prime_pow_eq_one_of_pow_eq_zero h0 (hn v)) hn1 (hzf v) (ht v)] at h2
  have h3 : ∏ v, (hu v).unit ^ t v = γ := Units.ext (Algebra.TensorProduct.includeRight_injective (R := ZMod C.p) (A := Cl K) (algebraMap (ZMod C.p) (Cl K)).injective (by
    rw [Units.coe_prod, map_prod]; exact h2))
  rw [← h3, map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨w, hw⟩ := ht v
  rw [eq_add_of_sub_eq hw, AddChar.map_add_eq_mul, ← Nat.cast_pow, ← nsmul_eq_mul, hΨ, one_mul, ← nsmul_one, AddChar.map_nsmul_eq_pow, hΨ1, map_pow]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
