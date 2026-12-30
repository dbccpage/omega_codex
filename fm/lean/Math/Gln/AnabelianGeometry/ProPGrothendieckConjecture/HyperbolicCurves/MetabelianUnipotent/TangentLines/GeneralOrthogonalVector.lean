import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.LeastOrder
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Genericity.GenericDeterminant

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Polynomial Submodule
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
theorem exists_le_span_singleton_sup {S T : Submodule k Ω} (Ξ : Ω → Ω) [FiniteDimensional k S] (d : 3 ≤ Module.finrank k S)
    (h : ∀ ψ : Module.Dual k Ω, T ≤ ψ.ker → ∃ α β : Ω, ∀ ω ∈ S, algebraMap k Ω (ψ ω) = α * ω + β * Ξ ω) : ∃ G, S ≤ span k {G} ⊔ T := by
  by_contra! n
  obtain ⟨G, g1, g2⟩ := SetLike.not_le_iff_exists.1 (n 0)
  obtain ⟨ω, o1, o2⟩ := SetLike.not_le_iff_exists.1 (n G)
  obtain ⟨ψ, a1, a2⟩ := Submodule.exists_le_ker_of_notMem o2
  obtain ⟨φ, b1, b2⟩ := Submodule.exists_le_ker_of_notMem g2
  obtain ⟨α, β, e⟩ := h ψ (le_sup_right.trans a2)
  obtain ⟨α', β', e'⟩ := h φ (le_sup_right.trans b2)
  obtain ⟨x, x1, x0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := ψ.prod φ ∘ₗ S.subtype) (by simp; omega))
  have y := e x x.2
  have y' := e' x x.2
  rw [show ψ x = 0 from congrArg Prod.fst x1, map_zero] at y
  rw [show φ x = 0 from congrArg Prod.snd x1, map_zero] at y'
  have z : β' * α - β * α' = 0 := (mul_eq_zero.1 (by linear_combination β * y' - β' * y : _ * x.1 = 0)).resolve_right (by simpa using x0)
  have u := e G g1
  rw [show ψ G = 0 from a2 (mem_sup_left (mem_span_singleton_self G)), map_zero] at u
  obtain rfl : β = 0 := (mul_eq_zero.1 (by linear_combination β * e' G g1 - β' * u - G * z : β * algebraMap k Ω (φ G) = 0)).resolve_right (by simpa using b1)
  obtain rfl : α = 0 := (mul_eq_zero.1 (by linear_combination -u : α * G = 0)).resolve_right fun o => b1 (by rw [o, map_zero])
  exact a1 (by simpa using e ω o1)
theorem exists_linearIndependent_decomposition {n : ℕ} (a : Fin n → Ω) {G : Fin n → Ω} (li : LinearIndependent k G) : ∃ (m : ℕ) (f H : Fin m → Ω), LinearIndependent k f ∧ LinearIndependent k H ∧
    (∀ r, H r ∈ span k (Set.range G)) ∧ ∀ T : Ω →ₗ[k] Ω, ∑ r, f r * T (H r) = ∑ i, a i * T (G i) := by
  classical
  have : FiniteDimensional k (span k (Set.range a)) := .span_of_finite _ (Set.finite_range _)
  let b := Module.finBasis k (span k (Set.range a))
  let v : Fin n → span k (Set.range a) := fun i => ⟨a i, subset_span ⟨i, rfl⟩⟩
  refine ⟨_, fun r => b r, fun r => ∑ i, b.repr (v i) r • G i, b.linearIndependent.map' (Submodule.subtype _) (ker_subtype _), Fintype.linearIndependent_iff.2 fun c hc r => ?_,
    fun r => sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩), fun T => ?_⟩
  · simp only [Finset.smul_sum, smul_smul] at hc
    rw [Finset.sum_comm] at hc
    simp only [← Finset.sum_smul] at hc
    have z := Fintype.linearIndependent_iff.1 li _ hc
    obtain ⟨d, e⟩ := (mem_span_range_iff_exists_fun _).1 (b r).2
    have : b r = ∑ i, d i • v i := Subtype.ext (by simpa [v] using e.symm)
    have q := congrArg (b.constr k c) this
    rw [Module.Basis.constr_basis, map_sum] at q
    refine q.trans (Finset.sum_eq_zero fun i _ => ?_)
    rw [map_smul, Module.Basis.constr_apply_fintype, show ∑ x, b.equivFun (v i) x • c x = 0 from (Finset.sum_congr rfl fun x _ => mul_comm _ _).trans (z i), smul_zero]
  · simp only [map_sum, map_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg Subtype.val (b.sum_repr (v i))
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
    rw [show a i = _ from this.symm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by rw [mul_smul_comm, smul_mul_assoc]
theorem exists_linearIndependent_of_not_prime_pow {F : Type} [Field F] [Algebra F Ω] [IsAlgClosed Ω] {a : F} (ha : ∀ q : ℕ, q.Prime → ∀ b : F, b ^ q ≠ a) (n : ℕ) : ∃ φ : Fin n → Ω, LinearIndependent F φ := by
  obtain ⟨q, l, hq⟩ := Nat.exists_infinite_primes n
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F Ω a) hq.pos
  have i : IsIntegral F z := IsIntegral.of_pow hq.pos (hz ▸ isIntegral_algebraMap)
  exact ⟨_, (linearIndependent_pow (K := F) z).comp (Fin.castLE (l.trans (prime_le_natDegree_of_root_binomial hq (ha q hq) hz (minpoly.ne_zero i) (minpoly.aeval F z)))) (Fin.castLE_injective _)⟩
variable [CharZero k] [IsAlgClosed k] (d : Algebra.trdeg k Ω = 1) {D : Derivation k Ω Ω} {t : Ω} (dt : D t = 1)
include d dt
theorem chain_rule_general_point (f : Ω) : ∃ S : Set k, S.Finite ∧ ∀ (R : Type) [Field R] [Algebra k R] (β : Ω →ₐ[k] R) (δ : intDerivation R), (∀ c ∈ S, δ (algebraMap k R c) = 0) → δ (β f) = β (D f) * δ (β t) := by
  obtain ⟨Ψ, z, n⟩ := exists_aevalAeval_eq_zero_derivative_ne_zero d (transcendental_of_derivation_eq_one₂ dt) f
  obtain ⟨Θ, S, fS, e⟩ := derivation_aevalAeval_chain_rule Ψ
  refine ⟨S, fS, fun R _ _ β δ h => ?_⟩
  have e1 := e R δ (β t) (β f) h
  have e2 := congrArg β (e _ (D.restrictScalars ℤ) t f fun c _ => D.map_algebraMap c)
  have A : ∀ Φ : k[X][X], aevalAeval (β t) (β f) Φ = β (aevalAeval t f Φ) := fun Φ => by
    induction Φ using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a => simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_algHom_apply]
  simp only [A, z, map_zero, Derivation.restrictScalars_apply, dt, mul_one, map_add, map_mul] at e1 e2
  exact mul_left_cancel₀ ((map_ne_zero β).2 n) (by linear_combination δ (β t) * e2 - e1)
theorem exists_general_orthogonal_vector [Uncountable k] {n : ℕ} {L : IntermediateField k Ω} {G N φ : Fin n → Ω} (m : ∀ i, G i ∈ L ∧ N i ∈ L) (li : LinearIndependent L φ) {i j : Fin n} (Δ : G i * N j - G j * N i ≠ 0)
    {P : (Fin n → Ω) → Prop} (hP : ∀ v, P v ↔ ∃ α β : Ω, ∀ e, v e = α * G e + β * N e) : ∃ a : Fin n → Ω, (∀ v, P v → ∑ e, a e * v e = 0) ∧ (∀ v : Fin n → Ω, (∀ e, v e ∈ L) → ∑ e, a e * v e = 0 → P v) ∧
      ∀ θ : Ω →ₐ[k] Ω, ∑ e, a e * θ (G e) = 0 → ∑ e, a e * θ (D (G e)) = 0 → P (fun e => θ (G e)) ∧ P fun e => θ (D (G e)) := by
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  let M : Fin n → (Fin n → Ω) → Ω := fun e v => (G i * N j - G j * N i) * v e - (v i * N j - v j * N i) * G e - (G i * v j - G j * v i) * N e
  have M1 : ∀ v, P v ↔ ∀ e, M e v = 0 := fun v => (hP v).trans ⟨fun ⟨α, β, h⟩ e => by simp only [M, h]; ring,
    fun h => ⟨(v i * N j - v j * N i) / (G i * N j - G j * N i), (G i * v j - G j * v i) / (G i * N j - G j * N i), fun e => by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff Δ]; linear_combination h e⟩⟩
  choose S fS hS using chain_rule_general_point d dt
  obtain ⟨γ, fr⟩ := exists_derivationValuesFree (algebraMap k Ω) n _ ((((Set.finite_iUnion fun e => (fS (G e)).union (fS (D (G e)))).image (algebraMap k Ω)).union (Set.finite_range φ)).union ((Set.finite_range G).union (Set.finite_range N)))
  obtain ⟨a, ha⟩ : ∃ a : Fin n → Ω, ∀ v, ∑ e, a e * v e = ∑ e, algebraMap k Ω (γ e) * φ e * M e v :=
    ⟨fun x => ∑ e, algebraMap k Ω (γ e) * φ e * M e (Pi.single x 1), fun v => by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum]
      congr 2
      simp [M, sub_mul, Finset.sum_sub_distrib, Pi.single_apply]
      ring⟩
  choose δ d1 d2 using fun e => fr (Pi.single e 1)
  have dM : ∀ e x v, δ e (M x v) = M x fun y => δ e (v y) := fun e x v => by
    simp only [M, map_sub, Derivation.leibniz, fun y => d1 e (G y) (.inr (.inl ⟨y, rfl⟩)), fun y => d1 e (N y) (.inr (.inr ⟨y, rfl⟩)), smul_eq_mul]
    ring
  have sM : ∀ x v τ, M x (fun y => v y * τ) = M x v * τ := fun x v τ => by simp only [M]; ring
  have key : ∀ e (v v' : Fin n → Ω) τ, ∑ x, a x * v x = 0 → (∀ y, δ e (v y) = v' y * τ) → (∑ x, a x * v' x) * τ = 0 → M e v = 0 := fun e v v' τ z h z' => by
    have := congrArg (δ e) ((ha v).symm.trans z)
    rw [ha, Finset.sum_mul] at z'
    simp only [map_sum, Derivation.leibniz, dM, h, sM, smul_eq_mul, fun y => d1 e (φ y) (.inl (.inr ⟨y, rfl⟩)), fun y => show δ e (algebraMap k Ω (γ y)) = _ from d2 e y,
      Finset.sum_add_distrib, ← mul_assoc, z'] at this
    simpa [Pi.single_apply, li.ne_zero e] using this
  refine ⟨a, fun v h => by simp [ha, (M1 v).1 h], fun v h z => (M1 v).2 fun e => ?_, fun θ z z' => ?_⟩
  · have mm : ∀ e, M e v ∈ L := fun e => by
      have := fun e => (m e).1
      have := fun e => (m e).2
      refine sub_mem (sub_mem (mul_mem (sub_mem (mul_mem ?_ ?_) (mul_mem ?_ ?_)) ?_) (mul_mem (sub_mem (mul_mem ?_ ?_) (mul_mem ?_ ?_)) ?_)) (mul_mem (sub_mem (mul_mem ?_ ?_) (mul_mem ?_ ?_)) ?_) <;> apply_assumption
    have := congrArg Subtype.val (Fintype.linearIndependent_iff.1 li (fun e => ⟨_, mul_mem (L.algebraMap_mem (γ e)) (mm e)⟩)
      ((Finset.sum_congr rfl fun x _ => mul_right_comm _ _ _).trans ((ha v).symm.trans z)) e)
    refine (mul_eq_zero.1 this).resolve_left fun o => ?_
    simpa [o] using d2 e e
  have c1 := fun e y => hS (G y) Ω θ (δ e) fun c o => d1 e _ (.inl (.inl ⟨c, Set.mem_iUnion.2 ⟨y, .inl o⟩, rfl⟩))
  have c2 := fun e y => hS (D (G y)) Ω θ (δ e) fun c o => d1 e _ (.inl (.inl ⟨c, Set.mem_iUnion.2 ⟨y, .inr o⟩, rfl⟩))
  have p1 := fun e => key e _ _ _ z (c1 e) (by rw [z', zero_mul])
  refine ⟨(M1 _).2 p1, (M1 _).2 fun e => ?_⟩
  by_cases o : δ e (θ t) = 0
  · exact key e _ _ _ z' (c2 e) (by rw [o, mul_zero])
  · have := congrArg (δ e) (p1 e)
    simp only [dM, c1, sM, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_right o
end ProPGrothendieck.HyperbolicCurves
