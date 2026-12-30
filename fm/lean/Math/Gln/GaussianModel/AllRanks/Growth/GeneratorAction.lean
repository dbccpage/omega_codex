import Gln.GaussianModel.AllRanks.Growth.SimpleRootSublattices
import Gln.GaussianModel.AllRanks.ShtukaField.LatticeLinearDirections
import Gln.GaussianModel.AllRanks.ShtukaField.Refinements.Level
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

noncomputable section

namespace Grand.Growth
open Filter 𝔸 Matrix Far Finset Polynomial NumberField
variable {n N p : ℕ} {Θ Θ' M : Matrix (Fin n) (Fin n) ℤ} {g m : GL (Fin n) 𝔸}

theorem map_cast {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix (Fin n) (Fin n) ℤ) : (cast R M).map f = cast S M := by ext; simp

def Similar (p : ℕ) (Θ Θ' : Matrix (Fin n) (Fin n) ℤ) : Prop := ∃ M, M * Θ = Θ' * M ∧ ¬(p : ℤ) ∣ M.det

theorem Similar.transpose : Similar p Θ Θ' → Similar p Θ'ᵀ Θᵀ | ⟨M, e, u⟩ => ⟨Mᵀ, by rw [← transpose_mul, ← e, transpose_mul], by rwa [det_transpose]⟩

theorem Similar.symm (prime : p.Prime) : Similar p Θ Θ' → Similar p Θ' Θ
  | ⟨M, e, u⟩ => ⟨M.adjugate, smul_right_injective _ (r := M.det) (fun z => u (by simp [z])) (by
      have := congr(M.adjugate * $e.symm * M.adjugate)
      rwa [← mul_assoc, ← mul_assoc, adjugate_mul, mul_assoc _ M, mul_adjugate, mul_smul_one, smul_one_mul, smul_mul_assoc] at this),
    fun d => u ((Nat.prime_iff_prime_int.1 prime).dvd_of_dvd_pow (M.det_adjugate ▸ d))⟩

theorem exists_idempotent {a b : ℤ} (h : IsCoprime a b) : ∃ e : Zhat, e * e = e ∧ (a : Zhat) ∣ e ∧ (b : Zhat) ∣ 1 - e := by
  have : CompactSpace Zhat := isCompact_iff_compactSpace.1 isCompact_Zhat
  have c (d : Zhat) : IsClosed {x | d ∣ x} := by simpa [Set.range, Dvd.dvd, eq_comm] using (isCompact_range (continuous_const_mul d)).isClosed
  obtain ⟨u, v, h⟩ := h.intCast (R := Zhat)
  obtain ⟨e, m, idem⟩ := exists_idempotent_in_compact_subsemigroup continuous_mul_const {e : Zhat | (a : Zhat) ∣ e ∧ (b : Zhat) ∣ 1 - e}
    ⟨u * a, dvd_mul_left .., v, by linear_combination -h⟩ ((c _).inter ((c b).preimage (continuous_sub_left 1))).isCompact
    fun a x b y => ⟨x.1.mul_right _, by convert dvd_add x.2 (y.2.mul_left a) using 1; ring⟩
  exact ⟨e, idem, m⟩

theorem Similar.exists_refines (s : Similar p Θ Θ') (prime : p.Prime) (comm : M * Θ = Θ' * M) {j : ℕ} (dvd : M.det.natAbs ∣ p ^ j) (unit : ¬p ∣ N) :
    ∃ m : GL (Fin n) 𝔸, finiteGL m ∈ integralGL _ ∧ m.1 * cast 𝔸 Θ = cast 𝔸 Θ' * m.1 ∧ ∀ g', finiteGL g' ∈ integralGL _ → Refines N M (g' * m) g' := by
  obtain ⟨M', comm', u⟩ := s
  have irr := Nat.prime_iff_prime_int.1 prime
  obtain ⟨B, b⟩ := exists_real_eq (M := M) fun z => by simp [z, prime.ne_zero] at dvd
  obtain ⟨e, idem, ⟨f, d⟩, f', d'⟩ := exists_idempotent (a := M.det) (b := M'.det * N)
    ((irr.coprime_iff_not_dvd.2 (irr.not_dvd_mul u (mod_cast unit))).pow_left (m := j) |>.of_isCoprime_of_dvd_left (Int.natAbs_dvd.1 (mod_cast dvd)))
  obtain ⟨k, eq⟩ : ∃ k : GL (Fin n) Zhat, k.1 = e • cast _ M + (1 - e) • cast _ M' := by
    refine ⟨.mkOfMulEqOne _ ((e * f) • (cast _ M).adjugate + ((1 - e) * N * f') • (cast _ M').adjugate) ?_, rfl⟩
    simp only [add_mul, mul_add, smul_mul_smul_comm, mul_adjugate, det_cast]
    rw [Int.cast_mul, Int.cast_natCast] at d'
    generalize (M.det : Zhat) = x, (M'.det : Zhat) = y at *
    match_scalars
    · linear_combination 3 * idem - e * e * d - (1 - e) ^ 2 * d'
    · linear_combination -f * idem
    · linear_combination -N * f' * idem
  refine ⟨lat B k, by simp, ?_, fun _ m => ?_⟩
  · have x : (realGL (lat B k)).1 * cast ℝ Θ = cast ℝ Θ' * (realGL (lat B k)).1 := by
      rw [realGL_lat, show B.1 = cast ℝ M from b, ← map_mul, comm, map_mul]
    have y : k.1 * cast _ Θ = cast _ Θ' * k.1 := by simp only [eq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← map_mul, comm, comm']
    replace y : (finiteGL (lat B k)).1 * cast _ Θ = cast _ Θ' * (finiteGL (lat B k)).1 := by
      rw [lat, finiteGL_joinGL]; have := congr(Matrix.map $y Zhat.subtype); rwa [Matrix.map_mul, Matrix.map_mul, map_cast, map_cast] at this
    have ext {A A' : Matrix (Fin n) (Fin n) 𝔸} (a : A.map (RingHom.fst ..) = A'.map (RingHom.fst ..)) (b : A.map (RingHom.snd ..) = A'.map (RingHom.snd ..)) : A = A' :=
      Matrix.ext fun i j => Prod.ext (congrFun₂ a i j) (congrFun₂ b i j)
    apply ext <;> simp only [Matrix.map_mul, map_cast] <;> assumption
  obtain ⟨A, k', rfl⟩ := exists_lat m
  have one : (Ideal.Quotient.mk _ e : Res N) = 1 := (sub_eq_zero.1 (by simpa using congr((Ideal.Quotient.mk _ $d' : Res N)))).symm
  rw [lat_mul]; exact refines_lat (by simp [b]) (by simp [show Far.res N k.1 = M.map (↑) by ext; simp [Far.res, eq, one]])

variable (n) [HasField n]

theorem exists_generator : ∃ (θ : 𝓞 (Fld n)) (T : Matrix (Fin n) (Fin n) ℤ), cast ℚ T = mult n θ ∧ IntermediateField.adjoin ℚ {(θ : Fld n)} = ⊤ := by
  obtain ⟨x, top⟩ := Field.exists_primitive_element ℚ (Fld n)
  obtain ⟨⟨D, ne⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun y : Fin n × Fin n => mult n x y.1 y.2
  choose T h using fun i j => h (i, j)
  replace h : cast ℚ (of T) = mult n (D • x) := by rw [map_zsmul]; exact Matrix.ext h
  refine ⟨⟨D • x, (isIntegral_algHom_iff ((mult n).restrictScalars ℤ) (mult_injective n)).1 ?_⟩, _, h, top_unique (top.ge.trans (IntermediateField.adjoin_simple_le_iff.2 ?_))⟩
  · rw [AlgHom.restrictScalars_apply, ← h]; exact (Matrix.isIntegral (of T)).map (Algebra.ofId ℤ ℚ).mapMatrix
  · convert mul_mem (inv_mem (intCast_mem _ D)) (IntermediateField.mem_adjoin_simple_self ℚ (D • x)) using 1
    all_goals first | rfl | simp [nonZeroDivisors.ne_zero ne]

def gen : 𝓞 (Fld n) := (exists_generator n).choose
def genMat : Matrix (Fin n) (Fin n) ℤ := (exists_generator n).choose_spec.choose
theorem cast_genMat : cast ℚ (genMat n) = mult n (gen n) := (exists_generator n).choose_spec.choose_spec.1
theorem adjoin_gen : IntermediateField.adjoin ℚ {(gen n : Fld n)} = ⊤ := (exists_generator n).choose_spec.choose_spec.2
attribute [irreducible] gen genMat

def genPoly : ℤ[X] := minpoly ℤ (gen n : Fld n)

theorem map_genPoly : (genPoly n).map (algebraMap ℤ ℚ) = minpoly ℚ (gen n : Fld n) := (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (gen n).isIntegral_coe).symm
theorem natDegree_minpoly_gen : (minpoly ℚ (gen n : Fld n)).natDegree = fdeg n := (Field.primitive_element_iff_minpoly_natDegree_eq ..).1 (adjoin_gen n)
theorem monic_genPoly : (genPoly n).Monic := minpoly.monic (gen n).isIntegral_coe
theorem natDegree_genPoly : (genPoly n).natDegree = fdeg n := by rw [← natDegree_minpoly_gen, ← map_genPoly, (monic_genPoly n).natDegree_map]
theorem aeval_genPoly : aeval (gen n) (genPoly n) = 0 := (aeval_algebraMap_eq_zero_iff (Fld n) ..).1 (minpoly.aeval ..)

theorem linearIndependent_gen : LinearIndependent ℚ fun j : Fin (fdeg n) => (gen n : Fld n) ^ j.1 := by
  rw [← natDegree_minpoly_gen]; exact linearIndependent_pow _

theorem exists_genBound : ∃ C ≥ (1 : ℝ), ∀ j ≤ fdeg n, ∀ a b, |((genMat n ^ j) a b : ℝ)| ≤ C :=
  ((eventually_ge_atTop 1).and ((Set.finite_le_nat _).eventually_all.2 fun _ _ => eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_ge_atTop _)).exists

def genBound : ℝ := (exists_genBound n).choose
theorem one_le_genBound : 1 ≤ genBound n := (exists_genBound n).choose_spec.1

variable {n}

theorem le_genBound {j} (l : j ≤ fdeg n) (a b) : |cast ℝ (genMat n ^ j) a b| ≤ genBound n := (exists_genBound n).choose_spec.2 j l a b

theorem exists_aeval_gen (c : Fld n) : ∃ f : ℚ[X], aeval (gen n : Fld n) f = c := by
  rw [← AlgHom.mem_range, ← Algebra.adjoin_singleton_eq_range_aeval,
    ← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic _), adjoin_gen]; trivial

variable {ρ : 𝓞 (Fld n) →+* ZMod p}

theorem dvd_norm {c} (h : ρ c = 0) : p ∣ (Algebra.norm ℤ c).natAbs := by
  have := _root_.map_dvd ρ (Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (.span {c})))
  rwa [h, zero_dvd_iff, map_natCast, ZMod.natCast_eq_zero_iff, Ideal.absNorm_span_singleton] at this

theorem aeval_res (ρ : 𝓞 (Fld n) →+* ZMod p) (c) (f : ℤ[X]) : aeval (ρ c) f = ρ (aeval c f) := by simp [aeval_eq_sum_range]

def IsSimple (ρ : 𝓞 (Fld n) →+* ZMod p) : Prop := aeval (ρ (gen n)) (derivative (genPoly n)) ≠ 0

variable (n) in
theorem eventually_isSimple : ∀ᶠ p in atTop, ∀ ρ : 𝓞 (Fld n) →+* ZMod p, IsSimple ρ := by
  have ne := (Algebra.IsSeparable.isSeparable ℚ (gen n : Fld n)).aeval_derivative_ne_zero (minpoly.aeval ℚ (gen n : Fld n))
  rw [← map_genPoly, derivative_map, aeval_map_algebraMap, Ne, aeval_algebraMap_eq_zero_iff, ← Algebra.norm_eq_zero_iff (R := ℤ)] at ne
  exact (eventually_gt_atTop _).mono fun p big ρ z => big.not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 ne) (dvd_norm ((aeval_res ρ ..).symm.trans z)))

def HasAction (g : GL (Fin n) 𝔸) (Θ : Matrix (Fin n) (Fin n) ℤ) : Prop := g.1 * cast 𝔸 Θ = cast 𝔸 (genMat n) * g.1

theorem hasAction_iff : HasAction g Θ ↔ g.1 * (cast ℚ Θ).map (algebraMap ℚ 𝔸) = multIn n 𝔸 (gen n) * g.1 := by
  rw [multIn_eq, ← cast_genMat, map_cast, map_cast, HasAction]

theorem exists_hasAction (s : IsStable g) (int : finiteGL g ∈ integralGL _) : ∃ Θ, HasAction g Θ := by
  obtain ⟨k, e⟩ := int
  have h : (finiteGL g).1 * _ = _ * (finiteGL g).1 := s.map_mul_multAt (RingHom.snd ..) (gen n)
  rw [← Units.eq_inv_mul_iff_mul_eq, ← e, multIn_eq, ← cast_genMat, map_cast, ← map_cast Zhat.subtype] at h
  replace h := h.trans (show _ = (k⁻¹.1 * (cast _ (genMat n) * k.1)).map Zhat.subtype by rw [Matrix.map_mul, Matrix.map_mul]; rfl)
  choose Θ h using fun i j => (algebraMap_mem_Zhat (q := multAt g (gen n) i j)).1 (by rw [show algebraMap ℚ 𝔸f _ = _ from congrFun₂ h i j]; exact Subtype.prop _)
  exact ⟨of Θ, hasAction_iff.2 (by rw [show cast ℚ (of Θ) = multAt g (gen n) from Matrix.ext h, s.mul_multAt])⟩

namespace HasAction
variable (h : HasAction g Θ) {α : Fin n → 𝓞 (Fld n)}
include h

theorem isStable : IsStable g := fun c => by
  obtain ⟨f, rfl⟩ := exists_aeval_gen c
  refine ⟨aeval (cast ℚ Θ) f, ?_⟩
  change _ * (Algebra.ofId ℚ 𝔸).mapMatrix _ = _
  simp only [aeval_eq_sum_range, map_sum, map_smul, map_pow, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact sum_congr rfl fun j _ => congrArg _ (SemiconjBy.pow_right (hasAction_iff.1 h) j)

theorem multAt_gen : multAt g (gen n) = cast ℚ Θ := h.isStable.multAt_eq (hasAction_iff.1 h)

theorem real_eq : (realGL g).1 * cast ℝ Θ = cast ℝ (genMat n) * (realGL g).1 := by
  have := congrArg (Matrix.map · (RingHom.fst ..)) h
  simp only [Matrix.map_mul, map_cast] at this; exact this

theorem mul (e : m.1 * cast 𝔸 Θ' = cast 𝔸 Θ * m.1) : HasAction (g * m) Θ' := SemiconjBy.mul_left h e
theorem mul_inv (e : m.1 * cast 𝔸 Θ = cast 𝔸 Θ' * m.1) : HasAction (g * m⁻¹) Θ' := h.mul (SemiconjBy.units_inv_symm_left e)

theorem aeval_eq : aeval Θ (genPoly n) = 0 := cast_injective (R := ℚ) <| by
  rw [cast_aeval, ← h.multAt_gen, map_genPoly, aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]

theorem charpoly_eq : Θ.charpoly = genPoly n ^ frank n :=
  charpoly_eq_pow (minpoly.prime_of_isIntegrallyClosed (gen n).isIntegral_coe) (monic_genPoly n) h.aeval_eq ((congrArg _ (natDegree_genPoly n)).trans (fieldRank_mul_finrank n))

theorem abs_le {R R' : ℝ} (a : ∀ i j, |(realGL g).1 i j| ≤ R) (b : ∀ i j, |(realGL g).1⁻¹ i j| ≤ R') (i j) : |(Θ i j : ℝ)| ≤ n ^ 2 * genBound n * (R * R') := by
  have e : cast ℝ Θ = (realGL g).1⁻¹ * (cast ℝ (genMat n ^ 1) * (realGL g).1) := by rw [pow_one, ← h.real_eq, nonsing_inv_mul_cancel_left _ _ (realGL g).det_ne_zero.isUnit]
  exact congr(|$e i j|).trans_le ((abs_dotProduct_le (b i) fun k => abs_dotProduct_le (le_genBound (fieldDegree_pos n) k) (a · j)).trans_eq (by ring))

theorem mem_linearAt : intDir α ∈ linearAt g ↔ α ᵥ* cast _ Θ = gen n • α := by
  have key : α ᵥ* cast _ Θ = gen n • α ↔ (fun i => (α i : Fld n)) ᵥ* (multAt g (gen n)).map (↑) = (gen n : Fld n) • fun i => (α i : Fld n) := by
    simp [h.multAt_gen, funext_iff, vecMul, dotProduct, RingOfIntegers.ext_iff]; rfl
  rw [key, fieldEmb_mem_linearAt_iff]
  refine ⟨fun h => h _, fun e c => ?_⟩
  obtain ⟨f, rfl⟩ := exists_aeval_gen c
  have := vecMul_aeval e (f.map (algebraMap ℚ _))
  rw [aeval_map_algebraMap, eval_map_algebraMap] at this
  exact (congrArg _ (aeval_algHom_apply ((Algebra.ofId ℚ (Fld n)).mapMatrix.comp (multAt g)) (gen n : Fld n) f).symm).trans this

theorem vecMul_res (m : intDir α ∈ linearAt g) (ρ : 𝓞 (Fld n) →+* ZMod p) : (ρ ∘ α) ᵥ* cast _ Θ = ρ (gen n) • ρ ∘ α := funext fun i => by
  rw [← map_cast ρ, ← ρ.map_vecMul, h.mem_linearAt.1 m]; simp

theorem exists_lift [Fact p.Prime] (simple : IsSimple ρ) {a : Fin n → ZMod p} (e : a ᵥ* cast _ Θ = ρ (gen n) • a) : ∃ α, intDir α ∈ linearAt g ∧ ∀ i, ρ (α i) = a i := by
  obtain ⟨β, b⟩ := (ZMod.ringHom_surjective ρ).comp_left ((aeval (ρ (gen n)) (derivative (genPoly n)))⁻¹ • a)
  refine ⟨_, h.mem_linearAt.2 (vecMul_cofactor (aeval_genPoly n) h.aeval_eq β), fun i => ?_⟩
  have (q : (𝓞 (Fld n))[X]) : (aeval (cast (𝓞 (Fld n)) Θ) q).map ρ = aeval (cast (ZMod p) Θ) (q.map ρ) := by
    rw [← map_cast ρ]; exact map_aeval_eq_aeval_map (φ := ρ) (ψ := ρ.mapMatrix (m := Fin n)) (by ext; simp [algebraMap_matrix_apply, apply_ite ρ]) q (cast _ Θ)
  rw [ρ.map_vecMul, this, show ρ ∘ β = _ from b, smul_vecMul, vecMul_aeval e, eval_map_apply, eval_cofactor (aeval_genPoly n), ← aeval_res, inv_smul_smul₀ simple]

theorem linearIndependent {t : Fin n → ℤ} (ne : t ≠ 0) : LinearIndependent ℤ fun j : Fin (fdeg n) => Θᵀ ^ j.1 *ᵥ t := Fintype.linearIndependent_iff.2 fun c z => by
  refine Fintype.linearIndependent_iff.1 ((linearIndependent_gen n).restrict_scalars' ℤ) c (by_contra fun nz => ne ?_)
  simp only [← smul_mulVec, ← sum_mulVec, ← transpose_pow, ← transpose_smul, ← transpose_sum] at z
  have := (Ne.isUnit nz).map (multAt g)
  rw [show multAt g (∑ j, c j • (gen n : Fld n) ^ j.1) = cast ℚ (∑ j, c j • Θ ^ j.1) by simp only [map_sum, map_zsmul, map_pow, h.multAt_gen],
    isUnit_iff_isUnit_det, det_cast, ← det_transpose] at this
  exact eq_zero_of_mulVec_eq_zero (Int.cast_ne_zero.1 this.ne_zero) z

end HasAction
end Grand.Growth
