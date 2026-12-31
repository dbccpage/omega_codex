import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.EigenformStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k}

theorem tmul_inj : Function.Injective fun a : Ad k => a ⊗ₜ[k] (1 : B) :=
  Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := Ad k) (B := B)
    (algebraMap k B).injective

theorem similitude_one_iff {x : UnitaryTraceComparison.FiniteAdelicUnits k B} {ν : (RationalFiniteAdeles k)ˣ} :
    Sim C 1 x ν ↔ dag B (adc C) x.val * x.val = ((ν : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) := by
  simp [Sim, ← Algebra.TensorProduct.one_def]

theorem dag_tmul_one (a : Ad k) : dag B (adc C) (a ⊗ₜ[k] (1 : B)) = C.c a ⊗ₜ[k] (1 : B) := by
  rw [dagger_tmul₂, star_one]; rfl

def nuQ (g : UnitarySimilitudeGroupType B C) : (RationalFiniteAdeles k)ˣ := (show ∃ ν, Sim C 1 g.1 ν from g.2).choose
theorem adjoint_mul_self_eq_similitudeFactor (g : UnitarySimilitudeGroupType B C) :
    dag B (adc C) g.1.val * g.1.val = ((nuQ g : RationalFiniteAdeles k) : Ad k) ⊗ₜ[k] (1 : B) :=
  similitude_one_iff.1 (show ∃ ν, Sim C 1 g.1 ν from g.2).choose_spec

theorem similitudeFactor_eq_of_adjoint_mul_self {g : UnitarySimilitudeGroupType B C} {a : Ad k} (h : dag B (adc C) g.1.val * g.1.val = a ⊗ₜ[k] (1 : B)) :
    ((nuQ g : RationalFiniteAdeles k) : Ad k) = a := tmul_inj ((adjoint_mul_self_eq_similitudeFactor g).symm.trans h)

theorem rationalSimilitudeFactor_mul (g h : UnitarySimilitudeGroupType B C) : nuQ (g * h) = nuQ g * nuQ h := by
  refine Units.ext (Subtype.ext (similitudeFactor_eq_of_adjoint_mul_self ?_))
  change dag B (adc C) (g.1.val * h.1.val) * (g.1.val * h.1.val) = _
  rw [adjointInvolution_mul, mul_assoc, ← mul_assoc (dag B _ g.1.val), adjoint_mul_self_eq_similitudeFactor, cen, ← mul_assoc, adjoint_mul_self_eq_similitudeFactor,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm]
  rfl

def nu : UnitarySimilitudeGroupType B C →* (Ad k)ˣ where
  toFun g := Units.map (RationalFiniteAdeles k).subtype (nuQ g)
  map_one' := by
    refine Units.ext ?_
    change ((nuQ (1 : UnitarySimilitudeGroupType B C) : RationalFiniteAdeles k) : Ad k) = 1
    exact similitudeFactor_eq_of_adjoint_mul_self (by rw [← Algebra.TensorProduct.one_def]; change dag B (adc C) 1 * 1 = 1; rw [dagger_one, one_mul])
  map_mul' g h := by rw [rationalSimilitudeFactor_mul, map_mul]

theorem nu_val (g : UnitarySimilitudeGroupType B C) : ((nu g : (Ad k)ˣ) : Ad k) = ((nuQ g : RationalFiniteAdeles k) : Ad k) := rfl
theorem nu_spec (g : UnitarySimilitudeGroupType B C) : dag B (adc C) g.1.val * g.1.val = ((nu g : (Ad k)ˣ) : Ad k) ⊗ₜ[k] (1 : B) :=
  adjoint_mul_self_eq_similitudeFactor g
theorem nu_eq {g : UnitarySimilitudeGroupType B C} {a : Ad k} (h : dag B (adc C) g.1.val * g.1.val = a ⊗ₜ[k] (1 : B)) :
    ((nu g : (Ad k)ˣ) : Ad k) = a := similitudeFactor_eq_of_adjoint_mul_self h

theorem c_nu (g : UnitarySimilitudeGroupType B C) : C.c (nu g : Ad k) = nu g := by
  have h := congrArg (dag B (adc C)) (nu_spec g)
  rw [adjointInvolution_mul, adjointInvolution_adjointInvolution, nu_spec, dag_tmul_one] at h
  exact (tmul_inj h).symm

theorem c_nu_u (g : UnitarySimilitudeGroupType B C) : C.u (nu g) = nu g := Units.ext (c_nu g)

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ}

def reducedNormHom₂ (hF : ReducedNormProperties N k B) : Ad k ⊗[k] B →* Ad k where
  toFun x := reducedNorm₂ N (Ad k) x
  map_one' := hF.one _
  map_mul' := hF.mul _

def reducedNormHom (hF : ReducedNormProperties N k B) : UnitarySimilitudeGroupType B C →* (Ad k)ˣ := (Units.map (reducedNormHom₂ hF)).comp (GUs B C).subtype

theorem reducedNormHom_val (hF : ReducedNormProperties N k B) (g : UnitarySimilitudeGroupType B C) : ((reducedNormHom hF g : (Ad k)ˣ) : Ad k) = reducedNorm₂ N (Ad k) g.1.val := rfl

theorem nrd_tmul_one (hF : ReducedNormProperties N k B) (a : Ad k) : reducedNorm₂ N (Ad k) (a ⊗ₜ[k] (1 : B)) = a ^ N :=
  hF.scal (Ad k) a

theorem reducedNormHom_c (hF : ReducedNormProperties N k B) (g : UnitarySimilitudeGroupType B C) : C.u (reducedNormHom hF g) * reducedNormHom hF g = nu g ^ N := by
  refine Units.ext ?_
  change C.c (reducedNorm₂ N (Ad k) g.1.val) * reducedNorm₂ N (Ad k) g.1.val = ((nu g : (Ad k)ˣ) : Ad k) ^ N
  rw [show C.c (reducedNorm₂ N (Ad k) g.1.val) = reducedNorm₂ N (Ad k) (dag B (adc C) g.1.val) from (hF.dag (Ad k) (adc C) _).symm,
    ← hF.mul, nu_spec, nrd_tmul_one hF]

variable (C) in
def AdelicCentre₂ : Subgroup (Ad k)ˣ where
  carrier := {z | ∃ ν : (RationalFiniteAdeles k)ˣ, z * C.u z = Units.map (RationalFiniteAdeles k).subtype ν}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x * y, by rw [map_mul, map_mul, ← hx, ← hy]; ac_rfl⟩
  inv_mem' := by
    rintro a ⟨x, hx⟩
    exact ⟨x⁻¹, by rw [map_inv, map_inv, ← hx, mul_inv]⟩

theorem map_includeLeft_centre_mem (z : AdelicCentre₂ C) : Units.map (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := Ad k) (B := B)).toMonoidHom
    z.1 ∈ GUs B C := by
  obtain ⟨ν, hν⟩ := z.2
  refine ⟨ν, similitude_one_iff.2 ?_⟩
  change dag B (adc C) ((z.1 : Ad k) ⊗ₜ[k] (1 : B)) * ((z.1 : Ad k) ⊗ₜ[k] (1 : B)) = _
  rw [dag_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_comm]
  exact congrArg (fun u : (Ad k)ˣ => (u : Ad k) ⊗ₜ[k] (1 : B)) hν

def iZ : AdelicCentre₂ C →* UnitarySimilitudeGroupType B C where
  toFun z := ⟨_, map_includeLeft_centre_mem z⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp

theorem coe_iZ (z : AdelicCentre₂ C) : ((iZ (B := B) z).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (z.1 : Ad k) ⊗ₜ[k] (1 : B) := rfl

theorem similitudeFactor_central (z : AdelicCentre₂ C) : nu (iZ (B := B) z) = C.u z.1 * z.1 :=
  Units.ext (nu_eq (by rw [coe_iZ, dag_tmul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one]; rfl))

theorem iZ_mul_comm (z : AdelicCentre₂ C) (g : UnitarySimilitudeGroupType B C) : iZ z * g = g * iZ z :=
  Subtype.ext (Units.ext (cen _ _))

def zA (hF : ReducedNormProperties N k B) (g : UnitarySimilitudeGroupType B C) : (Ad k)ˣ := reducedNormHom hF g * (nu g)⁻¹ ^ (N / 2)

theorem zA_mul_conj_eq_nu (hF : ReducedNormProperties N k B) (hN : Odd N) (g : UnitarySimilitudeGroupType B C) : zA hF g * C.u (zA hF g) = nu g := by
  obtain ⟨m, rfl⟩ := hN
  have h2 : (2 * m + 1) / 2 = m := by omega
  have h1 := reducedNormHom_c hF g
  have hc := c_nu_u g
  simp only [zA, map_mul, map_pow, map_inv, hc, h2]
  calc reducedNormHom hF g * (nu g)⁻¹ ^ m * (C.u (reducedNormHom hF g) * (nu g)⁻¹ ^ m)
      = (C.u (reducedNormHom hF g) * reducedNormHom hF g) * ((nu g)⁻¹ ^ m * (nu g)⁻¹ ^ m) := by ac_rfl
    _ = nu g := by rw [h1]; group

def zh (hF : ReducedNormProperties N k B) (hN : Odd N) : UnitarySimilitudeGroupType B C →* AdelicCentre₂ C where
  toFun g := ⟨zA hF g, nuQ g, zA_mul_conj_eq_nu hF hN g⟩
  map_one' := by ext1; simp [zA]
  map_mul' a b := by
    ext1
    simp only [zA, map_mul, Subgroup.coe_mul, mul_inv, mul_pow]
    ac_rfl

theorem coe_zh (hF : ReducedNormProperties N k B) (hN : Odd N) (g : UnitarySimilitudeGroupType B C) : ((zh hF hN g : AdelicCentre₂ C) : (Ad k)ˣ) = zA hF g := rfl

theorem mem_unitary_of_similitudeFactor_eq_one {x : UnitarySimilitudeGroupType B C} (h : nu x = 1) : x.1 ∈ U B (adc C) := by
  change dag B (adc C) x.1.val * x.1.val = 1
  rw [nu_spec, h]
  simp [Algebra.TensorProduct.one_def]

theorem nu_u (hF : ReducedNormProperties N k B) (hN : Odd N) (g : UnitarySimilitudeGroupType B C) : nu ((iZ (zh hF hN g))⁻¹ * g) = 1 := by
  rw [map_mul, map_inv, similitudeFactor_central, coe_zh, mul_comm (C.u _), zA_mul_conj_eq_nu hF hN, inv_mul_cancel]

def uh (hF : ReducedNormProperties N k B) (hN : Odd N) : UnitarySimilitudeGroupType B C →* FiniteAdelicUnitaryGroup₄ B C where
  toFun g := ⟨((iZ (zh hF hN g))⁻¹ * g).1, mem_unitary_of_similitudeFactor_eq_one (nu_u hF hN g)⟩
  map_one' := by ext1; simp
  map_mul' a b := by
    apply Subtype.ext
    change (((iZ (zh hF hN (a * b)))⁻¹ * (a * b)) : UnitarySimilitudeGroupType B C).1 = ((((iZ (zh hF hN a))⁻¹ * a) * ((iZ (zh hF hN b))⁻¹ * b)) : UnitarySimilitudeGroupType B C).1
    congr 1
    rw [map_mul, map_mul, mul_inv_rev]
    have := iZ_mul_comm (B := B) (zh hF hN b)⁻¹ ((iZ (zh hF hN a))⁻¹ * a)
    rw [map_inv] at this
    generalize (iZ (B := B) (zh hF hN b))⁻¹ = T at *
    generalize (iZ (B := B) (zh hF hN a))⁻¹ = S at *
    calc T * S * (a * b) = (T * (S * a)) * b := by group
      _ = S * a * (T * b) := by rw [this]; group

theorem coe_uh (hF : ReducedNormProperties N k B) (hN : Odd N) (g : UnitarySimilitudeGroupType B C) :
    ((uh hF hN g).1 : UnitaryTraceComparison.FiniteAdelicUnits k B) = ((iZ (zh hF hN g))⁻¹ * g).1 := rfl

theorem dec (hF : ReducedNormProperties N k B) (hN : Odd N) (g : UnitarySimilitudeGroupType B C) : iZ (zh hF hN g) * unitaryToSimilitude₃ (uh hF hN g) = g := by
  have : unitaryToSimilitude₃ (uh hF hN g) = (iZ (zh hF hN g))⁻¹ * g := Subtype.ext rfl
  rw [this, mul_inv_cancel_left]

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
section
variable {k : Type} [Field k] [NumberField k]

instance pl_nonempty : Nonempty (Pl k) := by
  obtain ⟨p, h0, hp⟩ := Ring.not_isField_iff_exists_prime.1 (RingOfIntegers.not_isField k)
  exact ⟨⟨p, hp, h0⟩⟩

instance ad_nontrivial : Nontrivial (Ad k) :=
  (ev (Classical.arbitrary (Pl k))).toRingHom.domain_nontrivial

theorem alg_inj : Function.Injective (algebraMap k (Ad k)) := (algebraMap k (Ad k)).injective

theorem exists_rat_congruent_of_mem_rationalFiniteAdeles {x : k} (h : algebraMap k (Ad k) x ∈ RationalFiniteAdeles k) {n : ℕ} (hn : 0 < n) :
    ∃ (r : ℚ) (t : k), IsIntegral ℤ t ∧ x = algebraMap ℚ k r + n * t := by
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  let F : Ad k → Ad k := fun y => algebraMap k (Ad k) (n : k)⁻¹ * (algebraMap k (Ad k) x - y)
  have hF : Continuous F := continuous_const.mul (continuous_const.sub continuous_id)
  have ho : IsOpen (F ⁻¹' (finiteIntegralAdeles k : Set (Ad k))) := isOpen_finiteIntegralAdeles.preimage hF
  have hm : algebraMap k (Ad k) x ∈ F ⁻¹' (finiteIntegralAdeles k : Set (Ad k)) := by
    simp only [Set.mem_preimage, F, sub_self, mul_zero]
    exact zero_mem _
  obtain ⟨_, hy, ⟨r, rfl⟩⟩ := mem_closure_iff.1 h _ ho hm
  refine ⟨r, (n : k)⁻¹ * (x - algebraMap ℚ k r), ?_, ?_⟩
  · rw [← algebraMap_mem_finiteIntegralAdeles_iff]
    have : F (((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r) = algebraMap k (Ad k) ((n : k)⁻¹ * (x - algebraMap ℚ k r)) := by
      simp [F]
    rw [← this]; exact hy
  · field_simp
    ring

theorem tr_int {t : k} (h : IsIntegral ℤ t) : ∃ m : ℤ, Algebra.trace ℚ k t = m := by
  have := Algebra.isIntegral_trace (R := ℤ) (L := ℚ) (F := k) h
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨m, by simpa using hm.symm⟩

theorem exists_rat_of_mem_rationalFiniteAdeles₂ {x : k} (h : algebraMap k (Ad k) x ∈ RationalFiniteAdeles k) : ∃ r : ℚ, x = algebraMap ℚ k r := by
  set d : ℕ := Module.finrank ℚ k with hdd
  have hd : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  let T := Algebra.trace ℚ k
  have hT : ∀ a : ℚ, T (algebraMap ℚ k a) = d * a := fun a => by
    change Algebra.trace ℚ k (algebraMap ℚ k a) = _
    rw [Algebra.trace_algebraMap, nsmul_eq_mul]
  have key : ∀ y : k, IsIntegral ℤ y → (d : ℚ) * T (x * y) - T x * T y = 0 := fun y hy => by
    have hdiv : ∀ n : ℕ, 0 < n → ∃ m : ℤ, (d : ℚ) * T (x * y) - T x * T y = n * m := fun n hn => by
      obtain ⟨r, t, ht, e⟩ := exists_rat_congruent_of_mem_rationalFiniteAdeles h hn
      obtain ⟨a, ha⟩ := tr_int (ht.mul hy)
      obtain ⟨b, hb⟩ := tr_int ht
      obtain ⟨c, hc⟩ := tr_int hy
      refine ⟨d * a - b * c, ?_⟩
      have e0 : x * y = r • y + (n : ℚ) • (t * y) := by
        rw [e, Algebra.smul_def, Algebra.smul_def]; simp; ring
      have e1 : x = algebraMap ℚ k r + (n : ℚ) • t := by
        rw [Algebra.smul_def]; simpa using e
      have e2 : T (x * y) = r * T y + n * T (t * y) := by
        rw [e0, map_add, map_smul, map_smul]; rfl
      have e3 : T x = d * r + n * T t := by
        rw [e1, map_add, map_smul, hT]; rfl
      have ha' : T (t * y) = a := ha
      have hb' : T t = b := hb
      have hc' : T y = c := hc
      rw [e2, e3, ha', hb', hc']
      push_cast; ring
    obtain ⟨m₁, h₁⟩ := hdiv 1 one_pos
    obtain ⟨m₂, h₂⟩ := hdiv (m₁.natAbs + 1) (Nat.succ_pos _)
    have h3 : m₁ = ((m₁.natAbs + 1 : ℕ) : ℤ) * m₂ := by
      have : (m₁ : ℚ) = ((m₁.natAbs + 1 : ℕ) : ℚ) * m₂ := by rw [← h₂, h₁]; simp
      have g : ∀ A : ℕ, (m₁ : ℚ) = (A : ℚ) * m₂ → m₁ = (A : ℤ) * m₂ := fun A h => by exact_mod_cast h
      exact g _ this
    have h4 : m₂ = 0 := by
      by_contra h0
      have h5 := congrArg Int.natAbs h3
      rw [Int.natAbs_mul] at h5
      have : 0 < m₂.natAbs := Int.natAbs_pos.2 h0
      rw [Int.natAbs_natCast] at h5
      have h7 : m₁.natAbs + 1 ≤ (m₁.natAbs + 1) * m₂.natAbs := Nat.le_mul_of_pos_right _ this
      omega
    rw [h₂, h4]; simp
  have all : ∀ y : k, Algebra.trace ℚ k (((d : k) * x - algebraMap ℚ k (T x)) * y) = 0 := fun y => by
    obtain ⟨M, hM, hy⟩ := den_E y
    have h0 := key _ hy
    have hM' : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    have e1 : M • y = (M : ℚ) • y := by rw [Nat.cast_smul_eq_nsmul]
    have e2 : ((d : k) * x - algebraMap ℚ k (T x)) * y = (d : ℚ) • (x * y) - T x • y := by
      rw [Algebra.smul_def, Algebra.smul_def]; simp; ring
    rw [e1, mul_smul_comm, map_smul, map_smul] at h0
    rw [e2, map_sub, map_smul, map_smul]
    apply mul_left_cancel₀ hM'
    simp only [smul_eq_mul] at h0 ⊢
    change _ = _
    have e3 : T (x * y) = Algebra.trace ℚ k (x * y) := rfl
    have e4 : T y = Algebra.trace ℚ k y := rfl
    rw [e3, e4] at h0
    rw [mul_zero, ← h0]; ring
  have z0 : (d : k) * x - algebraMap ℚ k (T x) = 0 := (traceForm_nondegenerate ℚ k).1 _ fun y => by
    rw [Algebra.traceForm_apply]; exact all y
  refine ⟨T x / d, ?_⟩
  have hk : (d : k) ≠ 0 := Nat.cast_ne_zero.2 (by exact_mod_cast hd)
  rw [map_div₀, map_natCast]
  field_simp
  linear_combination z0
end
end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ}

theorem exists_scalar_of_one_tmul_eq_tmul_one {x : B} {a : Ad k} (h : (1 : Ad k) ⊗ₜ[k] x = a ⊗ₜ[k] (1 : B)) :
    ∃ s : k, x = algebraMap k B s ∧ a = algebraMap k (Ad k) s := by
  let e := Module.finBasis k B
  have hr : ∀ i, algebraMap k (Ad k) (e.repr x i) = algebraMap k (Ad k) (e.repr 1 i) * a := fun i => by
    have := congrArg (fun z => (e.baseChange (Ad k)).repr z i) h
    simpa [Module.Basis.baseChange_repr_tmul, Algebra.smul_def] using this
  obtain ⟨i, hi⟩ : ∃ i, e.repr 1 i ≠ 0 := by
    by_contra hh
    push Not at hh
    exact one_ne_zero (e.repr.injective (Finsupp.ext fun i => by simpa using hh i) : (1 : B) = 0)
  have hi' : algebraMap k (Ad k) (e.repr 1 i) ≠ 0 := fun h0 => hi (alg_inj (by rw [h0, map_zero]))
  let s := e.repr x i / e.repr 1 i
  have ha : a = algebraMap k (Ad k) s := by
    have h1 : algebraMap k (Ad k) (e.repr 1 i) * algebraMap k (Ad k) (e.repr 1 i)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hi, map_one]
    simp only [s, div_eq_mul_inv, map_mul]
    rw [hr i, mul_comm (algebraMap k (Ad k) (e.repr 1 i)) a, mul_assoc, h1, mul_one]
  refine ⟨s, e.ext_elem fun j => ?_, ha⟩
  apply alg_inj
  rw [hr j, ha, ← map_mul, mul_comm]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

variable (C) in
def RationalCentre : Subgroup (AdelicCentre₂ C) := (Units.map (algebraMap k (Ad k)).toMonoidHom).range.subgroupOf (AdelicCentre₂ C)

theorem mem_rationalCentre {z : AdelicCentre₂ C} : z ∈ RationalCentre C ↔ ∃ x : kˣ, Units.map (algebraMap k (Ad k)).toMonoidHom x = z.1 := Iff.rfl

theorem mem_Del {γ : UnitarySimilitudeGroupType B C} : γ ∈ Del B C ↔ ∃ b : Bˣ, UnitaryTraceComparison.rationalToFiniteAdelicUnits b = γ.1 := Iff.rfl

theorem rat_val (b : Bˣ) : (UnitaryTraceComparison.rationalToFiniteAdelicUnits (E := k) b).val = (1 : Ad k) ⊗ₜ[k] (b : B) := rfl

theorem del_rat (hF : ReducedNormProperties N k B) {γ : UnitarySimilitudeGroupType B C} {b : Bˣ} (hb : UnitaryTraceComparison.rationalToFiniteAdelicUnits b = γ.1) :
    (∃ s : kˣ, nu γ = Units.map (algebraMap k (Ad k)).toMonoidHom s ∧ star (b : B) * b = algebraMap k B s) ∧
    ∃ t : kˣ, reducedNormHom hF γ = Units.map (algebraMap k (Ad k)).toMonoidHom t := by
  have hv : γ.1.val = (1 : Ad k) ⊗ₜ[k] (b : B) := by rw [← hb]; rfl
  constructor
  · have h := nu_spec γ
    rw [hv, dagger_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one] at h
    obtain ⟨s, h1, h2⟩ := exists_scalar_of_one_tmul_eq_tmul_one h
    have s0 : s ≠ 0 := fun e => (nu γ).ne_zero (by rw [h2, e, map_zero])
    exact ⟨Units.mk0 s s0, Units.ext h2, h1⟩
  · have h : ((reducedNormHom hF γ : (Ad k)ˣ) : Ad k) = algebraMap k (Ad k) (reducedNorm₂ N k (b : B)) := by
      rw [reducedNormHom_val, hv]; exact hF.rat _ _
    have s0 : reducedNorm₂ N k (b : B) ≠ 0 := fun e => (reducedNormHom hF γ).ne_zero (by rw [h, e, map_zero])
    exact ⟨Units.mk0 _ s0, Units.ext h⟩

theorem zh_mem_Zq (hF : ReducedNormProperties N k B) (hN : Odd N) {γ : UnitarySimilitudeGroupType B C} (h : γ ∈ Del B C) : zh hF hN γ ∈ RationalCentre C := by
  obtain ⟨b, hb⟩ := mem_Del.1 h
  obtain ⟨⟨s, hs, -⟩, t, ht⟩ := del_rat hF hb
  refine mem_rationalCentre.2 ⟨t * s⁻¹ ^ (N / 2), ?_⟩
  rw [coe_zh, zA, hs, ht, map_mul, map_pow, map_inv]

theorem uh_mem_rationalPoints (hF : ReducedNormProperties N k B) (hN : Odd N) {γ : UnitarySimilitudeGroupType B C} (h : γ ∈ Del B C) : uh hF hN γ ∈ RationalPoints B C := by
  obtain ⟨b, hb⟩ := mem_Del.1 h
  obtain ⟨x, hx⟩ := mem_rationalCentre.1 (zh_mem_Zq hF hN h)
  have hv : γ.1.val = (1 : Ad k) ⊗ₜ[k] (b : B) := by rw [← hb]; rfl
  refine Subgroup.mem_subgroupOf.2 ⟨Units.map (algebraMap k B).toMonoidHom x⁻¹ * b, Units.ext ?_⟩
  have e : (((iZ (B := B) (zh hF hN γ))⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (algebraMap k (Ad k) ((x⁻¹ : kˣ) : k)) ⊗ₜ[k] (1 : B) := by
    rw [← map_inv, coe_iZ]
    congr 1
    have : ((zh hF hN γ)⁻¹ : AdelicCentre₂ C).1 = Units.map (algebraMap k (Ad k)).toMonoidHom x⁻¹ := by
      rw [map_inv, hx]; rfl
    rw [this]; rfl
  have : ((uh hF hN γ).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = (((iZ (B := B) (zh hF hN γ))⁻¹).1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val * γ.1.val := rfl
  rw [this, e, hv, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]
  change (1 : Ad k) ⊗ₜ[k] (algebraMap k B ((x⁻¹ : kˣ) : k) * (b : B)) = _
  rw [← Algebra.smul_def]

theorem toGU_mem_of_mem_rationalPoints {γ : FiniteAdelicUnitaryGroup₄ B C} (h : γ ∈ RationalPoints B C) : unitaryToSimilitude₃ γ ∈ Del B C := by
  obtain ⟨b, hb⟩ := Subgroup.mem_subgroupOf.1 h
  exact mem_Del.2 ⟨b, hb⟩

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k}

theorem u1_le : U1 C ≤ AdelicCentre₂ C := fun z hz => ⟨1, by
  have : z * C.u z = 1 := hz
  rw [this, map_one]⟩

def normOneInclusionCentre : U1 C →* AdelicCentre₂ C := Subgroup.inclusion u1_le

theorem similitudeFactor_central_normOne (z : U1 C) : nu (iZ (B := B) (normOneInclusionCentre z)) = 1 := by
  rw [similitudeFactor_central, mul_comm]
  exact z.2

def iU : U1 C →* FiniteAdelicUnitaryGroup₄ B C where
  toFun z := ⟨(iZ (normOneInclusionCentre z)).1, mem_unitary_of_similitudeFactor_eq_one (similitudeFactor_central_normOne z)⟩
  map_one' := by ext1; simp
  map_mul' a b := by ext1; simp

theorem toGU_normOneInclusion (z : U1 C) : unitaryToSimilitude₃ (iU (B := B) z) = iZ (normOneInclusionCentre z) := Subtype.ext rfl

theorem iU_mul_comm (z : U1 C) (g : FiniteAdelicUnitaryGroup₄ B C) : iU z * g = g * iU z :=
  Subtype.ext (Units.ext (cen _ _))

theorem act_trivial_one_dim_apply (g : FiniteAdelicUnitaryGroup₄ B C) (f : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) (h : FiniteAdelicUnitaryGroup₄ B C) : act (tr1 _) g f h = f (h * g) := by
  simp [act, tr1]

theorem form_left_invariant_and_smooth {f : FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ} (hf : f ∈ SmoothAlgebraicForms (RationalPoints B C) (tr1 _)) :
    (∀ γ ∈ RationalPoints B C, ∀ x, f (γ * x) = f x) ∧ (f = 0 ∨ ∃ V : Subgroup (FiniteAdelicUnitaryGroup₄ B C), IsOpen (V : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧
      IsCompact (V : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ ∀ u ∈ V, ∀ x, f (x * u) = f x) := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨h1, V, ho, hc, hV⟩ := h
    exact ⟨h1, Or.inr ⟨V, ho, hc, fun u hu x => by
      have := congrFun (hV u hu) x
      rwa [act_trivial_one_dim_apply] at this⟩⟩
  | zero => exact ⟨fun _ _ _ => rfl, Or.inl rfl⟩
  | add f g _ _ hf hg =>
    obtain ⟨h1, hf⟩ := hf
    obtain ⟨h1', hg⟩ := hg
    refine ⟨fun γ hγ x => by simp [h1 γ hγ x, h1' γ hγ x], ?_⟩
    rcases hf with rfl | ⟨V, ho, hc, hV⟩
    · simpa using hg
    rcases hg with rfl | ⟨V', ho', hc', hV'⟩
    · exact Or.inr ⟨V, ho, hc, by simpa using hV⟩
    refine Or.inr ⟨V ⊓ V', ho.inter ho', ?_, fun u hu x => ?_⟩
    · exact hc.inter_right (Subgroup.isClosed_of_isOpen _ ho')
    · simp [hV u hu.1 x, hV' u hu.2 x]
  | smul c f _ hf =>
    obtain ⟨h1, hf⟩ := hf
    refine ⟨fun γ hγ x => by simp [h1 γ hγ x], ?_⟩
    rcases hf with rfl | ⟨V, ho, hc, hV⟩
    · simp
    · exact Or.inr ⟨V, ho, hc, fun u hu x => by simp [hV u hu x]⟩

theorem cls (V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (hV : IsOpen (V : Set (FiniteAdelicUnitaryGroup₄ B C))) :
    ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, ∃ γ ∈ RationalPoints B C, ∃ a ∈ X, ∃ b ∈ V, x = γ * a * b := by
  have : Nonempty (Fin (Module.finrank k B)) := ⟨⟨0, Module.finrank_pos⟩⟩
  exact cls_fin (Module.finBasis k B) C V hV

section
variable {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)}

def piV (π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)) (V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) :=
  π ⊓ { carrier := {f | ∀ u ∈ V, ∀ x, f (x * u) = f x}
        add_mem' := fun ha hb u h x => by simp [ha u h x, hb u h x]
        zero_mem' := fun _ _ _ => rfl
        smul_mem' := fun c f hf u h x => by simp [hf u h x] }

theorem mem_fixedForms_iff {V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} {f} : f ∈ piV π V ↔ f ∈ π ∧ ∀ u ∈ V, ∀ x, f (x * u) = f x := Iff.rfl

theorem finiteDimensional_fixedForms (hπ : Const (RationalPoints B C) (tr1 _) π) (V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (hV : IsOpen (V : Set (FiniteAdelicUnitaryGroup₄ B C))) :
    FiniteDimensional ℂ (piV π V) := by
  obtain ⟨X, hX⟩ := cls V hV
  let L : piV π V →ₗ[ℂ] (X → Fin 1 → ℂ) :=
    { toFun := fun f a => f.1 a.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine FiniteDimensional.of_injective L ((injective_iff_map_eq_zero _).2 fun f hf => ?_)
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨γ, hγ, a, ha, b, hb, rfl⟩ := hX x
  rw [(mem_fixedForms_iff.1 f.2).2 b hb, (form_left_invariant_and_smooth (hπ.1 (mem_fixedForms_iff.1 f.2).1)).1 γ hγ]
  exact congrFun hf ⟨a, ha⟩

theorem schur (hπ : Const (RationalPoints B C) (tr1 _) π) {z : FiniteAdelicUnitaryGroup₄ B C} (hz : ∀ g, z * g = g * z) :
    ∃ μ : ℂ, ∀ f ∈ π, act (tr1 _) z f = μ • f := by
  obtain ⟨f₀, h₀, n₀⟩ := (Submodule.ne_bot_iff _).1 hπ.2.1
  obtain ⟨-, h1 | ⟨V, hV, -, hf⟩⟩ := form_left_invariant_and_smooth (hπ.1 h₀)
  · exact absurd h1 n₀
  have := finiteDimensional_fixedForms hπ V hV
  have : Nontrivial (piV π V) := ⟨⟨⟨f₀, h₀, hf⟩, 0, fun e => n₀ (congrArg Subtype.val e)⟩⟩
  let T : Module.End ℂ (piV π V) :=
    { toFun := fun f => ⟨act (tr1 _) z f.1, hπ.2.2.1 z _ (mem_fixedForms_iff.1 f.2).1, fun u hu x => by
        rw [act_trivial_one_dim_apply, act_trivial_one_dim_apply, mul_assoc, ← hz u, ← mul_assoc, (mem_fixedForms_iff.1 f.2).2 u hu]⟩
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun c a => Subtype.ext (map_smul _ _ _) }
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
  obtain ⟨g, hg⟩ := hμ.exists_hasEigenvector
  have hg1 : act (tr1 _) z g.1 = μ • g.1 := congrArg Subtype.val hg.apply_eq_smul
  have g0 : g.1 ≠ 0 := fun e => hg.2 (Subtype.ext e)
  let π' : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ) := π ⊓ LinearMap.eqLocus (act (tr1 _) z) (μ • LinearMap.id)
  have hle : π' ≤ π := inf_le_left
  have hst : ∀ g, ∀ f ∈ π', act (tr1 _) g f ∈ π' := fun h f hf => ⟨hπ.2.2.1 h _ hf.1, by
    have e : act (tr1 _) z f = μ • f := hf.2
    change act (tr1 _) z (act (tr1 _) h f) = μ • act (tr1 _) h f
    rw [← Module.End.mul_apply, ← map_mul, hz, map_mul, Module.End.mul_apply, e, map_smul]⟩
  rcases hπ.2.2.2 π' hle hst with h | h
  · exact absurd ((Submodule.mem_bot ℂ).1 (h ▸ (⟨(mem_fixedForms_iff.1 g.2).1, hg1⟩ : g.1 ∈ π'))) g0
  · exact ⟨μ, fun f hf => (h ▸ hf : f ∈ π').2⟩
end
end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {π : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → Fin 1 → ℂ)}

theorem iU_of_rational {z : U1 C} (h : ∃ x : kˣ, Units.map (algebraMap k (Ad k)).toMonoidHom x = z.1) :
    iU (B := B) z ∈ RationalPoints B C := by
  obtain ⟨x, hx⟩ := h
  refine Subgroup.mem_subgroupOf.2 ⟨Units.map (algebraMap k B).toMonoidHom x, Units.ext ?_⟩
  change (1 : Ad k) ⊗ₜ[k] (algebraMap k B (x : k)) = (z.1 : Ad k) ⊗ₜ[k] (1 : B)
  rw [← hx]
  change _ = algebraMap k (Ad k) (x : k) ⊗ₜ[k] (1 : B)
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, TensorProduct.tmul_smul]

theorem exists_lam (hπ : Const (RationalPoints B C) (tr1 _) π) : ∃ lam : U1 C →* ℂˣ,
    (∀ z, ∀ f ∈ π, ∀ x, f (x * iU z) = (lam z : ℂ) • f x) ∧
    (∀ z : U1 C, (∃ x : kˣ, Units.map (algebraMap k (Ad k)).toMonoidHom x = z.1) → lam z = 1) ∧
    (∃ V₀ : Subgroup (FiniteAdelicUnitaryGroup₄ B C), IsOpen (V₀ : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ IsCompact (V₀ : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧
      ∀ z, iU z ∈ V₀ → lam z = 1) ∧
    ∃ m, 0 < m ∧ ∀ z, lam z ^ m = 1 := by
  obtain ⟨f₀, h₀, n₀⟩ := (Submodule.ne_bot_iff _).1 hπ.2.1
  obtain ⟨hl, h1 | ⟨V, hV, hc, hf⟩⟩ := form_left_invariant_and_smooth (hπ.1 h₀)
  · exact absurd h1 n₀
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f₀ x₀ 0 ≠ 0 := by
    by_contra hh
    push Not at hh
    exact n₀ (funext fun x => funext fun i => by rw [Subsingleton.elim i 0]; exact hh x)
  choose μ hμ using fun z : U1 C => schur hπ (z := iU (B := B) z) (iU_mul_comm z)
  have hv : ∀ z, ∀ f ∈ π, ∀ x, f (x * iU z) = μ z • f x := fun z f hf x => by
    have h := congrFun (hμ z f hf) x
    rwa [act_trivial_one_dim_apply, Pi.smul_apply] at h
  have hv0 : ∀ z x, f₀ (x * iU z) 0 = μ z * f₀ x 0 := fun z x => by rw [hv z f₀ h₀ x]; rfl
  have one_of : ∀ z, f₀ (x₀ * iU z) 0 = f₀ x₀ 0 → μ z = 1 := fun z h => by
    rw [hv0] at h
    exact mul_right_cancel₀ hx₀ (h.trans (one_mul _).symm)
  let lam₀ : U1 C →* ℂ :=
    { toFun := μ
      map_one' := one_of 1 (by rw [map_one, mul_one])
      map_mul' := fun a b => mul_right_cancel₀ hx₀ (by
        rw [← hv0, map_mul, ← mul_assoc, hv0, hv0]; ring) }
  refine ⟨lam₀.toHomUnits, hv, ?_, ⟨V, hV, hc, ?_⟩, ?_⟩
  · intro z h
    refine Units.ext (one_of z ?_)
    rw [← iU_mul_comm, hl _ (iU_of_rational h)]
  · intro z h
    exact Units.ext (one_of z (by rw [hf _ h]))
  · obtain ⟨X, hX⟩ := cls V hV
    have hfin : (Set.range (lam₀.toHomUnits)).Finite := by
      refine Set.Finite.of_finite_image (f := Units.val) ?_ Units.val_injective.injOn
      refine (X.finite_toSet.image fun a => f₀ a 0 / f₀ x₀ 0).subset ?_
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      obtain ⟨γ, hγ, a, ha, b, hb, e⟩ := hX (x₀ * iU z)
      refine ⟨a, ha, ?_⟩
      have h2 := hv0 z x₀
      rw [e, hf b hb, hl γ hγ] at h2
      change f₀ a 0 / f₀ x₀ 0 = μ z
      rw [h2]; field_simp
    have : Finite (lam₀.toHomUnits.range) := hfin.to_subtype
    refine ⟨Nat.card lam₀.toHomUnits.range, Nat.card_pos, fun z => ?_⟩
    have := pow_card_eq_one' (x := (⟨_, z, rfl⟩ : lam₀.toHomUnits.range))
    exact congrArg Subtype.val this

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
section
variable {k : Type} [Field k] [NumberField k]

def IntegralMultiples (k : Type) [Field k] [NumberField k] (M : ℕ) : Set (Ad k) := {x | ∀ v, Valued.v (x v) ≤ Valued.v (M : Ew k v)}

theorem ev_alg (a : k) (v : Pl k) : (algebraMap k (Ad k) a) v = algebraMap k (Ew k v) a := rfl

theorem valuation_natCast_ne_zero {M : ℕ} (hM : 0 < M) (v : Pl k) : Valued.v (M : Ew k v) ≠ 0 := by
  have : (M : Ew k v) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  exact (Valuation.ne_zero_iff _).2 this

theorem mem_OM_iff {M : ℕ} (hM : 0 < M) (x : Ad k) :
    x ∈ IntegralMultiples k M ↔ algebraMap k (Ad k) (M : k)⁻¹ * x ∈ finiteIntegralAdeles k := by
  have hv : ∀ v : Pl k, Valued.v ((algebraMap k (Ad k) (M : k)⁻¹ * x) v) = (Valued.v (M : Ew k v))⁻¹ * Valued.v (x v) := fun v => by
    rw [ad_mul, ev_alg, map_mul, map_inv₀, map_inv₀, map_natCast]
  constructor
  · intro h v
    rw [hv]
    exact (inv_mul_le_iff₀ (zero_lt_iff.2 (valuation_natCast_ne_zero hM v))).2 (by simpa using h v)
  · intro h v
    have := h v
    rw [hv] at this
    simpa using (inv_mul_le_iff₀ (zero_lt_iff.2 (valuation_natCast_ne_zero hM v))).1 this

theorem isOpen_OM {M : ℕ} (hM : 0 < M) : IsOpen (IntegralMultiples k M) := by
  have : IntegralMultiples k M = (fun x => algebraMap k (Ad k) (M : k)⁻¹ * x) ⁻¹' (finiteIntegralAdeles k : Set (Ad k)) :=
    Set.ext fun x => mem_OM_iff hM x
  rw [this]
  exact isOpen_finiteIntegralAdeles.preimage (continuous_const.mul continuous_id)

theorem mem_finR_of_mem_OM {M : ℕ} {x : Ad k} (h : x ∈ IntegralMultiples k M) : x ∈ finiteIntegralAdeles k := fun v => (h v).trans (v_nat v M)

theorem add_mem_OM {M : ℕ} {x y : Ad k} (h : x ∈ IntegralMultiples k M) (h' : y ∈ IntegralMultiples k M) : x + y ∈ IntegralMultiples k M := fun v => by
  rw [ad_add]
  exact (Valuation.map_add _ _ _).trans (max_le (h v) (h' v))

theorem mul_mem_OM {M : ℕ} {x y : Ad k} (h : x ∈ IntegralMultiples k M) (h' : y ∈ finiteIntegralAdeles k) : x * y ∈ IntegralMultiples k M := fun v => by
  rw [ad_mul, map_mul]
  exact (mul_le_of_le_one_right' (h' v)).trans (h v)

theorem zero_mem_OM {M : ℕ} : (0 : Ad k) ∈ IntegralMultiples k M := fun v => by
  change Valued.v (0 : Ew k v) ≤ _
  simp

theorem mem_integralAdeles_of_sub_one_mem_integralMultiples {M : ℕ} {x : Ad k} (h : x - 1 ∈ IntegralMultiples k M) : x ∈ finiteIntegralAdeles k := by
  have := add_mem (mem_finR_of_mem_OM h) (one_mem (finiteIntegralAdeles k))
  simpa using this

def WM (k : Type) [Field k] [NumberField k] (M : ℕ) : Subgroup (Ad k)ˣ where
  carrier := {z | (z : Ad k) - 1 ∈ IntegralMultiples k M ∧ ((z⁻¹ : (Ad k)ˣ) : Ad k) - 1 ∈ IntegralMultiples k M}
  one_mem' := by simp [zero_mem_OM]
  inv_mem' := fun {a} h => ⟨h.2, by simpa using h.1⟩
  mul_mem' := fun {a b} ha hb => by
    refine ⟨?_, ?_⟩
    · have : ((a * b : (Ad k)ˣ) : Ad k) - 1 = ((a : Ad k) - 1) * b + (b - 1) := by push_cast; ring
      rw [this]
      exact add_mem_OM (mul_mem_OM ha.1 (mem_integralAdeles_of_sub_one_mem_integralMultiples hb.1)) hb.1
    · have : (((a * b)⁻¹ : (Ad k)ˣ) : Ad k) - 1 = (((a⁻¹ : (Ad k)ˣ) : Ad k) - 1) * ((b⁻¹ : (Ad k)ˣ) : Ad k) + (((b⁻¹ : (Ad k)ˣ) : Ad k) - 1) := by
        rw [mul_inv, Units.val_mul]; ring
      rw [this]
      exact add_mem_OM (mul_mem_OM ha.2 (mem_integralAdeles_of_sub_one_mem_integralMultiples hb.2)) hb.2

theorem isOpen_WM {M : ℕ} (hM : 0 < M) : IsOpen (WM k M : Set (Ad k)ˣ) := by
  have h1 : Continuous fun z : (Ad k)ˣ => (z : Ad k) - 1 := Units.continuous_val.sub continuous_const
  have h2 : Continuous fun z : (Ad k)ˣ => ((z⁻¹ : (Ad k)ˣ) : Ad k) - 1 :=
    (Units.continuous_val.comp continuous_inv).sub continuous_const
  exact ((isOpen_OM hM).preimage h1).inter ((isOpen_OM hM).preimage h2)

theorem exists_nat_valuation_lt (v : Pl k) {a : Ew k v} (ha : a ≠ 0) : ∃ n : ℕ, 0 < n ∧ Valued.v (n : Ew k v) < Valued.v a := by
  have hn0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  set n₀ := Ideal.absNorm v.asIdeal
  have hm : ((n₀ : ℕ) : 𝓞 k) ∈ v.asIdeal := by
    have := Ideal.absNorm_mem v.asIdeal
    simpa using this
  have h1 : Valued.v (n₀ : Ew k v) < 1 := by
    have := (v.valuation_lt_one_iff_mem (K := k) ((n₀ : ℕ) : 𝓞 k)).2 hm
    have e := v_alg v (n₀ : k)
    rw [map_natCast] at e
    rw [e]
    simpa using this
  have h0 : Valued.v (n₀ : Ew k v) ≠ 0 := valuation_natCast_ne_zero (Nat.pos_of_ne_zero hn0) v
  have hy : 1 < (Valued.v (n₀ : Ew k v))⁻¹ := (one_lt_inv₀ (zero_lt_iff.2 h0)).2 h1
  have ha' : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  obtain ⟨j, hj⟩ := MulArchimedean.arch (Valued.v a)⁻¹ hy
  refine ⟨n₀ ^ (j + 1), pow_pos (Nat.pos_of_ne_zero hn0) _, ?_⟩
  push_cast
  rw [map_pow, pow_succ]
  have h2 : Valued.v (n₀ : Ew k v) ^ j ≤ Valued.v a := by
    rw [inv_pow] at hj
    exact (inv_le_inv₀ (zero_lt_iff.2 ha') (pow_pos (zero_lt_iff.2 h0) j)).1 hj
  calc _ < Valued.v (n₀ : Ew k v) ^ j * 1 := (mul_lt_mul_iff_right₀ (pow_pos (zero_lt_iff.2 h0) j)).2 h1
    _ ≤ _ := by rwa [mul_one]

theorem OM_subset_of_dvd {M M' : ℕ} (h : M ∣ M') (h' : 0 < M') : IntegralMultiples k M' ⊆ IntegralMultiples k M := fun x hx v => by
  obtain ⟨c, rfl⟩ := h
  refine (hx v).trans ?_
  push_cast
  rw [map_mul]
  exact mul_le_of_le_one_right' (v_nat v c)

theorem isClosed_integralAdeles : IsClosed (finiteIntegralAdeles k : Set (Ad k)) := hat_cpt.isClosed

theorem isClosed_OM {M : ℕ} (hM : 0 < M) : IsClosed (IntegralMultiples k M) := by
  have : IntegralMultiples k M = (fun x => algebraMap k (Ad k) (M : k)⁻¹ * x) ⁻¹' (finiteIntegralAdeles k : Set (Ad k)) :=
    Set.ext fun x => mem_OM_iff hM x
  rw [this]
  exact isClosed_integralAdeles.preimage (continuous_const.mul continuous_id)

theorem nb0 {U : Set (Ad k)} (hU : U ∈ 𝓝 (0 : Ad k)) : ∃ M, 0 < M ∧ IntegralMultiples k M ⊆ U := by
  by_contra hh
  push Not at hh
  let t : ℕ → Set (Ad k) := fun n => IntegralMultiples k (n + 1).factorial ∩ (interior U)ᶜ
  have hp : ∀ n, 0 < (n + 1).factorial := fun n => Nat.factorial_pos _
  have h1 : (⋂ i, t i).Nonempty := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t
    (fun n x hx => ⟨OM_subset_of_dvd (Nat.factorial_dvd_factorial (Nat.le_succ _)) (hp _) hx.1, hx.2⟩)
    (fun n => by
      obtain ⟨x, hx, hx'⟩ := Set.not_subset.1 (hh _ (hp n))
      exact ⟨x, hx, fun h => hx' (interior_subset h)⟩)
    (by
      refine IsCompact.inter_right (hat_cpt.of_isClosed_subset (isClosed_OM (hp 0)) fun x hx => mem_finR_of_mem_OM hx) isOpen_interior.isClosed_compl)
    (fun n => (isClosed_OM (hp n)).inter isOpen_interior.isClosed_compl)
  obtain ⟨x, hx⟩ := h1
  have hx' := Set.mem_iInter.1 hx
  have x0 : x = 0 := by
    refine FiniteAdeleRing.ext _ fun v => ?_
    by_contra hne
    obtain ⟨n, hn, hlt⟩ := exists_nat_valuation_lt v (a := x v) hne
    have h2 := OM_subset_of_dvd (k := k) (Nat.dvd_factorial hn (Nat.le_succ n)) (hp n) (hx' n).1 v
    exact absurd h2 (not_le.2 hlt)
  rw [x0] at hx
  exact (Set.mem_iInter.1 hx 0).2 (mem_interior_iff_mem_nhds.2 hU)

theorem nb1 {U : Set (Ad k)ˣ} (hU : U ∈ 𝓝 (1 : (Ad k)ˣ)) : ∃ M, 0 < M ∧ (WM k M : Set (Ad k)ˣ) ⊆ U := by
  rw [Units.isEmbedding_embedProduct.nhds_eq_comap] at hU
  obtain ⟨T, hT, hTU⟩ := Filter.mem_comap.1 hU
  have e1 : Units.embedProduct (Ad k) 1 = (1, MulOpposite.op 1) := rfl
  rw [e1] at hT
  obtain ⟨A, hA, A', hA', hAA⟩ := mem_nhds_prod_iff.1 hT
  have h1 : (fun x : Ad k => x + 1) ⁻¹' A ∈ 𝓝 (0 : Ad k) :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hA)
  have h2 : (fun x : Ad k => MulOpposite.op (x + 1)) ⁻¹' A' ∈ 𝓝 (0 : Ad k) :=
    (MulOpposite.continuous_op.comp (continuous_id.add continuous_const)).continuousAt.preimage_mem_nhds (by simpa using hA')
  obtain ⟨M, hM, hs⟩ := nb0 (Filter.inter_mem h1 h2)
  refine ⟨M, hM, fun z hz => hTU (hAA ⟨?_, ?_⟩)⟩
  · have := (hs hz.1).1
    simpa using this
  · have := (hs hz.2).2
    simpa using this

end
end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ}

theorem cont_val : Continuous fun g : UnitarySimilitudeGroupType B C => (g.1 : Ad k ⊗[k] B) :=
  Units.continuous_val.comp continuous_subtype_val
theorem cont_inv : Continuous fun g : UnitarySimilitudeGroupType B C => ((g⁻¹).1 : Ad k ⊗[k] B) := cont_val.comp continuous_inv

theorem cont_reducedNormHom (hF : ReducedNormProperties N k B) : Continuous (reducedNormHom hF : UnitarySimilitudeGroupType B C → (Ad k)ˣ) := by
  have h1 : Continuous fun g : UnitarySimilitudeGroupType B C => reducedNorm₂ N (Ad k) (g.1 : Ad k ⊗[k] B) := (hF.cont (Ad k)).comp cont_val
  refine Units.continuous_iff.2 ⟨h1, ?_⟩
  have : (fun g : UnitarySimilitudeGroupType B C => (((reducedNormHom hF g)⁻¹ : (Ad k)ˣ) : Ad k)) = fun g => reducedNorm₂ N (Ad k) ((g⁻¹).1 : Ad k ⊗[k] B) :=
    funext fun g => by rw [← map_inv]; rfl
  change Continuous fun g : UnitarySimilitudeGroupType B C => (((reducedNormHom hF g)⁻¹ : (Ad k)ˣ) : Ad k)
  rw [this]
  exact (hF.cont (Ad k)).comp cont_inv

theorem continuous_coe_similitudeFactor : Continuous fun g : UnitarySimilitudeGroupType B C => ((nu g : (Ad k)ˣ) : Ad k) := by
  let e := Module.finBasis k B
  obtain ⟨i, hi⟩ : ∃ i, e.repr 1 i ≠ 0 := by
    by_contra hh
    push Not at hh
    exact one_ne_zero (e.repr.injective (Finsupp.ext fun i => by simpa using hh i) : (1 : B) = 0)
  have h1 : Continuous fun g : UnitarySimilitudeGroupType B C => (e.baseChange (Ad k)).repr (dag B (adc C) (g.1 : Ad k ⊗[k] B) * g.1) i :=
    (cont_repr e i).comp ((cont_groupAlgebraAdjoint C |>.comp cont_val).mul cont_val)
  have h2 : (fun g : UnitarySimilitudeGroupType B C => ((nu g : (Ad k)ˣ) : Ad k)) = fun g => algebraMap k (Ad k) (e.repr 1 i)⁻¹ *
      (e.baseChange (Ad k)).repr (dag B (adc C) (g.1 : Ad k ⊗[k] B) * g.1) i := funext fun g => by
    rw [nu_spec, Module.Basis.baseChange_repr_tmul, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hi,
      map_one, one_mul]
  rw [h2]
  exact continuous_const.mul h1

theorem cont_nu : Continuous (nu : UnitarySimilitudeGroupType B C → (Ad k)ˣ) := by
  refine Units.continuous_iff.2 ⟨continuous_coe_similitudeFactor, ?_⟩
  change Continuous fun g : UnitarySimilitudeGroupType B C => (((nu g)⁻¹ : (Ad k)ˣ) : Ad k)
  have : (fun g : UnitarySimilitudeGroupType B C => (((nu g)⁻¹ : (Ad k)ˣ) : Ad k)) = fun g => ((nu g⁻¹ : (Ad k)ˣ) : Ad k) :=
    funext fun g => by rw [map_inv]
  rw [this]
  exact continuous_coe_similitudeFactor.comp continuous_inv

theorem continuous_centralIdele (hF : ReducedNormProperties N k B) : Continuous (zA hF : UnitarySimilitudeGroupType B C → (Ad k)ˣ) :=
  (cont_reducedNormHom hF).mul ((cont_nu.inv).pow _)

theorem continuous_centralComponent (hF : ReducedNormProperties N k B) (hN : Odd N) : Continuous (zh hF hN : UnitarySimilitudeGroupType B C → AdelicCentre₂ C) :=
  Continuous.subtype_mk (continuous_centralIdele hF) _

theorem continuous_centreInclusion : Continuous (iZ : AdelicCentre₂ C → UnitarySimilitudeGroupType B C) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact (cont_tmul (1 : B)).comp (Units.continuous_val.comp continuous_subtype_val)
  · change Continuous fun z : AdelicCentre₂ C => (((z.1)⁻¹ : (Ad k)ˣ) : Ad k) ⊗ₜ[k] (1 : B)
    exact (cont_tmul (1 : B)).comp ((Units.continuous_val.comp continuous_inv).comp continuous_subtype_val)

theorem continuous_unitaryComponent₃ (hF : ReducedNormProperties N k B) (hN : Odd N) : Continuous (uh hF hN : UnitarySimilitudeGroupType B C → FiniteAdelicUnitaryGroup₄ B C) := by
  refine Continuous.subtype_mk ?_ _
  exact continuous_subtype_val.comp (((continuous_centreInclusion.comp (continuous_centralComponent hF hN)).inv).mul continuous_id)

theorem continuous_toGU : Continuous (unitaryToSimilitude₃ : FiniteAdelicUnitaryGroup₄ B C → UnitarySimilitudeGroupType B C) :=
  Continuous.subtype_mk continuous_subtype_val _

end UnitarySimilitudeShimura.Ex
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura.Ex
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {N : ℕ}

theorem isClosed_rationalFiniteAdeles : IsClosed (RationalFiniteAdeles k : Set (Ad k)) := isClosed_closure

theorem continuous_conj_ideles : Continuous (C.u : (Ad k)ˣ → (Ad k)ˣ) := Continuous.units_map _ (cont_c C)

theorem unit_sub {R : Type} [Ring R] (S : Subring R) (t : Rˣ) (h1 : (t : R) ∈ S) (h2 : ((t⁻¹ : Rˣ) : R) ∈ S) :
    ∃ ν : Sˣ, Units.map (S.subtype : S →* R) ν = t :=
  ⟨⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext t.mul_inv, Subtype.ext t.inv_mul⟩, Units.ext rfl⟩

theorem isClosed_adelicCentre : IsClosed (AdelicCentre₂ C : Set (Ad k)ˣ) := by
  have e : (AdelicCentre₂ C : Set (Ad k)ˣ) = {z | ((z * C.u z : (Ad k)ˣ) : Ad k) ∈ RationalFiniteAdeles k ∧
      (((z * C.u z)⁻¹ : (Ad k)ˣ) : Ad k) ∈ RationalFiniteAdeles k} := by
    ext z
    constructor
    · rintro ⟨ν, hν⟩
      change ((z * C.u z : (Ad k)ˣ) : Ad k) ∈ RationalFiniteAdeles k ∧ (((z * C.u z)⁻¹ : (Ad k)ˣ) : Ad k) ∈ RationalFiniteAdeles k
      rw [hν, ← map_inv]
      exact ⟨(ν : RationalFiniteAdeles k).2, ((ν⁻¹ : (RationalFiniteAdeles k)ˣ) : RationalFiniteAdeles k).2⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨ν, hν⟩ := unit_sub (RationalFiniteAdeles k) _ h1 h2
      exact ⟨ν, hν.symm⟩
  rw [e]
  have hc : Continuous fun z : (Ad k)ˣ => z * C.u z := continuous_id.mul continuous_conj_ideles
  exact (isClosed_rationalFiniteAdeles.preimage (Units.continuous_val.comp hc)).inter
    (isClosed_rationalFiniteAdeles.preimage (Units.continuous_val.comp (hc.inv)))

theorem emb_units {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] :
    Topology.IsClosedEmbedding (Units.embedProduct R) := by
  refine ⟨Units.isEmbedding_embedProduct, ?_⟩
  have : Set.range (Units.embedProduct R) = {p | p.1 * MulOpposite.unop p.2 = 1 ∧ MulOpposite.unop p.2 * p.1 = 1} := by
    ext p
    constructor
    · rintro ⟨u, rfl⟩
      simp
    · rintro ⟨h1, h2⟩
      exact ⟨⟨p.1, MulOpposite.unop p.2, h1, h2⟩, rfl⟩
  rw [this]
  exact (isClosed_eq (continuous_fst.mul (MulOpposite.continuous_unop.comp continuous_snd)) continuous_const).inter
    (isClosed_eq ((MulOpposite.continuous_unop.comp continuous_snd).mul continuous_fst) continuous_const)

theorem isCompact_WM {M : ℕ} (hM : 0 < M) : IsCompact (WM k M : Set (Ad k)ˣ) := by
  have h1 : IsCompact (IntegralMultiples k M) := hat_cpt.of_isClosed_subset (isClosed_OM hM) fun x hx => mem_finR_of_mem_OM hx
  have h2 : IsCompact ((fun x : Ad k => x + 1) '' IntegralMultiples k M) := h1.image (continuous_id.add continuous_const)
  have h3 : IsCompact (MulOpposite.op '' ((fun x : Ad k => x + 1) '' IntegralMultiples k M)) := h2.image MulOpposite.continuous_op
  have := emb_units.isCompact_preimage (h2.prod h3)
  convert this using 1
  ext z
  constructor
  · rintro ⟨a, b⟩
    exact ⟨⟨_, a, by simp⟩, _, ⟨_, b, by simp⟩, rfl⟩
  · rintro ⟨⟨x, hx, e⟩, y, ⟨x', hx', rfl⟩, e'⟩
    have e2 : x + 1 = (z : Ad k) := e
    refine ⟨by rw [← e2]; simpa using hx, ?_⟩
    have : x' + 1 = ((z⁻¹ : (Ad k)ˣ) : Ad k) := MulOpposite.op_injective e'
    rw [← this]
    simpa using hx'

def lev (hF : ReducedNormProperties N k B) (hN : Odd N) (V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) (M : ℕ) : Subgroup (UnitarySimilitudeGroupType B C) :=
  V.comap (uh hF hN) ⊓ (WM k M).comap ((AdelicCentre₂ C).subtype.comp (zh hF hN))

theorem mem_lev {hF : ReducedNormProperties N k B} {hN : Odd N} {V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} {M : ℕ} {g : UnitarySimilitudeGroupType B C} :
    g ∈ lev hF hN V M ↔ uh hF hN g ∈ V ∧ (zh hF hN g).1 ∈ WM k M := Iff.rfl

theorem lev_open (hF : ReducedNormProperties N k B) (hN : Odd N) {V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} (hV : IsOpen (V : Set (FiniteAdelicUnitaryGroup₄ B C)))
    {M : ℕ} (hM : 0 < M) : IsOpen (lev hF hN V M : Set (UnitarySimilitudeGroupType B C)) :=
  (hV.preimage (continuous_unitaryComponent₃ hF hN)).inter ((isOpen_WM hM).preimage (continuous_centralIdele hF))

theorem lev_cpt (hF : ReducedNormProperties N k B) (hN : Odd N) {V : Subgroup (FiniteAdelicUnitaryGroup₄ B C)} (hV : IsOpen (V : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (hc : IsCompact (V : Set (FiniteAdelicUnitaryGroup₄ B C))) {M : ℕ} (hM : 0 < M) : IsCompact (lev hF hN V M : Set (UnitarySimilitudeGroupType B C)) := by
  have h1 : IsCompact ((fun z : AdelicCentre₂ C => z.1) ⁻¹' (WM k M : Set (Ad k)ˣ)) :=
    (isClosed_adelicCentre.isClosedEmbedding_subtypeVal).isCompact_preimage (isCompact_WM hM)
  have h2 := (h1.prod hc).image (f := fun p : AdelicCentre₂ C × FiniteAdelicUnitaryGroup₄ B C => iZ (B := B) p.1 * unitaryToSimilitude₃ p.2)
    ((continuous_centreInclusion.comp continuous_fst).mul (continuous_toGU.comp continuous_snd))
  refine h2.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (lev_open hF hN hV hM)) fun g hg => ?_
  exact ⟨(zh hF hN g, uh hF hN g), ⟨hg.2, hg.1⟩, dec hF hN g⟩

end UnitarySimilitudeShimura.Ex
end
end
