import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.LocalData
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.Topology
import Gln.Functoriality.SmallRank.PadicGroups.HyperspecialSubgroups.HermitianMatricesLocalRing
section

end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k : Fld} [NumberField k] [IsCMField k]

def integerToAdele : 𝓞 k →+* Ad k := (algebraMap k (Ad k)).comp (algebraMap (𝓞 k) k)
theorem oa_apply_eq_algebraMap (t : 𝓞 k) (u : Pl k) : integerToAdele t u = algebraMap k (Ew k u) (t : k) := by
  simp only [integerToAdele, RingHom.comp_apply]
  rw [← ev_apply, AlgHom.commutes]

theorem v_mem_pow {u : Pl k} {x : 𝓞 k} {m : ℕ} (h : x ∈ u.asIdeal ^ m) :
    Valued.v (algebraMap k (Ew k u) (x : k)) ≤ WithZero.exp (-(m : ℤ)) := by
  rw [v_alg]
  have : u.valuation k (x : k) = u.intValuation x := HeightOneSpectrum.valuation_of_algebraMap u x
  rw [this]
  exact (HeightOneSpectrum.intValuation_le_pow_iff_mem u x m).2 h

theorem v_int (u : Pl k) (x : 𝓞 k) : Valued.v (algebraMap k (Ew k u) (x : k)) ≤ 1 := by
  simpa using v_mem_pow (u := u) (x := x) (m := 0) (by simp)

theorem v_eq_one {u : Pl k} {x : 𝓞 k} (h : x ∉ u.asIdeal) : Valued.v (algebraMap k (Ew k u) (x : k)) = 1 := by
  rw [v_alg]
  have : u.valuation k (x : k) = u.intValuation x := HeightOneSpectrum.valuation_of_algebraMap u x
  rw [this]
  exact le_antisymm (u.intValuation_le_one x) (not_lt.1 fun h' => h ((u.intValuation_lt_one_iff_mem x).1 h'))

theorem mem_of_v_lt {u : Pl k} {x : 𝓞 k} (h : Valued.v (algebraMap k (Ew k u) (x : k)) < 1) : x ∈ u.asIdeal := by
  by_contra h'
  rw [v_eq_one h'] at h; exact lt_irrefl _ h

theorem tends_zero' {u : Pl k} {x : ℕ → Ew k u}
    (h : ∀ m : ℕ, ∀ᶠ n in atTop, Valued.v (x n) ≤ WithZero.exp (-(m : ℤ))) : Tendsto x atTop (𝓝 0) := by
  intro s hs
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hs
  set g := MonoidWithZeroHom.ValueGroup₀.embedding γ.val
  have g0 : g ≠ 0 := by simp [g]
  refine Filter.mem_map.2 ?_
  filter_upwards [h ((-(WithZero.log g)).toNat + 1)] with n hn
  apply hγ
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding]
  refine hn.trans_lt ?_
  change WithZero.exp _ < g
  conv_rhs => rw [← WithZero.exp_log g0]
  rw [WithZero.exp_lt_exp]
  push_cast
  omega

def Eid (t : 𝓞 k) : Ad k := mkAd (fun u => if t ∈ u.asIdeal then 0 else 1)
  (Set.finite_empty.subset fun u hu => hu (by split_ifs <;> simp))
theorem Eid_apply (t : 𝓞 k) (u : Pl k) : Eid t u = if t ∈ u.asIdeal then 0 else 1 := rfl
theorem Eid_sq (t : 𝓞 k) : Eid t * Eid t = Eid t := FiniteAdeleRing.ext _ fun u => by
  rw [ad_mul, Eid_apply]; split_ifs <;> simp

theorem pow_fact_sub_one {u : Pl k} {t : 𝓞 k} (h : t ∉ u.asIdeal) (m : ℕ) :
    ∀ᶠ n in atTop, t ^ (n !) - 1 ∈ u.asIdeal ^ m := by
  have hu : u.asIdeal ^ m ≠ ⊥ := pow_ne_zero _ u.ne_bot
  have : Finite (𝓞 k ⧸ u.asIdeal ^ m) := Ideal.finiteQuotientOfFreeOfNeBot _ hu
  have hmax := u.isMaximal
  have hun : IsUnit (Ideal.Quotient.mk (u.asIdeal ^ m) t) := Ideal.Quotient.isUnit_mk_pow_of_notMem _ h
  obtain ⟨x, hx⟩ := hun
  have hd : x ^ Nat.card (𝓞 k ⧸ u.asIdeal ^ m)ˣ = 1 := pow_card_eq_one'
  filter_upwards [eventually_ge_atTop (Nat.card (𝓞 k ⧸ u.asIdeal ^ m)ˣ)] with n hn
  obtain ⟨c, hc⟩ := Nat.dvd_factorial Nat.card_pos hn
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, ← hx, hc, map_one, ← Units.val_pow_eq_pow_val,
    pow_mul, hd]
  simp

theorem E_tend (t : 𝓞 k) : Tendsto (fun n : ℕ => integerToAdele t ^ n !) atTop (𝓝 (Eid t)) := by
  let f : ℕ → Ad k := fun n => integerToAdele t ^ n ! + 1 - Eid t
  have hf : ∀ n v, f n v = (if t ∈ v.asIdeal then algebraMap k (Ew k v) ((t ^ n ! + 1 : 𝓞 k) : k) else
      algebraMap k (Ew k v) ((t ^ n ! : 𝓞 k) : k)) := fun n v => by
    simp only [f, ad_sub, ad_add, Eid_apply, ← map_pow, oa_apply_eq_algebraMap, show ((1 : Ad k) v) = 1 from rfl]
    split_ifs <;> simp
  have h1 : ∀ᶠ n in atTop, ∀ v : Pl k, Valued.v (f n v) ≤ 1 :=
    Eventually.of_forall fun n v => by rw [hf]; split_ifs <;> exact v_int v _
  have h2 : ∀ v : Pl k, Tendsto (fun n => f n v) atTop (𝓝 1) := by
    intro v
    by_cases hv : t ∈ v.asIdeal
    · have : Tendsto (fun n : ℕ => algebraMap k (Ew k v) ((t ^ n ! : 𝓞 k) : k)) atTop (𝓝 0) :=
        tends_zero' fun m => by
          filter_upwards [eventually_ge_atTop m] with n hn
          exact v_mem_pow (Ideal.pow_le_pow_right (hn.trans (Nat.self_le_factorial n)) (Ideal.pow_mem_pow hv _))
      have := this.add_const 1
      simp only [zero_add] at this
      refine this.congr fun n => ?_
      rw [hf, if_pos hv]; simp
    · have : Tendsto (fun n : ℕ => algebraMap k (Ew k v) ((t ^ (n !) - 1 : 𝓞 k) : k)) atTop (𝓝 0) :=
        tends_zero' fun m => by
          filter_upwards [pow_fact_sub_one hv m] with n hn
          exact v_mem_pow hn
      have := this.add_const 1
      simp only [zero_add] at this
      refine this.congr fun n => ?_
      rw [hf, if_neg hv]; simp
  have hT := (ClassFieldsTheory.B.tends_ad' h1 h2).sub_const (1 - Eid t)
  simp only [f, add_sub_sub_cancel, sub_sub_cancel] at hT
  simpa using hT

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

def AdelicLattice₃ : AddSubgroup (Ad k ⊗[k] B) where
  carrier := {x | b.eV.symm x ∈ D.Λ}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by simpa using D.Λ.add_mem hx hy
  neg_mem' {x} hx := by simpa using D.Λ.neg_mem hx

theorem mem_Lh' {x} : x ∈ AdelicLattice₃ b ↔ b.eV.symm x ∈ D.Λ := Iff.rfl
theorem eV_mem_adelicLattice_iff (y : D.V) : b.eV y ∈ AdelicLattice₃ b ↔ y ∈ D.Λ := by simp [mem_Lh']
theorem coe_adelicLattice₂ : (AdelicLattice₃ b : Set (Ad k ⊗[k] B)) = b.eV '' D.Λ := by
  ext x; constructor
  · intro h; exact ⟨b.eV.symm x, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; exact (eV_mem_adelicLattice_iff b y).2 hy
theorem isOpen_adelicLattice₂ : IsOpen (AdelicLattice₃ b : Set (Ad k ⊗[k] B)) := by rw [coe_adelicLattice₂]; exact b.Λ_open
theorem isCompact_adelicLattice₂ : IsCompact (AdelicLattice₃ b : Set (Ad k ⊗[k] B)) := by rw [coe_adelicLattice₂]; exact b.Λ_cpt
theorem isClosed_adelicLattice₂ : IsClosed (AdelicLattice₃ b : Set (Ad k ⊗[k] B)) := (isCompact_adelicLattice₂ b).isClosed

omit [NumberField k] [IsCMField k] [StarRing B] [StarModule k B] [FiniteDimensional k B] in
theorem mul_cen {A : Type} [CommRing A] [Algebra k A] (c : k) (x : A ⊗[k] B) :
    x * ((1 : A) ⊗ₜ[k] algebraMap k B c) = algebraMap k A c • x := by
  induction x with
  | zero => simp
  | add x y h h' => simp [add_mul, h, h']
  | tmul a d =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← Algebra.commutes, ← Algebra.smul_def,
      TensorProduct.tmul_smul]
    exact (algebraMap_smul A c _).symm

def Act (a : Ad k) : Prop := ∀ x ∈ AdelicLattice₃ b, a • x ∈ AdelicLattice₃ b

instance csm : ContinuousSMul (Ad k) (Ad k ⊗[k] B) := IsModuleTopology.toContinuousSMul _ _

theorem act_oa_tau (z : D.Z) : Act b (integerToAdele (D.τ z)) := fun x hx => by
  have h2 := (eV_mem_adelicLattice_iff b _).2 (D.Λ.smul_mem (z : D.O) hx)
  rw [b.eV_lin, AddEquiv.apply_symm_apply, b.orderEmbedding_center, mul_cen] at h2
  exact h2

theorem act_one : Act b 1 := fun x hx => by simpa using hx
theorem act_mul {a c : Ad k} (ha : Act b a) (hc : Act b c) : Act b (a * c) := fun x hx => by
  rw [mul_smul]; exact ha _ (hc _ hx)
theorem act_sub {a c : Ad k} (ha : Act b a) (hc : Act b c) : Act b (a - c) := fun x hx => by
  rw [sub_smul]; exact sub_mem (ha _ hx) (hc _ hx)
theorem act_add {a c : Ad k} (ha : Act b a) (hc : Act b c) : Act b (a + c) := fun x hx => by
  rw [add_smul]; exact add_mem (ha _ hx) (hc _ hx)
theorem act_pow {a : Ad k} (ha : Act b a) (n : ℕ) : Act b (a ^ n) := by
  induction n with
  | zero => simpa using act_one b
  | succ n h => rw [pow_succ]; exact act_mul b h ha

theorem act_lim {f : ℕ → Ad k} {a : Ad k} (h : Tendsto f atTop (𝓝 a)) {x : Ad k ⊗[k] B}
    (hx : ∀ᶠ n in atTop, f n • x ∈ AdelicLattice₃ b) : a • x ∈ AdelicLattice₃ b :=
  (isClosed_adelicLattice₂ b).mem_of_tendsto (h.smul_const x) hx

theorem E_pow (z : D.Z) (j : ℕ) {x : Ad k ⊗[k] B} (h : integerToAdele (D.τ z) ^ j • x ∈ AdelicLattice₃ b) :
    Eid (D.τ z) • x ∈ AdelicLattice₃ b := by
  refine act_lim b (E_tend _) ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  have h1 : j ≤ n ! := hn.trans (Nat.self_le_factorial n)
  rw [← Nat.sub_add_cancel h1, pow_add, mul_smul]
  exact act_pow b (act_oa_tau b z) _ _ h

theorem E_act (z : D.Z) : Act b (Eid (D.τ z)) := fun x hx => E_pow b z 0 (by simpa using hx)

theorem val_zero {u : Pl k} {a : Ew k u} (h : ∀ n : ℕ, Valued.v a ≤ WithZero.exp (-(n : ℤ))) : a = 0 := by
  by_contra ha
  have h0 : Valued.v a ≠ 0 := (Valuation.ne_zero_iff _).2 ha
  obtain ⟨g, hg⟩ : ∃ g : ℤ, Valued.v a = WithZero.exp g := ⟨_, (WithZero.exp_log h0).symm⟩
  have := h ((-g).toNat + 1)
  rw [hg, WithZero.exp_le_exp] at this
  omega

theorem eq_zero_of_divisible_adelicLattice₂ {x : Ad k ⊗[k] B} (h : ∀ n : ℕ, 0 < n → ∃ y ∈ AdelicLattice₃ b, x = n • y) : x = 0 := by
  let e := Module.finBasis k B
  obtain ⟨M, hM, hMs⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (isCompact_adelicLattice₂ b)
  refine (e.baseChange (Ad k)).ext_elem fun i => ?_
  rw [map_zero, Finsupp.zero_apply]
  refine FiniteAdeleRing.ext _ fun u => ?_
  obtain ⟨p, hp, hpu⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.ex_prime u
  have : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
  have key : ((M : Ew k u) * ((e.baseChange (Ad k)).repr x i) u) = 0 := by
    refine val_zero fun n => ?_
    obtain ⟨y, hy, hxy⟩ := h (p ^ n) (pow_pos hp.pos n)
    have h1 := hMs y hy i
    have hs : ∀ (m : ℕ) (r : Ad k), (m • r) u = (m : Ew k u) * r u := fun m r => by
      rw [nsmul_eq_mul, ad_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply]
    have hr : ∀ (m : ℕ) (y : Ad k ⊗[k] B), ((e.baseChange (Ad k)).repr (m • y)) i =
        m • ((e.baseChange (Ad k)).repr y) i := fun m y => by
      rw [map_nsmul, Finsupp.smul_apply]
    have h2 : (M : Ew k u) * ((e.baseChange (Ad k)).repr x i) u =
        ((p ^ n : ℕ) : Ew k u) * ((e.baseChange (Ad k)).repr (M • y) i) u := by
      rw [hxy, hr, hs, hr, hs]; ring
    have h3 : Valued.v ((p ^ n : ℕ) : Ew k u) ≤ WithZero.exp (-(n : ℤ)) := by
      have := v_mem_pow (u := u) (x := (p : 𝓞 k) ^ n) (m := n) (Ideal.pow_mem_pow hpu n)
      simpa using this
    rw [h2, map_mul]
    calc _ ≤ WithZero.exp (-(n : ℤ)) * 1 := mul_le_mul' h3 (h1 u)
      _ = _ := mul_one _
  rcases mul_eq_zero.1 key with h0 | h0
  · exact absurd h0 (Nat.cast_ne_zero.2 hM.ne')
  · exact h0

theorem add_zero' (f : (Ad k ⊗[k] B) →+ (Ad k ⊗[k] B)) (h : ∀ y, f y ∈ AdelicLattice₃ b) (y) : f y = 0 :=
  eq_zero_of_divisible_adelicLattice₂ b fun n hn => ⟨f (((n : k)⁻¹) • y), h _, by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]⟩

def AdelicTraceForm₂ (x x' : Ad k ⊗[k] B) : Ad k := algebraMap k (Ad k) b.ξ * UnitaryShimuraModels.trA (dag B (adc C) x * x')
def AdelicRatCircleForm (x x' : Ad k ⊗[k] B) : UnitaryShimuraModels.RatModInt := b.χ (AdelicTraceForm₂ b x x')

theorem Ps_eV (y y' : D.V) : AdelicRatCircleForm b (b.eV y) (b.eV y') = D.ψ y y' := (b.ψ_eq y y').symm

theorem Ps_add_right (x x' x'' : Ad k ⊗[k] B) : AdelicRatCircleForm b x (x' + x'') = AdelicRatCircleForm b x x' + AdelicRatCircleForm b x x'' := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  obtain ⟨y', rfl⟩ := b.eV.surjective x'
  obtain ⟨y'', rfl⟩ := b.eV.surjective x''
  simp only [← map_add, Ps_eV b]

theorem Ps_sub_right (x x' x'' : Ad k ⊗[k] B) : AdelicRatCircleForm b x (x' - x'') = AdelicRatCircleForm b x x' - AdelicRatCircleForm b x x'' := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  obtain ⟨y', rfl⟩ := b.eV.surjective x'
  obtain ⟨y'', rfl⟩ := b.eV.surjective x''
  simp only [← map_sub, Ps_eV b]

theorem Ps_skew (x x' : Ad k ⊗[k] B) : AdelicRatCircleForm b x x' = -AdelicRatCircleForm b x' x := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  obtain ⟨y', rfl⟩ := b.eV.surjective x'
  simp only [Ps_eV b]; exact D.ψ_skew _ _

theorem Ps_adj (h x x' : Ad k ⊗[k] B) : AdelicRatCircleForm b (h * x) x' = AdelicRatCircleForm b x (dag B (adc C) h * x') := by
  simp [AdelicRatCircleForm, AdelicTraceForm₂, adjointInvolution_mul, mul_assoc]

theorem adjoint_smul (a : Ad k) (x : Ad k ⊗[k] B) : dag B (adc C) (a • x) = C.c a • dag B (adc C) x := by
  induction x with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul c d =>
    rw [TensorProduct.smul_tmul', dagger_tmul₂, dagger_tmul₂, TensorProduct.smul_tmul']
    simp [adc]

theorem Ps_smul (a : Ad k) (x x' : Ad k ⊗[k] B) : AdelicRatCircleForm b (a • x) x' = AdelicRatCircleForm b x (C.c a • x') := by
  simp [AdelicRatCircleForm, AdelicTraceForm₂, adjoint_smul]

theorem trA_smul (a : Ad k) (y : Ad k ⊗[k] B) : UnitaryShimuraModels.trA (a • y) = a * UnitaryShimuraModels.trA y := by
  have : LinearMap.mulLeft (Ad k) (a • y) = a • LinearMap.mulLeft (Ad k) y := by
    ext x; simp
  simp [UnitaryShimuraModels.trA, this]

theorem adelicTraceForm_smul_right₂ (a : Ad k) (x x' : Ad k ⊗[k] B) : AdelicTraceForm₂ b x (a • x') = a * AdelicTraceForm₂ b x x' := by
  simp only [AdelicTraceForm₂, mul_smul_comm, trA_smul]; ring

theorem adelicTraceForm_smul_left₂ (a : Ad k) (x x' : Ad k ⊗[k] B) : AdelicTraceForm₂ b (a • x) x' = C.c a * AdelicTraceForm₂ b x x' := by
  simp only [AdelicTraceForm₂, adjoint_smul, smul_mul_assoc, trA_smul]; ring

theorem perf {x : Ad k ⊗[k] B} : x ∈ AdelicLattice₃ b ↔ ∀ x' ∈ AdelicLattice₃ b, AdelicRatCircleForm b x x' = 0 := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  rw [eV_mem_adelicLattice_iff b, D.perf]
  constructor
  · intro h x' hx'
    obtain ⟨y', rfl⟩ := b.eV.surjective x'
    rw [Ps_eV b]; exact h _ ((eV_mem_adelicLattice_iff b _).1 hx')
  · intro h y' hy'
    rw [← Ps_eV b]; exact h _ ((eV_mem_adelicLattice_iff b _).2 hy')

theorem perf' {x : Ad k ⊗[k] B} (h : ∀ x' ∈ AdelicLattice₃ b, AdelicRatCircleForm b x' x = 0) : x ∈ AdelicLattice₃ b :=
  (perf b).2 fun x' hx' => by rw [Ps_skew, h _ hx', neg_zero]

theorem nondeg {x : Ad k ⊗[k] B} (h : ∀ x', AdelicRatCircleForm b x x' = 0) : x = 0 :=
  eq_zero_of_divisible_adelicLattice₂ b fun n hn => ⟨((n : k)⁻¹) • x, (perf b).2 fun x' _ => by
    rw [← algebraMap_smul (Ad k), Ps_smul b]; exact h _, by
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]⟩

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

variable (k B) in
theorem exists_Lr : ∃ L : (Ad k ⊗[k] B) →ₗ[Ad k] Ad k, Continuous L ∧ ∀ a, L (a ⊗ₜ[k] (1 : B)) = a := by
  let ℓ : B →ₗ[k] k := ((Module.finrank k B : k)⁻¹) • ((LinearMap.trace k B).comp (LinearMap.mul k B))
  have h1 : ℓ 1 = 1 := by
    have h0 : (Module.finrank k B : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have h2 : LinearMap.mul k B 1 = LinearMap.id := by ext; simp
    simp only [ℓ, LinearMap.smul_apply, LinearMap.comp_apply, h2, LinearMap.trace_id, smul_eq_mul]
    exact inv_mul_cancel₀ h0
  let L : (Ad k ⊗[k] B) →ₗ[Ad k] Ad k :=
    (TensorProduct.AlgebraTensorModule.rid k (Ad k) (Ad k)).toLinearMap ∘ₗ (LinearMap.baseChange (Ad k) ℓ)
  refine ⟨L, IsModuleTopology.continuous_of_linearMap L, fun a => ?_⟩
  simp [L, h1]

variable (k B) in
def AdelicScalarRetraction : (Ad k ⊗[k] B) →ₗ[Ad k] Ad k := (exists_Lr k B).choose
theorem Lr_cont : Continuous (AdelicScalarRetraction k B) := (exists_Lr k B).choose_spec.1
theorem Lr_t (a : Ad k) : AdelicScalarRetraction k B (a ⊗ₜ[k] (1 : B)) = a := (exists_Lr k B).choose_spec.2 a
theorem t1_inj {a a' : Ad k} (h : a ⊗ₜ[k] (1 : B) = a' ⊗ₜ[k] (1 : B)) : a = a' := by
  rw [← Lr_t (B := B) a, h, Lr_t]
theorem t1_smul (a : Ad k) (x : Ad k ⊗[k] B) : (a ⊗ₜ[k] (1 : B)) * x = a • x := by
  rw [Algebra.smul_def]; rfl

theorem nsmul_cancel {n : ℕ} (hn : 0 < n) {x y : Ad k ⊗[k] B} (h : n • x = n • y) : x = y := by
  have := congrArg (fun z => ((n : k)⁻¹) • z) h
  simpa [← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne' : (n : k) ≠ 0)] using this

theorem nat_tend : Tendsto (fun n : ℕ => ((n ! : ℕ) : Ad k)) atTop (𝓝 0) := by
  let f : ℕ → Ad k := fun n => ((n ! : ℕ) : Ad k) + 1
  have hf : ∀ n v, f n v = algebraMap k (Ew k v) (((n ! + 1 : ℕ) : 𝓞 k) : k) := fun n v => by
    simp only [f, ad_add, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply, show ((1 : Ad k) v) = 1 from rfl]; simp
  have h1 : ∀ᶠ n in atTop, ∀ v : Pl k, Valued.v (f n v) ≤ 1 :=
    Eventually.of_forall fun n v => by rw [hf]; exact v_int v _
  have h2 : ∀ v : Pl k, Tendsto (fun n => f n v) atTop (𝓝 1) := by
    intro v
    obtain ⟨p, hp, hpv⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.ex_prime v
    have : Tendsto (fun n : ℕ => algebraMap k (Ew k v) (((n ! : ℕ) : 𝓞 k) : k)) atTop (𝓝 0) :=
      tends_zero' fun m => by
        filter_upwards [eventually_ge_atTop (p ^ m)] with n hn
        obtain ⟨c, hc⟩ := Nat.dvd_factorial (pow_pos hp.pos m) hn
        refine v_mem_pow ?_
        rw [hc]; push_cast
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpv m)
    have := this.add_const 1
    simp only [zero_add] at this
    refine this.congr fun n => ?_
    rw [hf]; simp
  have := (ClassFieldsTheory.B.tends_ad' h1 h2).sub_const 1
  simpa [f] using this

theorem eventually_smul_adelicLattice_mem {f : ℕ → Ad k} (hf : Tendsto f atTop (𝓝 0)) {S : Set (Ad k ⊗[k] B)} (hS : S ∈ 𝓝 0) :
    ∀ᶠ n in atTop, ∀ y ∈ AdelicLattice₃ b, f n • y ∈ S := by
  have : ∀ᶠ a in 𝓝 (0 : Ad k), ∀ y ∈ AdelicLattice₃ b, a • y ∈ S :=
    (isCompact_adelicLattice₂ b).eventually_forall_of_forall_eventually fun y _ => by
      have hc := (continuous_smul (M := Ad k) (X := Ad k ⊗[k] B)).tendsto (0, y)
      exact hc.eventually (by simpa using hS)
  exact hf this

theorem exM : ∃ M : ℕ, 0 < M ∧ M • (1 : Ad k ⊗[k] B) ∈ AdelicLattice₃ b := by
  obtain ⟨n, hn, h⟩ := D.tors (b.eV.symm 1)
  exact ⟨n, hn, by simpa [map_nsmul] using (eV_mem_adelicLattice_iff b _).2 h⟩

abbrev gv (g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : Ad k ⊗[k] B := (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val
theorem groupVal_mul (g h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : gv (g * h) = gv g * gv h := rfl
theorem groupVal_one : gv (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) = 1 := rfl
theorem groupVal_inv_mul (g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : gv g⁻¹ * gv g = 1 := by rw [← groupVal_mul, inv_mul_cancel, groupVal_one]
theorem groupVal_mul_inv (g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : gv g * gv g⁻¹ = 1 := by rw [← groupVal_mul, mul_inv_cancel, groupVal_one]
theorem continuous_gv : Continuous (gv : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C → Ad k ⊗[k] B) :=
  Units.continuous_val.comp continuous_subtype_val
theorem continuous_gv_inv : Continuous (fun g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C => gv g⁻¹) := continuous_gv.comp continuous_inv

theorem eV_smul_eq_gv_mul (δ : D.G) (y : D.V) : b.eV (δ • y) = gv (b.eG δ) * b.eV y := b.groupEquiv_smul δ y
theorem act_gv' (δ : D.G) (y : D.V) : b.eV (δ⁻¹ • y) = gv (b.eG δ)⁻¹ * b.eV y := by
  rw [eV_smul_eq_gv_mul b, map_inv]

def StabilisesAdelicLattice (g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) : Prop := (∀ x ∈ AdelicLattice₃ b, gv g * x ∈ AdelicLattice₃ b) ∧ ∀ x ∈ AdelicLattice₃ b, gv g⁻¹ * x ∈ AdelicLattice₃ b

theorem stab_iff (δ : D.G) : (∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) ↔ StabilisesAdelicLattice b (b.eG δ) := by
  constructor
  · intro h
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, rfl⟩ := b.eV.surjective x
      rw [← eV_smul_eq_gv_mul b, eV_mem_adelicLattice_iff b, h]; exact (eV_mem_adelicLattice_iff b _).1 hx
    · obtain ⟨y, rfl⟩ := b.eV.surjective x
      rw [← act_gv' b, eV_mem_adelicLattice_iff b, ← h, smul_inv_smul]; exact (eV_mem_adelicLattice_iff b _).1 hx
  · rintro ⟨h1, h2⟩ y
    constructor
    · intro hy
      have := h2 _ ((eV_mem_adelicLattice_iff b _).2 hy)
      rwa [← act_gv' b, inv_smul_smul, eV_mem_adelicLattice_iff b] at this
    · intro hy
      have := h1 _ ((eV_mem_adelicLattice_iff b _).2 hy)
      rwa [← eV_smul_eq_gv_mul b, eV_mem_adelicLattice_iff b] at this

theorem StabilisesAdelicLattice.inv {g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (h : StabilisesAdelicLattice b g) : StabilisesAdelicLattice b g⁻¹ := ⟨h.2, by simpa using h.1⟩
theorem StabilisesAdelicLattice.mul {g g' : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C} (h : StabilisesAdelicLattice b g) (h' : StabilisesAdelicLattice b g') : StabilisesAdelicLattice b (g * g') :=
  ⟨fun x hx => by rw [groupVal_mul, mul_assoc]; exact h.1 _ (h'.1 _ hx),
   fun x hx => by rw [mul_inv_rev, groupVal_mul, mul_assoc]; exact h'.2 _ (h.2 _ hx)⟩

def LevelFixedPoints₂ (i : UnitaryShimuraModels.Lev D) : Set (Ad k ⊗[k] B) := b.eV '' {y | UnitaryShimuraModels.Lev.Pts i y}

theorem levelFixedPoints_finite (i : UnitaryShimuraModels.Lev D) : (LevelFixedPoints₂ b i).Finite := by
  refine Set.Finite.image _ ?_
  have : {y | UnitaryShimuraModels.Lev.Pts i y} = Set.range (fun j => (i.n : ℚ)⁻¹ • D.e j) ∪ Set.range i.x := by
    ext y; simp [UnitaryShimuraModels.Lev.Pts, eq_comm]
  rw [this]
  exact (Set.finite_range _).union (Set.finite_range _)

theorem mem_K (i : UnitaryShimuraModels.Lev D) (g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) :
    g ∈ b.K i ↔ StabilisesAdelicLattice b g ∧ ∀ q ∈ LevelFixedPoints₂ b i, gv g * q - q ∈ AdelicLattice₃ b := by
  constructor
  · rintro ⟨δ, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨(stab_iff b δ).1 h1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    change gv (b.eG δ) * b.eV y - b.eV y ∈ AdelicLattice₃ b
    rw [← eV_smul_eq_gv_mul b, ← map_sub, eV_mem_adelicLattice_iff b]
    rcases hy with ⟨j, rfl⟩ | ⟨s, rfl⟩
    · exact h2 j
    · exact h3 s
  · rintro ⟨h1, h2⟩
    refine ⟨b.eG.symm g, ⟨?_, fun j => ?_, fun s => ?_⟩, by simp⟩
    · rw [stab_iff b]; simpa using h1
    · have := h2 _ ⟨_, Or.inl ⟨j, rfl⟩, rfl⟩
      rw [← eV_mem_adelicLattice_iff b, map_sub, eV_smul_eq_gv_mul b]; simpa using this
    · have := h2 _ ⟨_, Or.inr ⟨s, rfl⟩, rfl⟩
      rw [← eV_mem_adelicLattice_iff b, map_sub, eV_smul_eq_gv_mul b]; simpa using this

theorem sub_one_mul_mem_adelicLattice_mem_nhds {Q : Set (Ad k ⊗[k] B)} (hQ : IsCompact Q) : {h | ∀ q ∈ Q, (h - 1) * q ∈ AdelicLattice₃ b} ∈ 𝓝 (1 : Ad k ⊗[k] B) :=
  hQ.eventually_forall_of_forall_eventually fun q _ => by
    have hc : Continuous fun z : (Ad k ⊗[k] B) × (Ad k ⊗[k] B) => (z.1 - 1) * z.2 := by fun_prop
    exact (hc.tendsto (1, q)).eventually ((isOpen_adelicLattice₂ b).mem_nhds (by simp))

theorem K_open (i : UnitaryShimuraModels.Lev D) : IsOpen (b.K i : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) := by
  refine Subgroup.isOpen_of_mem_nhds (b.K i) (g := 1) ?_
  have T := sub_one_mul_mem_adelicLattice_mem_nhds b ((isCompact_adelicLattice₂ b).union (levelFixedPoints_finite b i).isCompact)
  have h1 := continuous_gv.continuousAt.preimage_mem_nhds (x := (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) T
  have h2 := continuous_gv_inv.continuousAt.preimage_mem_nhds (x := (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) (by rw [inv_one, groupVal_one]; exact T)
  filter_upwards [h1, h2] with g a1 a2
  have e : ∀ (h x : Ad k ⊗[k] B), h * x = (h - 1) * x + x := fun h x => by rw [sub_mul, one_mul, sub_add_cancel]
  rw [SetLike.mem_coe, mem_K b]
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_⟩, fun q hq => ?_⟩
  · rw [e]; exact add_mem (a1 x (Or.inl hx)) hx
  · rw [e]; exact add_mem (a2 x (Or.inl hx)) hx
  · have := a1 q (Or.inr hq)
    rw [sub_mul, one_mul] at this; exact this

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

variable (k B) in
def RationalAdelicScalars : Set (Ad k ⊗[k] B) := {x | ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k, x = ν ⊗ₜ[k] (1 : B)}

theorem isClosed_QS : IsClosed (RationalAdelicScalars k B) := by
  have h1 : IsClosed {x : Ad k ⊗[k] B | x = (AdelicScalarRetraction k B x) ⊗ₜ[k] (1 : B)} :=
    isClosed_eq continuous_id ((cont_tmul (1 : B)).comp Lr_cont)
  have h2 : IsClosed {x : Ad k ⊗[k] B | AdelicScalarRetraction k B x ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k} :=
    (Subring.isClosed_topologicalClosure _).preimage Lr_cont
  convert h1.inter h2 using 1
  ext x; constructor
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨by simp [Lr_t], by simpa [Lr_t] using hν⟩
  · rintro ⟨h, h'⟩; exact ⟨_, h', h⟩

theorem similitude_mul_eq_one_of_inverse {h h' : Ad k ⊗[k] B} (h1 : h * h' = 1) (h2 : h' * h = 1) {ν ν' : Ad k}
    (e : dag B (adc C) h * h = ν ⊗ₜ[k] (1 : B)) (e' : dag B (adc C) h' * h' = ν' ⊗ₜ[k] (1 : B)) : ν * ν' = 1 := by
  have a1 : dag B (adc C) h' = (ν' ⊗ₜ[k] (1 : B)) * h := by
    rw [← e', mul_assoc, h2, mul_one]
  have a2 : h' * dag B (adc C) h' = ν' ⊗ₜ[k] (1 : B) := by
    rw [a1, ← mul_assoc, ← UnitarySimilitudeShimura.cen, mul_assoc, h2, mul_one]
  have a3 : (ν ⊗ₜ[k] (1 : B)) * (ν' ⊗ₜ[k] (1 : B)) = 1 := by
    rw [← e, ← a2]
    calc dag B (adc C) h * h * (h' * dag B (adc C) h') = dag B (adc C) h * (h * h') * dag B (adc C) h' := by
          simp only [mul_assoc]
      _ = dag B (adc C) (h' * h) := by rw [h1, mul_one, adjointInvolution_mul]
      _ = 1 := by rw [h2, dagger_one]
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul] at a3
  have := congrArg (AdelicScalarRetraction k B) a3
  rw [Lr_t, Algebra.TensorProduct.one_def, Lr_t] at this
  exact this

theorem K_cpt (i : UnitaryShimuraModels.Lev D) : IsCompact (b.K i : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) := by
  have hI : Topology.IsInducing (fun x : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C => (gv x, gv x⁻¹)) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.isInd
  rw [hI.isCompact_iff]
  obtain ⟨M, hM, hMl⟩ := exM b
  let Q₁ : Set (Ad k ⊗[k] B) := (fun x => ((M : k)⁻¹) • x) '' (AdelicLattice₃ b : Set (Ad k ⊗[k] B))
  have hQ₁ : IsCompact Q₁ := (isCompact_adelicLattice₂ b).image (by
    have : (fun x : Ad k ⊗[k] B => ((M : k)⁻¹) • x) = fun x => algebraMap k (Ad k) ((M : k)⁻¹) • x := by
      ext x; rw [algebraMap_smul]
    rw [this]; fun_prop)
  have sub₁ : ∀ h : Ad k ⊗[k] B, (∀ x ∈ AdelicLattice₃ b, h * x ∈ AdelicLattice₃ b) → h ∈ Q₁ := fun h hh => by
    refine ⟨M • h, ?_, ?_⟩
    · have := hh _ hMl
      rw [mul_smul_comm, mul_one] at this; exact this
    · simp only [← Nat.cast_smul_eq_nsmul k, smul_smul]
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), one_smul]
  let Cl : Set ((Ad k ⊗[k] B) × (Ad k ⊗[k] B)) := {p | p.1 * p.2 = 1} ∩ {p | p.2 * p.1 = 1} ∩
    {p | dag B (adc C) p.1 * p.1 ∈ RationalAdelicScalars k B} ∩ {p | dag B (adc C) p.2 * p.2 ∈ RationalAdelicScalars k B} ∩
    {p | ∀ x ∈ AdelicLattice₃ b, p.1 * x ∈ AdelicLattice₃ b} ∩ {p | ∀ x ∈ AdelicLattice₃ b, p.2 * x ∈ AdelicLattice₃ b} ∩
    {p | ∀ q ∈ LevelFixedPoints₂ b i, p.1 * q - q ∈ AdelicLattice₃ b}
  have hdag := cont_groupAlgebraAdjoint (B := B) C
  have hCl : IsClosed Cl := by
    refine IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter (IsClosed.inter
      (isClosed_eq (by fun_prop) continuous_const) (isClosed_eq (by fun_prop) continuous_const))
      (isClosed_QS.preimage ?_)) (isClosed_QS.preimage ?_)) ?_) ?_) ?_
    · exact (hdag.comp continuous_fst).mul continuous_fst
    · exact (hdag.comp continuous_snd).mul continuous_snd
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => (isClosed_adelicLattice₂ b).preimage (by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => (isClosed_adelicLattice₂ b).preimage (by fun_prop)
    · simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun _ => (isClosed_adelicLattice₂ b).preimage (by fun_prop)
  have hEq : (fun x : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C => (gv x, gv x⁻¹)) '' (b.K i : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) = Cl := by
    ext p; constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_K b i g).1 hg
      obtain ⟨ν, hν⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_unitarySimilitudes_iff.1 g.2
      obtain ⟨ν', hν'⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_unitarySimilitudes_iff.1 (g⁻¹).2
      exact ⟨⟨⟨⟨⟨⟨groupVal_mul_inv g, groupVal_inv_mul g⟩, ⟨_, (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2, hν⟩⟩, ⟨_, (ν' : UnitarySimilitudeShimura.RationalFiniteAdeles k).2, hν'⟩⟩, h1⟩, h2⟩, h3⟩
    · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, ⟨ν, hν, e⟩⟩, ⟨ν', hν', e'⟩⟩, a1⟩, a2⟩, a3⟩
      have hu := similitude_mul_eq_one_of_inverse h1 h2 e e'
      let νu : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ := ⟨⟨ν, hν⟩, ⟨ν', hν'⟩, Subtype.ext hu, Subtype.ext (by rw [mul_comm] at hu; exact hu)⟩
      let x : UnitaryTraceComparison.FiniteAdelicUnits k B := ⟨p.1, p.2, h1, h2⟩
      let g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C := ⟨x, UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_unitarySimilitudes_iff.2 ⟨νu, e⟩⟩
      refine ⟨g, ?_, rfl⟩
      rw [SetLike.mem_coe, mem_K b]
      exact ⟨⟨a1, a2⟩, a3⟩
  rw [hEq]
  refine (hQ₁.prod hQ₁).of_isClosed_subset hCl ?_
  rintro p ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, a1⟩, a2⟩, -⟩
  exact ⟨sub₁ _ a1, sub₁ _ a2⟩

def lvN (n : ℕ) (hn : 3 ≤ n) : UnitaryShimuraModels.Lev D := ⟨n, 4, 0, 1, Fin.elim0, hn, le_rfl, one_pos, fun s => s.elim0⟩

theorem K_tor {i : UnitaryShimuraModels.Lev D} {δ : D.G} (h : δ ∈ i.K) {y : D.V} (hy : i.n • y ∈ D.Λ) : δ • y - y ∈ D.Λ := by
  have hn : 0 < i.n := lt_of_lt_of_le (by norm_num) i.hn
  obtain ⟨c, z, hz, e⟩ := D.e_span i.n _ hn hy
  have hq : ((i.n : ℚ)⁻¹) • (i.n • y) = y := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]
  have hq' : ((i.n : ℚ)⁻¹) • (i.n • z) = z := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne'), one_smul]
  have e2 : y = ∑ j, c j • ((i.n : ℚ)⁻¹ • D.e j) + z := by
    rw [← hq, e, smul_add, hq', Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  let f : D.V →+ D.V := DistribMulAction.toAddMonoidHom D.V δ - AddMonoidHom.id _
  have hf : ∀ y, f y = δ • y - y := fun y => rfl
  rw [← hf, e2, map_add, map_sum]
  refine D.Λ.add_mem (D.Λ.sum_mem fun j _ => ?_) ?_
  · rw [map_zsmul, hf]; exact zsmul_mem (h.2.1 j) _
  · rw [hf]; exact D.Λ.sub_mem ((h.1 z).2 hz) hz

theorem K_small (i : UnitaryShimuraModels.Lev D) {U : Subgroup (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)} (hU : IsOpen (U : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C))) :
    ∃ j : UnitaryShimuraModels.Lev D, b.K j ≤ b.K i ⊓ U ∧ ∀ a : D.G, (∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ) → ∀ x ∈ j.K, a * x * a⁻¹ ∈ j.K := by
  have hI : Topology.IsInducing (fun x : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C => (gv x, gv x⁻¹)) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.isInd
  obtain ⟨M, hM, hMl⟩ := exM b
  have hU1 : (U : Set (UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C)) ∈ 𝓝 (1 : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) := hU.mem_nhds (one_mem U)
  rw [hI.nhds_eq_comap, Filter.mem_comap] at hU1
  obtain ⟨T, hT, hTU⟩ := hU1
  have hT' : T ∈ 𝓝 ((1 : Ad k ⊗[k] B), (1 : Ad k ⊗[k] B)) := by simpa [groupVal_one] using hT
  obtain ⟨T₁, h₁, T₂, h₂, hTT⟩ := mem_nhds_prod_iff.1 hT'
  have hS : {y : Ad k ⊗[k] B | 1 + y ∈ T₁ ∩ T₂} ∈ 𝓝 0 := by
    have hc : Continuous fun y : Ad k ⊗[k] B => 1 + y := by fun_prop
    have h3 : (T₁ ∩ T₂) ∈ 𝓝 ((fun y : Ad k ⊗[k] B => 1 + y) 0) := by
      simp only [add_zero]; exact inter_mem h₁ h₂
    exact hc.continuousAt.preimage_mem_nhds h3
  obtain ⟨n₀, hn₀⟩ := (eventually_smul_adelicLattice_mem b nat_tend hS).exists
  have hi : 0 < i.n := lt_of_lt_of_le (by norm_num) i.hn
  have hn₁ : 0 < n₀ ! := Nat.factorial_pos _
  set n₁ := n₀ ! with hn₁d
  have hc : 0 < i.m := i.hm
  let N := i.n * (M * n₁ * i.m)
  have hN : 3 ≤ N := i.hn.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hN0 : 0 < N := by positivity
  let j : UnitaryShimuraModels.Lev D := lvN N hN
  have key : ∀ δ ∈ j.K, gv (b.eG δ) ∈ T₁ ∩ T₂ := fun δ hδ => by
    let y₀ := b.eV.symm (M • (1 : Ad k ⊗[k] B))
    let y₁ := ((N : ℚ)⁻¹) • y₀
    have e1 : N • y₁ = y₀ := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN0.ne'), one_smul]
    have hz : δ • y₁ - y₁ ∈ D.Λ := K_tor hδ (by change N • y₁ ∈ D.Λ; rw [e1]; exact hMl)
    have e2 : N • (δ • y₁ - y₁) = δ • y₀ - y₀ := by rw [nsmul_sub, smul_comm, e1]
    set z := b.eV (δ • y₁ - y₁) with hzd
    have hy₀ : b.eV y₀ = M • (1 : Ad k ⊗[k] B) := by simp [y₀]
    have e3 : N • z = M • gv (b.eG δ) - M • (1 : Ad k ⊗[k] B) := by
      rw [hzd, ← map_nsmul, e2, map_sub, eV_smul_eq_gv_mul b, hy₀, mul_smul_comm, mul_one]
    have e4 : M • (n₁ • ((i.n * i.m) • z)) = M • (gv (b.eG δ) - 1) := by
      rw [smul_smul, smul_smul, smul_sub, ← e3]
      congr 1
      simp only [N]; ring
    have e5 := nsmul_cancel hM e4
    have hm : (i.n * i.m) • z ∈ AdelicLattice₃ b := nsmul_mem ((eV_mem_adelicLattice_iff b _).2 hz) _
    have := hn₀ _ hm
    rw [Nat.cast_smul_eq_nsmul] at this
    simp only [Set.mem_setOf_eq] at this
    rw [e5] at this
    simpa using this
  refine ⟨j, fun g hg => ?_, fun a ha x hx => ?_⟩
  · obtain ⟨δ, hδ, rfl⟩ := hg
    refine ⟨⟨δ, ⟨hδ.1, fun l => K_tor hδ ?_, fun s => K_tor hδ ?_⟩, rfl⟩, ?_⟩
    · change N • ((i.n : ℚ)⁻¹ • D.e l) ∈ D.Λ
      have hq : i.n • ((i.n : ℚ)⁻¹ • D.e l) = D.e l := by
        rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hi.ne'), one_smul]
      have : N • ((i.n : ℚ)⁻¹ • D.e l) = (M * n₁ * i.m) • D.e l := by
        calc N • ((i.n : ℚ)⁻¹ • D.e l) = ((M * n₁ * i.m) * i.n) • ((i.n : ℚ)⁻¹ • D.e l) := by
              simp only [N]; rw [mul_comm]
          _ = (M * n₁ * i.m) • (i.n • ((i.n : ℚ)⁻¹ • D.e l)) := mul_smul _ _ _
          _ = _ := by rw [hq]
      rw [this]; exact nsmul_mem (D.e_mem l) _
    · change N • i.x s ∈ D.Λ
      have : N • i.x s = (i.n * (M * n₁)) • (i.m • i.x s) := by rw [smul_smul]; simp only [N]; ring_nf
      rw [this]; exact nsmul_mem (i.hx s) _
    · have a1 := (key δ hδ).1
      have a2 := (key _ (inv_mem hδ)).2
      rw [map_inv] at a2
      exact hTU (hTT ⟨a1, a2⟩)
  · have ha' : ∀ y, a⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by rw [← ha, smul_inv_smul]
    refine ⟨fun y => ?_, fun l => ?_, fun s => s.elim0⟩
    · rw [mul_smul, mul_smul, ha, hx.1, ha']
    · set q := (N : ℚ)⁻¹ • D.e l with hq
      have e1 : N • q = D.e l := by
        rw [hq, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hN0.ne'), one_smul]
      have h1 : x • a⁻¹ • q - a⁻¹ • q ∈ D.Λ := K_tor hx (by
        change N • a⁻¹ • q ∈ D.Λ
        rw [smul_comm, e1, ha']; exact D.e_mem l)
      have h2 := (ha _).2 h1
      rw [smul_sub, smul_inv_smul] at h2
      change (a * x * a⁻¹) • q - q ∈ D.Λ
      rwa [mul_smul, mul_smul]

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

def IsIntegerLimit (a : Ad k) : Prop := ∀ N : ℕ, 0 < N → ∃ m : ℤ, ∃ r ∈ finiteIntegralAdeles k, a - (m : Ad k) = (N : Ad k) * r

theorem nat_inv_mul {N : ℕ} (h : 0 < N) : algebraMap k (Ad k) ((N : k)⁻¹) * (N : Ad k) = 1 := by
  have : (N : Ad k) = algebraMap k (Ad k) (N : k) := by simp
  rw [this, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 h.ne'), map_one]

theorem natCast_mem_finR (N : ℕ) : (N : Ad k) ∈ finiteIntegralAdeles k := natCast_mem _ N

theorem isIntegerLimit_of_valued_le_one {a : Ad k} (ha : a ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (h : ∀ u, Valued.v (a u) ≤ 1) : IsIntegerLimit a := fun N hN => by
  have hU : IsOpen {x : Ad k | algebraMap k (Ad k) ((N : k)⁻¹) * (x - a) ∈ finiteIntegralAdeles k} :=
    (isOpen_finiteIntegralAdeles (E := k)).preimage (by fun_prop)
  have haU : a ∈ {x : Ad k | algebraMap k (Ad k) ((N : k)⁻¹) * (x - a) ∈ finiteIntegralAdeles k} := by
    simp [zero_mem]
  obtain ⟨x, hxU, r, rfl⟩ := mem_closure_iff.1 ha _ hU haU
  set t := algebraMap k (Ad k) ((N : k)⁻¹) *
    (((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r - a) with ht
  have e : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r - a = (N : Ad k) * t := by
    rw [ht, ← mul_assoc, mul_comm (N : Ad k), nat_inv_mul hN, one_mul]
  have hr : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r ∈ finiteIntegralAdeles k := by
    have : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) r = (N : Ad k) * t + a := by rw [← e]; ring
    rw [this]
    exact add_mem (mul_mem (natCast_mem_finR N) hxU) h
  have hi : IsIntegral ℤ (algebraMap ℚ k r) := (algebraMap_mem_finiteIntegralAdeles_iff _).1 hr
  have hi' : IsIntegral ℤ r := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ k).injective).1 hi
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  refine ⟨m, -t, neg_mem hxU, ?_⟩
  have : ((algebraMap k (Ad k)).comp (algebraMap ℚ k)) (algebraMap ℤ ℚ m) = (m : Ad k) := by simp
  rw [this] at e
  rw [mul_neg, ← e]; ring

theorem chi_surj : Function.Surjective b.χ := fun x => by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hd : (Module.finrank ℚ k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  refine ⟨algebraMap k (Ad k) (algebraMap ℚ k (r / Module.finrank ℚ k)), ?_⟩
  rw [b.χ_rat, Algebra.trace_algebraMap]
  simp only [nsmul_eq_mul]
  rw [mul_div_cancel₀ _ hd]

theorem chi_mul_eq_zero_of_isIntegerLimit {ε : Ad k} (hε : IsIntegerLimit ε) {a : Ad k} (ha : b.χ a = 0) : b.χ (ε * a) = 0 := by
  obtain ⟨N, hN, hNa⟩ := den_ad a
  obtain ⟨m, r, hr, e⟩ := hε N hN
  have e1 : ε * a = m • a + r * (N • a) := by
    have : ε = (m : Ad k) + (N : Ad k) * r := by rw [← e]; ring
    rw [this, zsmul_eq_mul, nsmul_eq_mul]; ring
  rw [e1, map_add, map_zsmul, ha, smul_zero, zero_add]
  exact b.χ_int _ (mul_mem hr hNa)

theorem exists_F {ε : Ad k} (hε : IsIntegerLimit ε) : ∃ F : UnitaryShimuraModels.RatModInt →+ UnitaryShimuraModels.RatModInt, ∀ a, F (b.χ a) = b.χ (ε * a) := by
  let s := Function.surjInv (chi_surj b)
  have hs : ∀ x, b.χ (s x) = x := Function.surjInv_eq _
  have h0 : ∀ a c, b.χ a = b.χ c → b.χ (ε * a) = b.χ (ε * c) := fun a c h => by
    have := chi_mul_eq_zero_of_isIntegerLimit b hε (a := a - c) (by rw [map_sub, h, sub_self])
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  refine ⟨AddMonoidHom.mk' (fun x => b.χ (ε * s x)) fun x y => ?_, fun a => h0 _ _ (hs _)⟩
  rw [← map_add, ← mul_add]
  exact h0 _ _ (by rw [map_add, hs, hs, hs])

theorem exists_u {ε ε' : Ad k} (hε : IsIntegerLimit ε) (hε' : IsIntegerLimit ε') (h : ε * ε' = 1) :
    ∃ u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt, ∀ a, b.χ (ε * a) = u (b.χ a) := by
  obtain ⟨F, hF⟩ := exists_F b hε
  obtain ⟨F', hF'⟩ := exists_F b hε'
  refine ⟨{ toFun := F, invFun := F', left_inv := fun x => ?_, right_inv := fun x => ?_, map_add' := map_add F },
    fun a => (hF a).symm⟩
  · obtain ⟨a, rfl⟩ := chi_surj b x
    rw [hF, hF', ← mul_assoc, mul_comm ε', h, one_mul]
  · obtain ⟨a, rfl⟩ := chi_surj b x
    rw [hF', hF, ← mul_assoc, h, one_mul]

theorem eV_rat (c : ℚ) (y : D.V) : b.eV (c • y) = algebraMap k (Ad k) (c : k) • b.eV y := by
  rw [algebraMap_smul]
  simpa using map_ratCast_smul b.eV ℚ k c y

theorem c_rat (c : ℚ) : C.c (algebraMap k (Ad k) (c : k)) = algebraMap k (Ad k) (c : k) := by
  rw [C.ext]; congr 1; exact map_ratCast (starRingEnd k) c

theorem Ps_g (g : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C) (x x' : Ad k ⊗[k] B) :
    AdelicRatCircleForm b (gv g * x) (gv g * x') = AdelicRatCircleForm b x ((dag B (adc C) (gv g) * gv g) * x') := by
  rw [Ps_adj b, mul_assoc]

theorem sim_psi {δ : D.G} {c : ℚ} {u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt} :
    (∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (c • y) y')) ↔
    ∀ x x', AdelicRatCircleForm b x ((dag B (adc C) (gv (b.eG δ)) * gv (b.eG δ)) * x') =
      u (AdelicRatCircleForm b (algebraMap k (Ad k) (c : k) • x) x') := by
  constructor
  · intro h x x'
    obtain ⟨y, rfl⟩ := b.eV.surjective x
    obtain ⟨y', rfl⟩ := b.eV.surjective x'
    rw [← Ps_g b, ← eV_smul_eq_gv_mul b, ← eV_smul_eq_gv_mul b, Ps_eV b, h, ← eV_rat b, Ps_eV b]
  · intro h y y'
    rw [← Ps_eV b, eV_smul_eq_gv_mul b, eV_smul_eq_gv_mul b, Ps_g b, h, ← eV_rat b, Ps_eV b]

theorem sim_of {δ : D.G} {c : ℚ} (hc : 0 < c) (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) (hs : UnitarySimilitudeShimura.Sim C (1 : B) (b.eG δ).1 ν)
    (hv : ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = Valued.v (c : Ew k u)) : D.Sim δ c := by
  have hc0 : (c : ℚ) ≠ 0 := hc.ne'
  set n1 : Ad k := ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hn1
  set n2 : Ad k := (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) with hn2
  have h12 : n1 * n2 = 1 := by
    exact congrArg Subtype.val (Units.mul_inv ν)
  have hvc : ∀ u : Pl k, Valued.v (c : Ew k u) ≠ 0 := fun u => by
    have : (c : Ew k u) ≠ 0 := by
      have : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
      exact Rat.cast_ne_zero.2 hc0
    exact (Valuation.ne_zero_iff _).2 this
  have hv2 : ∀ u : Pl k, Valued.v (n2 u) = (Valued.v (c : Ew k u))⁻¹ := fun u => by
    have h := congrArg (fun x : Ad k => Valued.v (x u)) h12
    simp only [ad_mul, map_mul, hv u] at h
    have h1 : Valued.v ((1 : Ad k) u) = 1 := map_one _
    rw [h1] at h
    exact eq_inv_of_mul_eq_one_right h
  have hε : IsIntegerLimit (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * n1) := isIntegerLimit_of_valued_le_one (mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2)
    fun u => by
      rw [ad_mul, map_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, hv u, Rat.cast_inv, map_inv₀, inv_mul_cancel₀ (hvc u)]
  have hε' : IsIntegerLimit (algebraMap k (Ad k) (c : k) * n2) := isIntegerLimit_of_valued_le_one (mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) ((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k).2)
    fun u => by
      rw [ad_mul, map_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, hv2 u, mul_inv_cancel₀ (hvc u)]
  have hcc : algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * algebraMap k (Ad k) (c : k) = 1 := by
    rw [← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hc0]; simp
  have h1 : algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * n1 * (algebraMap k (Ad k) (c : k) * n2) = 1 := by
    calc _ = (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * algebraMap k (Ad k) (c : k)) * (n1 * n2) := by ring
      _ = 1 := by rw [hcc, h12, one_mul]
  obtain ⟨u, hu⟩ := exists_u b hε hε' h1
  refine ⟨u, (sim_psi b).2 fun x x' => ?_⟩
  have e : dag B (adc C) (gv (b.eG δ)) * gv (b.eG δ) = n1 ⊗ₜ[k] (1 : B) := UnitarySimilitudeShimura.AdelicSimilitudeGroup.sim_iff.1 hs
  rw [e, t1_smul]
  simp only [AdelicRatCircleForm]
  rw [adelicTraceForm_smul_right₂ b, adelicTraceForm_smul_left₂ b, c_rat, ← hu]
  congr 1
  calc n1 * AdelicTraceForm₂ b x x' = (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * algebraMap k (Ad k) (c : k)) * (n1 * AdelicTraceForm₂ b x x') := by
        rw [hcc, one_mul]
    _ = _ := by ring

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

theorem Ps_zsmul_right (m : ℤ) (x x' : Ad k ⊗[k] B) : AdelicRatCircleForm b x (m • x') = m • AdelicRatCircleForm b x x' := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  obtain ⟨y', rfl⟩ := b.eV.surjective x'
  rw [← map_zsmul, Ps_eV b, Ps_eV b, map_zsmul]

theorem Ps_nsmul_right (m : ℕ) (x x' : Ad k ⊗[k] B) : AdelicRatCircleForm b x (m • x') = m • AdelicRatCircleForm b x x' := by
  obtain ⟨y, rfl⟩ := b.eV.surjective x
  obtain ⟨y', rfl⟩ := b.eV.surjective x'
  rw [← map_nsmul, Ps_eV b, Ps_eV b, map_nsmul]

theorem c_nat (n : ℕ) : C.c (n : Ad k) = n := map_natCast C.c n

theorem uN (u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt) {N : ℕ} (hN : 0 < N) : ∃ m : ℤ, ∀ t : UnitaryShimuraModels.RatModInt, N • t = 0 → u t = m • t := by
  let t₀ : UnitaryShimuraModels.RatModInt := ((1 / (N : ℚ) : ℚ) : AddCircle (1 : ℚ))
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have ht₀ : N • t₀ = 0 := by
    simp only [t₀]
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨1, by simp [hN0]⟩
  have key : ∀ t : UnitaryShimuraModels.RatModInt, N • t = 0 → ∃ j : ℤ, t = j • t₀ := fun t ht => by
    obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
    have h1 : N • ((r : ℚ) : AddCircle (1 : ℚ)) = 0 := ht
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff] at h1
    obtain ⟨j, hj⟩ := h1
    refine ⟨j, ?_⟩
    simp only [t₀]
    rw [← AddCircle.coe_zsmul]
    have : r = j • (1 / (N : ℚ)) := by
      simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hj ⊢
      field_simp
      linarith
    rw [← this]
  obtain ⟨m, hm⟩ := key (u t₀) (by rw [← map_nsmul, ht₀, map_zero])
  refine ⟨m, fun t ht => ?_⟩
  obtain ⟨j, rfl⟩ := key t ht
  rw [map_zsmul, hm, smul_comm]

theorem smul_one_t (a : Ad k) : a • (1 : Ad k ⊗[k] B) = a ⊗ₜ[k] (1 : B) := by
  rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem isClosed_finR : IsClosed (finiteIntegralAdeles k : Set (Ad k)) := (hat_cpt (E := k)).isClosed

theorem sim_step {δ : D.G} {c : ℚ} (hc : 0 < c) {u : UnitaryShimuraModels.RatModInt ≃+ UnitaryShimuraModels.RatModInt}
    (H : ∀ x x', AdelicRatCircleForm b x ((dag B (adc C) (gv (b.eG δ)) * gv (b.eG δ)) * x') =
      u (AdelicRatCircleForm b (algebraMap k (Ad k) (c : k) • x) x')) (n : ℕ) :
    ∃ (m : ℤ), ∃ y ∈ AdelicLattice₃ b, dag B (adc C) (gv (b.eG δ)) * gv (b.eG δ) -
      (algebraMap k (Ad k) (c : k) * (m : Ad k)) • 1 = ((n ! : ℕ) : Ad k) • y := by
  set X := dag B (adc C) (gv (b.eG δ)) * gv (b.eG δ) with hX
  obtain ⟨M, hM, hMl⟩ := exM b
  set A := algebraMap k (Ad k) (c : k) with hA
  set d₀ := c.den with hd₀
  set a₀ := c.num.toNat with ha₀
  have hd0 : 0 < d₀ := c.den_pos
  have hcd : (c : ℚ) * d₀ = a₀ := by
    have h1 : ((a₀ : ℕ) : ℤ) = c.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hc.le)
    have h2 : ((a₀ : ℕ) : ℚ) = (c.num : ℚ) := by exact_mod_cast h1
    rw [h2]; exact Rat.mul_den_eq_num c
  have hAD : A * (d₀ : Ad k) = (a₀ : Ad k) := by
    have : (algebraMap k (Ad k) ((c * d₀ : ℚ) : k)) = (a₀ : Ad k) := by rw [hcd]; simp
    rw [← this, hA]; simp
  set N := M * d₀ * n ! with hNd
  have hN : 0 < N := by have := Nat.factorial_pos n; positivity
  obtain ⟨m, hm⟩ := uN u hN
  set s : Ad k := algebraMap k (Ad k) ((N : k)⁻¹) * (M : Ad k) with hs
  have hNs : (N : Ad k) * s = M := by
    rw [hs, ← mul_assoc, mul_comm (N : Ad k), nat_inv_mul hN, one_mul]
  set x' : Ad k ⊗[k] B := s • 1 with hx'
  have hNx : N • x' ∈ AdelicLattice₃ b := by
    rw [← Nat.cast_smul_eq_nsmul (Ad k), hx', smul_smul, hNs, Nat.cast_smul_eq_nsmul]; exact hMl
  set z := (d₀ : Ad k) • (X * x') - ((m : Ad k) * (a₀ : Ad k)) • x' with hz
  have hzL : z ∈ AdelicLattice₃ b := perf' b fun x₁ hx₁ => by
    have ha1 : (a₀ : Ad k) • x₁ ∈ AdelicLattice₃ b := by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem hx₁ _
    set t := AdelicRatCircleForm b ((a₀ : Ad k) • x₁) x' with ht
    have htN : N • t = 0 := by
      rw [ht, ← Ps_nsmul_right b]; exact (perf b).1 ha1 _ hNx
    have e1 : AdelicRatCircleForm b x₁ ((d₀ : Ad k) • (X * x')) = u t := by
      rw [← c_nat (C := C) d₀, ← Ps_smul b, H, smul_smul, hAD]
    have e3 : AdelicRatCircleForm b x₁ (((m : Ad k) * (a₀ : Ad k)) • x') = m • t := by
      rw [mul_smul, Int.cast_smul_eq_zsmul, Ps_zsmul_right b, ht, Ps_smul b, c_nat]
    rw [hz, Ps_sub_right b, e1, e3, hm t htN, sub_self]
  refine ⟨m, z, hzL, ?_⟩
  have e : (M * d₀) • (X - (A * (m : Ad k)) • 1) = (M * d₀) • (((n ! : ℕ) : Ad k) • z) := by
    have e6 : z = ((d₀ : Ad k) * s) • X - ((m : Ad k) * (a₀ : Ad k) * s) • (1 : Ad k ⊗[k] B) := by
      rw [hz, hx', mul_smul_comm, mul_one, smul_smul, smul_smul]
    rw [← Nat.cast_smul_eq_nsmul (Ad k), ← Nat.cast_smul_eq_nsmul (Ad k), smul_smul]
    have e3 : (((M * d₀ : ℕ) : Ad k) * ((n ! : ℕ) : Ad k)) = (N : Ad k) := by
      rw [hNd]; push_cast; ring
    rw [e3, e6, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    have e4 : (N : Ad k) * ((d₀ : Ad k) * s) = ((M * d₀ : ℕ) : Ad k) := by
      push_cast; rw [← hNs]; ring
    have e5 : (N : Ad k) * ((m : Ad k) * (a₀ : Ad k) * s) = ((M * d₀ : ℕ) : Ad k) * (A * (m : Ad k)) := by
      push_cast; rw [← hAD, ← hNs]; ring
    rw [e4, e5]
  exact nsmul_cancel (by positivity) e

theorem sim_core {δ : D.G} {c : ℚ} (hc : 0 < c) (h : D.Sim δ c) : ∃ ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k,
    dag B (adc C) (gv (b.eG δ)) * gv (b.eG δ) = ν ⊗ₜ[k] (1 : B) ∧ algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * ν ∈ finiteIntegralAdeles k := by
  obtain ⟨u, hu⟩ := h
  have H := (sim_psi b).1 hu
  set X := dag B (adc C) (gv (b.eG δ)) * gv (b.eG δ) with hX
  set A := algebraMap k (Ad k) (c : k) with hA
  choose m y hy e using fun n => sim_step b hc H n
  have T : Tendsto (fun n => ((n ! : ℕ) : Ad k) • y n) atTop (𝓝 0) := fun S hS =>
    (eventually_smul_adelicLattice_mem b nat_tend hS).mono fun n h => h _ (hy n)
  have T2 : Tendsto (fun n => (A * (m n : Ad k)) ⊗ₜ[k] (1 : B)) atTop (𝓝 X) := by
    have := T.const_sub X
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [← e n, sub_sub_cancel, smul_one_t]
  have T3 : Tendsto (fun n => A * (m n : Ad k)) atTop (𝓝 (AdelicScalarRetraction k B X)) := by
    have := (Lr_cont.tendsto X).comp T2
    refine this.congr fun n => ?_
    simp [Lr_t]
  have hc0 : (c : ℚ) ≠ 0 := hc.ne'
  have hcc : algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * A = 1 := by
    rw [hA, ← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hc0]; simp
  refine ⟨AdelicScalarRetraction k B X, (Subring.isClosed_topologicalClosure _).mem_of_tendsto T3
    (Eventually.of_forall fun n => mul_mem (UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_mem _) (intCast_mem _ _)),
    tendsto_nhds_unique T2 (((cont_tmul (1 : B)).tendsto _).comp T3), ?_⟩
  refine isClosed_finR.mem_of_tendsto (T3.const_mul _) (Eventually.of_forall fun n => ?_)
  rw [SetLike.mem_coe, ← mul_assoc, hcc, one_mul]
  exact intCast_mem _ _

theorem sim_inv {δ : D.G} {c : ℚ} (hc : c ≠ 0) (h : D.Sim δ c) : D.Sim δ⁻¹ c⁻¹ := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u.symm, fun y y' => ?_⟩
  rw [AddEquiv.eq_symm_apply]
  have h1 := hu (δ⁻¹ • c⁻¹ • y) (δ⁻¹ • y')
  rw [smul_inv_smul, smul_inv_smul] at h1
  have h2 : c • δ⁻¹ • c⁻¹ • y = δ⁻¹ • y := by
    have := map_rat_smul (DistribMulAction.toAddMonoidHom D.V δ⁻¹) c⁻¹ y
    simp only [DistribMulAction.toAddMonoidHom_apply] at this
    rw [this, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rw [h2] at h1
  rw [← h1]

theorem sim_to {δ : D.G} {c : ℚ} (hc : 0 < c) (h : D.Sim δ c) : ∃ ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ, UnitarySimilitudeShimura.Sim C (1 : B) (b.eG δ).1 ν ∧
    ∀ u : Pl k, Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) u) = Valued.v (c : Ew k u) := by
  obtain ⟨ν, hν, e, h1⟩ := sim_core b hc h
  obtain ⟨ν', hν', e', h2⟩ := sim_core b (inv_pos.2 hc) (sim_inv hc.ne' h)
  rw [map_inv] at e'
  have hu := similitude_mul_eq_one_of_inverse (groupVal_mul_inv (b.eG δ)) (groupVal_inv_mul (b.eG δ)) e e'
  let νu : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ := ⟨⟨ν, hν⟩, ⟨ν', hν'⟩, Subtype.ext hu, Subtype.ext (by rw [mul_comm] at hu; exact hu)⟩
  refine ⟨νu, UnitarySimilitudeShimura.AdelicSimilitudeGroup.sim_iff.2 e, fun u => ?_⟩
  have hc0 : (c : ℚ) ≠ 0 := hc.ne'
  have hvc : Valued.v (c : Ew k u) ≠ 0 := by
    have : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
    exact (Valuation.ne_zero_iff _).2 (Rat.cast_ne_zero.2 hc0)
  have hp := h1 u
  have hq := h2 u
  rw [inv_inv] at hq h2
  have hpq : (algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * ν) * (algebraMap k (Ad k) (c : k) * ν') = 1 := by
    calc _ = algebraMap k (Ad k) (((c⁻¹ * c : ℚ)) : k) * (ν * ν') := by
          rw [Rat.cast_mul, map_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hc0, hu]; simp
  have h3 := congrArg (fun x : Ad k => Valued.v (x u)) hpq
  simp only [ad_mul (_ * _), map_mul] at h3
  have h1' : Valued.v ((1 : Ad k) u) = 1 := map_one _
  rw [h1'] at h3
  have h4 : Valued.v ((algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * ν) u) = 1 := by
    refine le_antisymm hp ?_
    calc (1 : _) = _ := h3.symm
      _ ≤ Valued.v ((algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * ν) u) * 1 := mul_le_mul_right hq _
      _ = _ := mul_one _
  rw [ad_mul, map_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, Rat.cast_inv, map_inv₀] at h4
  change Valued.v (ν u) = _
  exact (inv_mul_eq_one₀ hvc).1 h4 |>.symm

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
def OtherPlacesAvoidElement : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] (C : AdConj k) (φ₀ : Qb →+* ℂ) (D : Dat k)
  (b : Br (B := B) D C E₀ φ₀) (w : Pl k) (l : Loc D w) (u : Pl k), (l.p : 𝓞 k) ∈ u.asIdeal → u ≠ w →
  D.τ (l.b₀ : D.Z) ∉ u.asIdeal
def OppositePlacesCharacterisation : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] (C : AdConj k) (φ₀ : Qb →+* ℂ) (D : Dat k)
  (b : Br (B := B) D C E₀ φ₀) (w : Pl k) (l : Loc D w), UnitarySimilitudeShimura.Base k E₀ → UnitarySimilitudeShimura.SplitE E₀ w →
  D.τ l.π ∈ w.asIdeal ∧ D.τ l.π' ∉ w.asIdeal ∧ (∀ u : Pl k, (l.p : 𝓞 k) ∈ u.asIdeal → (D.τ l.π ∈ u.asIdeal ↔ D.τ l.π' ∉ u.asIdeal)) ∧
  ∀ u : Pl k, UnitarySimilitudeShimura.Opp E₀ w u ↔ (l.p : 𝓞 k) ∈ u.asIdeal ∧ D.τ l.π' ∈ u.asIdeal
end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀)

def Ind (P : Pl k → Prop) : Ad k := mkAd (fun u => if P u then 1 else 0)
  (Set.finite_empty.subset fun u hu => hu (by split_ifs <;> simp))
theorem Ind_apply (P : Pl k → Prop) (u : Pl k) : Ind P u = if P u then 1 else 0 := rfl
theorem Ind_ext {a : Ad k} {P : Pl k → Prop} (h : ∀ u, a u = if P u then 1 else 0) : a = Ind P :=
  FiniteAdeleRing.ext _ h
theorem Eid_eq (t : 𝓞 k) : Eid t = Ind fun u => t ∉ u.asIdeal := Ind_ext fun u => by
  rw [Eid_apply]; by_cases h : t ∈ u.asIdeal <;> simp [h]
theorem Ind_mul (P Q : Pl k → Prop) : Ind P * Ind Q = Ind fun u => P u ∧ Q u := Ind_ext fun u => by
  rw [ad_mul, Ind_apply, Ind_apply]; by_cases h : P u <;> by_cases h' : Q u <;> simp [h, h']
theorem one_sub_Ind (P : Pl k → Prop) : 1 - Ind P = Ind fun u => ¬ P u := Ind_ext fun u => by
  rw [ad_sub, Ind_apply, show ((1 : Ad k) u) = 1 from rfl]; by_cases h : P u <;> simp [h]
theorem Ind_add {P Q : Pl k → Prop} (h : ∀ u, ¬ (P u ∧ Q u)) : Ind P + Ind Q = Ind fun u => P u ∨ Q u :=
  Ind_ext fun u => by
    rw [ad_add, Ind_apply, Ind_apply]
    by_cases h1 : P u <;> by_cases h2 : Q u <;> simp [h1, h2]
    exact h u ⟨h1, h2⟩
theorem Ind_congr {P Q : Pl k → Prop} (h : ∀ u, P u ↔ Q u) : Ind P = Ind Q := by
  have : P = Q := funext fun u => propext (h u)
  rw [this]
theorem Ind_true : Ind (fun _ : Pl k => True) = 1 := (Ind_ext fun u => by simp; rfl).symm
theorem c_Ind (P : Pl k → Prop) : C.c (Ind P) = Ind fun u => P (conjPlace k u) := Ind_ext fun u => by
  rw [c_apply C (cPl_cPl u), Ind_apply]
  split_ifs <;> simp

theorem localProj_smul (a : Ad k) (x : Ad k ⊗[k] B) (u : Pl k) : pr B u (a • x) = a u • pr B u x := by
  induction x with
  | zero => simp
  | add x y h h' => simp [h, h']
  | tmul c d =>
    rw [TensorProduct.smul_tmul', localComponent_tmul, localComponent_tmul, TensorProduct.smul_tmul']
    rfl

theorem pr_Ind_smul (P : Pl k → Prop) (x : Ad k ⊗[k] B) (u : Pl k) :
    pr B u (Ind P • x) = if P u then pr B u x else 0 := by
  rw [localProj_smul, Ind_apply]; split_ifs <;> simp

theorem eV_Z (z : D.Z) (y : D.V) : b.eV ((z : D.O) • y) = integerToAdele (D.τ z) • b.eV y := by
  rw [b.eV_lin, b.orderEmbedding_center, mul_cen]; rfl

theorem mem_adelicLattice_of_smul_mem₂ (z : D.Z) {y : Ad k ⊗[k] B} (h1 : integerToAdele (D.τ z) • y ∈ AdelicLattice₃ b)
    (h2 : ∀ u : Pl k, D.τ z ∈ u.asIdeal → pr B u y = 0) : y ∈ AdelicLattice₃ b := by
  have h3 := E_pow b z 1 (by simpa using h1)
  have : Eid (D.τ z) • y = y := ext_localComponent₂ fun u => by
    rw [Eid_eq, pr_Ind_smul]
    by_cases h : D.τ z ∈ u.asIdeal
    · simp [h, h2 u h]
    · simp [h]
  rwa [this] at h3

theorem act_E (z : D.Z) : Act b (Ind fun u => D.τ z ∉ u.asIdeal) := by
  rw [← Eid_eq]; exact E_act b z

theorem power_mem_aux (t : 𝓞 k) {z : Ad k ⊗[k] B} (h : ∀ u : Pl k, t ∉ u.asIdeal → pr B u z = 0) :
    ∀ᶠ n in atTop, integerToAdele t ^ (n !) • z ∈ AdelicLattice₃ b := by
  have e : (1 - Eid t) • z = z := ext_localComponent₂ fun u => by
    rw [Eid_eq, one_sub_Ind, pr_Ind_smul]
    by_cases h' : t ∈ u.asIdeal
    · simp [h']
    · simp [h', h u h']
  have hT : Tendsto (fun n : ℕ => (integerToAdele t ^ (n !) * (1 - Eid t)) • z) atTop (𝓝 0) := by
    have := ((E_tend t).mul_const (1 - Eid t)).smul_const z
    rw [mul_sub, mul_one, Eid_sq, sub_self, zero_smul] at this
    exact this
  filter_upwards [hT ((isOpen_adelicLattice₂ b).mem_nhds (zero_mem _))] with n hn
  have hn' : (integerToAdele t ^ (n !) * (1 - Eid t)) • z ∈ AdelicLattice₃ b := hn
  rwa [mul_smul, e] at hn'

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELOrderCentre
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

theorem central (b : Br (B := B) D C E₀ φ₀) (o : D.O) (x : k) (h : (b.eO o).unop = algebraMap k B x) :
    o ∈ Subring.center D.O := by
  rw [Subring.mem_center_iff]
  intro g
  apply b.integersEquivInjective
  apply MulOpposite.unop_injective
  simp only [map_mul, MulOpposite.unop_mul, h]
  exact Algebra.commutes _ _

theorem exists_mul (b : Br (B := B) D C E₀ φ₀) (x : 𝓞 k) :
    ∃ (n : ℕ) (z : D.Z), 0 < n ∧ D.τ z = (n : 𝓞 k) * x := by
  obtain ⟨n, o, hn, h⟩ := b.orderEmbedding_span (algebraMap k B (x : k))
  have e : (b.eO o).unop = algebraMap k B ((n : k) * (x : k)) := by
    rw [← h, map_mul, map_natCast, nsmul_eq_mul]
  have hc := central b o _ e
  refine ⟨n, ⟨o, hc⟩, hn, ?_⟩
  have h2 := b.orderEmbedding_center ⟨o, hc⟩
  rw [show (((⟨o, hc⟩ : D.Z)) : D.O) = o from rfl, e] at h2
  apply RingOfIntegers.ext
  have := (algebraMap k B).injective h2
  rw [← this]
  simp

theorem exists_c (b : Br (B := B) D C E₀ φ₀) :
    ∃ c : ℕ, 0 < c ∧ ∀ x : 𝓞 k, ∃ z : D.Z, D.τ z = (c : 𝓞 k) * x := by
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule ℤ (𝓞 k)).FG)
  choose n z hn hz using exists_mul (D := D) b
  refine ⟨∏ f ∈ s, n f, Finset.prod_pos fun f _ => hn f, fun x => ?_⟩
  have hx : x ∈ Submodule.span ℤ (s : Set (𝓞 k)) := hs ▸ trivial
  induction hx using Submodule.span_induction with
  | mem f hf =>
    have e : ∏ g ∈ s, n g = (∏ g ∈ s.erase f, n g) * n f := (Finset.prod_erase_mul _ _ hf).symm
    refine ⟨((∏ g ∈ s.erase f, n g : ℕ) : D.Z) * z f, ?_⟩
    rw [map_mul, hz, e, map_natCast]
    push_cast
    ring
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨a', ha'⟩ := hy
    exact ⟨a + a', by rw [map_add, ha, ha', mul_add]⟩
  | smul t x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨t • a, by rw [map_zsmul, ha, mul_smul_comm]⟩

theorem not_mem_pow_all {u : Pl k} {c : 𝓞 k} (hc : c ≠ 0) : ¬ ∀ n : ℕ, c ∈ u.asIdeal ^ n := by
  intro h
  have : c ∈ (⨅ n : ℕ, u.asIdeal ^ n) := (Submodule.mem_iInf _).2 h
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ u.isPrime.ne_top] at this
  exact hc (by simpa using this)

theorem mem_pow_of_mul {u : Pl k} {c x : 𝓞 k} {n : ℕ} (hx : x ∉ u.asIdeal)
    (h : c * x ^ n ∈ u.asIdeal ^ n) : c ∈ u.asIdeal ^ n := by
  rw [← HeightOneSpectrum.intValuation_le_pow_iff_mem] at h ⊢
  have h1 : u.intValuation x = 1 :=
    le_antisymm (u.intValuation_le_one x) (not_lt.1 fun h' => hx ((u.intValuation_lt_one_iff_mem x).1 h'))
  rwa [map_mul, map_pow, h1, one_pow, mul_one] at h

end UnitaryShimuraModels.PELOrderCentre
namespace UnitaryShimuraModels.Bd
open UnitaryShimuraModels.PELOrderCentre

theorem otherPlacesAvoidElement_holds : OtherPlacesAvoidElement := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b w l u hpu huw hb
  obtain ⟨c, hc0, hc⟩ := exists_c b
  obtain ⟨x, hxw, hxu⟩ : ∃ x ∈ w.asIdeal, x ∉ u.asIdeal := by
    by_contra h
    push Not at h
    exact huw (HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top h)).symm
  refine not_mem_pow_all (u := u) (c := (c : 𝓞 k)) (by exact_mod_cast hc0.ne') fun n => ?_
  obtain ⟨z, hz⟩ := hc (x ^ n)
  have h1 : D.τ z ∈ w.asIdeal ^ n := hz ▸ Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hxw n)
  obtain ⟨z₁, z₂, h2⟩ := (l.τ_pow n z).1 h1
  refine mem_pow_of_mul hxu ?_
  rw [← hz, h2, map_add, map_mul, map_mul, map_pow, map_pow, map_natCast]
  exact add_mem (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hb n))
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hpu n))

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELOrderCentre
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

theorem tau_pi {w : Pl k} (l : Loc D w) : D.τ l.π = D.τ D.a - (l.r : 𝓞 k) := by
  simp [Loc.π]
theorem tau_pi' {w : Pl k} (l : Loc D w) : D.τ l.π' = D.τ D.a' - (l.r : 𝓞 k) := by
  simp [Loc.π']

theorem cc_tau (b : Br (B := B) D C E₀ φ₀) {z z' : D.Z} (h : star (z : D.O) = z') :
    D.τ z' = UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc (D.τ z) := by
  have e := b.orderEquiv_star (z : D.O)
  rw [h, b.orderEmbedding_center, b.orderEmbedding_center, ← algebraMap_star_comm] at e
  apply RingOfIntegers.ext
  exact (algebraMap k B).injective e

end UnitaryShimuraModels.PELOrderCentre
namespace UnitaryShimuraModels.Bd
open UnitaryShimuraModels.PELOrderCentre

theorem oppositePlacesCharacterisation_holds : OppositePlacesCharacterisation := by
  intro k E₀ _ _ B _ _ _ _ _ C φ₀ D b w l hB hs
  obtain ⟨-, -, -, -, -, -, -, -, n, m, hn, hm, -, hpn, hpm, hst⟩ := locAlg_holds k D w l
  have e1 : D.τ l.π * D.τ l.π' = (n : 𝓞 k) := by rw [← map_mul, hn, map_intCast]
  have e2 : D.τ l.π + D.τ l.π' = (m : 𝓞 k) := by rw [← map_add, hm, map_intCast]
  have h1 : D.τ l.π ∈ w.asIdeal := by rw [tau_pi]; exact l.r_mem
  have h2 : D.τ l.π' ∉ w.asIdeal := fun h => l.dis_notMem (by
    have : D.dis = D.τ l.π - D.τ l.π' := by rw [tau_pi, tau_pi', Dat.dis]; ring
    rw [this]; exact sub_mem h1 h)
  have h3 : ∀ u : Pl k, (l.p : 𝓞 k) ∈ u.asIdeal → (D.τ l.π ∈ u.asIdeal ↔ D.τ l.π' ∉ u.asIdeal) := by
    intro u hpu
    have nmem : (n : 𝓞 k) ∈ u.asIdeal := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime hpu n).2 hpn
    have mnot : (m : 𝓞 k) ∉ u.asIdeal := fun h => hpm ((UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime hpu m).1 h)
    refine ⟨fun a c => mnot (e2 ▸ add_mem a c), fun h => ?_⟩
    exact (u.isPrime.mem_or_mem (e1 ▸ nmem)).resolve_right h
  have hE : (((D.τ l.π : 𝓞 k) : k) : Qb) ∈ E₀ := by
    have : (((D.τ l.π : 𝓞 k) : k) : Qb) = ((D.τ D.a : k) : Qb) - (l.r : Qb) := by
      rw [tau_pi]; simp
    rw [this]
    exact sub_mem b.a_mem (intCast_mem E₀ l.r)
  have back : ∀ u : Pl k, (l.p : 𝓞 k) ∈ u.asIdeal → D.τ l.π' ∈ u.asIdeal → UnitarySimilitudeShimura.Opp E₀ w u :=
    fun u hpu h => ⟨⟨l.p, l.prime, l.p_mem, hpu⟩, D.τ l.π, h1, hE, fun a => (h3 u hpu).1 a h⟩
  refine ⟨h1, h2, h3, fun u => ⟨fun hO => ?_, fun h => back u h.1 h.2⟩⟩
  obtain ⟨⟨q, hq, hqw, hqu⟩, -⟩ := id hO
  have hqp : l.p = q := by
    have : ((q : ℤ) : 𝓞 k) ∈ w.asIdeal := by simpa using hqw
    have := (UnitarySimilitudeShimura.AdelicSimilitudeGroup.int_mem_iff l.prime l.p_mem (q : ℤ)).1 this
    exact (Nat.prime_dvd_prime_iff_eq l.prime hq).1 (Int.natCast_dvd_natCast.1 this)
  have hpu : (l.p : 𝓞 k) ∈ u.asIdeal := hqp ▸ hqu
  refine ⟨hpu, ?_⟩
  by_contra hn'
  have hπ := (h3 u hpu).2 hn'
  have hc : D.τ l.π' ∈ (conjPlace k u).asIdeal := by
    rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cPl, cc_tau b hst, UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc_cc]
    exact hπ
  have hpc : (l.p : 𝓞 k) ∈ (conjPlace k u).asIdeal := by
    rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cPl, UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc_nat]; exact hpu
  exact (UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one hB hs l.prime l.p_mem hpu).2 ⟨hO, back _ hpc hc⟩

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)

def PlaceIdempotent (w : Pl k) : Ad k := Ind fun u => u = w
def IO (E₀ : Fld) (w : Pl k) : Ad k := Ind fun u => UnitarySimilitudeShimura.Opp E₀ w u
def IR (E₀ : Fld) (w : Pl k) : Ad k := Ind fun u => u ≠ w ∧ ¬ UnitarySimilitudeShimura.Opp E₀ w u
def NonOppositePlacesIdempotent (E₀ : Fld) (w : Pl k) (l : UnitaryShimuraModels.Loc D w) : Ad k := Ind fun u => (l.p : 𝓞 k) ∈ u.asIdeal ∧ ¬ UnitarySimilitudeShimura.Opp E₀ w u

theorem tau_p : D.τ ((l.p : ℕ) : D.Z) = (l.p : 𝓞 k) := map_natCast _ _

theorem b0_mem : D.τ (l.b₀ : D.Z) ∈ w.asIdeal := mem_of_v_lt (by
  have := l.b₀_val
  have h2 : UnitaryShimuraModels.integersToCompletion w (D.τ l.b₀) = algebraMap k (Ew k w) ((D.τ l.b₀ : 𝓞 k) : k) := rfl
  rw [h2] at this
  rw [this, ← WithZero.exp_zero]
  exact WithZero.exp_lt_exp.2 (by norm_num))

theorem act_not (z : D.Z) : Act b (Ind fun u => D.τ z ∈ u.asIdeal) := by
  have := act_sub b (act_one b) (act_E b z)
  rw [one_sub_Ind] at this
  simpa using this

include l in
theorem act_placeIdempotent : Act b (PlaceIdempotent w) := by
  have h := act_mul b (act_not b (((l.p : ℕ) : D.Z))) (act_not b l.b₀)
  rw [Ind_mul] at h
  rw [PlaceIdempotent, Ind_congr (Q := fun u => D.τ ((l.p : ℕ) : D.Z) ∈ u.asIdeal ∧ D.τ (l.b₀ : D.Z) ∈ u.asIdeal) fun u => ?_]
  · exact h
  rw [tau_p]
  constructor
  · rintro rfl; exact ⟨l.p_mem, b0_mem l⟩
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact otherPlacesAvoidElement_holds k E₀ B C φ₀ D b w l u h1 h3 h2

section
variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b l hB hs

theorem opp_iff (u : Pl k) : UnitarySimilitudeShimura.Opp E₀ w u ↔ (l.p : 𝓞 k) ∈ u.asIdeal ∧ D.τ l.π' ∈ u.asIdeal :=
  (oppositePlacesCharacterisation_holds k E₀ B C φ₀ D b w l hB hs).2.2.2 u

theorem not_opp_w : ¬ UnitarySimilitudeShimura.Opp E₀ w w := fun h =>
  (oppositePlacesCharacterisation_holds k E₀ B C φ₀ D b w l hB hs).2.1 ((opp_iff b l hB hs w).1 h).2

theorem opp_ne {u : Pl k} (h : UnitarySimilitudeShimura.Opp E₀ w u) : u ≠ w := by
  rintro rfl; exact not_opp_w b l hB hs h

theorem opp_c (u : Pl k) : UnitarySimilitudeShimura.Opp E₀ w (conjPlace k u) ↔ (l.p : 𝓞 k) ∈ u.asIdeal ∧ ¬ UnitarySimilitudeShimura.Opp E₀ w u := by
  by_cases hu : (l.p : 𝓞 k) ∈ u.asIdeal
  · have := UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_one hB hs l.prime l.p_mem hu
    tauto
  · have := UnitarySimilitudeShimura.AdelicSimilitudeGroup.opp_not (E₀ := E₀) l.prime l.p_mem hu
    tauto

theorem opp_cPl : UnitarySimilitudeShimura.Opp E₀ w (conjPlace k w) := (opp_c b l hB hs w).2 ⟨l.p_mem, not_opp_w b l hB hs⟩

theorem act_secondAuxiliaryAdele : Act b (IO E₀ w) := by
  have h := act_mul b (act_not b (((l.p : ℕ) : D.Z))) (act_not b l.π')
  rw [Ind_mul] at h
  rw [IO, Ind_congr (Q := fun u => D.τ ((l.p : ℕ) : D.Z) ∈ u.asIdeal ∧ D.τ l.π' ∈ u.asIdeal) fun u => ?_]
  · exact h
  rw [tau_p]; exact opp_iff b l hB hs u

theorem act_IS : Act b (NonOppositePlacesIdempotent E₀ w l) := by
  have h := act_mul b (act_not b (((l.p : ℕ) : D.Z))) (act_E b l.π')
  rw [Ind_mul] at h
  rw [NonOppositePlacesIdempotent, Ind_congr (Q := fun u => D.τ ((l.p : ℕ) : D.Z) ∈ u.asIdeal ∧ D.τ l.π' ∉ u.asIdeal) fun u => ?_]
  · exact h
  rw [tau_p, opp_iff b l hB hs u]; tauto

theorem sum_pieces : PlaceIdempotent w + IO E₀ w + IR E₀ w = 1 := by
  rw [PlaceIdempotent, IO, IR, Ind_add (fun u h => opp_ne b l hB hs h.2 h.1), Ind_add (fun u h => by tauto), ← Ind_true]
  exact Ind_congr fun u => by tauto

theorem act_auxiliaryAdele : Act b (IR E₀ w) := by
  have : IR E₀ w = 1 - PlaceIdempotent w - IO E₀ w := by rw [← sum_pieces b l hB hs]; ring
  rw [this]
  exact act_sub b (act_sub b (act_one b) (act_placeIdempotent b l)) (act_secondAuxiliaryAdele b l hB hs)

theorem conj_IO_eq_IS : C.c (IO E₀ w) = NonOppositePlacesIdempotent E₀ w l := by
  rw [IO, c_Ind, NonOppositePlacesIdempotent]; exact Ind_congr fun u => opp_c b l hB hs u

end

theorem intM_matrix_mul {m : Type} [Fintype m] {X Y : Matrix m m (Ew k w)} (hX : UnitaryShimuraModels.IsIntegralMatrix₅ X) (hY : UnitaryShimuraModels.IsIntegralMatrix₅ Y) :
    UnitaryShimuraModels.IsIntegralMatrix₅ (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun c _ => ?_
  rw [map_mul]; exact mul_le_one' (hX i c) (hY c j)

variable {ψ : Spl B D.N w} {g₀ : GL (Fin D.N) (Ew k w)}
  (hι : ∀ Y, ψ (pr B w (b.eV (l.ι Y))) = Y * g₀.val ∧ ∀ u : Pl k, u ≠ w → pr B u (b.eV (l.ι Y)) = 0)
section
include hι

theorem sup_w {x : Ad k ⊗[k] B} (hx : ∀ u : Pl k, u ≠ w → pr B u x = 0) : ∃ Y, x = b.eV (l.ι Y) := by
  refine ⟨ψ (pr B w x) * (g₀⁻¹).val, ext_localComponent₂ fun u => ?_⟩
  by_cases hu : u = w
  · subst hu
    apply ψ.injective
    rw [(hι _).1, mul_assoc, Units.inv_mul, mul_one]
  · rw [hx u hu, (hι _).2 u hu]

theorem integral_mul_placeIdempotent_smul_mem {h : Ad k ⊗[k] B} (hA : UnitaryShimuraModels.IsIntegralMatrix₅ (ψ (pr B w h))) {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice₃ b) :
    h * (PlaceIdempotent w • x) ∈ AdelicLattice₃ b := by
  have hy := act_placeIdempotent b l x hx
  obtain ⟨Y, hY⟩ := sup_w b l hι (x := PlaceIdempotent w • x) fun u hu => by
    rw [PlaceIdempotent, pr_Ind_smul, if_neg hu]
  have hYi : UnitaryShimuraModels.IsIntegralMatrix₅ Y := (l.ι_mem Y).1 ((eV_mem_adelicLattice_iff b _).1 (hY ▸ hy))
  have hz := (l.ι_mem _).2 (intM_matrix_mul hA hYi)
  have : h * (PlaceIdempotent w • x) = b.eV (l.ι (ψ (pr B w h) * Y)) := ext_localComponent₂ fun u => by
    by_cases hu : u = w
    · subst hu
      apply ψ.injective
      rw [map_mul, map_mul, hY, (hι _).1, (hι _).1, mul_assoc]
    · rw [map_mul, hY, (hι _).2 u hu, (hι _).2 u hu, mul_zero]
  rw [this]; exact (eV_mem_adelicLattice_iff b _).2 hz

end
variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include hB hs

theorem mul_oppositeIdempotent_smul_mem {h : Ad k ⊗[k] B} (H : ∀ x ∈ AdelicLattice₃ b, dag B (adc C) h * (NonOppositePlacesIdempotent E₀ w l • x) ∈ AdelicLattice₃ b) {y : Ad k ⊗[k] B}
    (hy : y ∈ AdelicLattice₃ b) : h * (IO E₀ w • y) ∈ AdelicLattice₃ b := (perf b).2 fun x hx => by
  rw [Ps_adj b, Ps_smul b, conj_IO_eq_IS b l hB hs, ← mul_smul_comm]
  exact (perf b).1 hy _ (H x hx)

include hι in
theorem stab_h {h : Ad k ⊗[k] B} (hA : UnitaryShimuraModels.IsIntegralMatrix₅ (ψ (pr B w h)))
    (H : ∀ x ∈ AdelicLattice₃ b, dag B (adc C) h * (NonOppositePlacesIdempotent E₀ w l • x) ∈ AdelicLattice₃ b)
    (HR : ∀ x ∈ AdelicLattice₃ b, h * (IR E₀ w • x) ∈ AdelicLattice₃ b) {x : Ad k ⊗[k] B} (hx : x ∈ AdelicLattice₃ b) : h * x ∈ AdelicLattice₃ b := by
  have e : x = PlaceIdempotent w • x + IO E₀ w • x + IR E₀ w • x := by
    rw [← add_smul, ← add_smul, sum_pieces b l hB hs, one_smul]
  rw [e, mul_add, mul_add]
  exact add_mem (add_mem (integral_mul_placeIdempotent_smul_mem b l hι hA hx) (mul_oppositeIdempotent_smul_mem b l hB hs H hx)) (HR x hx)

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)

theorem supp_fix {h : Ad k ⊗[k] B} (hg : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u h = 1) (x : Ad k ⊗[k] B) :
    h * (IR E₀ w • x) = IR E₀ w • x := ext_localComponent₂ fun u => by
  rw [map_mul, IR, pr_Ind_smul]
  split_ifs with hu
  · rw [hg u hu.1 hu.2, one_mul]
  · rw [mul_zero]

theorem eV_pow (z : D.Z) (n : ℕ) (y : D.V) : b.eV ((z : D.O) ^ n • y) = integerToAdele (D.τ z) ^ n • b.eV y := by
  have := eV_Z b (z ^ n) y
  rwa [map_pow, map_pow, Subring.coe_pow] at this

theorem natCast_centre_pow_smul (p n : ℕ) (y : D.V) : (((p : ℕ) : D.Z) : D.O) ^ n • y = p ^ n • y := by
  rw [show ((((p : ℕ) : D.Z) : D.O)) = (p : D.O) from by simp, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

theorem G_eV (δ : D.G) (y : D.V) : (gv (b.eG δ) - 1) * b.eV y = b.eV (δ • y - y) := by
  rw [map_sub, eV_smul_eq_gv_mul b, sub_mul, one_mul]

theorem triv_aux {δ : D.G} (t : D.Z) (hT : ∀ y : D.V, ∃ n : ℕ, (t : D.O) ^ n • (δ • y - y) ∈ D.Λ)
    {u : Pl k} (ht : D.τ t ∉ u.asIdeal) : pr B u (gv (b.eG δ)) = 1 := by
  let F : (Ad k ⊗[k] B) →+ (Ad k ⊗[k] B) := (DistribMulAction.toAddMonoidHom _ (Eid (D.τ t))).comp
    (AddMonoidHom.mulLeft (gv (b.eG δ) - 1))
  have hv : ∀ x, F x ∈ AdelicLattice₃ b := fun x => by
    obtain ⟨y, rfl⟩ := b.eV.surjective x
    obtain ⟨n, hn⟩ := hT y
    refine E_pow b t n ?_
    change _ • ((gv (b.eG δ) - 1) * b.eV y) ∈ AdelicLattice₃ b
    rw [G_eV b, ← eV_pow b, eV_mem_adelicLattice_iff b]; exact hn
  have h0 := add_zero' b F hv 1
  have h1 : Eid (D.τ t) • (gv (b.eG δ) - 1) = 0 := by simpa [F] using h0
  have h2 := congrArg (pr B u) h1
  rw [Eid_eq, pr_Ind_smul, if_pos ht, map_sub, map_one, map_zero, sub_eq_zero] at h2
  exact h2

variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include b hB hs

theorem triv_iff (δ : D.G) : l.Triv δ ↔ ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (gv (b.eG δ)) = 1 := by
  constructor
  · intro h u hu ho
    by_cases hp : (l.p : 𝓞 k) ∈ u.asIdeal
    · have h1 : D.τ l.b ∉ u.asIdeal := by
        rw [UnitaryShimuraModels.Loc.b, map_mul]
        intro h2
        rcases u.isPrime.mem_or_mem h2 with h3 | h3
        · exact otherPlacesAvoidElement_holds k E₀ B C φ₀ D b w l u hp hu h3
        · exact ho ((opp_iff b l hB hs u).2 ⟨hp, h3⟩)
      exact triv_aux b l.b (fun y => (h y).imp fun n hn => hn.1) h1
    · refine triv_aux b ((l.p : ℕ) : D.Z) (fun y => (h y).imp fun n hn => ?_) (by rwa [tau_p])
      rw [natCast_centre_pow_smul]; exact hn.2
  · intro h y
    have hz : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (b.eV (δ • y - y)) = 0 := fun u h1 h2 => by
      rw [← G_eV b, map_mul, map_sub, h u h1 h2, map_one, sub_self, zero_mul]
    have h1 := power_mem_aux b (D.τ l.b) (z := b.eV (δ • y - y)) fun u hu => hz u (by
      rintro rfl
      exact hu (by rw [UnitaryShimuraModels.Loc.b, map_mul]; exact Ideal.mul_mem_right _ _ (b0_mem l))) fun ho => hu (by
        rw [UnitaryShimuraModels.Loc.b, map_mul]; exact Ideal.mul_mem_left _ _ ((opp_iff b l hB hs u).1 ho).2)
    have h2 := power_mem_aux b (l.p : 𝓞 k) (z := b.eV (δ • y - y)) fun u hu => hz u (by
      rintro rfl; exact hu l.p_mem) fun ho => hu ((opp_iff b l hB hs u).1 ho).1
    obtain ⟨n, a1, a2⟩ := (h1.and h2).exists
    refine ⟨n !, ?_, ?_⟩
    · rw [← eV_mem_adelicLattice_iff b, eV_pow b]; exact a1
    · have : integerToAdele (D.τ ((l.p : ℕ) : D.Z)) ^ (n !) • b.eV (δ • y - y) ∈ AdelicLattice₃ b := by rw [tau_p]; exact a2
      rw [← eV_pow b, eV_mem_adelicLattice_iff b, natCast_centre_pow_smul] at this
      exact this

def jn (l : UnitaryShimuraModels.Loc D w) (n : ℕ) : D.Z := ((l.p : ℕ) : D.Z) ^ (n !) +
  (1 - ((l.p : ℕ) : D.Z) ^ (n !)) * l.π' ^ (n !) * l.b₀ ^ (n !)

theorem tendsto_oa_jn : Tendsto (fun n => integerToAdele (D.τ (jn l n))) atTop (𝓝 (IR E₀ w)) := by
  have e : IR E₀ w = Eid (l.p : 𝓞 k) + (1 - Eid (l.p : 𝓞 k)) * Eid (D.τ l.π') * Eid (D.τ l.b₀) := by
    rw [Eid_eq, Eid_eq, Eid_eq, one_sub_Ind, Ind_mul, Ind_mul, Ind_add (fun u h => by tauto), IR]
    refine Ind_congr fun u => ?_
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp : (l.p : 𝓞 k) ∈ u.asIdeal
      · exact Or.inr ⟨⟨not_not.2 hp, fun h => h2 ((opp_iff b l hB hs u).2 ⟨hp, h⟩)⟩,
          otherPlacesAvoidElement_holds k E₀ B C φ₀ D b w l u hp h1⟩
      · exact Or.inl hp
    · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨by rintro rfl; exact h l.p_mem, fun ho => h ((opp_iff b l hB hs u).1 ho).1⟩
      · exact ⟨by rintro rfl; exact h3 (b0_mem l), fun ho => h2 ((opp_iff b l hB hs u).1 ho).2⟩
  rw [e]
  have T := (E_tend (l.p : 𝓞 k)).add ((((tendsto_const_nhds (x := (1 : Ad k))).sub (E_tend (l.p : 𝓞 k))).mul
    (E_tend (D.τ l.π'))).mul (E_tend (D.τ l.b₀)))
  refine T.congr fun n => ?_
  simp only [jn, map_add, map_mul, map_sub, map_pow, map_one, tau_p]

theorem EtR (y : Ad k ⊗[k] B) : ∃ x : D.V, b.eV x = IR E₀ w • y ∧ l.Et x := by
  have hT : Tendsto (fun n => (integerToAdele (D.τ (jn l n)) - IR E₀ w) • y) atTop (𝓝 0) := by
    have := ((tendsto_oa_jn b l hB hs).sub_const (IR E₀ w)).smul_const y
    simpa using this
  obtain ⟨n, hn⟩ := (hT.eventually ((isOpen_adelicLattice₂ b).mem_nhds (zero_mem _))).exists
  have hn' : (integerToAdele (D.τ (jn l n)) - IR E₀ w) • y ∈ AdelicLattice₃ b := hn
  have hf : 0 < n ! := Nat.factorial_pos n
  obtain ⟨m, hm⟩ : ∃ m, n ! = m + 1 := ⟨(n !) - 1, by omega⟩
  have hjw : D.τ (jn l n) ∈ w.asIdeal := by
    simp only [jn, map_add, map_mul, map_pow, tau_p]
    rw [hm]
    exact Ideal.add_mem _ (Ideal.pow_mem_of_mem _ l.p_mem _ (by omega))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ (b0_mem l) _ (by omega)))
  refine ⟨b.eV.symm (IR E₀ w • y), by simp, 1 - jn l n, ⟨fun h => ?_, 1, ?_⟩, ?_⟩
  · have h1 := w.asIdeal.add_mem h hjw
    rw [map_sub, sub_add_cancel, map_one] at h1
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · refine ⟨-((1 - ((l.p : ℕ) : D.Z) ^ (n !)) * l.π' ^ m * l.b₀ ^ (n !)), -(((l.p : ℕ) : D.Z) ^ m), ?_⟩
    simp only [jn]; rw [hm]; ring
  · have h1 := act_auxiliaryAdele b l hB hs _ (neg_mem hn')
    rw [← eV_mem_adelicLattice_iff b, eV_Z b, AddEquiv.apply_symm_apply]
    have e : integerToAdele (D.τ (1 - jn l n)) • IR E₀ w • y = IR E₀ w • -((integerToAdele (D.τ (jn l n)) - IR E₀ w) • y) := by
      have hI : IR E₀ w * IR E₀ w = IR E₀ w := by rw [IR, Ind_mul]; simp
      have e2 : integerToAdele (D.τ (1 - jn l n)) = 1 - integerToAdele (D.τ (jn l n)) := by simp [map_sub]
      rw [← neg_smul, smul_smul, smul_smul, e2]
      congr 1
      linear_combination (-1 : Ad k) * hI
    rw [e]; exact h1

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
def DatumDictionaryFourthClause : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] (C : AdConj k) (φ₀ : Qb →+* ℂ) (D : Dat k) (b : Br (B := B) D C E₀ φ₀),
  ∀ (i : UnitaryShimuraModels.Lev D) (h : D.G), ∃ R : Finset (Pl k), ∀ w ∉ R, ∀ (l : UnitaryShimuraModels.Loc D w) (ψ : Spl B D.N w), b.IsLoc l ψ →
    l.Good i ∧ UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw h) ∧ UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw h⁻¹)
def ChangeOfSplitting : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] (C : AdConj k) (N : ℕ) (w : Pl k) (ψ ψ' : Spl B N w), conjPlace k w ≠ w →
  ∃ h : UnitarySimilitudeShimura.UnitarySimilitudeGroupType B C, UnitarySimilitudeShimura.AtW w h ∧ ∀ δ, UnitarySimilitudeShimura.cw ψ' (h * δ * h⁻¹) = UnitarySimilitudeShimura.cw ψ δ
def PQv : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (ν : Ad k) (p : ℕ) (w u : Pl k), ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k → p.Prime →
  (p : 𝓞 k) ∈ w.asIdeal → (p : 𝓞 k) ∈ u.asIdeal → ν u ≠ 0 → Valued.v (ν w) = 1 → Valued.v (ν u) = 1
end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
  (b : Br (B := B) D C E₀ φ₀) {w : Pl k} (l : UnitaryShimuraModels.Loc D w)

include b in
theorem c_int {c : ℚ} (hc : 0 < c) (h : ∀ y, c • y ∈ D.Λ ↔ y ∈ D.Λ) : ∃ m : ℤ, c = m := by
  have hc0 : (c : ℚ) ≠ 0 := hc.ne'
  obtain ⟨M, hM, hMl⟩ := exM b
  have hpow : ∀ (n : ℕ) (y : D.V), y ∈ D.Λ → (c ^ n) • y ∈ D.Λ := fun n => by
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; rw [pow_succ, mul_smul]; exact ih _ ((h y).2 hy)
  obtain ⟨M', hM', hd⟩ := den_cpt (finiteIntegralAdeles k).toAddSubgroup isOpen_finiteIntegralAdeles den_ad
    ((isCompact_adelicLattice₂ b).image (Lr_cont (k := k) (B := B)))
  have hb : ∀ n : ℕ, (M' : Ad k) * ((M : Ad k) * algebraMap k (Ad k) ((c ^ n : ℚ) : k)) ∈ finiteIntegralAdeles k := fun n => by
    have h1 := (eV_mem_adelicLattice_iff b _).2 (hpow n _ hMl)
    rw [eV_rat b, AddEquiv.apply_symm_apply] at h1
    have h2 := hd _ ⟨_, h1, rfl⟩
    have h3 : AdelicScalarRetraction k B (algebraMap k (Ad k) ((c ^ n : ℚ) : k) • M • (1 : Ad k ⊗[k] B)) =
        (M : Ad k) * algebraMap k (Ad k) ((c ^ n : ℚ) : k) := by
      rw [← Nat.cast_smul_eq_nsmul (Ad k), smul_smul, smul_one_t, Lr_t, mul_comm]
    rw [h3, nsmul_eq_mul] at h2
    exact h2
  have hv : ∀ u : Pl k, Valued.v (algebraMap k (Ad k) (c : k) u) ≤ 1 := fun u => by
    have hz : CharZero (Ew k u) := charZero_of_injective_algebraMap (algebraMap k (Ew k u)).injective
    by_contra hlt
    rw [not_le, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply] at hlt
    have hx0 : Valued.v (c : Ew k u) ≠ 0 := (Valuation.ne_zero_iff _).2 (Rat.cast_ne_zero.2 hc0)
    have he0 : Valued.v (((M' * M : ℕ)) : Ew k u) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 (by positivity))
    obtain ⟨s, hs⟩ : ∃ s : ℤ, Valued.v (c : Ew k u) = WithZero.exp s := ⟨_, (WithZero.exp_log hx0).symm⟩
    obtain ⟨f, hf⟩ : ∃ f : ℤ, Valued.v (((M' * M : ℕ)) : Ew k u) = WithZero.exp f := ⟨_, (WithZero.exp_log he0).symm⟩
    have h1 := hb ((-f).toNat + 1) u
    rw [ad_mul, ad_mul, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply, UnitarySimilitudeShimura.AdelicSimilitudeGroup.natCast_apply, UnitarySimilitudeShimura.AdelicSimilitudeGroup.rat_apply, ← mul_assoc, map_mul,
      ← Nat.cast_mul, hf, Rat.cast_pow, map_pow, hs, ← WithZero.exp_nsmul, ← WithZero.exp_add,
      ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
    rw [hs, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
    have h2 : (((-f).toNat + 1 : ℕ) : ℤ) ≤ ((-f).toNat + 1 : ℕ) * s := by
      nlinarith [Int.natCast_nonneg ((-f).toNat + 1)]
    rw [nsmul_eq_mul] at h1
    omega
  have hi : IsIntegral ℤ (algebraMap ℚ k c) := (algebraMap_mem_finiteIntegralAdeles_iff _).1 hv
  have hi' : IsIntegral ℤ c := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ k).injective).1 hi
  obtain ⟨m, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi'
  exact ⟨m, by simp⟩

include b in
theorem stab_sim {δ : D.G} (h : ∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) : D.Sim δ 1 := by
  obtain ⟨c, u, hc, hu⟩ := D.G_sim δ
  have hcl : ∀ y, c • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by
    constructor
    · intro hy
      rw [← h y, D.perf]
      intro z hz
      have h1 := hu y (δ⁻¹ • z)
      rw [smul_inv_smul] at h1
      have hz' : δ⁻¹ • z ∈ D.Λ := by rw [← h, smul_inv_smul]; exact hz
      rw [h1, (D.perf _).1 hy _ hz', map_zero]
    · intro hy
      rw [D.perf]
      intro y' hy'
      have h1 := hu y y'
      rw [(D.perf _).1 ((h y).2 hy) _ ((h y').2 hy')] at h1
      exact (map_eq_zero_iff u u.injective).1 h1.symm
  have hcl' : ∀ y, c⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by
    rw [← hcl (c⁻¹ • y), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  obtain ⟨m, hm⟩ := c_int b hc hcl
  obtain ⟨m', hm'⟩ := c_int b (inv_pos.2 hc) hcl'
  have h1 : m * m' = 1 := by
    have : (m : ℚ) * m' = 1 := by rw [← hm, ← hm', mul_inv_cancel₀ hc.ne']
    exact_mod_cast this
  have h2 : m = 1 := by
    have hm0 : 0 < m := by rw [hm] at hc; exact_mod_cast hc
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> omega
  have hc1 : c = 1 := by rw [hm, h2]; simp
  subst hc1
  exact ⟨u, hu⟩

theorem intM_matrix_one {m : Type} [DecidableEq m] : UnitaryShimuraModels.IsIntegralMatrix₅ (1 : Matrix m m (Ew k w)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem intM_cw_of_stabilises {δ : D.G} (h : ∀ y, δ • y ∈ D.Λ ↔ y ∈ D.Λ) : UnitaryShimuraModels.IsIntegralMatrix₅ (l.cw δ) := by
  have h1 := (h _).2 ((l.ι_mem 1).2 intM_matrix_one)
  rw [l.smul_embedding_eq_localMatrix_mul, l.ι_mem, mul_one] at h1
  exact h1

variable (k B) in
theorem t_inj {A : Type} [CommRing A] [Algebra k A] {a a' : A}
    (h : a ⊗ₜ[k] (1 : B) = a' ⊗ₜ[k] (1 : B)) : a = a' := by
  let ℓ : B →ₗ[k] k := ((Module.finrank k B : k)⁻¹) • ((LinearMap.trace k B).comp (LinearMap.mul k B))
  have h1 : ℓ 1 = 1 := by
    have h0 : (Module.finrank k B : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    have h2 : LinearMap.mul k B 1 = LinearMap.id := by ext; simp
    simp only [ℓ, LinearMap.smul_apply, LinearMap.comp_apply, h2, LinearMap.trace_id, smul_eq_mul]
    exact inv_mul_cancel₀ h0
  let L : (A ⊗[k] B) →ₗ[A] A :=
    (TensorProduct.AlgebraTensorModule.rid k A A).toLinearMap ∘ₗ (LinearMap.baseChange A ℓ)
  have := congrArg L h
  simpa [L, h1] using this

variable (hB : UnitarySimilitudeShimura.Base k E₀) (hs : UnitarySimilitudeShimura.SplitE E₀ w)
include l hB hs

theorem sim_one (hq : PQv) {δ : D.G} (ht : ∀ u : Pl k, u ≠ w → ¬ UnitarySimilitudeShimura.Opp E₀ w u → pr B u (gv (b.eG δ)) = 1)
    (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) (hν : UnitarySimilitudeShimura.Sim C (1 : B) (b.eG δ).1 ν) (hw : Valued.v (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) w) = 1) : D.Sim δ 1 := by
  refine sim_of b one_pos ν hν fun u => ?_
  rw [Rat.cast_one, map_one]
  by_cases hp : (l.p : 𝓞 k) ∈ u.asIdeal
  · refine hq k _ l.p w u (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2 l.prime l.p_mem hp ?_ hw
    intro h0
    have h1 : ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) * (((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) = 1 :=
      congrArg Subtype.val (Units.mul_inv ν)
    have h2 := congrArg (fun x : Ad k => x u) h1
    simp only [ad_mul, h0, zero_mul] at h2
    exact zero_ne_one h2
  · have hu1 : u ≠ w := by rintro rfl; exact hp l.p_mem
    have hu2 : ¬ UnitarySimilitudeShimura.Opp E₀ w u := fun ho => hp ((opp_iff b l hB hs u).1 ho).1
    have hp' : (l.p : 𝓞 k) ∉ (conjPlace k u).asIdeal := by
      rw [UnitarySimilitudeShimura.AdelicSimilitudeGroup.mem_cPl, UnitarySimilitudeShimura.AdelicSimilitudeGroup.cc_nat]; exact hp
    have hc1 : conjPlace k u ≠ w := by intro e; exact hp' (e ▸ l.p_mem)
    have hc2 : ¬ UnitarySimilitudeShimura.Opp E₀ w (conjPlace k u) := fun ho => hp' ((opp_iff b l hB hs _).1 ho).1
    have e := congrArg (pr B u) (UnitarySimilitudeShimura.AdelicSimilitudeGroup.sim_iff.1 hν)
    rw [map_mul, pr_dagger_eq_localDagger C (cPl_cPl u)] at e
    have e1 := ht u hu1 hu2
    have e2 := ht _ hc1 hc2
    change _ * pr B u (gv (b.eG δ)) = _ at e
    change localDagger C (cPl_cPl u) (pr B (conjPlace k u) (gv (b.eG δ))) * _ = _ at e
    rw [e1, e2, localDagger_one, one_mul, localComponent_tmul, Algebra.TensorProduct.one_def] at e
    have := t_inj k B e
    rw [← this]; exact map_one _

theorem inN_iff_inN_eG (hq : PQv) [NeZero D.N] {ψ : Spl B D.N w} (hL : b.IsLoc l ψ) (δ : D.G) :
    l.InMirabolicUnitSubgroup δ ↔ UnitarySimilitudeShimura.ActsTriviallyOnIgusa ψ E₀ (b.eG δ) := by
  have hcw := hL.1 δ
  simp only [UnitaryShimuraModels.Loc.InMirabolicUnitSubgroup, UnitaryShimuraModels.Loc.InP, UnitarySimilitudeShimura.ActsTriviallyOnIgusa, UnitarySimilitudeShimura.InP, hcw]
  rw [triv_iff b l hB hs]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨ν, a1, a2⟩ := sim_to b one_pos h5
    exact ⟨h1, h2, h3, h4, ν, a1, by rw [a2 w, Rat.cast_one, map_one]⟩
  · rintro ⟨h1, h2, h3, h4, ν, a1, a2⟩
    exact ⟨h1, h2, h3, h4, sim_one b l hB hs hq h4 ν a1 a2⟩

theorem inN_of_inP [NeZero D.N] {ψ : Spl B D.N w} (hL : b.IsLoc l ψ) (a : D.G) (hst : ∀ y, a • y ∈ D.Λ ↔ y ∈ D.Λ)
    (h1 : l.InP a) (h2 : ∀ y, l.Et y → a • y - y ∈ D.Λ)
    (h3 : ∀ i j, i ≠ 0 → j ≠ 0 → l.cw a i j = if i = j then 1 else 0) : l.InMirabolicUnitSubgroup a := by
  have hT : l.Triv a := by
    rw [triv_iff b l hB hs]
    intro u hu ho
    let F : (Ad k ⊗[k] B) →+ (Ad k ⊗[k] B) := (DistribMulAction.toAddMonoidHom _ (IR E₀ w)).comp
      (AddMonoidHom.mulLeft (gv (b.eG a) - 1))
    have hv : ∀ x, F x ∈ AdelicLattice₃ b := fun x => by
      obtain ⟨y, hy, hEt⟩ := EtR b l hB hs x
      have e : F x = (gv (b.eG a) - 1) * b.eV y := by
        rw [hy, mul_smul_comm]; rfl
      rw [e, G_eV b, eV_mem_adelicLattice_iff b]; exact h2 y hEt
    have h0 := add_zero' b F hv 1
    have h1 : IR E₀ w • (gv (b.eG a) - 1) = 0 := by simpa [F] using h0
    have h2 := congrArg (pr B u) h1
    rw [IR, pr_Ind_smul, if_pos ⟨hu, ho⟩, map_sub, map_one, map_zero, sub_eq_zero] at h2
    exact h2
  have hi1 := intM_cw_of_stabilises l hst
  have hst' : ∀ y, a⁻¹ • y ∈ D.Λ ↔ y ∈ D.Λ := fun y => by rw [← hst, smul_inv_smul]
  have hi2 := intM_cw_of_stabilises l hst'
  have hm : l.cw a⁻¹ * l.cw a = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h00 : l.cw a⁻¹ 0 0 * l.cw a 0 0 = 1 := by
    have := congrFun (congrFun hm 0) 0
    rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single 0 (fun j _ hj => by rw [h1 j hj, mul_zero])
      (by simp)] at this
    exact this
  have hv : Valued.v (l.cw a 0 0) = 1 := by
    refine le_antisymm (hi1 0 0) ?_
    have := congrArg Valued.v h00
    rw [map_mul, map_one] at this
    calc (1 : _) = _ := this.symm
      _ ≤ 1 * Valued.v (l.cw a 0 0) := mul_le_mul_left (hi2 0 0) _
      _ = _ := one_mul _
  exact ⟨h1, hv, h3, hT, stab_sim b hst⟩

end UnitaryShimuraModels.Bd
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology Nat
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.Bd

theorem changeOfSplitting_holds₂ : ChangeOfSplitting := by
  intro k _ _ B _ _ _ _ _ C N w ψ ψ' hw
  obtain ⟨a, hinc, -, -, -⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.splitW (C := C) w ψ' hw
  obtain ⟨y, hy⟩ := DefiniteUnitaryGroup.inner (ψ.symm.trans ψ')
  refine ⟨a y⁻¹, (hinc _).1, fun δ => ?_⟩
  have hc : UnitarySimilitudeShimura.cwG ψ' (a y⁻¹) = y⁻¹ := (hinc _).2
  have hm : UnitarySimilitudeShimura.cwG ψ' (a y⁻¹ * δ * (a y⁻¹)⁻¹) = y⁻¹ * UnitarySimilitudeShimura.cwG ψ' δ * y := by
    rw [map_mul, map_mul, map_inv (UnitarySimilitudeShimura.cwG ψ'), hc, inv_inv]
  have hδ : UnitarySimilitudeShimura.cw ψ' δ * y.val = y.val * UnitarySimilitudeShimura.cw ψ δ := by
    have := hy (UnitarySimilitudeShimura.cw ψ δ)
    simpa [UnitarySimilitudeShimura.cw] using this
  have hv : UnitarySimilitudeShimura.cw ψ' (a y⁻¹ * δ * (a y⁻¹)⁻¹) = (y⁻¹).val * UnitarySimilitudeShimura.cw ψ' δ * y.val :=
    congrArg Units.val hm
  rw [hv, mul_assoc, hδ, ← mul_assoc, Units.inv_mul, one_mul]
end UnitaryShimuraModels.Bd
end
end
