import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.HeckeData
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.OppositePlaces
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}
def Sat (b : Br (B := B) D C E₀ φ₀) : Prop := ∀ β : B,
  (∀ y ∈ D.Λ, b.eV.symm (b.eV y * (1 ⊗ₜ[k] β)) ∈ D.Λ) → ∃ o, (b.eO o).unop = β
def Stab (b : Br (B := B) D C E₀ φ₀) (w : Pl k) : Prop := ∀ z : Ew k w, Valued.v z ≤ 1 →
  ∀ y ∈ D.Λ, b.eV.symm (singleTerm₂ w z • b.eV y) ∈ D.Λ
def DivisionPlaceProperty : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (C : AdConj k) (φ₀ : Qb →+* ℂ) (D : Dat k)
  (b : Br (B := B) D C E₀ φ₀) (s : Pl k), Sat b → Stab b s → (∀ x : LocalAlgebraAt B s, x ≠ 0 → IsUnit x) →
  ∃ dv : Div D, (dv.l : 𝓞 k) ∈ s.asIdeal
def LocalDatumProperty : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (C : AdConj k) (φ₀ : Qb →+* ℂ) (D : Dat k)
  (b : Br (B := B) D C E₀ φ₀) (w : Pl k) (ψ : Spl B D.N w) (c : Ew k w), UnitarySimilitudeShimura.Base k E₀ → Sat b →
  (∀ u, UnitarySimilitudeShimura.SplitE E₀ u → Stab b u) → UnitarySimilitudeShimura.SplitE E₀ w → c ≠ 0 →
  (∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (c • ψ y)) → ∃ l : Loc D w, b.IsLoc l ψ
def ExistsImaginaryElement : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (φ₀ : k →+* ℂ) (a : k), star a ≠ a →
  ∃ ξ : k, star ξ = -ξ ∧ ξ ≠ 0 ∧ ∀ φ : k →+* ℂ, φ a = φ₀ a → φ ≠ φ₀ → (φ ξ).im * (φ₀ ξ).im < 0
def OmP : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k], UnitarySimilitudeShimura.Base k E₀ →
  (∀ w : Pl k, (2 : 𝓞 k) ∈ w.asIdeal → UnitarySimilitudeShimura.SplitE E₀ w) ∧
  ∃ (ω : 𝓞 k) (t n : ℤ), Odd t ∧ ((ω : k) : Qb) ∈ E₀ ∧ (ω : k) + star (ω : k) = t ∧ (ω : k) * star (ω : k) = n ∧
    ω ≠ t - ω ∧ ∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → ω - (t - ω) ∉ w.asIdeal
def Psi (C : AdConj k) (χ : Ad k →+ RatModInt) (ξ : k) (y y' : Ad k ⊗[k] B) : RatModInt :=
  χ (algebraMap k (Ad k) ξ * trA (dag B (adc C) y * y'))
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
variable {k : Type} [Field k] [NumberField k] [IsCMField k]

theorem approx (x : Ad k) (n : ℕ) (hn : 0 < n) : ∃ a : k, ∃ z ∈ finiteIntegralAdeles k, x = algebraMap k _ a + n • z := by
  have hn' : (n : k) ≠ 0 := by exact_mod_cast hn.ne'
  obtain ⟨c, hc⟩ := (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := k)).exists_mem_open
    (isOpen_finiteIntegralAdeles.preimage (continuous_sub_left (algebraMap k (Ad k) (n : k)⁻¹ * x))) ⟨algebraMap k (Ad k) (n : k)⁻¹ * x, by simp⟩
  refine ⟨n * c, _, hc, ?_⟩
  rw [nsmul_eq_mul, mul_sub, ← mul_assoc, ← map_natCast (algebraMap k (Ad k)), ← map_mul, mul_inv_cancel₀ hn', map_mul]
  simp

theorem tr_int {a : k} (h : IsIntegral ℤ a) : ((Algebra.trace ℚ k a : ℚ) : RatModInt) = 0 := by
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (R := ℤ) (L := ℚ) h)
  rw [← hm]
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨m, by simp⟩

structure IsChi (χ : Ad k →+ RatModInt) : Prop where
  rat : ∀ a : k, χ (algebraMap k (Ad k) a) = (Algebra.trace ℚ k a : ℚ)
  int : ∀ z ∈ finiteIntegralAdeles k, χ z = 0

theorem ex_chi : ∃ χ : Ad k →+ RatModInt, IsChi χ := by
  choose a z hz e using fun x : Ad k => approx x 1 one_pos
  have key : ∀ x (b : k), x - algebraMap k _ b ∈ finiteIntegralAdeles k →
      ((Algebra.trace ℚ k (a x) : ℚ) : RatModInt) = (Algebra.trace ℚ k b : ℚ) := fun x b h => by
    have : algebraMap k (Ad k) (a x - b) ∈ finiteIntegralAdeles k := by
      have := sub_mem h (hz x)
      convert this using 1
      have e' := e x
      rw [one_smul] at e'
      rw [map_sub]; linear_combination -e'
    have := tr_int ((algebraMap_mem_finiteIntegralAdeles_iff _).1 this)
    rwa [map_sub, AddCircle.coe_sub, sub_eq_zero] at this
  have h1 : ∀ x, x - algebraMap k _ (a x) ∈ finiteIntegralAdeles k := fun x => by
    have := hz x
    convert this using 1
    rw [sub_eq_iff_eq_add', ← one_smul ℕ (z x)]; exact e x
  refine ⟨AddMonoidHom.mk' (fun x => ((Algebra.trace ℚ k (a x) : ℚ) : RatModInt)) fun x y => ?_, fun b => key _ b (by simp),
    fun x hx => (key x 0 (by simpa using hx)).trans (by simp)⟩
  rw [key (x + y) (a x + a y), map_add, AddCircle.coe_add]
  convert add_mem (h1 x) (h1 y) using 1
  rw [map_add]; ring

variable {χ : Ad k →+ RatModInt} (hχ : IsChi χ)
include hχ
theorem c_fin (C : AdConj k) {z : Ad k} (hz : z ∈ finiteIntegralAdeles k) : C.c z ∈ finiteIntegralAdeles k := fun u => by
  have := C.val z (conjPlace k u)
  rw [cPl_cPl] at this
  rw [this]; exact hz _

theorem IsChi.conj (C : AdConj k) (x : Ad k) : χ (C.c x) = χ x := by
  obtain ⟨a, z, hz, rfl⟩ := approx x 1 one_pos
  rw [one_smul, map_add, map_add, map_add, hχ.int _ hz, hχ.int _ (c_fin hχ C hz), C.ext, hχ.rat, hχ.rat]
  congr 2
  exact Algebra.trace_eq_of_algEquiv ((IsCMField.complexConj k).restrictScalars ℚ) a

theorem IsChi.den : ∃ D : ℕ, 0 < D ∧ ∀ x : Ad k, (∀ z ∈ finiteIntegralAdeles k, χ (z * x) = 0) → D • x ∈ finiteIntegralAdeles k := by
  obtain ⟨D, hD, h⟩ := tr_dual k
  refine ⟨D, hD, fun x hx => ?_⟩
  obtain ⟨a, z, hz, rfl⟩ := approx x 1 one_pos
  rw [one_smul] at *
  rw [smul_add]
  refine add_mem ?_ (nsmul_mem hz _)
  rw [← map_nsmul, algebraMap_mem_finiteIntegralAdeles_iff]
  refine h a fun b hb => ?_
  have hb' := (algebraMap_mem_finiteIntegralAdeles_iff b).2 hb
  have := hx _ hb'
  rw [mul_add, map_add, hχ.int _ (mul_mem hb' hz), add_zero, ← map_mul, hχ.rat] at this
  obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff _).1 this
  exact ⟨m, by simpa using hm.symm⟩

theorem IsChi.surj : Function.Surjective χ := fun q => by
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective q
  refine ⟨algebraMap k _ (algebraMap ℚ k (q / Module.finrank ℚ k)), ?_⟩
  rw [hχ.rat, Algebra.trace_algebraMap, nsmul_eq_mul, mul_div_cancel₀]
  exact_mod_cast Module.finrank_pos.ne'

omit hχ in
theorem sgl_mem_finR {w : Pl k} {z : Ew k w} (h : Valued.v z ≤ 1) : singleTerm₂ w z ∈ finiteIntegralAdeles k := fun u => by
  by_cases e : u = w
  · subst e; rwa [singleAdele_apply_self]
  · rw [singleAdele_apply_of_ne e]; simp

omit hχ in
theorem single_adele_mul (w : Pl k) (z : Ew k w) (x : Ad k) : singleTerm₂ w z * x = singleTerm₂ w (z * x w) :=
  FiniteAdeleRing.ext _ fun u => by
    rw [ad_mul]
    by_cases e : u = w
    · subst e; rw [singleAdele_apply_self, singleAdele_apply_self]
    · rw [singleAdele_apply_of_ne e, singleAdele_apply_of_ne e, zero_mul]

theorem IsChi.loc (w : Pl k) : ∃ d : Ew k w, d ≠ 0 ∧ ∀ x : Ew k w,
    (∀ z, Valued.v z ≤ 1 → χ (singleTerm₂ w (z * x)) = 0) ↔ Valued.v (d * x) ≤ 1 := by
  obtain ⟨D, hD, h⟩ := hχ.den
  have hD' : (D : Ew k w) ≠ 0 := by exact_mod_cast hD.ne'
  let P : ℕ → Prop := fun n => ∀ x : Ew k w, (∀ z, Valued.v z ≤ 1 → χ (singleTerm₂ w (z * x)) = 0) →
    Valued.v x ≤ WithZero.exp (n : ℤ)
  have hv : ∀ n : ℤ, ∃ x : Ew k w, Valued.v x = WithZero.exp n := fun n =>
    HeightOneSpectrum.valuedAdicCompletion_surjective k w _
  have hP : ∃ n, P n := by
    refine ⟨(-WithZero.log (Valued.v (D : Ew k w))).toNat, fun x hx => ?_⟩
    have := h (singleTerm₂ w x) (fun z hz => by rw [mul_comm, single_adele_mul, mul_comm]; exact hx _ (hz w)) w
    rw [← map_nsmul, singleAdele_apply_self, nsmul_eq_mul, map_mul] at this
    have h0 : Valued.v (D : Ew k w) ≠ 0 := by simpa using hD'
    calc _ ≤ (Valued.v (D : Ew k w))⁻¹ := by rw [← mul_one (_⁻¹), le_inv_mul_iff₀ (zero_lt_iff.2 h0)]; exact this
      _ = WithZero.exp (-WithZero.log (Valued.v (D : Ew k w))) := by rw [WithZero.exp_neg, WithZero.exp_log h0]
      _ ≤ _ := WithZero.exp_le_exp.2 (Int.self_le_toNat _)
  obtain ⟨d, hd⟩ := hv (-(Nat.find hP : ℤ))
  have hd0 : d ≠ 0 := fun e => by rw [e, map_zero] at hd; exact WithZero.exp_ne_zero hd.symm
  have hi : ∀ x : Ew k w, Valued.v (d * x) ≤ 1 ↔ Valued.v x ≤ WithZero.exp (Nat.find hP : ℤ) := fun x => by
    rw [map_mul, hd, WithZero.exp_neg, inv_mul_le_iff₀ WithZero.exp_pos, mul_one]
  refine ⟨d, hd0, fun x => ⟨fun hx => (hi x).2 (Nat.find_spec hP x hx), fun hx z hz => ?_⟩⟩
  rw [hi] at hx
  rcases Nat.eq_zero_or_pos (Nat.find hP) with e | e
  · rw [e] at hx
    exact hχ.int _ (sgl_mem_finR (by rw [map_mul]; exact mul_le_one' hz (by simpa using hx)))
  · have := Nat.find_min hP (Nat.sub_one_lt e.ne')
    simp only [P, not_forall, not_le] at this
    obtain ⟨y, hy, hy'⟩ := this
    have hy0 : Valued.v y ≠ 0 := (lt_of_le_of_lt zero_le hy').ne'
    have : Valued.v x ≤ Valued.v y := by
      refine hx.trans ?_
      rw [← WithZero.exp_log hy0] at hy' ⊢
      rw [WithZero.exp_lt_exp] at hy'
      rw [WithZero.exp_le_exp]; omega
    have y0 : y ≠ 0 := by simpa using hy0
    have := hy (z * (x / y)) (by
      rw [map_mul, map_div₀]; exact mul_le_one' hz ((div_le_one₀ (zero_lt_iff.2 hy0)).2 this))
    rwa [mul_assoc, div_mul_cancel₀ _ y0] at this
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
variable {k : Type} [Field k] [NumberField k] [IsCMField k]

theorem rat_mem (q : ℚ) : algebraMap k (Ad k) (q : k) ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k :=
  Subring.le_topologicalClosure _ ⟨q, by simp⟩

theorem exists_rat_sub_mul_mem_finR {ν : Ad k} (h : ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (s s' : Ad k) :
    ∃ q : ℚ, (ν - algebraMap k _ (q : k)) * s ∈ finiteIntegralAdeles k ∧ (ν - algebraMap k _ (q : k)) * s' ∈ finiteIntegralAdeles k := by
  have o : ∀ s : Ad k, IsOpen ((fun y : Ad k => (ν - y) * s) ⁻¹' (finiteIntegralAdeles k : Set (Ad k))) := fun s =>
    isOpen_finiteIntegralAdeles.preimage ((continuous_mul_const s).comp (continuous_sub_left ν))
  have z : ∀ s : Ad k, ν ∈ (fun y : Ad k => (ν - y) * s) ⁻¹' (finiteIntegralAdeles k : Set (Ad k)) := fun s => by
    change (ν - ν) * s ∈ finiteIntegralAdeles k
    rw [sub_self, zero_mul]; exact zero_mem _
  obtain ⟨y, ⟨h1, h2⟩, q, rfl⟩ := mem_closure_iff.1 h _ ((o s).inter (o s')) ⟨z s, z s'⟩
  exact ⟨q, h1, h2⟩

theorem rat_int {q : ℚ} (h : algebraMap k (Ad k) (q : k) ∈ finiteIntegralAdeles k) : ∃ m : ℤ, q = m := by
  have h1 := (algebraMap_mem_finiteIntegralAdeles_iff _).1 h
  have : IsIntegral ℤ q := (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ k).injective).1 h1
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨m, by simpa using hm.symm⟩

theorem nat_inv {n : ℕ} (hn : 0 < n) : (n : Ad k) * algebraMap k (Ad k) (n : k)⁻¹ = 1 := N_mul_inv hn

theorem zhat {ν : Ad k} (h : ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (hi : ν ∈ finiteIntegralAdeles k) {n : ℕ} (hn : 0 < n) :
    ∃ (a : ℤ) (z : Ad k), z ∈ finiteIntegralAdeles k ∧ ν = a + n * z := by
  obtain ⟨q, h1, h2⟩ := exists_rat_sub_mul_mem_finR h 1 (algebraMap k (Ad k) (n : k)⁻¹)
  obtain ⟨m, rfl⟩ := rat_int (q := q) (by simpa using sub_mem hi h1)
  refine ⟨m, _, h2, ?_⟩
  rw [mul_left_comm, nat_inv hn]; simp

theorem exists_rat_scale_mem_finR (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : ∃ c : ℚ, 0 < c ∧
    ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) * algebraMap k _ ((c⁻¹ : ℚ) : k) ∈ finiteIntegralAdeles k ∧
    ((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k).1 * algebraMap k _ (c : k) ∈ finiteIntegralAdeles k := by
  set x : Ad k := ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k)
  set y : Ad k := ((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k).1
  have xy : x * y = 1 := congrArg Subtype.val ν.mul_inv
  obtain ⟨M, hM, h⟩ := den_ad x
  obtain ⟨M', hM', h'⟩ := den_ad y
  let f : ℚ →+* Ad k := (algebraMap k (Ad k)).comp (Rat.castHom k)
  have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  let J : Ideal ℤ :=
    { carrier := {m | y * f (m / M) ∈ finiteIntegralAdeles k}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        have := (finiteIntegralAdeles k).add_mem ha hb
        rwa [← mul_add, ← map_add, ← add_div, ← Int.cast_add] at this
      smul_mem' := fun c a ha => by
        have := mul_mem (intCast_mem (finiteIntegralAdeles k) c) ha
        change y * f (((c * a : ℤ) : ℚ) / M) ∈ finiteIntegralAdeles k
        rw [Int.cast_mul, mul_div_assoc, map_mul, map_intCast, mul_left_comm]; exact this }
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal J).principal
  have hJ : ∀ m, y * f ((m : ℤ) / M) ∈ finiteIntegralAdeles k ↔ g ∣ m := fun m => by
    change m ∈ J ↔ _
    rw [hg]; exact Ideal.mem_span_singleton
  have g0 : g ≠ 0 := by
    rintro rfl
    have := (hJ (M' * M)).1 (by
      push_cast; rw [mul_div_cancel_right₀ _ hM0, map_natCast, mul_comm, ← nsmul_eq_mul]; exact h')
    simp at this; omega
  have gq : ((|g| : ℤ) : ℚ) ≠ 0 := by simpa using g0
  refine ⟨(|g| : ℤ) / M, by positivity, ?_, (hJ _).2 ((dvd_abs _ _).2 dvd_rfl)⟩
  change x * f _ ∈ _
  obtain ⟨q, h1, h2⟩ := exists_rat_sub_mul_mem_finR (ν : UnitarySimilitudeShimura.RationalFiniteAdeles k).2 y (f (((|g| : ℤ) : ℚ) / M)⁻¹)
  change (x - f q) * _ ∈ _ at h1 h2
  have h3 : y * f q ∈ finiteIntegralAdeles k := by
    have := sub_mem (one_mem _) h1
    convert this using 1; linear_combination xy
  obtain ⟨m, hm⟩ := rat_int (k := k) (q := M * q) (by
    have := mul_mem h h3
    change f _ ∈ _
    convert this using 1
    rw [map_mul, map_natCast, nsmul_eq_mul]; linear_combination (-(M : Ad k) * f q) * xy)
  have hq : q = m / M := by rw [← hm]; field_simp
  obtain ⟨j, hj⟩ := (abs_dvd _ _).2 ((hJ m).1 (hq ▸ h3))
  have : f q * f (((|g| : ℤ) : ℚ) / M)⁻¹ = j := by
    rw [← map_mul, ← map_intCast f, hq, hj]; congr 1; push_cast at gq ⊢; field_simp
  have h4 := add_mem h2 (intCast_mem (finiteIntegralAdeles k) j)
  rw [← this] at h4
  convert h4 using 1; ring

variable {χ : Ad k →+ RatModInt} (hχ : IsChi χ)
include hχ
theorem IsChi.ker {ν : Ad k} (h : ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (hi : ν ∈ finiteIntegralAdeles k) {x : Ad k} (hx : χ x = 0) : χ (ν * x) = 0 := by
  obtain ⟨M, hM, h'⟩ := den_ad x
  obtain ⟨a, z, hz, rfl⟩ := zhat h hi hM
  rw [add_mul, map_add, ← zsmul_eq_mul, map_zsmul, hx, smul_zero, zero_add]
  refine hχ.int _ ?_
  convert mul_mem hz h' using 1
  rw [nsmul_eq_mul]; ring

theorem IsChi.unit {ν ν' : Ad k} (h : ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (hi : ν ∈ finiteIntegralAdeles k) (h' : ν' ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k) (hi' : ν' ∈ finiteIntegralAdeles k)
    (e : ν * ν' = 1) : ∃ u : RatModInt ≃+ RatModInt, ∀ x, χ (ν * x) = u (χ x) := by
  let s := Function.surjInv hχ.surj
  have key : ∀ {ν : Ad k}, ν ∈ UnitarySimilitudeShimura.RationalFiniteAdeles k → ν ∈ finiteIntegralAdeles k → ∀ x, χ (ν * s (χ x)) = χ (ν * x) := fun h hi x => by
    have := hχ.ker h hi (x := s (χ x) - x) (by rw [map_sub, Function.surjInv_eq hχ.surj, sub_self])
    rwa [mul_sub, map_sub, sub_eq_zero] at this
  refine ⟨{ toFun := fun q => χ (ν * s q), invFun := fun q => χ (ν' * s q), left_inv := fun q => ?_,
            right_inv := fun q => ?_, map_add' := fun q q' => ?_ }, fun x => (key h hi x).symm⟩
  · simp only [key h' hi']
    rw [← mul_assoc, mul_comm ν', e, one_mul, Function.surjInv_eq hχ.surj]
  · simp only [key h hi]
    rw [← mul_assoc, e, one_mul, Function.surjInv_eq hχ.surj]
  · obtain ⟨x, rfl⟩ := hχ.surj q
    obtain ⟨y, rfl⟩ := hχ.surj q'
    rw [← map_add, key h hi, key h hi, key h hi, mul_add, map_add]

theorem IsChi.sim (ν : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : ∃ (c : ℚ) (u : RatModInt ≃+ RatModInt), 0 < c ∧
    ∀ x, χ (((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) * x) = u (χ (algebraMap k _ (c : k) * x)) := by
  obtain ⟨c, hc, h1, h2⟩ := exists_rat_scale_mem_finR ν
  have e : algebraMap k (Ad k) ((c⁻¹ : ℚ) : k) * algebraMap k _ (c : k) = 1 := by
    rw [← map_mul, ← Rat.cast_mul, inv_mul_cancel₀ hc.ne']; simp
  have xy : ((ν : UnitarySimilitudeShimura.RationalFiniteAdeles k) : Ad k) * ((ν⁻¹ : (UnitarySimilitudeShimura.RationalFiniteAdeles k)ˣ) : UnitarySimilitudeShimura.RationalFiniteAdeles k).1 = 1 := congrArg Subtype.val ν.mul_inv
  obtain ⟨u, hu⟩ := hχ.unit (mul_mem (Subtype.property _) (rat_mem _)) h1
    (mul_mem (Subtype.property _) (rat_mem _)) h2 (by rw [mul_mul_mul_comm, xy, e, one_mul])
  refine ⟨c, u, hc, fun x => ?_⟩
  rw [← hu, mul_assoc, ← mul_assoc (algebraMap k (Ad k) _), e, one_mul]
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B]

structure IsCompactOpenSubgroup₃ (Λ : AddSubgroup (Ad k ⊗[k] B)) : Prop where
  opn : IsOpen (Λ : Set (Ad k ⊗[k] B))
  cpt : IsCompact (Λ : Set (Ad k ⊗[k] B))

theorem nsmul_inv {n : ℕ} (hn : 0 < n) (y : Ad k ⊗[k] B) : n • ((n : k)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul k, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
theorem inv_nsmul {n : ℕ} (hn : 0 < n) (y : Ad k ⊗[k] B) : (n : k)⁻¹ • (n • y) = y := by
  rw [smul_comm, nsmul_inv hn]
theorem cont_ksmul (c : k) : Continuous fun y : Ad k ⊗[k] B => c • y := by
  simp only [Algebra.smul_def]; exact continuous_const_mul _

theorem co_hodgeBundleFrames {ι : Type} [Fintype ι] (e : Module.Basis ι k B) : IsCompactOpenSubgroup₃ (Om e) := ⟨isOpen_adelicBasisLattice e, isCompact_adelicBasisLattice e⟩

theorem IsCompactOpenSubgroup₃.of_cmp {Λ Λ' : AddSubgroup (Ad k ⊗[k] B)} (h : IsCompactOpenSubgroup₃ Λ) {M : ℕ} (hM : 0 < M)
    (h1 : ∀ y ∈ Λ, M • y ∈ Λ') (h2 : ∀ y ∈ Λ', M • y ∈ Λ) : IsCompactOpenSubgroup₃ Λ' := by
  have ho : IsOpen (Λ' : Set (Ad k ⊗[k] B)) :=
    Λ'.isOpen_of_mem_nhds (g := 0) (mem_of_superset
      ((h.opn.preimage (cont_ksmul (M : k)⁻¹)).mem_nhds (by simp)) fun y hy => by
        have := h1 _ hy
        rwa [nsmul_inv hM] at this)
  exact ⟨ho, (h.cpt.image (cont_ksmul (M : k)⁻¹)).of_isClosed_subset (Λ'.isClosed_of_isOpen ho)
    fun y hy => ⟨_, h2 y hy, inv_nsmul hM y⟩⟩

variable {Λ : AddSubgroup (Ad k ⊗[k] B)} (h : IsCompactOpenSubgroup₃ Λ)
include h
theorem IsCompactOpenSubgroup₃.den (y : Ad k ⊗[k] B) : ∃ n : ℕ, 0 < n ∧ n • y ∈ Λ := by
  obtain ⟨M, hM, h1⟩ := exists_nsmul_mem_adelicBasisLattice (Module.finBasis k B) y
  have := QuotientAddGroup.discreteTopology h.opn
  have hf := ((isCompact_adelicBasisLattice (Module.finBasis k B)).image (QuotientAddGroup.continuous_mk (N := Λ))).finite_of_discrete
  obtain ⟨a, b, hab, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun j : ℕ => ((j • M • y : Ad k ⊗[k] B) : _ ⧸ Λ)) (fun j => Set.mem_image_of_mem _ (nsmul_mem h1 j)) hf
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  refine ⟨(c + 1) * M, by positivity, ?_⟩
  have := QuotientAddGroup.eq.1 e
  rwa [add_assoc, add_smul, neg_add_cancel_left, ← mul_smul] at this

theorem IsCompactOpenSubgroup₃.cpt_den {s : Set (Ad k ⊗[k] B)} (hs : IsCompact s) : ∃ M : ℕ, 0 < M ∧ ∀ x ∈ s, M • x ∈ Λ :=
  den_cpt _ h.opn h.den hs

theorem IsCompactOpenSubgroup₃.inter {x : Ad k ⊗[k] B} (hx : ∀ n : ℕ, 0 < n → (n : k)⁻¹ • x ∈ Λ) : x = 0 := by
  let e := Module.finBasis k B
  obtain ⟨M, hM, h1⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e h.cpt
  refine (e.baseChange (Ad k)).ext_elem fun i => FiniteAdeleRing.ext _ fun u => ?_
  rw [map_zero]
  change _ = (0 : Ew k u)
  by_contra a0
  set a := (e.baseChange (Ad k)).repr x i u
  obtain ⟨t, ht⟩ : ∃ x : Ew k u, Valued.v x = WithZero.exp (1 : ℤ) :=
    HeightOneSpectrum.valuedAdicCompletion_surjective k u _
  obtain ⟨n, hn, h2⟩ := den_ad (singleTerm₂ u (t / a))
  have h3 := h1 _ (hx (n * M) (by positivity)) i u
  have h4 := h2 u
  rw [← map_nsmul, singleAdele_apply_self] at h4
  have : M • ((n * M : ℕ) : k)⁻¹ • x = algebraMap k (Ad k) (n : k)⁻¹ • x := by
    have : (M : k) ≠ 0 := by exact_mod_cast hM.ne'
    rw [← Nat.cast_smul_eq_nsmul k, smul_smul, algebraMap_smul]; congr 1; push_cast; field_simp
  rw [this, map_smul, Finsupp.smul_apply, smul_eq_mul, ad_mul, ← ev_apply, AlgHom.commutes] at h3
  have h5 := mul_le_one' h3 h4
  have n0 : (n : Ew k u) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← map_mul, map_inv₀, map_natCast, nsmul_eq_mul, show (n : Ew k u)⁻¹ * a * (n * (t / a)) = t by field_simp,
    ht, ← WithZero.exp_zero, WithZero.exp_le_exp] at h5
  omega

theorem IsCompactOpenSubgroup₃.approx (y : Ad k ⊗[k] B) {n : ℕ} (hn : 0 < n) : ∃ (β : B) (z : _), z ∈ Λ ∧ y = 1 ⊗ₜ[k] β + n • z := by
  obtain ⟨β, hβ⟩ := (dense_B (E := k) (B := B)).exists_mem_open
    (h.opn.preimage ((cont_ksmul (n : k)⁻¹).comp (continuous_sub_left y))) ⟨y, by simp⟩
  refine ⟨β, _, hβ, ?_⟩
  simp only [Function.comp, nsmul_inv hn]; abel

theorem IsCompactOpenSubgroup₃.mulL (g : Ad k ⊗[k] B) : ∃ M : ℕ, 0 < M ∧ ∀ y ∈ Λ, M • (g * y) ∈ Λ := by
  obtain ⟨M, hM, h1⟩ := h.cpt_den (h.cpt.image (continuous_const_mul g))
  exact ⟨M, hM, fun y hy => h1 _ ⟨y, hy, rfl⟩⟩
theorem IsCompactOpenSubgroup₃.mulR (g : Ad k ⊗[k] B) : ∃ M : ℕ, 0 < M ∧ ∀ y ∈ Λ, M • (y * g) ∈ Λ := by
  obtain ⟨M, hM, h1⟩ := h.cpt_den (h.cpt.image (continuous_mul_const g))
  exact ⟨M, hM, fun y hy => h1 _ ⟨y, hy, rfl⟩⟩
theorem IsCompactOpenSubgroup₃.exists_nsmul_mul_mem : ∃ M : ℕ, 0 < M ∧ ∀ x ∈ Λ, ∀ y ∈ Λ, M • (x * y) ∈ Λ := by
  obtain ⟨M, hM, h1⟩ := h.cpt_den ((h.cpt.prod h.cpt).image continuous_mul)
  exact ⟨M, hM, fun x hx y hy => h1 _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
theorem IsCompactOpenSubgroup₃.fin : ∃ M : ℕ, 0 < M ∧ ∀ z ∈ finiteIntegralAdeles k, ∀ y ∈ Λ, M • (z • y) ∈ Λ := by
  obtain ⟨M, hM, h1⟩ := h.cpt_den (((hat_cpt (E := k)).prod h.cpt).image continuous_smul)
  exact ⟨M, hM, fun x hx y hy => h1 _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩⟩
theorem IsCompactOpenSubgroup₃.faith {g : Ad k ⊗[k] B} (hg : ∀ y, g * y ∈ Λ) : g = 0 :=
  h.inter fun n _ => by simpa using hg ((n : k)⁻¹ • 1)

theorem IsCompactOpenSubgroup₃.exists_eq_mul_left_of_linear {Q : Type} [AddCommGroup Q] (π f : Ad k ⊗[k] B →+ Q) (hπ : ∀ y, π y = 0 ↔ y ∈ Λ)
    (hs : Function.Surjective π) (h0 : ∀ y ∈ Λ, f y = 0)
    (hl : ∀ β : B, (∀ y ∈ Λ, y * 1 ⊗ₜ[k] β ∈ Λ) → ∀ y z, f y = π z → f (y * 1 ⊗ₜ[k] β) = π (z * 1 ⊗ₜ[k] β)) :
    ∃ g, ∀ y, f y = π (g * y) := by
  let s : ℕ → Set (Ad k ⊗[k] B) := fun n => {g | π (((n.factorial : ℕ) : k)⁻¹ • g) = f (((n.factorial : ℕ) : k)⁻¹ • 1)}
  have down : ∀ (m n : ℕ) g, 0 < m → 0 < n → π (((m * n : ℕ) : k)⁻¹ • g) = f (((m * n : ℕ) : k)⁻¹ • 1) →
      π ((n : k)⁻¹ • g) = f ((n : k)⁻¹ • 1) := fun m n g hm hn e => by
    have : ∀ y : Ad k ⊗[k] B, (n : k)⁻¹ • y = m • ((m * n : ℕ) : k)⁻¹ • y := fun y => by
      rw [Nat.cast_mul, mul_inv, mul_smul, nsmul_inv hm]
    rw [this g, this 1, map_nsmul, map_nsmul, e]
  have ne : ∀ n, ∃ g₀, g₀ ∈ s n ∧ s n = (fun g => ((n.factorial : ℕ) : k)⁻¹ • g - ((n.factorial : ℕ) : k)⁻¹ • g₀) ⁻¹' Λ :=
    fun n => by
    obtain ⟨z, hz⟩ := hs (f (((n.factorial : ℕ) : k)⁻¹ • 1))
    refine ⟨n.factorial • z, by simp only [s, Set.mem_ofPred_eq, inv_nsmul n.factorial_pos, hz], ?_⟩
    ext g
    simp only [s, Set.mem_ofPred_eq, inv_nsmul n.factorial_pos, Set.mem_preimage, SetLike.mem_coe, ← hπ, map_sub,
      sub_eq_zero, hz]
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed s
    (fun n g hg => down (n + 1) _ g n.succ_pos n.factorial_pos hg) (fun n => (ne n).imp fun _ h => h.1)
    (by
      obtain ⟨g₀, -, e⟩ := ne 0
      rw [e]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
      exact (Homeomorph.subRight g₀).isCompact_preimage.2 h.cpt)
    fun n => by
      obtain ⟨g₀, -, e⟩ := ne n
      rw [e]
      exact h.cpt.isClosed.preimage ((cont_ksmul _).sub continuous_const)
  have hn : ∀ n : ℕ, 0 < n → π ((n : k)⁻¹ • g) = f ((n : k)⁻¹ • 1) := fun n hn =>
    down (n - 1).factorial n g (Nat.factorial_pos _) hn (by
      rw [mul_comm, Nat.mul_factorial_pred hn.ne']; exact Set.mem_iInter.1 hg n)
  refine ⟨g, fun y => ?_⟩
  obtain ⟨M, hM, h1⟩ := h.mulL g
  obtain ⟨β, z, hz, rfl⟩ := h.approx y hM
  obtain ⟨n, n0, h2⟩ := h.mulR (1 ⊗ₜ[k] β)
  have e : ∀ x : Ad k ⊗[k] B, ((n : k)⁻¹ • x) * 1 ⊗ₜ[k] (n • β) = x * 1 ⊗ₜ[k] β := fun x => by
    rw [TensorProduct.tmul_smul, mul_smul_comm, smul_mul_assoc, nsmul_inv n0]
  have := hl (n • β) (fun y hy => by rw [TensorProduct.tmul_smul, mul_smul_comm]; exact h2 y hy) _ _ (hn n n0).symm
  rw [e, e, one_mul] at this
  rw [map_add, h0 _ (nsmul_mem hz _), mul_add, map_add, mul_smul_comm, (hπ _).2 (h1 z hz), this]
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField ComplexConjugate
open NumberField NumberField.InfinitePlace CharactersWithLocalConditions
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence.PELFormApproximation

theorem approx_im {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (g : InfinitePlace K → ℝ) :
    ∃ x : K, ∀ v : InfinitePlace K, |(v.embedding x).im - g v| < 1 / 2 := by
  have hc : ∀ v : InfinitePlace K, IsComplex v := fun v => IsTotallyComplex.isComplex v
  let y : InfiniteAdeleRing K := fun v =>
    (Completion.ringEquivComplexOfIsComplex (hc v)).symm (Complex.I * (g v : ℂ))
  let U : Set (InfiniteAdeleRing K) :=
    ⋂ v : InfinitePlace K, {z | ‖Completion.extensionEmbedding v (z v) - Complex.I * (g v : ℂ)‖ < 1 / 2}
  have hU : IsOpen U := isOpen_iInter_of_finite fun v => by
    have hcont : Continuous fun z : InfiniteAdeleRing K =>
        ‖Completion.extensionEmbedding v (z v) - Complex.I * (g v : ℂ)‖ :=
      (((Completion.isometry_extensionEmbedding v).continuous.comp (continuous_apply v)).sub
        continuous_const).norm
    exact isOpen_lt hcont continuous_const
  have hy : y ∈ U := Set.mem_iInter.2 fun v => by
    have : Completion.extensionEmbedding v (y v) = Complex.I * (g v : ℂ) :=
      (Completion.ringEquivComplexOfIsComplex (hc v)).apply_symm_apply _
    simp [this]
  obtain ⟨x, hx⟩ := (InfiniteAdeleRing.denseRange_algebraMap K).exists_mem_open hU ⟨y, hy⟩
  refine ⟨x, fun v => ?_⟩
  have h1 := Set.mem_iInter.1 hx v
  have h2 : Completion.extensionEmbedding v (algebraMap K (InfiniteAdeleRing K) x v) = v.embedding x :=
    Completion.extensionEmbedding_coe v _
  simp only [Set.mem_ofPred_eq, h2] at h1
  have h3 := Complex.abs_im_le_norm (v.embedding x - Complex.I * (g v : ℂ))
  have h4 : (v.embedding x - Complex.I * (g v : ℂ)).im = (v.embedding x).im - g v := by simp
  rw [h4] at h3
  exact h3.trans_lt h1

end UnitaryShimuraModels.PELDatumExistence.PELFormApproximation
namespace UnitaryShimuraModels.PELDatumExistence

theorem xiP_holds : ExistsImaginaryElement := by
  intro k _ _ φ₀ a ha
  classical
  let cj : (k →+* ℂ) → (k →+* ℂ) := ComplexEmbedding.conjugate
  let P : (k →+* ℂ) → Prop := fun φ => φ a = φ₀ a
  let s : (k →+* ℂ) → ℝ := fun φ => if φ = φ₀ then 1 else -1
  let g : InfinitePlace k → ℝ := fun v =>
    if P v.embedding then s v.embedding else if P (cj v.embedding) then - s (cj v.embedding) else 0
  obtain ⟨x, hx⟩ := PELFormApproximation.approx_im g
  have hst : ∀ (φ : k →+* ℂ) (z : k), φ (star z) = conj (φ z) := fun φ z =>
    IsCMField.complexEmbedding_complexConj k φ z
  have hcj : ∀ (φ : k →+* ℂ) (z : k), cj φ z = conj (φ z) := fun φ z => rfl
  have hnP : ∀ φ, P φ → ¬ P (cj φ) := fun φ hφ h => by
    apply ha
    apply φ₀.injective
    rw [hst, ← (show φ a = φ₀ a from hφ), ← hcj]
    exact h.trans hφ.symm
  have hcc : ∀ φ, cj (cj φ) = φ := fun φ => RingHom.ext fun z => by simp only [hcj, Complex.conj_conj]
  have hs : ∀ φ, s φ = 1 ∨ s φ = -1 := fun φ => by
    by_cases h : φ = φ₀ <;> simp [s, h]
  have key : ∀ φ, P φ → 1 / 2 < s φ * (φ x).im := fun φ hφ => by
    have hv := hx (InfinitePlace.mk φ)
    rcases InfinitePlace.embedding_mk_eq φ with e | e
    · have hg : g (InfinitePlace.mk φ) = s φ := by
        simp only [g, e, if_pos hφ]
      rw [hg, e, abs_lt] at hv
      rcases hs φ with h | h <;> rw [h] at hv ⊢ <;> linarith [hv.1, hv.2]
    · have e' : (InfinitePlace.mk φ).embedding = cj φ := e
      have hg : g (InfinitePlace.mk φ) = - s φ := by
        simp only [g, e', if_neg (hnP φ hφ), hcc, if_pos hφ]
      rw [hg, e', hcj, abs_lt] at hv
      simp only [Complex.conj_im] at hv
      rcases hs φ with h | h <;> rw [h] at hv ⊢ <;> linarith [hv.1, hv.2]
  have him : ∀ φ : k →+* ℂ, (φ (x - star x)).im = 2 * (φ x).im := fun φ => by
    rw [map_sub, hst, Complex.sub_im, Complex.conj_im]; ring
  have h0 : 0 < (φ₀ x).im := by
    have := key φ₀ rfl
    simp only [s, if_true] at this
    linarith
  refine ⟨x - star x, by simp, fun h => ?_, fun φ hφ hne => ?_⟩
  · have := him φ₀
    rw [h] at this
    simp at this
    linarith
  · have h1 := key φ hφ
    simp only [s, if_neg hne] at h1
    rw [him, him]
    nlinarith
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField ComplexConjugate
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence.PELFormApproximation
variable {k : Fld} [NumberField k] [IsCMField k]

theorem star_rho {ρ : k} {a : ℕ} (ha : 0 < a) (h : ρ ^ 2 = -(a : k)) : star ρ = -ρ := by
  have h2 : (star ρ) ^ 2 = ρ ^ 2 := by rw [← star_pow, h]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with e | e
  · exfalso
    obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
    have h1 : conj (φ ρ) = φ ρ := by
      have h0 : φ (star ρ) = conj (φ ρ) := IsCMField.complexEmbedding_complexConj k φ ρ
      rw [e] at h0; exact h0.symm
    have h3 : (φ ρ).im = 0 := Complex.conj_eq_iff_im.1 h1
    have h4 : (φ ρ) ^ 2 = -(a : ℂ) := by rw [← map_pow, h]; simp
    have h5 := congrArg Complex.re h4
    have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    simp [pow_two, h3] at h5
    nlinarith [mul_self_nonneg (φ ρ).re]
  · exact e

theorem int_of_int {q : ℚ} {y : 𝓞 k} (h : (y : k) = q) : ∃ m : ℤ, q = m := by
  have h1 : IsIntegral ℤ (algebraMap ℚ k q) := by
    rw [eq_ratCast, ← h]; exact y.2
  have h2 : IsIntegral ℤ q :=
    (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap ℚ k).injective).1 h1
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.1 h2
  exact ⟨m, by simpa using hm.symm⟩

theorem exists_int_of_squarefree_mul_sq {a : ℕ} (hsq : Squarefree a) {u : ℚ} {T : ℤ} (h : (a : ℚ) * u ^ 2 = T) : ∃ B : ℤ, u = B := by
  have hd0 : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
  have e : (a : ℤ) * u.num ^ 2 = T * (u.den : ℤ) ^ 2 := by
    have : (a : ℚ) * (u.num : ℚ) ^ 2 = T * (u.den : ℚ) ^ 2 := by
      rw [← h]
      have hu : u * u.den = u.num := Rat.mul_den_eq_num u
      rw [← hu]; ring
    exact_mod_cast this
  have h1 : (u.den : ℤ) ^ 2 ∣ (a : ℤ) * u.num ^ 2 := ⟨T, by rw [e]; ring⟩
  have hcop : IsCoprime ((u.den : ℤ) ^ 2) (u.num ^ 2) := by
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one]
    have := u.reduced
    rw [Int.gcd_comm]
    simpa [Int.gcd, Nat.Coprime] using this
  have h2 : (u.den : ℤ) ^ 2 ∣ (a : ℤ) := hcop.dvd_of_dvd_mul_right h1
  have h3 : u.den * u.den ∣ a := by
    have : ((u.den ^ 2 : ℕ) : ℤ) ∣ (a : ℤ) := by exact_mod_cast h2
    rw [Int.natCast_dvd_natCast, pow_two] at this
    exact this
  have h4 : u.den = 1 := Nat.isUnit_iff.1 (hsq _ h3)
  exact ⟨u.num, ((Rat.den_eq_one_iff u).1 h4).symm⟩

theorem exists_int_coords_one_add_sqrt_div_two {a : ℕ} (ha7 : a % 8 = 7) (hsq : Squarefree a) {ρ : k} (hρ : ρ ^ 2 = -(a : k))
    {x : 𝓞 k} {r s : ℚ} (hx : (x : k) = r + s * ρ) :
    ∃ C B : ℤ, (x : k) = C + B * ((1 + ρ) / 2) := by
  have ha : 0 < a := by omega
  have hs : star ρ = -ρ := star_rho ha hρ
  have hxs : ((IsCMField.ringOfIntegersComplexConj k x : 𝓞 k) : k) = r - s * ρ := by
    change star (x : k) = _
    rw [hx]; simp [hs]; ring
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 k, (y : k) = r - s * ρ := ⟨_, hxs⟩
  have h1 : ((x + y : 𝓞 k) : k) = ((2 * r : ℚ) : k) := by
    change (x : k) + (y : k) = _
    rw [hy, hx]; push_cast; ring
  have h2 : ((x * y : 𝓞 k) : k) = ((r ^ 2 + a * s ^ 2 : ℚ) : k) := by
    change (x : k) * (y : k) = _
    rw [hy, hx]
    push_cast
    linear_combination (-(s : k) ^ 2) * hρ
  obtain ⟨A, hA⟩ := int_of_int h1
  obtain ⟨M, hM⟩ := int_of_int h2
  have h3 : (a : ℚ) * (2 * s) ^ 2 = ((4 * M - A ^ 2 : ℤ) : ℚ) := by
    push_cast
    rw [← hA, ← hM]; ring
  obtain ⟨B, hB⟩ := exists_int_of_squarefree_mul_sq hsq h3
  have h4 : (A : ℚ) ^ 2 + a * B ^ 2 = 4 * M := by rw [← hA, ← hB, ← hM] ; ring
  have h5 : A ^ 2 + (a : ℤ) * B ^ 2 = 4 * M := by exact_mod_cast h4
  obtain ⟨c, hc⟩ : ∃ c : ℕ, a = 8 * c + 7 := ⟨a / 8, by omega⟩
  have h6 : (A - B) % 2 = 0 := by
    rw [hc] at h5
    push_cast at h5
    rcases Int.even_or_odd' A with ⟨A', rfl | rfl⟩ <;> rcases Int.even_or_odd' B with ⟨B', rfl | rfl⟩
    · omega
    · exfalso
      ring_nf at h5
      omega
    · exfalso
      ring_nf at h5
      omega
    · omega
  obtain ⟨C, hC⟩ : ∃ C, A - B = 2 * C := ⟨(A - B) / 2, by omega⟩
  refine ⟨C, B, ?_⟩
  have hAq : (r : k) = (A : k) / 2 := by
    have : ((2 * r : ℚ) : k) = (A : k) := by rw [hA]; simp
    push_cast at this
    rw [← this]; ring
  have hBq : (s : k) = (B : k) / 2 := by
    have : ((2 * s : ℚ) : k) = (B : k) := by rw [hB]; simp
    push_cast at this
    rw [← this]; ring
  have hCk : (A : k) - B = 2 * C := by exact_mod_cast hC
  rw [hx, hAq, hBq]
  linear_combination (1 / 2 : k) * hCk

end UnitaryShimuraModels.PELDatumExistence.PELFormApproximation
end
end
section
open scoped NumberField ComplexConjugate
open NumberField IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumExistence.PELFormApproximation

theorem adjoin_form {δ : Qb} {d : ℕ} (hd : 0 < d) (hδ : δ ^ 2 = -(d : Qb)) {x : Qb}
    (hx : x ∈ IntermediateField.adjoin ℚ {δ}) : ∃ r s : ℚ, x = r + s * δ := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨0, 1, by simp [Set.mem_singleton_iff.1 hx]⟩
  | algebraMap q => exact ⟨q, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨r, s, rfl⟩ := hx
    obtain ⟨r', s', rfl⟩ := hy
    exact ⟨r + r', s + s', by push_cast; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨r, s, rfl⟩ := hx
    obtain ⟨r', s', rfl⟩ := hy
    refine ⟨r * r' - d * s * s', r * s' + s * r', ?_⟩
    push_cast
    linear_combination (s : Qb) * s' * hδ
  | inv x _ hx =>
    obtain ⟨r, s, rfl⟩ := hx
    by_cases hN : r ^ 2 + d * s ^ 2 = 0
    · have hs : s = 0 := by
        by_contra h
        have := sq_pos_of_ne_zero h
        nlinarith [sq_nonneg r]
      have hr : r = 0 := by
        rw [hs] at hN
        simpa using hN
      exact ⟨0, 0, by simp [hs, hr]⟩
    · refine ⟨r / (r ^ 2 + d * s ^ 2), -s / (r ^ 2 + d * s ^ 2), ?_⟩
      have hN' : (r : Qb) ^ 2 + d * s ^ 2 ≠ 0 := by exact_mod_cast hN
      apply inv_eq_of_mul_eq_one_right
      push_cast
      have e : ((r : Qb) + s * δ) * (r - s * δ) = r ^ 2 + d * s ^ 2 := by
        linear_combination (-(s : Qb) ^ 2) * hδ
      calc _ = (((r : Qb) + s * δ) * (r - s * δ)) / ((r : Qb) ^ 2 + d * s ^ 2) := by ring
        _ = 1 := by rw [e, div_self hN']

theorem field_form {δ ρ : Qb} {d a : ℕ} (hd : 0 < d) (ha : 0 < a) (hδ : δ ^ 2 = -(d : Qb)) (hρ : ρ ^ 2 = -(a : Qb))
    (hm : ρ ∈ IntermediateField.adjoin ℚ {δ}) {x : Qb} (hx : x ∈ IntermediateField.adjoin ℚ {δ}) :
    ∃ r s : ℚ, x = r + s * ρ := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  obtain ⟨r₀, s₀, e⟩ := adjoin_form hd hδ hm
  obtain ⟨r, s, rfl⟩ := adjoin_form hd hδ hx
  have h1 : ((r₀ : Qb) ^ 2 - d * s₀ ^ 2 + a) + 2 * r₀ * s₀ * δ = 0 := by
    rw [e] at hρ
    linear_combination hρ - (s₀ : Qb) ^ 2 * hδ
  have hrs : r₀ * s₀ = 0 := by
    by_contra hne
    have hq : δ = ((-(r₀ ^ 2 - d * s₀ ^ 2 + a) / (2 * r₀ * s₀) : ℚ) : Qb) := by
      have h2 : (2 * (r₀ : Qb) * s₀) ≠ 0 := by
        have : (2 * r₀ * s₀ : ℚ) ≠ 0 := by
          rw [mul_assoc]; exact mul_ne_zero two_ne_zero hne
        exact_mod_cast this
      push_cast
      rw [eq_div_iff h2]
      linear_combination h1
    rw [hq] at hδ
    have h3 : (-(r₀ ^ 2 - d * s₀ ^ 2 + a) / (2 * r₀ * s₀) : ℚ) ^ 2 = -(d : ℚ) := by exact_mod_cast hδ
    nlinarith [sq_nonneg (-(r₀ ^ 2 - d * s₀ ^ 2 + a) / (2 * r₀ * s₀) : ℚ)]
  rcases mul_eq_zero.1 hrs with h0 | h0
  · by_cases hs : s₀ = 0
    · exfalso
      rw [h0, hs] at e
      simp only [Rat.cast_zero, zero_mul, add_zero] at e
      rw [e] at hρ
      simp at hρ
      omega
    · have hs' : (s₀ : Qb) ≠ 0 := by exact_mod_cast hs
      refine ⟨r, s / s₀, ?_⟩
      rw [h0] at e
      push_cast
      rw [e]
      simp only [Rat.cast_zero, zero_add]
      field_simp
  · exfalso
    rw [h0] at e
    simp only [Rat.cast_zero, zero_mul, add_zero] at e
    rw [e] at hρ
    have h3 : r₀ ^ 2 = -(a : ℚ) := by exact_mod_cast hρ
    nlinarith [sq_nonneg r₀]


theorem exists_omega_trace_norm {k E₀ : Fld} [NumberField k] [IsCMField k] {a c : ℕ} (hac : a = 8 * c + 7)
    (hsq : Squarefree a) {ρ : k} (hρ : ρ ^ 2 = -(a : k)) (hρE : ((ρ : k) : Qb) ∈ E₀)
    (hform : ∀ x : k, (x : Qb) ∈ E₀ → ∃ r s : ℚ, x = r + s * ρ) :
    (∀ w : Pl k, (2 : 𝓞 k) ∈ w.asIdeal → UnitarySimilitudeShimura.SplitE E₀ w) ∧
    ∃ (ω : 𝓞 k) (t n : ℤ), Odd t ∧ ((ω : k) : Qb) ∈ E₀ ∧ (ω : k) + star (ω : k) = t ∧
      (ω : k) * star (ω : k) = n ∧ ω ≠ t - ω ∧ ∀ w : Pl k, UnitarySimilitudeShimura.SplitE E₀ w → ω - (t - ω) ∉ w.asIdeal := by
  have ha7 : a % 8 = 7 := by omega
  have ha : 0 < a := by omega
  have hack : (a : k) = 8 * c + 7 := by exact_mod_cast hac
  have hs : star ρ = -ρ := star_rho ha hρ
  let ωk : k := (1 + ρ) / 2
  have hq : ωk ^ 2 - ωk + (2 * (c : k) + 2) = 0 := by
    simp only [ωk]
    linear_combination (1 / 4 : k) * hρ + (-1 / 4 : k) * hack
  have hint : IsIntegral ℤ ωk := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C (2 * (c : ℤ) + 2), by monicity!, ?_⟩
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_pow] using hq
  let ω : 𝓞 k := ⟨ωk, hint⟩
  have hstar : star ωk = 1 - ωk := by
    simp only [ωk, star_div₀, star_add, star_one, hs, star_ofNat]
    ring
  have hcc : IsCMField.ringOfIntegersComplexConj k ω = 1 - ω := by
    apply RingOfIntegers.ext
    change star ωk = (1 : k) - ωk
    exact hstar
  have hωE : ((ωk : k) : Qb) ∈ E₀ := by
    have e : ((ωk : k) : Qb) = (1 + (ρ : Qb)) / 2 := by
      change algebraMap k Qb ((1 + ρ) / 2) = _
      rw [map_div₀, map_add, map_one, map_ofNat]
      rfl
    rw [e]
    exact div_mem (add_mem (one_mem _) hρE) (ofNat_mem _ 2)
  have hfm : ∀ x : 𝓞 k, ((x : k) : Qb) ∈ E₀ → ∃ C B : ℤ, x = C + B * ω := fun x hx => by
    obtain ⟨r, s, e⟩ := hform _ hx
    obtain ⟨C, B, e'⟩ := exists_int_coords_one_add_sqrt_div_two ha7 hsq hρ e
    refine ⟨C, B, RingOfIntegers.ext ?_⟩
    rw [e']
    change _ = ((C : k) + (B : k) * ωk)
    rfl
  have hone : ∀ w : Pl k, (1 : 𝓞 k) ∉ w.asIdeal := fun w h =>
    w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have hmul : ω * (1 - ω) = 2 * ((c : 𝓞 k) + 1) := by
    apply RingOfIntegers.ext
    change ωk * ((1 : k) - ωk) = 2 * ((c : k) + 1)
    linear_combination -hq
  refine ⟨fun w h2 => ?_, ω, 1, 2 * (c : ℤ) + 2, odd_one, hωE, ?_, ?_, ?_, ?_⟩
  · have hm : ω * (1 - ω) ∈ w.asIdeal := by
      rw [hmul]; exact Ideal.mul_mem_right _ _ h2
    rcases w.isPrime.mem_or_mem hm with h | h
    · refine ⟨ω, h, hωE, fun hc => hone w ?_⟩
      change IsCMField.ringOfIntegersComplexConj k ω ∈ w.asIdeal at hc
      rw [hcc] at hc
      simpa using add_mem hc h
    · refine ⟨1 - ω, h, ?_, fun hc => hone w ?_⟩
      · have e : (((1 - ω : 𝓞 k) : k) : Qb) = 1 - ((ωk : k) : Qb) := by
          change algebraMap k Qb ((1 : k) - ωk) = _
          simp
        rw [e]
        exact sub_mem (one_mem _) hωE
      · change IsCMField.ringOfIntegersComplexConj k (1 - ω) ∈ w.asIdeal at hc
        rw [map_sub, map_one, hcc, sub_sub_cancel] at hc
        simpa using add_mem h hc
  · change ωk + star ωk = _
    rw [hstar]; simp
  · change ωk * star ωk = _
    rw [hstar]
    push_cast
    linear_combination -hq
  · intro e
    have e2 : ωk = (1 : k) - ωk := by
      have := congrArg (algebraMap (𝓞 k) k) e
      rw [map_sub, Int.cast_one, map_one] at this
      exact this
    have h0 : ρ = 0 := by
      simp only [ωk] at e2
      linear_combination e2
    rw [h0] at hρ
    have : (a : k) = 0 := by simpa using hρ.symm
    have : a = 0 := by exact_mod_cast this
    omega
  · rintro w ⟨x, hxw, hxE, hxc⟩ hm
    obtain ⟨C, B, rfl⟩ := hfm x hxE
    apply hxc
    change IsCMField.ringOfIntegersComplexConj k (C + B * ω) ∈ w.asIdeal
    have e : IsCMField.ringOfIntegersComplexConj k (C + B * ω) =
        (C + B * ω) - B * (ω - (((1 : ℤ) : 𝓞 k) - ω)) := by
      rw [map_add, map_mul, map_intCast, map_intCast, hcc]
      push_cast
      ring
    rw [e]
    exact sub_mem hxw (Ideal.mul_mem_left _ _ hm)

end UnitaryShimuraModels.PELDatumExistence.PELFormApproximation
namespace UnitaryShimuraModels.PELDatumExistence

theorem omP_holds : OmP := by
  intro k E₀ _ _ hb
  obtain ⟨d', δ', hd', hδ', hE⟩ := hb.iq
  obtain ⟨d, δ, hd8, hδE, hδ⟩ := hb.two
  obtain ⟨a, b, hab, hsq⟩ := Nat.sq_mul_squarefree d
  have key : ∀ x < 8, ∀ y < 8, (x ^ 2 * y) % 8 = 7 → y = 7 := by decide
  have ha7 : a % 8 = 7 := by
    refine key (b % 8) (Nat.mod_lt _ (by norm_num)) (a % 8) (Nat.mod_lt _ (by norm_num)) ?_
    rw [← hd8, ← hab]
    simp [Nat.mul_mod, Nat.pow_mod]
  obtain ⟨c, hac⟩ : ∃ c : ℕ, a = 8 * c + 7 := ⟨a / 8, by omega⟩
  have ha : 0 < a := by omega
  have hb0 : (b : Qb) ≠ 0 := by
    have : b ≠ 0 := by
      rintro rfl
      simp at hab
      omega
    exact_mod_cast this
  have hρ : (δ / b) ^ 2 = -(a : Qb) := by
    rw [div_pow, hδ, ← hab]
    push_cast
    field_simp
  have hρE : δ / b ∈ E₀ := div_mem hδE (natCast_mem _ b)
  let ρk : k := ⟨δ / b, hb.le hρE⟩
  have hρk : ρk ^ 2 = -(a : k) := by
    apply (algebraMap k Qb).injective
    rw [map_pow, map_neg, map_natCast]
    exact hρ
  have hd0 : 0 < d' := hd'
  refine PELFormApproximation.exists_omega_trace_norm hac hsq hρk hρE fun x hx => ?_
  rw [hE] at hx hρE
  obtain ⟨r, s, e⟩ := PELFormApproximation.field_form hd0 ha hδ' hρ hρE hx
  refine ⟨r, s, (algebraMap k Qb).injective ?_⟩
  rw [map_add, map_mul, map_ratCast, map_ratCast]
  exact e
end UnitaryShimuraModels.PELDatumExistence
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

def DatumAdelicLattice (b : Br (B := B) D C E₀ φ₀) : AddSubgroup (Ad k ⊗[k] B) where
  carrier := {x | b.eV.symm x ∈ D.Λ}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq, map_add] at *
    exact add_mem hx hy
  neg_mem' {x} hx := by
    simp only [Set.mem_setOf_eq, map_neg] at *
    exact neg_mem hx

variable (b : Br (B := B) D C E₀ φ₀)

theorem mem_datumAdelicLattice {x} : x ∈ DatumAdelicLattice b ↔ b.eV.symm x ∈ D.Λ := Iff.rfl
theorem eV_mem {y : D.V} : b.eV y ∈ DatumAdelicLattice b ↔ y ∈ D.Λ := by simp [mem_datumAdelicLattice]

theorem coe_datumAdelicLattice : (DatumAdelicLattice b : Set (Ad k ⊗[k] B)) = b.eV '' D.Λ := by
  ext x
  constructor
  · intro h; exact ⟨_, h, by simp⟩
  · rintro ⟨y, hy, rfl⟩; exact (eV_mem b).2 hy

theorem isOpen_datumAdelicLattice : IsOpen (DatumAdelicLattice b : Set (Ad k ⊗[k] B)) := by rw [coe_datumAdelicLattice]; exact b.Λ_open
theorem isCompact_datumAdelicLattice : IsCompact (DatumAdelicLattice b : Set (Ad k ⊗[k] B)) := by rw [coe_datumAdelicLattice]; exact b.Λ_cpt

theorem torsion_exists_nsmul_mem_datumAdelicLattice (x : Ad k ⊗[k] B) : ∃ M : ℕ, 0 < M ∧ M • x ∈ DatumAdelicLattice b := by
  obtain ⟨M, h0, h⟩ := D.tors (b.eV.symm x)
  exact ⟨M, h0, by rw [mem_datumAdelicLattice, map_nsmul]; exact h⟩

theorem datumAdelicLattice_mul_eO_mem (o : D.O) {x} (hx : x ∈ DatumAdelicLattice b) : x * (1 ⊗ₜ[k] (b.eO o).unop) ∈ DatumAdelicLattice b := by
  have := b.eV_lin o (b.eV.symm x)
  rw [AddEquiv.apply_symm_apply] at this
  rw [← this]
  exact (eV_mem b).2 (D.Λ.smul_mem o hx)

theorem exists_eO_of_stabilises_datumAdelicLattice (hS : Sat b) (β : B) (h : ∀ x ∈ DatumAdelicLattice b, x * (1 ⊗ₜ[k] β) ∈ DatumAdelicLattice b) :
    ∃ o, (b.eO o).unop = β :=
  hS β fun y hy => h _ ((eV_mem b).2 hy)

def LatticeStabilisingAdeles : Subring (Ad k) where
  carrier := {z | ∀ x ∈ DatumAdelicLattice b, z • x ∈ DatumAdelicLattice b}
  one_mem' x hx := by simpa using hx
  mul_mem' {a c} ha hc x hx := by rw [mul_smul]; exact ha _ (hc _ hx)
  zero_mem' x _ := by simp
  add_mem' {a c} ha hc x hx := by rw [add_smul]; exact add_mem (ha _ hx) (hc _ hx)
  neg_mem' {a} ha x hx := by rw [neg_smul]; exact neg_mem (ha _ hx)

theorem mem_latticeStabilisingAdeles {z} : z ∈ LatticeStabilisingAdeles b ↔ ∀ x ∈ DatumAdelicLattice b, z • x ∈ DatumAdelicLattice b := Iff.rfl

theorem R_open : ∃ M : ℕ, 0 < M ∧ ∀ z ∈ finiteIntegralAdeles k, M • z ∈ LatticeStabilisingAdeles b := by
  let e := Module.finBasis k B
  obtain ⟨M₁, h1, h1'⟩ := exists_nsmul_mem_adelicBasisLattice_of_isCompact e (isCompact_datumAdelicLattice b)
  obtain ⟨M₂, h2, h2'⟩ := den_cpt (DatumAdelicLattice b) (isOpen_datumAdelicLattice b) (torsion_exists_nsmul_mem_datumAdelicLattice b) (isCompact_adelicBasisLattice e)
  refine ⟨M₂ * M₁, by positivity, fun z hz x hx => ?_⟩
  have := h2' _ (smul_mem_adelicBasisLattice e hz (h1' x hx))
  convert this using 1
  rw [smul_comm z, smul_smul, smul_assoc]

theorem stab_R {u : Pl k} (h : Stab b u) {z : Ew k u} (hz : Valued.v z ≤ 1) : singleTerm₂ u z ∈ LatticeStabilisingAdeles b := fun x hx => by
  have := h z hz _ hx
  simpa [mem_datumAdelicLattice] using this

end UnitaryShimuraModels.PELDatumLattice
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura.AdelicSimilitudeGroup
variable {k E₀ : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {C : AdConj k} {φ₀ : Qb →+* ℂ} {D : Dat k}

theorem v_int (u : Pl k) (x : 𝓞 k) : Valued.v (algebraMap k (Ew k u) (x : k)) = u.intValuation x := by
  rw [v_alg]; exact HeightOneSpectrum.valuation_of_algebraMap u x

theorem v_le (u : Pl k) (x : 𝓞 k) : Valued.v (algebraMap k (Ew k u) (x : k)) ≤ 1 := by
  rw [v_int]; exact u.intValuation_le_one x

theorem v_one {u : Pl k} {x : 𝓞 k} (h : x ∉ u.asIdeal) : Valued.v (algebraMap k (Ew k u) (x : k)) = 1 := by
  rw [v_int]; exact HeightOneSpectrum.intValuation_eq_one_iff.2 h

theorem v_pow {u : Pl k} {x : 𝓞 k} {n : ℕ} (h : x ∈ u.asIdeal ^ n) :
    Valued.v (algebraMap k (Ew k u) (x : k)) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [v_int]; exact (u.intValuation_le_pow_iff_mem x n).2 h

theorem single_adele_mul_eq (w : Pl k) (z : Ew k w) (x : Ad k) : singleTerm₂ w z * x = singleTerm₂ w (z * x w) :=
  FiniteAdeleRing.ext _ fun u => by
    rw [ad_mul]
    by_cases e : u = w
    · subst e; rw [singleAdele_apply_self, singleAdele_apply_self]
    · rw [singleAdele_apply_of_ne e, singleAdele_apply_of_ne e, zero_mul]

theorem prime_idempotent_sum (p : ℕ) (hp : p.Prime) (z : Ad k) :
    eP (k := k) p * z = ∑ u ∈ (finite_over (k := k) p hp).toFinset, singleTerm₂ u (z u) :=
  FiniteAdeleRing.ext _ fun v => by
    rw [ad_mul, primeIdempotent_apply]
    change _ = ev v _
    rw [map_sum]
    by_cases h : (p : 𝓞 k) ∈ v.asIdeal
    · rw [if_pos h, one_mul, Finset.sum_eq_single v]
      · rw [ev_apply, singleAdele_apply_self]
      · intro u _ e; rw [ev_apply, singleAdele_apply_of_ne e.symm]
      · intro e; exact absurd (by simpa using h) e
    · rw [if_neg h, zero_mul]
      refine (Finset.sum_eq_zero fun u hu => ?_).symm
      have : v ≠ u := fun e => h (by subst e; simpa using hu)
      rw [ev_apply, singleAdele_apply_of_ne this]

variable (b : Br (B := B) D C E₀ φ₀)

theorem datumMap_of_mem_integralAdeles {p : ℕ} (hp : p.Prime) (hs : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumExistence.Stab b u) {z : Ad k}
    (hz : z ∈ finiteIntegralAdeles k) : eP (k := k) p * z ∈ LatticeStabilisingAdeles b := by
  rw [prime_idempotent_sum p hp]
  exact sum_mem fun u hu => stab_R b (hs u (by simpa using hu)) (hz u)

theorem nat_ne {u : Pl k} {p : ℕ} (h : (p : 𝓞 k) ∉ u.asIdeal) : Valued.v (p : Ew k u) = 1 := by
  have := v_one h
  simpa using this

theorem R_coprime {p : ℕ} (hp : p.Prime) (hs : ∀ u : Pl k, (p : 𝓞 k) ∈ u.asIdeal → PELDatumExistence.Stab b u) :
    ∃ M : ℕ, 0 < M ∧ ¬ p ∣ M ∧ ∀ z ∈ finiteIntegralAdeles k, M • z ∈ LatticeStabilisingAdeles b := by
  obtain ⟨M₀, h0, hM₀⟩ := R_open b
  obtain ⟨a, M, hM, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0.ne' p hp.ne_one
  have hMp : 0 < M := Nat.pos_of_ne_zero fun e' => hM (by simp [e'])
  refine ⟨M, hMp, hM, fun z hz => ?_⟩
  have hpa : 0 < p ^ a := pow_pos hp.pos a
  set q : Ad k := algebraMap k (Ad k) ((p ^ a : ℕ) : k)⁻¹
  have hq : ((p ^ a : ℕ) : Ad k) * q = 1 := N_mul_inv hpa
  have h1 : (1 - eP (k := k) p) * q * z ∈ finiteIntegralAdeles k := fun u => by
    change Valued.v ((1 - (if (p : 𝓞 k) ∈ u.asIdeal then (1 : Ew k u) else 0)) * q u * z u) ≤ 1
    by_cases h : (p : 𝓞 k) ∈ u.asIdeal
    · rw [if_pos h]; simp
    · rw [if_neg h, sub_zero, one_mul, map_mul]
      have h2 : Valued.v (q u) = 1 := by
        have : ((p ^ a : ℕ) : Ew k u) * q u = 1 := by
          have := congrArg (ev u) hq
          rwa [map_mul, map_natCast, map_one, ev_apply] at this
        have h3 : Valued.v ((p ^ a : ℕ) : Ew k u) = 1 := by
          rw [Nat.cast_pow, map_pow, nat_ne h, one_pow]
        have := congrArg Valued.v this
        rwa [map_mul, h3, one_mul, map_one] at this
      rw [h2, one_mul]; exact hz u
  have h2 := hM₀ _ h1
  have h3 := datumMap_of_mem_integralAdeles b hp hs (nsmul_mem hz M)
  have : M • z = eP (k := k) p * (M • z) + M₀ • ((1 - eP (k := k) p) * q * z) := by
    rw [e]
    simp only [nsmul_eq_mul, Nat.cast_mul]
    have : ((p ^ a : ℕ) : Ad k) * (M : Ad k) * ((1 - eP (k := k) p) * q * z) =
        (((p ^ a : ℕ) : Ad k) * q) * ((M : Ad k) * (1 - eP (k := k) p) * z) := by ring
    rw [this, hq]; ring
  rw [this]
  exact add_mem h3 h2

theorem local_projection_smul (z : Ad k) (x : Ad k ⊗[k] B) (u : Pl k) : pr B u (z • x) = z u • pr B u x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | tmul a c => simp [TensorProduct.smul_tmul', localComponent_tmul, ad_mul]

theorem singleAdelicAlgebra_eq (w : Pl k) (x : Ad k ⊗[k] B) : singleAdelicAlgebra w (pr B w x) = singleTerm₂ w 1 • x :=
  ext_localComponent₂ fun u => by
    rw [local_projection_smul]
    by_cases e : u = w
    · subst e; simp [singleAdele_apply_self]
    · rw [pr_singleAdelicAlgebra_ne e, singleAdele_apply_of_ne e, zero_smul]

theorem mul_singleAdelicAlgebra (w : Pl k) (x : Ad k ⊗[k] B) (y : LocalAlgebraAt B w) : x * singleAdelicAlgebra w y = singleAdelicAlgebra w (pr B w x * y) :=
  ext_localComponent₂ fun u => by
    rw [map_mul]
    by_cases e : u = w
    · subst e; simp
    · rw [pr_singleAdelicAlgebra_ne e, pr_singleAdelicAlgebra_ne e, mul_zero]

theorem singleAdelicAlgebra_mul (w : Pl k) (x : Ad k ⊗[k] B) (y : LocalAlgebraAt B w) : singleAdelicAlgebra w y * x = singleAdelicAlgebra w (y * pr B w x) :=
  ext_localComponent₂ fun u => by
    rw [map_mul]
    by_cases e : u = w
    · subst e; simp
    · rw [pr_singleAdelicAlgebra_ne e, pr_singleAdelicAlgebra_ne e, zero_mul]

theorem intM_mul {w : Pl k} {n : ℕ} {X Y : Matrix (Fin n) (Fin n) (Ew k w)} (hX : IsIntegralMatrix₅ X) (hY : IsIntegralMatrix₅ Y) :
    IsIntegralMatrix₅ (X * Y) := fun i j => by
  rw [Matrix.mul_apply]
  exact Valuation.map_sum_le _ fun l _ => by rw [map_mul]; exact mul_le_one' (hX i l) (hY l j)

section loc
variable {w : Pl k} {ψ : Spl B D.N w} {c : Ew k w}
variable (hst : PELDatumExistence.Stab b w) (hl : ∀ y : LocalAlgebraAt B w, b.eV.symm (singleAdelicAlgebra w y) ∈ D.Λ ↔ IsIntegralMatrix₅ (c • ψ y))
include hst hl

theorem loc_int {x} (hx : x ∈ DatumAdelicLattice b) : IsIntegralMatrix₅ (c • ψ (pr B w x)) := by
  rw [← hl, ← mem_datumAdelicLattice, singleAdelicAlgebra_eq]
  exact stab_R b hst (by simp) _ hx

theorem right_loc {y : LocalAlgebraAt B w} (hy : IsIntegralMatrix₅ (ψ y)) {x} (hx : x ∈ DatumAdelicLattice b) : x * singleAdelicAlgebra w y ∈ DatumAdelicLattice b := by
  rw [mul_singleAdelicAlgebra, mem_datumAdelicLattice, hl, map_mul, ← Matrix.smul_mul]
  exact intM_mul (loc_int b hst hl hx) hy
end loc
end UnitaryShimuraModels.PELDatumLattice
end
end
section
open scoped NumberField TensorProduct Matrix Classical Topology
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryShimuraModels.PELDatumLattice
open UnitaryShimuraModels.PELDatumExistence UnitaryShimuraModels UnitarySimilitudeShimura.AdelicSimilitudeGroup UnitarySimilitudeShimura
variable {k E₀ : Fld} [NumberField k] [IsCMField k]

set_option maxHeartbeats 1000000 in
theorem arith (w : Pl k) {p M : ℕ} (hpw : (p : 𝓞 k) ∈ w.asIdeal) (hp0 : p ≠ 0) (hM0 : M ≠ 0)
    (hM : (M : 𝓞 k) ∉ w.asIdeal) :
    ∃ b₀ : 𝓞 k, (∃ t : 𝓞 k, b₀ = 1 + M * t) ∧ w.intValuation b₀ = WithZero.exp (-1 : ℤ) ∧
      ∀ n : ℕ, ∃ (h y : 𝓞 k) (x : k), h + p ^ n * y = 1 ∧ (b₀ : k) ^ n * x = h ∧
        ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g := by
  have hmax : w.asIdeal.IsMaximal := w.isMaximal
  have hI : Ideal.span {((p : 𝓞 k) * M)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (by exact_mod_cast hp0) (by exact_mod_cast hM0)
  obtain ⟨Q, hQ, hIQ⟩ := Ideal.eq_prime_pow_mul_coprime hI w.asIdeal
  set e := Multiset.count w.asIdeal (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {((p : 𝓞 k) * M)}))
  obtain ⟨ϖ, hϖ⟩ := w.intValuation_exists_uniformizer
  have c1 : IsCoprime w.asIdeal Q := Ideal.isCoprime_iff_sup_eq.2 hQ
  obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.1 (c1.pow_left (m := 2))
  have hjw : j ∉ w.asIdeal := fun h => by
    have : (1 : 𝓞 k) ∈ w.asIdeal := hij ▸ add_mem (Ideal.pow_le_self two_ne_zero hi) h
    exact hmax.ne_top ((Ideal.eq_top_iff_one _).2 this)
  have hvj : w.intValuation j = 1 := HeightOneSpectrum.intValuation_eq_one_iff.2 hjw
  have hvi : w.intValuation i ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := (w.intValuation_le_pow_iff_mem i 2).2 hi
  have lt21 : WithZero.exp (-((2 : ℕ) : ℤ)) < WithZero.exp (-1 : ℤ) := WithZero.exp_lt_exp.2 (by norm_num)
  have hv : w.intValuation (ϖ * j + i) = WithZero.exp (-1 : ℤ) := by
    rw [Valuation.map_add_eq_of_lt_left, map_mul, hϖ, hvj, mul_one]
    rw [map_mul, hϖ, hvj, mul_one]
    exact lt_of_le_of_lt hvi lt21
  set b₀ := ϖ * j + i with hb₀
  have hb1 : b₀ - 1 ∈ Q := by
    have : b₀ - 1 = (ϖ - 1) * j := by rw [hb₀]; linear_combination hij
    rw [this]; exact Ideal.mul_mem_left _ _ hj
  have hbw : b₀ ∈ w.asIdeal := by
    rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem, hv]
    rw [← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num)
  have hb0 : b₀ ≠ 0 := fun e => by rw [e, map_zero] at hv; exact WithZero.exp_ne_zero hv.symm
  have c2 : IsCoprime (w.asIdeal ^ e) (Ideal.span {(M : 𝓞 k)}) := by
    apply IsCoprime.pow_left
    obtain ⟨y, a, ha, h⟩ := hmax.exists_inv hM
    exact Ideal.isCoprime_iff_exists.2 ⟨a, ha, y * M, Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _), by rw [add_comm]; exact h⟩
  have hQM : Q ≤ Ideal.span {(M : 𝓞 k)} := fun q hq => by
    obtain ⟨a, ha, c, hc, h⟩ := Ideal.isCoprime_iff_exists.1 c2
    have h1 : a * q ∈ Ideal.span {((p : 𝓞 k) * M)} := hIQ ▸ Ideal.mul_mem_mul ha hq
    have h2 : a * q ∈ Ideal.span {(M : 𝓞 k)} := by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h1
      exact Ideal.mem_span_singleton'.2 ⟨t * p, by rw [← ht]; ring⟩
    have : q = a * q + c * q := by rw [← add_mul, h, one_mul]
    rw [this]
    exact add_mem h2 (Ideal.mul_mem_right _ _ hc)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (hQM hb1)
  obtain ⟨Q', hQ'⟩ : w.asIdeal ∣ Ideal.span {b₀} :=
    Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hbw)
  have c3 : IsCoprime w.asIdeal Q' := by
    refine Ideal.isCoprime_iff_sup_eq.2 ?_
    by_contra hne
    have h1 : Q' ≤ w.asIdeal := by
      have := hmax.eq_of_le hne le_sup_left
      exact this ▸ le_sup_right
    have h2 : b₀ ∈ w.asIdeal ^ 2 := by
      rw [pow_two]
      have : b₀ ∈ w.asIdeal * Q' := hQ' ▸ Ideal.mem_span_singleton_self _
      exact Ideal.mul_mono_right h1 this
    have h3 := (w.intValuation_le_pow_iff_mem b₀ 2).2 h2
    rw [hv] at h3
    exact absurd h3 (not_le.2 lt21)
  have hbQ' : b₀ ∈ Q' := by
    have : b₀ ∈ w.asIdeal * Q' := hQ' ▸ Ideal.mem_span_singleton_self _
    exact (Ideal.mul_le_right : w.asIdeal * Q' ≤ Q') this
  have c4 : IsCoprime Q' Q := Ideal.isCoprime_iff_exists.2
    ⟨b₀, hbQ', 1 - b₀, by have := neg_mem hb1; rwa [neg_sub] at this, by ring⟩
  have c5 : IsCoprime Q' (Ideal.span {(p : 𝓞 k)}) := by
    have : IsCoprime Q' (Ideal.span {((p : 𝓞 k) * M)}) := by
      rw [hIQ]; exact (c3.symm.pow_right).mul_right c4
    obtain ⟨a, ha, c, hc, h⟩ := Ideal.isCoprime_iff_exists.1 this
    refine Ideal.isCoprime_iff_exists.2 ⟨a, ha, c, ?_, h⟩
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 hc
    exact Ideal.mem_span_singleton'.2 ⟨s * M, by rw [← hs]; ring⟩
  refine ⟨b₀, ⟨t, ?_⟩, hv, fun n => ?_⟩
  · have : b₀ - 1 = M * t := by rw [← ht]; ring
    linear_combination this
  · obtain ⟨h, hh, c, hc, e1⟩ := Ideal.isCoprime_iff_exists.1 (c5.pow (m := n) (n := n))
    rw [Ideal.span_singleton_pow] at hc
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hc
    have hb0k : (b₀ : k) ≠ 0 := by exact_mod_cast hb0
    refine ⟨h, y, (h : k) / (b₀ : k) ^ n, by rw [← e1, ← hy]; ring, by field_simp, fun f hf => ?_⟩
    have h1 : f * h ∈ Ideal.span {b₀ ^ n} := by
      rw [← Ideal.span_singleton_pow, hQ', mul_pow]
      exact Ideal.mul_mem_mul hf hh
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 h1
    refine ⟨g, ?_⟩
    have h2 : (g : k) * (b₀ : k) ^ n = (f : k) * (h : k) := by exact_mod_cast hg
    field_simp
    rw [← h2]; ring

theorem x_val {w u : Pl k} (hu : u ≠ w) {n : ℕ} {x : k} (H : ∀ f ∈ w.asIdeal ^ n, ∃ g : 𝓞 k, (f : k) * x = g) :
    Valued.v (algebraMap k (Ew k u) x) ≤ 1 := by
  obtain ⟨f, hf, hfu⟩ : ∃ f ∈ w.asIdeal ^ n, f ∉ u.asIdeal := by
    by_contra hc
    push Not at hc
    have h1 : w.asIdeal ≤ u.asIdeal := fun a ha =>
      u.isPrime.mem_of_pow_mem n (hc _ (Ideal.pow_mem_pow ha n))
    exact hu (HeightOneSpectrum.ext (w.isMaximal.eq_of_le u.isPrime.ne_top h1).symm)
  obtain ⟨g, hg⟩ := H f hf
  have := v_le u g
  rw [← hg, map_mul, map_mul, v_one hfu, one_mul] at this
  exact this

theorem split_of (h : Base k E₀) {w u : Pl k} (hs : SplitE E₀ w) {p : ℕ} (hp : p.Prime)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) (hpu : (p : 𝓞 k) ∈ u.asIdeal) : SplitE E₀ u := by
  obtain ⟨x, hxw, hxE, hxc⟩ := hs
  obtain ⟨hcE, ⟨T, hT⟩, ⟨N, hN⟩⟩ := conj_mem_and_trace_norm_int h x hxE
  have hxc' : cc x ∉ w.asIdeal := fun e => hxc (mem_cPl.2 e)
  have hNu : (N : 𝓞 k) ∈ u.asIdeal := by
    refine (int_mem_iff hp hpu N).2 ((int_mem_iff hp hpw N).1 ?_)
    rw [← hN]; exact Ideal.mul_mem_right _ _ hxw
  have hnb : ¬ (x ∈ u.asIdeal ∧ cc x ∈ u.asIdeal) := fun ⟨h1, h2⟩ => by
    have hTu : (T : 𝓞 k) ∈ u.asIdeal := hT ▸ add_mem h1 h2
    have hTw : (T : 𝓞 k) ∈ w.asIdeal := (int_mem_iff hp hpw T).2 ((int_mem_iff hp hpu T).1 hTu)
    have : cc x = T - x := by rw [← hT]; ring
    exact hxc' (this ▸ sub_mem hTw hxw)
  rw [← hN] at hNu
  rcases u.isPrime.mem_or_mem hNu with h1 | h1
  · exact ⟨x, h1, hxE, fun e => hnb ⟨h1, mem_cPl.1 e⟩⟩
  · exact ⟨cc x, h1, hcE, fun e => hnb ⟨by simpa [cc_cc] using mem_cPl.1 e, h1⟩⟩

theorem exists_r (h : Base k E₀) {w : Pl k} (hs : SplitE E₀ w) {p : ℕ} (hp : p.Prime)
    (hpw : (p : 𝓞 k) ∈ w.asIdeal) (y : 𝓞 k) (hy : ((y : k) : Qb) ∈ E₀) :
    ∃ r : ℤ, y - r ∈ w.asIdeal ∧ ∀ u : Pl k, Opp E₀ w u → cc y - r ∈ u.asIdeal := by
  have mulE : ∀ a c : 𝓞 k, ((a : k) : Qb) ∈ E₀ → ((c : k) : Qb) ∈ E₀ → (((a * c : 𝓞 k) : k) : Qb) ∈ E₀ :=
    fun a c ha hc => by
      have : (((a * c : 𝓞 k) : k) : Qb) = ((a : k) : Qb) * ((c : k) : Qb) := by push_cast; rfl
      rw [this]; exact mul_mem ha hc
  obtain ⟨x, hxw, hxE, hxc⟩ := hs
  obtain ⟨hcE, ⟨T, hT⟩, -⟩ := conj_mem_and_trace_norm_int h x hxE
  have hxc' : cc x ∉ w.asIdeal := fun e => hxc (mem_cPl.2 e)
  obtain ⟨-, ⟨A, hA⟩, -⟩ := conj_mem_and_trace_norm_int h (y * cc x) (mulE _ _ hy hcE)
  have hA' : y * cc x + cc y * x = A := by
    rw [← hA]; simp [cc_cc]
  have hTw : (T : 𝓞 k) ∉ w.asIdeal := fun e => by
    have : cc x = T - x := by rw [← hT]; ring
    exact hxc' (this ▸ sub_mem e hxw)
  have hnd : ¬ (p : ℤ) ∣ T := fun e => hTw ((int_mem_iff hp hpw T).2 e)
  obtain ⟨a, c, hac⟩ : IsCoprime (p : ℤ) T :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hp).irreducible).2 hnd
  have hac' : (a : 𝓞 k) * p + c * T = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hac
  have hz : y - ((A * c : ℤ) : 𝓞 k) ∈ w.asIdeal := by
    have e : y - ((A * c : ℤ) : 𝓞 k) = p * (a * y) + x * (c * (y - cc y)) := by
      push_cast
      linear_combination (-y) * hac' + (-(c : 𝓞 k) * y) * hT + (c : 𝓞 k) * hA'
    rw [e]
    exact add_mem (Ideal.mul_mem_right _ _ hpw) (Ideal.mul_mem_right _ _ hxw)
  refine ⟨A * c, hz, fun u hu => ?_⟩
  obtain ⟨⟨q, hq, hqw, hqu⟩, x', hx'w, hx'E, hx'u⟩ := hu
  set ζ : 𝓞 k := y - ((A * c : ℤ) : 𝓞 k) with hζ
  have hζE : ((ζ : k) : Qb) ∈ E₀ := by
    have : ((ζ : k) : Qb) = ((y : k) : Qb) - ((A * c : ℤ) : Qb) := by simp [hζ]
    rw [this]
    exact sub_mem hy (intCast_mem _ _)
  obtain ⟨hc'E, -, ⟨N', hN'⟩⟩ := conj_mem_and_trace_norm_int h x' hx'E
  obtain ⟨-, ⟨A', hA₁⟩, -⟩ := conj_mem_and_trace_norm_int h (ζ * cc x') (mulE _ _ hζE hc'E)
  have hA₂ : ζ * cc x' + cc ζ * x' = A' := by
    rw [← hA₁]; simp [cc_cc]
  have hAu : (A' : 𝓞 k) ∈ u.asIdeal := (int_mem_iff hq hqu A').2 ((int_mem_iff hq hqw A').1 (by
    rw [← hA₂]; exact add_mem (Ideal.mul_mem_right _ _ hz) (Ideal.mul_mem_left _ _ hx'w)))
  have hNu : x' * cc x' ∈ u.asIdeal := by
    rw [hN']
    exact (int_mem_iff hq hqu N').2 ((int_mem_iff hq hqw N').1 (by
      rw [← hN']; exact Ideal.mul_mem_right _ _ hx'w))
  have hcu : cc x' ∈ u.asIdeal := (u.isPrime.mem_or_mem hNu).resolve_left hx'u
  have h3 : cc ζ * x' ∈ u.asIdeal := by
    have : cc ζ * x' = A' - ζ * cc x' := by rw [← hA₂]; ring
    rw [this]; exact sub_mem hAu (Ideal.mul_mem_left _ _ hcu)
  have h4 : cc ζ ∈ u.asIdeal := (u.isPrime.mem_or_mem h3).resolve_right hx'u
  have h5 : cc ζ = cc y - ((A * c : ℤ) : 𝓞 k) := by simp [hζ, cc]
  rwa [h5] at h4
end UnitaryShimuraModels.PELDatumLattice
end
end
