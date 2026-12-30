import Gln.ForMathlib.CommutativeAlgebra.IntegralExtension.DualBases
import Gln.ForMathlib.Derivation.Generators
import Gln.ForMathlib.CommutativeAlgebra.Etale.UnramifiedNormal
import Gln.ForMathlib.CommutativeAlgebra.Smooth.Local
import Gln.ForMathlib.Field.Automorphism.Steinitz
import Gln.ForMathlib.Field.FiniteExtension.TraceDual
import Gln.ForMathlib.Valuation.Inertia.Lift
import Gln.ForMathlib.Valuation.Discrete.Order
import Gln.ForMathlib.Valuation.AbsoluteValue.Real
import Gln.ForMathlib.Valuation.AbsoluteValue.Basic
import Gln.ForMathlib.Valuation.IntegralClosure.HeightOne
later_mathlib

open MulAction MulSemiringAction

variable {E Ω G : Type*} [Field E] [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω] [Group G]
  [MulSemiringAction G Ω]

namespace ValuationSubring

variable (O : ValuationSubring Ω) {y : Ω}

section

variable [SMulCommClass G E Ω] {H : Subgroup G}
omit [Algebra.IsAlgebraic E Ω]

variable (E G) in
def inertiaIntegers : Subalgebra (O.comap (algebraMap E Ω)) Ω :=
  IsOver.toSubalgebra (O := O) (·.2) ⊓ FixedPoints.subalgebra _ Ω (O.inertia G)

theorem mem_inertiaIntegers : y ∈ O.inertiaIntegers E G ↔ y ∈ O ∧ ∀ τ ∈ O.inertia G, τ • y = y :=
  and_congr_right' Subtype.forall

variable (E H) in
def fixedIntegralClosure : Subalgebra (O.comap (algebraMap E Ω)) Ω :=
  integralClosure _ Ω ⊓ FixedPoints.subalgebra _ Ω H

theorem smul_mem_of_isIntegral (integral : IsIntegral (O.comap (algebraMap E Ω)) y) (g : G) :
    g • y ∈ O := mem_of_isIntegral_comap (g • (⟨y, integral⟩ : integralClosure _ Ω)).2

theorem valuation_smul_le_one (mem : y ∈ O.fixedIntegralClosure E H) (g : G) :
    O.valuation (g • y) ≤ 1 := O.valuation_le_one ⟨_, O.smul_mem_of_isIntegral mem.1 g⟩

variable (E) [Algebra.IsAlgebraic E Ω]

theorem exists_mul_mem_fixedIntegralClosure (mem : y ∈ O) (fixed : ∀ g : H, g • y = y) :
    ∃ b ∈ O.fixedIntegralClosure E H, O.valuation b = 1 ∧ y * b ∈ O.fixedIntegralClosure E H := by
  let K : IntermediateField E Ω := FixedPoints.intermediateField H
  let x : K := ⟨y, fixed⟩
  obtain ⟨b, unit, hb, hxb⟩ :=
    (O.comap (algebraMap K Ω)).exists_isIntegral_mul_of_isAlgebraic (K := E) (x := x) mem
  have integers {z : K} (hz : IsIntegral (O.comap (algebraMap E Ω)) z) :
      z.1 ∈ O.fixedIntegralClosure E H := ⟨hz.algebraMap, z.2⟩
  exact ⟨b, integers hb, (O.isEquiv_valuation_comap _).eq_one_iff_eq_one.1 unit, integers hxb⟩

theorem exists_valuation_smul_mul_le (ne : y ≠ 0) (fixed : ∀ g : H, g • y = y) :
    ∃ b ∈ O.fixedIntegralClosure E H, O.valuation b = 1 ∧
      ∀ g : G, O.valuation (g • (y * b)) ≤ O.valuation y := by
  obtain ⟨n, pos, c, hc⟩ := O.exists_valuation_pow_eq (Algebra.IsAlgebraic.isAlgebraic (R := E) y)
  have c_pos : 0 < O.valuation (algebraMap E Ω c) := hc ▸ pow_pos (O.valuation.pos_iff.2 ne) n
  obtain ⟨b, hb, unit, hyb⟩ := O.exists_mul_mem_fixedIntegralClosure E (H := H)
    (y := y ^ n / algebraMap E Ω c) (O.mem_of_valuation_le_one _ (by simp [hc, div_self_le_one]))
    (by simp [smul_div₀', fixed])
  refine ⟨b, hb, unit, fun g ↦ le_of_pow_le_pow_left₀ pos.ne' zero_le ?_⟩
  calc O.valuation (g • (y * b)) ^ n = O.valuation (g • y) ^ n * O.valuation (g • b) ^ n := by
        simp [mul_pow]
    _ ≤ O.valuation (g • y) ^ n * O.valuation (g • b) := by
        grw [pow_le_of_le_one zero_le (O.valuation_smul_le_one hb g) pos.ne']
    _ ≤ O.valuation y ^ n := by
        simpa [smul_div₀', hc, div_mul_eq_mul_div, div_le_one₀ c_pos]
          using O.valuation_smul_le_one hyb g

end

variable [TopologicalSpace G] [CompactSpace G]
  (locallyConstant : ∀ b : Ω, IsLocallyConstant fun g : G ↦ g • b)
include locallyConstant

theorem isAlmostIntegral_of_forall_inertia [CharZero Ω] {B : Subring Ω} {k : Type*} [Field k]
    {ι : k →+* Ω} (constants : ∀ c, ι c ∈ O → ι c ∈ B)
    (le : ∀ a ∈ O, (∀ g ∈ O.inertia G, g • a = a) → a ∈ B) (mem : y ∈ O)
    (fixed : ∀ g ∈ O.inertia G, (∀ c, g • ι c = ι c) → g • y = y) : IsAlmostIntegral B y := by
  let I := O.inertia G
  have closed : IsClosed {g : G | ∀ x ∈ O, O.valuation (g • x - x) < 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦
      ⟨locallyConstant x {z | O.valuation (z - x) < 1}ᶜ⟩
  have : CompactSpace I := isCompact_iff_compactSpace.1 closed.isCompact
  have restricted (a : Ω) : IsLocallyConstant fun g : I ↦ g • a :=
    (locallyConstant a).comp_continuous continuous_subtype_val
  have invariants (a) (ha : a ∈ O) (fixes : ∀ g : I, g • a = a) : a ∈ B :=
    le a ha (Subtype.forall.1 fixes)
  have conjugates : Subring.closure (orbit I y) ≤ O.toSubring := Subring.closure_le.2 <|
    Set.range_subset_iff.2 fun g ↦ (O.smul_mem_iff_of_mem_inertia g.2).2 mem
  have integral : IsIntegral B y := isIntegral_of_finite_orbit (restricted y).range_finite
    fun a ha fixes ↦ ⟨⟨a, invariants a (conjugates ha) fixes⟩, rfl⟩
  let L := Subfield.closure (B : Set Ω)
  have mem_L {a} (h : a ∈ O → a ∈ B) (h' : a⁻¹ ∈ O → a⁻¹ ∈ B) : a ∈ L := by
    obtain ha | ha := O.mem_or_inv_mem a
    · exact Subfield.subset_closure (h ha)
    · exact inv_mem_iff.1 (Subfield.subset_closure (h' ha))
  have fixed_mem (a) (fixes : ∀ g : I, g • a = a) : a ∈ L :=
    mem_L (invariants a · fixes) (invariants a⁻¹ · (by simp [fixes]))
  have const_mem (c) : ι c ∈ L := mem_L (constants c) (by simpa using constants c⁻¹)
  have fraction : y ∈ L := Subfield.mem_of_forall_smul_eq restricted fixed_mem
    fun g keeps ↦ fixed g g.2 fun c ↦ keeps _ (const_mem c)
  exact integral.isAlmostIntegral_of_mem_closure fraction

variable [SMulCommClass G E Ω]

theorem mem_of_inertia_le {N : Subgroup G} (closed : IsClosed (N : Set G)) (le : O.inertia G ≤ N)
    {g : G} (close : ∀ c, IsIntegral (O.comap (algebraMap E Ω)) c → (∀ h ∈ N, h • c = c) →
      O.valuation (g • c - c) < 1) : g ∈ N := by
  let f := toResidueField (O := O.comap (algebraMap E Ω)) (U := O) rfl
  have eq_iff (τ : G) (c) : f (τ • c) = f c ↔ O.valuation (τ • c.1 - c) < 1 :=
    O.residue_eq_iff_valuation_sub_lt_one
  have inertia (τ : G) (keeps : ∀ c, f (τ • c) = f c) : τ ∈ O.inertia G := by
    have integral (c : Ω) (hc : IsIntegral (O.comap (algebraMap E Ω)) c) :
        O.valuation (τ • c - c ^ 1) < 1 := by
      rw [pow_one]
      exact (eq_iff τ ⟨c, hc⟩).1 (keeps _)
    intro x hx
    have congruent : O.valuation (τ • x - x ^ 1) < 1 :=
      O.valuation_sub_pow_lt_one_of_isIntegral E (toRingHom G Ω τ) (.id Ω) integral x hx
    rwa [pow_one] at congruent
  have agree (c) (fixed : ∀ h : N, h • c = c) : f (g • c) = f c :=
    (eq_iff g c).2 (close c c.2 fun h hh ↦ congrArg Subtype.val (fixed ⟨h, hh⟩))
  exact f.mem_of_inertia_le_of_eqOn_invariants (O.isLocallyConstant_smul locallyConstant) closed
    (fun τ keeps ↦ le (inertia τ keeps)) agree

variable [Algebra.IsInvariant E Ω G] (fixed : ∀ τ ∈ O.inertia G, τ • y = y)
include fixed

variable (E) in
theorem exists_hasDualBases : let A := O.comap (algebraMap E Ω)
    let B := O.fixedIntegralClosure E (stabilizer G y)
    ∃ (τ : B →ₗ[A] A) (u : B), τ.HasDualBases u ∧ O.valuation u = 1 ∧
      ∀ b γ, (∀ g : G, O.valuation (g • b.1) ≤ γ) → O.valuation (algebraMap A Ω (τ b)) ≤ γ := by
  intro A B
  let C := integralClosure A Ω
  let H := stabilizer G y
  have closed : IsClosed (H : Set G) := (locallyConstant y).isClosed_fiber y
  have : CompactSpace H := isCompact_iff_compactSpace.1 closed.isCompact
  have restricted (c : C) : IsLocallyConstant fun g : H ↦ g • c :=
    (O.isLocallyConstant_smul locallyConstant c).comp_continuous continuous_subtype_val
  let j : B →ₐ[A] C := Subalgebra.inclusion inf_le_left
  have integral : j.IsIntegral := .tower_top (algebraMap A B) _ integralClosure.isIntegral
  let 𝔪 : Ideal C := RingHom.ker (toResidueField (U := O) rfl)
  have : 𝔪.IsPrime := RingHom.ker_isPrime _
  let S := (𝔪.comap j).primeCompl
  have free (𝔮 : Ideal C) (_ : 𝔮.IsPrime) (off : ∀ u ∈ S, j u ∉ 𝔮) (g : G)
      (congruent : ∀ b, g • j b - j b ∈ 𝔮) : g ∈ H := by
    have invariants (c : C) (mem : c ∈ 𝔮) (invariant : ∀ h : H, h • c = c) : c ∈ 𝔪 :=
      by_contra fun notMem ↦ off ⟨c, c.2, fun h ↦ congr($(invariant h).1)⟩ notMem mem
    obtain ⟨k, moves⟩ : ∃ k : H, ∀ c ∈ 𝔮, k • c ∈ 𝔪 :=
      Ideal.exists_forall_smul_mem restricted invariants
    have close (b) (hb : IsIntegral A b) (keeps : ∀ h ∈ H, h • b = b) :
        O.valuation ((k * g) • b - b) < 1 := by
      have small : O.valuation (k.1 • (g • b - b)) < 1 :=
        (mem_ker_toResidueField _).1 (moves _ (congruent ⟨b, hb, Subtype.forall.2 keeps⟩))
      rwa [smul_sub, keeps k k.2, ← mul_smul] at small
    exact (mul_mem_cancel_left k.2).1 (O.mem_of_inertia_le locallyConstant closed fixed close)
  obtain ⟨τ, ⟨u, hu : j u ∉ 𝔪, dual⟩, trace⟩ :=
    MulSemiringAction.exists_hasDualBases integral (Subalgebra.inclusion_injective _)
      (locallyConstant y).range_finite (fun b g hg ↦ Subtype.ext (b.2.2 ⟨g, hg⟩)) free
  have unit : O.valuation u = 1 := by
    have large : ¬ O.valuation u < 1 := mt (mem_ker_toResidueField (b := j u) _).2 hu
    exact le_antisymm (by simpa using O.valuation_smul_le_one u.2 1) (not_lt.1 large)
  refine ⟨τ, u, dual, unit, fun b γ bound ↦ ?_⟩
  let ball := (O.valuation.leAddSubgroup γ).comap C.val.toAddMonoidHom
  exact ball.closure_le.2 (Set.range_subset_iff.2 bound) (trace b)

variable (E) in
theorem exists_valuation_eq_of_forall_inertia :
    ∃ a : E, O.valuation (algebraMap E Ω a) = O.valuation y := by
  obtain rfl | ne := eq_or_ne y 0
  · exact ⟨0, by simp⟩
  let B := O.fixedIntegralClosure E (stabilizer G y)
  have algebraic : IsAlgebraic (O.comap (algebraMap E Ω)) y :=
    (IsFractionRing.isAlgebraic_iff _ E Ω).2 (Algebra.IsAlgebraic.isAlgebraic y)
  obtain ⟨c, c_ne, integral⟩ := algebraic.exists_integral_multiple
  have x_fixed (g : stabilizer G y) : g • c • y = c • y := (smul_comm g c y).trans (congrArg _ g.2)
  let x : B := ⟨c • y, integral, x_fixed⟩
  have x_eq : x = algebraMap E Ω c * y := Algebra.smul_def c y
  have x_ne : x.1 ≠ 0 := smul_ne_zero c_ne ne
  obtain ⟨b, hb, unit, largest⟩ := O.exists_valuation_smul_mul_le E x_ne x_fixed
  let z := x * ⟨b, hb⟩
  obtain ⟨τ, u, ⟨n, a, a', -, dual⟩, u_unit, bound⟩ := O.exists_hasDualBases E locallyConstant fixed
  have traces (e : B) : O.valuation (algebraMap _ Ω (τ (e * z))) ≤ O.valuation x :=
    bound _ _ fun g ↦ by simpa [z] using mul_le_mul' (O.valuation_smul_le_one e.2 g) (largest g)
  suffices ∃ e : E, O.valuation (algebraMap E Ω e) = O.valuation x from
    this.elim fun e same ↦ ⟨e / c, by simp [same, x_eq, c_ne]⟩
  by_contra! new
  have term (i) : O.valuation (algebraMap _ Ω (τ (a' i * z)) * a i) < O.valuation x := by
    grw [map_mul, ← one_smul G (a i).1, O.valuation_smul_le_one (a i).2, mul_one]
    exact (traces _).lt_of_ne (new _)
  have expansion : ∑ i, algebraMap _ Ω (τ (a' i * z)) * a i = u * z := by
    simpa [Algebra.smul_def] using! congr(($(dual z)).1)
  have small : O.valuation (u * z) < O.valuation x :=
    expansion ▸ O.valuation.map_sum_lt (by simpa using x_ne) fun i _ ↦ term i
  simp [z, u_unit, unit] at small

omit fixed in
variable (E) in
theorem formallyUnramified_inertiaIntegers :
    Algebra.FormallyUnramified (O.comap (algebraMap E Ω)) (O.inertiaIntegers E G) := by
  let A := O.comap (algebraMap E Ω)
  let R := O.inertiaIntegers E G
  let d := KaehlerDifferential.D A R
  have isUnit {a : R} (unit : O.valuation a = 1) : IsUnit a := by
    obtain ⟨-, fixes⟩ := O.mem_inertiaIntegers.1 a.2
    have inverse : a.1⁻¹ ∈ R := O.mem_inertiaIntegers.2
      ⟨O.mem_of_valuation_le_one _ (by simp [unit]), fun τ hτ ↦ by rw [smul_inv'', fixes τ hτ]⟩
    have ne : a.1 ≠ 0 := O.valuation.ne_zero_iff.1 (unit.trans_ne one_ne_zero)
    exact .of_mul_eq_one ⟨_, inverse⟩ (Subtype.ext (mul_inv_cancel₀ ne))
  refine .of_derivation_eq_zero (Derivation.ext fun y ↦ show d y = 0 from ?_)
  let H := stabilizer G y.1
  obtain ⟨mem : y.1 ∈ O, fixes : O.inertia G ≤ H⟩ := O.mem_inertiaIntegers.1 y.2
  obtain ⟨τ, u, dual : τ.HasDualBases u, u_unit : O.valuation u = 1, -⟩ :=
    O.exists_hasDualBases E locallyConstant fixes
  have le : O.fixedIntegralClosure E H ≤ R := fun z ⟨integral, invariant⟩ ↦
    ⟨mem_of_isIntegral_comap integral, fun g ↦ invariant ⟨g, fixes g.2⟩⟩
  let j := Subalgebra.inclusion le
  have kills : ∀ z, d (j z) = 0 := dual.D_apply_eq_zero j (isUnit u_unit)
  obtain ⟨b, hb, unit, hyb⟩ := O.exists_mul_mem_fixedIntegralClosure E (H := H) mem Subtype.prop
  have product : d (y * j ⟨b, hb⟩) = 0 := kills ⟨_, hyb⟩
  rwa [d.leibniz, kills, smul_zero, zero_add, (isUnit (a := j ⟨b, hb⟩) unit).smul_eq_zero]
    at product

theorem derivation_mem_of_forall_inertia {k : Type*} [CommRing k] [Algebra k Ω]
    (D : Derivation k Ω Ω) (base : ∀ a : E, algebraMap E Ω a ∈ O → D (algebraMap E Ω a) ∈ O)
    (mem : y ∈ O) : D y ∈ O := by
  have := O.formallyUnramified_inertiaIntegers E locallyConstant
  let R := O.inertiaIntegers E G
  have stable (a : R) (m) : m ∈ O → a * m ∈ O := O.mul_mem _ _ (O.mem_inertiaIntegers.1 a.2).1
  exact D.map_mem_of_span_eq_top
    (R := O.comap (algebraMap E Ω)) KaehlerDifferential.span_empty_eq_top
    R.val.toRingHom stable (const_mem := fun a ↦ base a a.2) (coord_mem := (·.elim))
    ⟨y, O.mem_inertiaIntegers.2 ⟨mem, fixed⟩⟩

end ValuationSubring
