import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Valuation.Integral

namespace Abc.Galois

section Jacobian
variable {Ω : Type} [Field Ω]

def pointwiseFixer (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

end Jacobian

abbrev AlgNumbers := AlgebraicClosure ℚ

abbrev AlgNumberField := IntermediateField ℚ AlgNumbers

noncomputable abbrev AbsGalois (k : AlgNumberField) := pointwiseFixer (k : Set AlgNumbers)

def IsFrobeniusPower {p : ℕ} [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p) (q : ℕ)
    (g : RingAut AlgNumbers) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

def IsInertiaAbove (m : ℕ) (g : RingAut AlgNumbers) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (e : AlgNumbers →+* PadicAlgCl p), m < p ∧ IsFrobeniusPower e 1 g

def IsOpenSubgroup {k : AlgNumberField} (N : Subgroup (AbsGalois k)) : Prop :=
  ∃ S : Finset AlgNumbers, ∀ g : AbsGalois k, (∀ z ∈ S, g.1 z = z) → g ∈ N

end Abc.Galois

namespace Abc.Galois

section Places
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def IsUnramifiedOver : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

end Places

end Abc.Galois

namespace Abc.Galois

open Filter

theorem norm_le_one_of_isIntegral_int {F : Type*} [NormedField F] [IsUltrametricDist F] {x : F}
    (hx : IsIntegral ℤ x) : ‖x‖ ≤ 1 := by
  have := (Valuation.integer.integers (NormedField.valuation (K := F))).mem_of_integral
    (hx.tower_top)
  exact_mod_cast (Valuation.mem_integer_iff _ _).1 this

theorem padicAlgCl_norm_intCast_eq_one (p : ℕ) [hp : Fact p.Prime] {d : ℤ} (h0 : d ≠ 0)
    (h : d.natAbs < p) :
    ‖(d : PadicAlgCl p)‖ = 1 := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
    Padic.norm_intCast_eq_one_iff, Int.isCoprime_iff_gcd_eq_one]
  exact ((Nat.Prime.coprime_iff_not_dvd hp.out).2
    (Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.2 h0) h)).symm

theorem eventually_norm_padicAlgCl_le_one {M : Type} [Field M] [NumberField M] (z : M) :
    ∀ᶠ m in atTop, ∀ (q : ℕ) [Fact q.Prime], m < q → ∀ ι : M →+* PadicAlgCl q, ‖ι z‖ ≤ 1 := by
  have hz : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ M).2 (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨d, hd, hi⟩ := hz.exists_integral_multiple
  filter_upwards [eventually_ge_atTop d.natAbs] with m hm q _ hq ι
  have := norm_le_one_of_isIntegral_int (hi.map ι.toIntAlgHom)
  rw [map_zsmul, zsmul_eq_mul, norm_mul, padicAlgCl_norm_intCast_eq_one q hd (by
    omega), one_mul] at this
  exact this

end Abc.Galois

namespace Abc.Galois

variable {p : ℕ} [Fact p.Prime]

instance isAlgClosure_algNumbers : IsAlgClosure ℚ AlgNumbers := by
  convert AlgebraicClosure.instIsAlgClosure ℚ
  all_goals first | rfl | exact Subsingleton.elim _ _

instance isGalois_algNumbers : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers

noncomputable def ringAutToAlgEquiv : RingAut AlgNumbers →* (AlgNumbers ≃ₐ[ℚ] AlgNumbers) where
  toFun g := { g with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem exists_stable_numberField (S : Finset AlgNumbers) :
    ∃ (L : AlgNumberField) (_ : FiniteDimensional ℚ L)
    (r : RingAut AlgNumbers →* (L ≃ₐ[ℚ] L)), (∀ a ∈ S, a ∈ L) ∧ ∀ g (y : L),
      (r g y : AlgNumbers) = g y := by
  let L := FiniteGaloisIntermediateField.adjoin ℚ (S : Set AlgNumbers)
  have : Normal ℚ L.toIntermediateField := L.isGalois.to_normal
  exact ⟨L.toIntermediateField, inferInstance,
    (AlgEquiv.restrictNormalHom L).comp ringAutToAlgEquiv,
    fun a ha => FiniteGaloisIntermediateField.subset_adjoin ℚ (S : Set AlgNumbers) ha,
    fun g y => AlgEquiv.restrictNormalHom_apply _ _ y⟩

theorem exists_pow_apply_eq_self (S : Finset AlgNumbers) (g : RingAut AlgNumbers) :
    ∃ n ≠ 0, ∀ a ∈ S, (g ^ n) a = a := by
  obtain ⟨L, _, r, hS, hr⟩ := exists_stable_numberField S
  refine ⟨Nat.card (L ≃ₐ[ℚ] L), Nat.card_pos.ne', fun a ha => ?_⟩
  have := hr (g ^ Nat.card (L ≃ₐ[ℚ] L)) ⟨a, hS a ha⟩
  rw [map_pow, pow_card_eq_one'] at this
  exact this.symm

end Abc.Galois

namespace Abc.Galois

open NumberField Module IntermediateField

noncomputable def absGaloisToAlgEquiv (k : AlgNumberField) :
    AbsGalois k →* (AlgNumbers ≃ₐ[ℚ] AlgNumbers) where
  toFun g := { g.1 with commutes' := fun q => by simp }
  map_one' := rfl
  map_mul' _ _ := rfl

theorem absGaloisToAlgEquiv_injective (k : AlgNumberField) :
    Function.Injective (absGaloisToAlgEquiv k) := fun _ _ h =>
  Subtype.ext (RingEquiv.ext fun z => DFunLike.congr_fun h z)

theorem range_absGaloisToAlgEquiv (k : AlgNumberField) :
    (absGaloisToAlgEquiv k).range = k.fixingSubgroup := by
  ext f
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun ⟨g, hg⟩ x hx => hg ▸ g.2 x hx, fun h => ⟨⟨f.toRingEquiv, h⟩, rfl⟩⟩

theorem fixingSubgroup_fixedField_of_isOpen {k : AlgNumberField} [NumberField k]
    {N : Subgroup (AbsGalois k)} (hN : IsOpenSubgroup N) :
    (fixedField (N.map (absGaloisToAlgEquiv k))).fixingSubgroup = N.map
      (absGaloisToAlgEquiv k) := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  obtain ⟨S, hS⟩ := hN
  have : FiniteDimensional ℚ (adjoin ℚ (S : Set AlgNumbers)) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have h1 : (k ⊔ adjoin ℚ (S : Set AlgNumbers)).fixingSubgroup ≤ N.map (absGaloisToAlgEquiv k) := by
    intro f hf
    rw [IntermediateField.mem_fixingSubgroup_iff] at hf
    exact ⟨⟨f.toRingEquiv, fun x hx => hf x (le_sup_left (a := k) hx)⟩,
      hS _ fun z hz => hf z (le_sup_right (a := k) (subset_adjoin ℚ _ hz)), rfl⟩
  exact InfiniteGalois.fixingSubgroup_fixedField ⟨N.map (absGaloisToAlgEquiv k),
    Subgroup.isClosed_of_isOpen _
    (Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen _))⟩

end Abc.Galois

namespace Abc.Galois

def InertiaFixedValues : Prop :=
  ∀ (k : AlgNumberField) [NumberField k] (p : ℕ) [Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p)
    (z : AlgNumbers),
    (∀ g : AbsGalois k, IsFrobeniusPower e 1 g.1 → g.1 z = z) → ∃ w : k, ‖e z‖ = ‖e w‖

end Abc.Galois

namespace Abc.Galois

open NumberField Module IntermediateField

theorem finrank_normalClosure_algNumbers_le (k : Type) [Field k] [NumberField k] :
    finrank ℚ (normalClosure ℚ k AlgNumbers) ≤ finrank ℚ k ^ finrank ℚ k := by
  classical
  have key : ∀ s : Finset (k →ₐ[ℚ] AlgNumbers),
      finrank ℚ (⨆ f ∈ s, f.fieldRange : AlgNumberField) ≤ finrank ℚ k ^ s.card := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [show (⨆ f ∈ (∅ : Finset (k →ₐ[ℚ] AlgNumbers)), f.fieldRange : AlgNumberField) = ⊥ by simp]
      simp
    | insert f s hf ih =>
      rw [Finset.iSup_insert, Finset.card_insert_of_notMem hf, pow_succ']
      refine (finrank_sup_le _ _).trans (Nat.mul_le_mul (le_of_eq ?_) ih)
      exact (AlgEquiv.ofInjectiveField f).toLinearEquiv.finrank_eq.symm
  have := key Finset.univ
  rw [Finset.card_univ, AlgHom.card] at this
  rwa [show normalClosure ℚ k AlgNumbers = ⨆ f ∈ (Finset.univ : Finset (k →ₐ[ℚ] AlgNumbers)),
    f.fieldRange by
    simp [normalClosure_def]]

end Abc.Galois

namespace Abc.Galois

open Filter

theorem mem_of_forall_absGalois_fixed (k : AlgNumberField) {z : AlgNumbers} (h : ∀ g : AbsGalois k,
    g.1 z = z) : z ∈ k := by
  have : IsAlgClosure ℚ AlgNumbers := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ AlgNumbers := IsAlgClosure.isGalois ℚ AlgNumbers
  rw [← InfiniteGalois.fixedField_fixingSubgroup k, IntermediateField.mem_fixedField_iff]
  intro f hf
  exact h ⟨f.toRingEquiv, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hf⟩

end Abc.Galois
