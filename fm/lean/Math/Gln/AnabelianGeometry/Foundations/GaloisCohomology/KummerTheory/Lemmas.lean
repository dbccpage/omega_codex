import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.CharacterOnConstants
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaIndex.IteratedCongruencesKummer

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData
open Classical

variable {K : Type} [Field K] {l : ℕ} [NeZero l]

theorem pow_val_mod {M : Type} [Monoid M] {z : M} (hz : z ^ l = 1) (n : ℕ) :
    z ^ (n % l) = z ^ n := by
  conv_rhs => rw [← Nat.mod_add_div n l, pow_add, pow_mul, hz, one_pow, mul_one]

theorem pow_val_add {M : Type} [Monoid M] {z : M} (hz : z ^ l = 1) (a b : ZMod l) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [ZMod.val_add, pow_val_mod hz, pow_add]

theorem pow_val_mul {M : Type} [Monoid M] {z : M} (hz : z ^ l = 1) (a b : ZMod l) :
    z ^ (a * b).val = (z ^ b.val) ^ a.val := by
  rw [ZMod.val_mul, pow_val_mod hz, ← pow_mul, mul_comm]

def discreteLogRootOfUnity (ze z : Cl K) : ZMod l :=
  if h : ∃ i < l, ze ^ i = z then ((Classical.choose h : ℕ) : ZMod l) else 0

theorem pow_discreteLogRootOfUnity {ze z : Cl K} (hze : IsPrimitiveRoot ze l) (hz : z ^ l = 1) :
    ze ^ (discreteLogRootOfUnity ze z : ZMod l).val = z := by
  have h := hze.eq_pow_of_pow_eq_one hz
  unfold discreteLogRootOfUnity
  rw [dif_pos h, ZMod.val_natCast, Nat.mod_eq_of_lt (Classical.choose_spec h).1]
  exact (Classical.choose_spec h).2

theorem discreteLogRootOfUnity_pow {ze : Cl K} (hze : IsPrimitiveRoot ze l) (a : ZMod l) :
    (discreteLogRootOfUnity ze (ze ^ a.val) : ZMod l) = a := by
  have h : ∃ i < l, ze ^ i = ze ^ a.val := ⟨a.val, ZMod.val_lt a, rfl⟩
  unfold discreteLogRootOfUnity
  rw [dif_pos h]
  have := hze.pow_inj (Classical.choose_spec h).1 (ZMod.val_lt a) (Classical.choose_spec h).2
  rw [this, ZMod.natCast_zmod_val]

theorem discreteLogRootOfUnity_mul {ze z1 z2 : Cl K} (hze : IsPrimitiveRoot ze l) (h1 : z1 ^ l = 1)
    (h2 : z2 ^ l = 1) : (discreteLogRootOfUnity ze (z1 * z2) : ZMod l) = discreteLogRootOfUnity ze z1 + discreteLogRootOfUnity ze z2 := by
  conv_lhs => rw [← pow_discreteLogRootOfUnity hze h1, ← pow_discreteLogRootOfUnity hze h2, ← pow_val_add hze.pow_eq_one]
  exact discreteLogRootOfUnity_pow hze _

theorem discreteLogRootOfUnity_one {ze : Cl K} (hze : IsPrimitiveRoot ze l) : (discreteLogRootOfUnity ze 1 : ZMod l) = 0 := by
  have := discreteLogRootOfUnity_pow hze (0 : ZMod l)
  rwa [ZMod.val_zero, pow_zero] at this

def chK (ze : Cl K) (ka : GK K → ZMod l) : GK K → Cl K := fun g => ze ^ (ka g).val

variable {p : ℕ}

def characterDiscreteLog (p : ℕ) (y ze : Cl K) (χ : GK K → Cl K) : GK K → ZMod l := fun g =>
  if g ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) then discreteLogRootOfUnity ze (χ g) else 0

theorem chK_characterDiscreteLog {y ze : Cl K} (hze : IsPrimitiveRoot ze l) (χ : GK K → Cl K)
    (hχ : ∀ g ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y), χ g ^ l = 1) (g : GK K) (hg : g ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y)) :
    chK ze (characterDiscreteLog (l := l) p y ze χ) g = χ g := by
  unfold chK characterDiscreteLog; rw [if_pos hg]; exact pow_discreteLogRootOfUnity hze (hχ g hg)

theorem characterDiscreteLog_chK {y ze : Cl K} (hze : IsPrimitiveRoot ze l) (ka : GK K → ZMod l)
    (hoff : ∀ g, g ∉ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) → ka g = 0) : characterDiscreteLog p y ze (chK ze ka) = ka := by
  funext g
  unfold characterDiscreteLog
  split_ifs with hg
  · exact discreteLogRootOfUnity_pow hze _
  · exact (hoff g hg).symm


section HH
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

theorem fixes_iff_mem_geometricGroupOfSubfield (y : Cl K) (g : GK K) :
    (g y = y ∧ ∀ x ∈ kO (Cl K) p, g x = x) ↔ g ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) :=
  (geo_iff Fact.out y g).symm

theorem isUnramifiedGeometricCharacter_chK (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Cl K → AlgebraicClosure kk) (y ze : Cl K) (hze : ze ^ l = 1) (ka : GK K → ZMod l)
    (hka : ka ∈ ContinuousModLCharacterSet om io ep y ∅) : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) (chK ze ka) := by
  obtain ⟨_, hadd, ⟨E, hEf, hE⟩, hin, _⟩ := hka
  refine ⟨fun g hg h hh => ?_, fun g _ => ?_, ?_, fun w hw g hg hi => ?_⟩
  · unfold chK
    rw [hadd g h ((fixes_iff_mem_geometricGroupOfSubfield y g).2 hg) ((fixes_iff_mem_geometricGroupOfSubfield y h).2 hh), pow_val_add hze]
  · unfold chK; rw [← pow_mul, mul_comm, pow_mul, hze, one_pow]
  · haveI := hEf
    refine ⟨E.fixingSubgroup, E.fixingSubgroup_isOpen, fun g hg _ => ?_⟩
    unfold chK
    rw [hE g (fun x hx => (IntermediateField.mem_fixingSubgroup_iff E g).1 hg x hx),
      ZMod.val_zero, pow_zero]
  · unfold chK
    rw [hin w hw (fun h => h) g hi, ZMod.val_zero, pow_zero]

theorem characterDiscreteLog_mem (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Cl K → AlgebraicClosure kk) (y ze : Cl K) (hze : IsPrimitiveRoot ze l)
    (χ : GK K → Cl K) (hχ : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ)
    (heq : ∀ g h : GK K, (∀ x ∈ kSet (K := K) p, g x = x) → h ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) →
      characterDiscreteLog p y ze χ (g * h * g⁻¹) * chi om io ep y g = characterDiscreteLog p y ze χ h) :
    characterDiscreteLog p y ze χ ∈ ContinuousModLCharacterSet om io ep y ∅ := by
  obtain ⟨hmul, hpow, ⟨N, hN, hN1⟩, hin⟩ := hχ
  refine ⟨fun g hg => ?_, fun h1 h2 hh1 hh2 => ?_, ?_, fun w hw _ h hi => ?_,
    fun g h hg hh => heq g h hg ((fixes_iff_mem_geometricGroupOfSubfield y h).1 hh)⟩
  · unfold characterDiscreteLog; rw [if_neg (fun h => hg ((fixes_iff_mem_geometricGroupOfSubfield y g).2 h))]
  · have g1 := (fixes_iff_mem_geometricGroupOfSubfield y h1).1 hh1
    have g2 := (fixes_iff_mem_geometricGroupOfSubfield y h2).1 hh2
    have g12 : h1 * h2 ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) := fun x hx => by
      rw [AlgEquiv.mul_apply, g2 x hx, g1 x hx]
    unfold characterDiscreteLog
    rw [if_pos g12, if_pos g1, if_pos g2, hmul h1 g1 h2 g2,
      discreteLogRootOfUnity_mul hze (hpow h1 g1) (hpow h2 g2)]
  · obtain ⟨E, hEf, hEN⟩ := (krullTopology_mem_nhds_one_iff K (Cl K) N).1
      (hN.mem_nhds N.one_mem)
    refine ⟨E, hEf, fun h hh => ?_⟩
    have hhN : h ∈ N := hEN ((IntermediateField.mem_fixingSubgroup_iff E h).2 hh)
    unfold characterDiscreteLog
    split_ifs with hg
    · rw [hN1 h hhN hg, discreteLogRootOfUnity_one hze]
    · rfl
  · unfold characterDiscreteLog
    split_ifs with hg
    · rw [hin w hw h hg hi, discreteLogRootOfUnity_one hze]
    · rfl

end HH

section Ur
variable [Fact p.Prime] [CharP (Cl K) p]

theorem comap_lt_one (f : Cl K →+* Cl K) (W : ValuationSubring (Cl K)) (a : Cl K) :
    (W.comap f).valuation a < 1 ↔ W.valuation (f a) < 1 := by
  have := valuation_comap_le_iff₂ f W 1 a
  rw [map_one, map_one, map_one] at this
  rw [← not_le, ← not_le, this]

theorem geo_conj {Q m : ℕ} (hm : 1 ≤ m) (hQm : Q = p ^ m) (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0)
    {y : Cl K} (hy : y ^ (Q - 1) = algebraMap K (Cl K) b) (s g : GK K)
    (hg : g ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y)) : s⁻¹ * g * s ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) := fun x hx => by
  have hsx := (keepsL Fact.out m hm hQm hQ hb hy s x).2 hx
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ hsx, ← AlgEquiv.mul_apply, inv_mul_cancel,
    AlgEquiv.one_apply]

theorem inert_conj (s g : GK K) (w : ValuationSubring (Cl K)) (hi : InertAt g w) :
    InertAt (s⁻¹ * g * s) (w.comap (s : Cl K →+* Cl K)) := by
  have hss : ∀ a : Cl K, s (s⁻¹ a) = a := fun a => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  refine ⟨fun a => ?_, fun a ha => ?_⟩
  · simp only [ValuationSubring.mem_comap]
    show s ((s⁻¹ * g * s) a) ∈ w ↔ s a ∈ w
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hss]
    exact hi.1 (s a)
  · rw [comap_lt_one]
    show w.valuation (s ((s⁻¹ * g * s) a - a)) < 1
    rw [map_sub, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hss]
    exact hi.2 (s a) ha

theorem isUnramifiedGeometricCharacter_conj {Q m : ℕ} (hm : 1 ≤ m) (hQm : Q = p ^ m) (hQ : 2 ≤ Q) {b : K} (hb : b ≠ 0)
    {y : Cl K} (hy : y ^ (Q - 1) = algebraMap K (Cl K) b) (s : GK K) (χ : GK K → Cl K)
    (hχ : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ) : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) (fun g => χ (s⁻¹ * g * s)) := by
  obtain ⟨hmul, hpow, ⟨N, hN, hN1⟩, hin⟩ := hχ
  refine ⟨fun g hg h hh => ?_, fun g hg => hpow _ (geo_conj hm hQm hQ hb hy s g hg), ?_,
    fun w hw g hg hi => ?_⟩
  · have : s⁻¹ * (g * h) * s = (s⁻¹ * g * s) * (s⁻¹ * h * s) := by group
    dsimp only
    rw [this]
    exact hmul _ (geo_conj hm hQm hQ hb hy s g hg) _ (geo_conj hm hQm hQ hb hy s h hh)
  · refine ⟨N.comap (MulAut.conj s⁻¹).toMonoidHom, ?_, fun g hg hgeo => ?_⟩
    · have hc : Continuous fun g : GK K => s⁻¹ * g * s :=
        (continuous_const.mul continuous_id).mul continuous_const
      have := hN.preimage hc
      convert this using 1
      ext g; simp [MulAut.conj_apply]
    · have hg' : s⁻¹ * g * s ∈ N := by simpa [MulAut.conj_apply] using hg
      exact hN1 _ hg' (geo_conj hm hQm hQ hb hy s g hgeo)
  · refine hin _ ?_ _ (geo_conj hm hQm hQ hb hy s g hg) (inert_conj s g w hi)
    intro h
    apply hw
    rw [eq_top_iff]
    intro a _
    have h1 : s⁻¹ a ∈ w.comap (s : Cl K →+* Cl K) := by rw [h]; exact ValuationSubring.mem_top _
    have h2 : s (s⁻¹ a) ∈ w := h1
    rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2

theorem isUnramifiedGeometricCharacter_comp (ρ : Cl K ≃+* Cl K) {y : Cl K} (χ : GK K → Cl K)
    (hχ : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ) : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) (fun g => ρ (χ g)) := by
  obtain ⟨hmul, hpow, ⟨N, hN, hN1⟩, hin⟩ := hχ
  refine ⟨fun g hg h hh => by dsimp only; rw [hmul g hg h hh, map_mul], fun g hg => by
    dsimp only; rw [← map_pow, hpow g hg, map_one], ⟨N, hN, fun g hg hgeo => by
    dsimp only; rw [hN1 g hg hgeo, map_one]⟩,
    fun w hw g hg hi => by dsimp only; rw [hin w hw g hg hi, map_one]⟩

end Ur

end KummerConstantField
end G
end PadicSections
