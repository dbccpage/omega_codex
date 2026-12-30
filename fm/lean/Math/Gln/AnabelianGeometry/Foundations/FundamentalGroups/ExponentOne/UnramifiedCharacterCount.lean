import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ExponentOne.KummerCharacterReduction
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Decomposition
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.FromFunctionField
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantFieldExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.Curves.KummerPicardTorsion.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.PicardDivisible
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.UnramifiedCharacterLifting.RootsOfUnity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Main
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open HE

theorem pow_eq_pow_mod_of_pow_eq_one₉ {M : Type} [Monoid M] {r : ℕ} (z : M) (hz : z ^ r = 1) (n : ℕ) :
    z ^ n = z ^ (n % r) := by
  conv_lhs => rw [← Nat.mod_add_div n r, pow_add, pow_mul, hz, one_pow, mul_one]

theorem isPrimitiveRoot_pow_eq_pow_iff_pow_eq_pow {Y A : Type} [Field Y] [Field A] {r : ℕ} [NeZero r] {ζY : Y} {ζA : A}
    (hY : IsPrimitiveRoot ζY r) (hA : IsPrimitiveRoot ζA r) (a b : ℕ) :
    ζA ^ a = ζA ^ b ↔ ζY ^ a = ζY ^ b := by
  have hr : 0 < r := Nat.pos_of_ne_zero (NeZero.ne r)
  rw [pow_eq_pow_mod_of_pow_eq_one₉ ζA hA.pow_eq_one a, pow_eq_pow_mod_of_pow_eq_one₉ ζA hA.pow_eq_one b,
    pow_eq_pow_mod_of_pow_eq_one₉ ζY hY.pow_eq_one a, pow_eq_pow_mod_of_pow_eq_one₉ ζY hY.pow_eq_one b]
  constructor
  · intro h; rw [hA.pow_inj (Nat.mod_lt _ hr) (Nat.mod_lt _ hr) h]
  · intro h; rw [hY.pow_inj (Nat.mod_lt _ hr) (Nat.mod_lt _ hr) h]

open Classical in
def discreteLogBase {Y : Type} [Field Y] (r : ℕ) (ζ y : Y) : ℕ :=
  if h : ∃ a, a < r ∧ ζ ^ a = y then Classical.choose h else 0

theorem discreteLogBase_spec {Y : Type} [Field Y] {r : ℕ} [NeZero r] {ζ : Y}
    (hζ : IsPrimitiveRoot ζ r) {y : Y} (hy : y ^ r = 1) : ζ ^ discreteLogBase r ζ y = y := by
  have h : ∃ a, a < r ∧ ζ ^ a = y := by
    obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one hy
    exact ⟨i, hi, e⟩
  unfold discreteLogBase
  rw [dif_pos h]
  exact (Classical.choose_spec h).2


theorem unramifiedCharCount_geo {p : ℕ} {K' : Type} [Field K'] (L : Subfield (Cl K'))
    (hLd : L = Subfield.closure (Set.range (algebraMap K' (Cl K')) ∪ (ClosureConstantField (K := K') p : Set (Cl K')) ∪ ∅))
    (g : GK K') : g ∈ GeometricGroupOfSubfield L ↔ IsTrivialOnConstants p g := by
  constructor
  · intro hg c hc
    apply hg
    rw [hLd]
    exact Subfield.subset_closure (Or.inl (Or.inr (Subfield.subset_closure hc)))
  · intro hg x hx
    have hkb : ClosureConstantField (K := K') p ≤
        (IntermediateField.fixedField (Subgroup.zpowers g)).toSubfield := by
      unfold ClosureConstantField
      rw [Subfield.closure_le]
      intro c hc
      show c ∈ IntermediateField.fixedField (Subgroup.zpowers g)
      rw [IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
      have h1 : ∀ m : ℕ, (g ^ m) c = c := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [pow_succ, AlgEquiv.mul_apply, hg c hc, ih]
      rcases n with m | m
      · simpa using h1 m
      · rw [zpow_negSucc]
        have h3 : ((g ^ (m + 1))⁻¹ * g ^ (m + 1)) c = c := by rw [inv_mul_cancel]; rfl
        rw [AlgEquiv.mul_apply, h1 (m + 1)] at h3
        exact h3
    have hle : L ≤ (IntermediateField.fixedField (Subgroup.zpowers g)).toSubfield := by
      rw [hLd, Subfield.closure_le]
      rintro y ((⟨a, rfl⟩ | hy) | hy)
      · exact (IntermediateField.fixedField (Subgroup.zpowers g)).algebraMap_mem a
      · exact hkb hy
      · exact absurd hy (Set.notMem_empty y)
    have := hle hx
    change x ∈ IntermediateField.fixedField (Subgroup.zpowers g) at this
    rw [IntermediateField.mem_fixedField_iff] at this
    exact this g (Subgroup.mem_zpowers g)

theorem card_geometric_unramified_characters : KummerUnramifiedCharacterCount := by
  intro p _ F K' _ _ _ _ _ hK
  classical
  have hp : p.Prime := Fact.out
  have hS : IsFiniteFunctionFieldSetting p F K' (Cl K') := ⟨hp, inferInstance, inferInstance, hK, inferInstance⟩
  have : CharP (Cl K') p := charP_of_isFiniteFunctionFieldSetting hS
  set L : Subfield (Cl K') :=
    Subfield.closure (Set.range (algebraMap K' (Cl K')) ∪ (ClosureConstantField (K := K') p : Set (Cl K')) ∪ ∅) with hLd
  have hL : ClosureConstantField (K := K') p ≤ L := fun x hx =>
    Subfield.subset_closure (Or.inl (Or.inr hx))
  have hKL : ∀ a : K', algebraMap K' (Cl K') a ∈ L := fun a =>
    Subfield.subset_closure (Or.inl (Or.inl ⟨a, rfl⟩))
  have hB : KummerPicardCorrespondence := kummerPicardCorrespondence_of_functionField functionFieldOverClosureConstants_holds kummerPicardMapExists_holds
  obtain ⟨hkb, hLf, Φ, hΦ, -, -⟩ := hB p hp F K' hK L hL hKL ⟨∅, Set.finite_empty, hLd⟩
  let _ := SubfieldInclusionAlgebra hL
  have : IsAlgClosed (ClosureConstantField (K := K') p) := hkb
  obtain ⟨g0, hg0⟩ := (PadicSections.V.CBaseT_base (ClosureConstantField (K := K') p) L hLf).1
  refine ⟨2 * g0, ?_⟩
  intro r hr hrp χ hχ hU
  have : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨ζA, hζA⟩ := exists_isPrimitiveRoot_prime_pow_of_functionFieldSetting hS hr hrp 1
  rw [pow_one] at hζA
  have : CharP (Cl (RatFunc (ZMod p))) p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc (ZMod p)) (Cl (RatFunc (ZMod p)))).comp
      (algebraMap (ZMod p) (RatFunc (ZMod p)))).injective p
  have hrY : ((r : ℕ) : Cl (RatFunc (ZMod p))) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff _ p]
    intro h
    exact hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm
  have : NeZero ((r : ℕ) : Cl (RatFunc (ZMod p))) := ⟨hrY⟩
  obtain ⟨ζY, hζY⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Cl (RatFunc (ZMod p))) r
  have hgeo := unramifiedCharCount_geo (p := p) L hLd
  let χ' : Fin (r ^ (2 * g0) + 1) → GK K' → Cl K' := fun i g =>
    ζA ^ discreteLogBase r ζY (χ i g)
  have hpow : ∀ i g, IsTrivialOnConstants p g → ζY ^ discreteLogBase r ζY (χ i g) = χ i g :=
    fun i g hg => discreteLogBase_spec hζY ((hχ i).2.2 g hg)
  have hone : ∀ i g, IsTrivialOnConstants p g → χ i g = 1 → χ' i g = 1 := by
    intro i g hg h1
    show ζA ^ _ = 1
    rw [← pow_zero ζA, isPrimitiveRoot_pow_eq_pow_iff_pow_eq_pow hζY hζA, pow_zero, hpow i g hg, h1]
  have hUr : ∀ i, IsUnramifiedGeometricCharacter r L (χ' i) := by
    intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro g hg h hh
      have hg' := (hgeo g).mp hg
      have hh' := (hgeo h).mp hh
      have hgh : IsTrivialOnConstants p (g * h) := fun c hc => by
        rw [AlgEquiv.mul_apply, hh' c hc, hg' c hc]
      show ζA ^ _ = ζA ^ _ * ζA ^ _
      rw [← pow_add, isPrimitiveRoot_pow_eq_pow_iff_pow_eq_pow hζY hζA, pow_add, hpow i _ hgh, hpow i _ hg', hpow i _ hh']
      exact (hχ i).1 g h hg' hh'
    · intro g _
      show (ζA ^ _) ^ r = 1
      rw [← pow_mul, mul_comm, pow_mul, hζA.pow_eq_one, one_pow]
    · obtain ⟨N, hN, hN1⟩ := (hχ i).2.1
      exact ⟨N, hN, fun g hgN hg => hone i g ((hgeo g).mp hg) (hN1 g hgN)⟩
    · intro w hw g hg hi
      exact hone i g ((hgeo g).mp hg) (hU i w g hw hi ((hgeo g).mp hg))
  have hrp' : ¬ p ∣ r := fun h => hrp ((Nat.prime_dvd_prime_iff_eq hp hr).mp h).symm
  obtain ⟨hΦ0, -, hΦi, -⟩ := hΦ r hr.one_lt.le hrp'
  have hr0 : ((r : ℕ) : ClosureConstantField (K := K') p) ≠ 0 := by
    intro h
    apply natCast_prime_pow_ne_zero_of_functionFieldSetting hS hr hrp 1
    have h2 := congrArg (fun z : ClosureConstantField (K := K') p => (z : Cl K')) h
    simpa using h2
  obtain ⟨hfin, hcard⟩ := PadicSections.K.picZero_torsion_card_finiteField_closure (ClosureConstantField (K := K') p) L (closureConstantField_isAlgebraicOverFiniteField hp) hLf g0 hg0
    r hr.one_lt.le hr0
  let Fm : Fin (r ^ (2 * g0) + 1) → B.Pic0Tors (ClosureConstantField (K := K') p) L r :=
    fun i => ⟨Φ r (χ' i), hΦ0 _ (hUr i)⟩
  have hni : ¬ Function.Injective Fm := by
    intro hinj
    have := Nat.card_le_card_of_injective Fm hinj
    rw [hcard, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    omega
  simp only [Function.Injective, not_forall] at hni
  obtain ⟨i, j, he, hij⟩ := hni
  refine ⟨i, j, hij, fun g hg => ?_⟩
  have he' := congrArg Subtype.val he
  have hag := (hΦi _ _ (hUr i) (hUr j)).mp he' g ((hgeo g).mpr hg)
  have e2 := (isPrimitiveRoot_pow_eq_pow_iff_pow_eq_pow hζY hζA _ _).mp hag
  rwa [hpow i g hg, hpow j g hg] at e2

end G
end PadicSections
