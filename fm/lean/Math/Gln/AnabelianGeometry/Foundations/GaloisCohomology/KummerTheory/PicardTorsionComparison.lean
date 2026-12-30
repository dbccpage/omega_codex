import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerTheory.Lemmas

noncomputable section

namespace PadicSections
namespace G
namespace KummerConstantField

open HE LFunctionModPrime KummerReductionSourceData
open Classical

variable {K : Type} [Field K] {l p : ℕ} [NeZero l]

instance algebraClosedConstantsKummerField (p : ℕ) (y : Cl K) : Algebra (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) :=
  SubfieldInclusionAlgebra (closureConstantField_le₂ p y)

structure KummerTorsionEquivalence (l : ℕ) (y : Cl K) (Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)) :
    Prop where
  tor : ∀ χ, IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ → l • Φ χ = 0
  add : ∀ χ χ', IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ → IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ' →
    Φ (fun g => χ g * χ' g) = Φ χ + Φ χ'
  inj : ∀ χ χ', IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ → IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ' →
    (Φ χ = Φ χ' ↔ ∀ g ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y), χ g = χ' g)
  surj : ∀ x : B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y), l • x = 0 →
    ∃ χ, IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ ∧ Φ χ = x
  eqv : ∀ s : GK K, (∀ x : Cl K, s x ∈ ConstantsAndKummerRootField p y ↔ x ∈ ConstantsAndKummerRootField p y) →
    ∃ σ : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y), (∀ x : ConstantsAndKummerRootField p y, ((σ.σ x : ConstantsAndKummerRootField p y) : Cl K) = s x) ∧
      ∀ χ, IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ →
        Φ (fun g => s (χ (s⁻¹ * g * s))) = B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} σ (Φ χ)

theorem isUnramifiedGeometricCharacter_one₂ (y : Cl K) : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) (fun _ => (1 : Cl K)) :=
  ⟨fun _ _ _ _ => (mul_one 1).symm, fun _ _ => one_pow _, ⟨⊤, isOpen_univ, fun _ _ _ => rfl⟩,
    fun _ _ _ _ _ => rfl⟩

theorem isUnramifiedGeometricCharacter_pow₂ {y : Cl K} (χ : GK K → Cl K) (hχ : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ) (m : ℕ) :
    IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) (fun g => χ g ^ m) := by
  obtain ⟨hmul, hpow, ⟨N, hN, hN1⟩, hin⟩ := hχ
  refine ⟨fun g hg h hh => ?_, fun g hg => ?_, ⟨N, hN, fun g hg hgeo => ?_⟩,
    fun w hw g hg hi => ?_⟩
  · dsimp only; rw [hmul g hg h hh, mul_pow]
  · dsimp only; rw [← pow_mul, mul_comm, pow_mul, hpow g hg, one_pow]
  · dsimp only; rw [hN1 g hg hgeo, one_pow]
  · dsimp only; rw [hin w hw g hg hi, one_pow]

theorem Φ_one {y : Cl K} {Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)}
    (hΦ : KummerTorsionEquivalence l y Φ) : Φ (fun _ => 1) = 0 := by
  have := hΦ.add _ _ (isUnramifiedGeometricCharacter_one₂ y) (isUnramifiedGeometricCharacter_one₂ y)
  simp only [mul_one] at this
  exact left_eq_add.1 this

theorem Φ_pow {y : Cl K} {Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)}
    (hΦ : KummerTorsionEquivalence l y Φ) (χ : GK K → Cl K) (hχ : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ) (m : ℕ) :
    Φ (fun g => χ g ^ m) = m • Φ χ := by
  induction m with
  | zero => simp only [pow_zero, zero_smul]; exact Φ_one hΦ
  | succ m ih =>
    have := hΦ.add _ _ (isUnramifiedGeometricCharacter_pow₂ χ hχ m) hχ
    simp only [← pow_succ] at this
    rw [this, ih, succ_nsmul]


structure IsKummerRootData (p Q : ℕ) (b : K) (y : Cl K) : Prop where
  m_ex : ∃ m, 1 ≤ m ∧ Q = p ^ m
  hQ : 2 ≤ Q
  hb : b ≠ 0
  hy : y ^ (Q - 1) = algebraMap K (Cl K) b

section E
variable {kk : Type} [Field kk] [Fact p.Prime] [CharP (Cl K) p]

theorem inv_fix {s : GK K} (hs1 : ∀ x ∈ kSet (K := K) p, s x = x) :
    ∀ x ∈ kSet (K := K) p, s⁻¹ x = x := fun x hx => by
  conv_lhs => rw [← hs1 x hx]
  rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem root_kSet {z : Cl K} (hl : 1 ≤ l) (hz : z ^ l = 1) : z ∈ kSet (K := K) p :=
  (mem_closureConstantField_iff Fact.out z).1 (mem_closureConstantField_of_pow_eq_one Fact.out hl hz)

theorem chK_mem_kSet {ze : Cl K} (hl : 1 ≤ l) (hze : ze ^ l = 1) (ka : GK K → ZMod l) (g : GK K) :
    chK ze ka g ∈ kSet (K := K) p := by
  refine root_kSet hl ?_
  unfold chK; rw [← pow_mul, mul_comm, pow_mul, hze, one_pow]

theorem keeps_of {Q : ℕ} {b : K} {y : Cl K} (hY : IsKummerRootData p Q b y) (s : GK K) :
    ∀ x : Cl K, s x ∈ ConstantsAndKummerRootField p y ↔ x ∈ ConstantsAndKummerRootField p y := by
  obtain ⟨m, hm, hQm⟩ := hY.m_ex
  exact keepsL Fact.out m hm hQm hY.hQ hY.hb hY.hy s

def σOf {y : Cl K} {Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)} (hΦ : KummerTorsionEquivalence l y Φ)
    (s : GK K) (hs : ∀ x : Cl K, s x ∈ ConstantsAndKummerRootField p y ↔ x ∈ ConstantsAndKummerRootField p y) : B.ConstantPreservingAut₃ (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y) :=
  Classical.choose (hΦ.eqv s hs)

theorem σOf_val {y : Cl K} {Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)}
    (hΦ : KummerTorsionEquivalence l y Φ) (s : GK K) (hs : ∀ x : Cl K, s x ∈ ConstantsAndKummerRootField p y ↔ x ∈ ConstantsAndKummerRootField p y) (x : ConstantsAndKummerRootField p y) :
    (((σOf hΦ s hs).σ x : ConstantsAndKummerRootField p y) : Cl K) = s x :=
  (Classical.choose_spec (hΦ.eqv s hs)).1 x

theorem σOf_eqv {y : Cl K} {Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)}
    (hΦ : KummerTorsionEquivalence l y Φ) (s : GK K) (hs : ∀ x : Cl K, s x ∈ ConstantsAndKummerRootField p y ↔ x ∈ ConstantsAndKummerRootField p y) (χ : GK K → Cl K)
    (hχ : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ) :
    Φ (fun g => s (χ (s⁻¹ * g * s))) = B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} (σOf hΦ s hs) (Φ χ) :=
  (Classical.choose_spec (hΦ.eqv s hs)).2 χ hχ

theorem E1 (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) {b : K} {y : Cl K}
    (hY : IsKummerRootData p Q b y) (hl : 1 ≤ l) {ze : Cl K} (hze : IsPrimitiveRoot ze l)
    {Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)} (hΦ : KummerTorsionEquivalence l y Φ)
    (ka : GK K → ZMod l) (hka : ka ∈ ContinuousModLCharacterSet om io ep y ∅) (s : GK K)
    (hs1 : ∀ x ∈ kSet (K := K) p, s x = x) (hs : ∀ x : Cl K, s x ∈ ConstantsAndKummerRootField p y ↔ x ∈ ConstantsAndKummerRootField p y) :
    B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} (σOf hΦ s hs) (Φ (chK ze ka)) =
      (chi om io ep y s).val • Φ (chK ze ka) := by
  obtain ⟨m, hm, hQm⟩ := hY.m_ex
  have hur := isUnramifiedGeometricCharacter_chK om io ep y ze hze.pow_eq_one ka hka
  rw [← σOf_eqv hΦ s hs _ hur, ← Φ_pow hΦ _ hur]
  have e1 : (fun g => s (chK ze ka (s⁻¹ * g * s))) = fun g => chK ze ka (s⁻¹ * g * s) :=
    funext fun g => hs1 _ (chK_mem_kSet hl hze.pow_eq_one ka _)
  rw [e1]
  refine (hΦ.inj _ _ (isUnramifiedGeometricCharacter_conj hm hQm hY.hQ hY.hb hY.hy s _ hur) (isUnramifiedGeometricCharacter_pow₂ _ hur _)).2 fun g hg => ?_
  have h := hka.2.2.2.2 s⁻¹ g (inv_fix hs1) ((fixes_iff_mem_geometricGroupOfSubfield y g).2 hg)
  rw [inv_inv] at h
  have hc := chi_inv_mul om io hE m hm hQm hY.hQ hY.hb hY.hy s hs1
  have key : ka (s⁻¹ * g * s) = chi om io ep y s * ka g := by
    calc ka (s⁻¹ * g * s) = ka (s⁻¹ * g * s) * (chi om io ep y s⁻¹ * chi om io ep y s) := by
          rw [hc, mul_one]
      _ = (ka (s⁻¹ * g * s) * chi om io ep y s⁻¹) * chi om io ep y s := by ring
      _ = chi om io ep y s * ka g := by rw [h, mul_comm]
  unfold chK; rw [key, pow_val_mul hze.pow_eq_one]

theorem E2 (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    {ep : Cl K → AlgebraicClosure kk} (hE : IsConstantsRingBijection p kk (Cl K) ep) {b : K} {y : Cl K}
    (hY : IsKummerRootData p Q b y) (hl : 1 ≤ l) {ze : Cl K} (hze : IsPrimitiveRoot ze l)
    {Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)} (hΦ : KummerTorsionEquivalence l y Φ)
    (χ : GK K → Cl K) (hχ : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) χ)
    (hJ : ∀ s : GK K, (∀ x ∈ kSet (K := K) p, s x = x) →
      ∀ hs : (∀ x : Cl K, s x ∈ ConstantsAndKummerRootField p y ↔ x ∈ ConstantsAndKummerRootField p y),
      B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} (σOf hΦ s hs) (Φ χ) = (chi om io ep y s).val • Φ χ) :
    ∀ g h : GK K, (∀ x ∈ kSet (K := K) p, g x = x) → h ∈ GeometricGroupOfSubfield (ConstantsAndKummerRootField p y) →
      characterDiscreteLog p y ze χ (g * h * g⁻¹) * chi om io ep y g = characterDiscreteLog p y ze χ h := by
  obtain ⟨m, hm, hQm⟩ := hY.m_ex
  intro g h hg hh
  have hs := keeps_of hY g⁻¹
  have e := σOf_eqv hΦ g⁻¹ hs χ hχ
  rw [hJ g⁻¹ (inv_fix hg) hs, ← Φ_pow hΦ χ hχ] at e
  have hgeo' := geo_conj hm hQm hY.hQ hY.hb hY.hy g⁻¹ h hh
  rw [inv_inv] at hgeo'
  have h1 := (hΦ.inj _ _ (isUnramifiedGeometricCharacter_comp (g⁻¹ : GK K).toRingEquiv _ (isUnramifiedGeometricCharacter_conj hm hQm hY.hQ hY.hb hY.hy g⁻¹ χ hχ))
    (isUnramifiedGeometricCharacter_pow₂ χ hχ _)).1 e h hh
  have hroot : χ (g * h * g⁻¹) ^ l = 1 := hχ.2.1 _ hgeo'
  have hfix : g⁻¹ (χ (g * h * g⁻¹)) = χ (g * h * g⁻¹) := inv_fix hg _ (root_kSet hl hroot)
  simp only [inv_inv] at h1
  change g⁻¹ (χ (g * h * g⁻¹)) = χ h ^ (chi om io ep y g⁻¹).val at h1
  rw [hfix] at h1
  unfold characterDiscreteLog
  rw [if_pos hgeo', if_pos hh, h1]
  have ha : χ h = ze ^ (discreteLogRootOfUnity (l := l) ze (χ h)).val := (pow_discreteLogRootOfUnity hze (hχ.2.1 h hh)).symm
  set a : ZMod l := discreteLogRootOfUnity ze (χ h) with hadef
  rw [ha, ← pow_val_mul hze.pow_eq_one, discreteLogRootOfUnity_pow hze]
  have hc := chi_inv_mul om io hE m hm hQm hY.hQ hY.hb hY.hy g hg
  calc chi om io ep y g⁻¹ * a * chi om io ep y g
      = a * (chi om io ep y g⁻¹ * chi om io ep y g) := by ring
    _ = a := by rw [hc, mul_one]

theorem twistedConjugation_apply (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    (ep : Cl K → AlgebraicClosure kk) (y : Cl K) (ga : GK K) (ka : GK K → ZMod l) (h : GK K) :
    TwistedConjugationOperator om io ep y ga ka h = chi om io ep y ga * ka (ga * h * ga⁻¹) := by
  simp [TwistedConjugationOperator, LinearMap.funLeft_apply]

theorem E3 (om : TeichmullerMapData kk p) {Q : ℕ} (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l)
    {ep : Cl K → AlgebraicClosure kk} {b : K} {y : Cl K}
    (hY : IsKummerRootData p Q b y) (hl : 1 ≤ l) {ze : Cl K} (hze : IsPrimitiveRoot ze l)
    {Φ : (GK K → Cl K) → B.PicardZero (ClosureConstantField (K := K) p) (ConstantsAndKummerRootField p y)} (hΦ : KummerTorsionEquivalence l y Φ)
    (ka : GK K → ZMod l) (hka : ka ∈ ContinuousModLCharacterSet om io ep y ∅) (ga : GK K)
    (hga : ∀ x ∈ kSet (K := K) p, ga x = x ^ Q) (hs : ∀ x : Cl K, ga⁻¹ x ∈ ConstantsAndKummerRootField p y ↔ x ∈ ConstantsAndKummerRootField p y) :
    Φ (chK ze (TwistedConjugationOperator om io ep y ga ka)) =
      (chi om io ep y ga).val • Q • B.PicardZero.push B.placeDegreeAutInvariant_holds.{0} (σOf hΦ ga⁻¹ hs)
        (Φ (chK ze ka)) := by
  obtain ⟨m, hm, hQm⟩ := hY.m_ex
  have hur := isUnramifiedGeometricCharacter_chK om io ep y ze hze.pow_eq_one ka hka
  have hur1 := isUnramifiedGeometricCharacter_conj hm hQm hY.hQ hY.hb hY.hy ga⁻¹ _ hur
  have e1 : chK ze (TwistedConjugationOperator om io ep y ga ka) =
      fun h => chK ze ka (ga⁻¹⁻¹ * h * ga⁻¹) ^ (chi om io ep y ga).val := funext fun h => by
    unfold chK; rw [twistedConjugation_apply, pow_val_mul hze.pow_eq_one, inv_inv]
  rw [e1, Φ_pow hΦ _ hur1]
  congr 1
  have hgaQ : ∀ z ∈ kSet (K := K) p, (ga⁻¹ z) ^ Q = z := fun z hz => by
    have h1 := hga (ga⁻¹ z) ((kSet_map (ga⁻¹ : GK K).toRingEquiv z).2 hz)
    rw [← h1, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have e2 : (fun h => chK ze ka (ga⁻¹⁻¹ * h * ga⁻¹)) =
      fun h => (ga⁻¹ (chK ze ka (ga⁻¹⁻¹ * h * ga⁻¹))) ^ Q :=
    funext fun h => (hgaQ _ (chK_mem_kSet hl hze.pow_eq_one ka _)).symm
  have hU : IsUnramifiedGeometricCharacter l (ConstantsAndKummerRootField p y) (fun h => ga⁻¹ (chK ze ka (ga⁻¹⁻¹ * h * ga⁻¹))) :=
    isUnramifiedGeometricCharacter_comp (ga⁻¹ : GK K).toRingEquiv _ hur1
  rw [e2, Φ_pow hΦ _ hU, ← σOf_eqv hΦ ga⁻¹ hs _ hur]

end E

end KummerConstantField
end G
end PadicSections
