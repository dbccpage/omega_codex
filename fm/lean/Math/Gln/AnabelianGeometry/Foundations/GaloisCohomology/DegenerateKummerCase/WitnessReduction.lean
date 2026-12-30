import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.CommutatorStatements
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main02
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G

theorem mem_adjRoots_fixing_of_fixes_roots {K : Type} [Field K] (l b : ℕ) (g : HE.GK K)
    (hg : ∀ y : HE.Cl K, y ^ (l ^ b) = 1 → g y = y) :
    g ∈ (HE.adjRoots (K := K) l b).fixingSubgroup := by
  have hz : Subgroup.zpowers g ≤ (HE.adjRoots (K := K) l b).fixingSubgroup := by
    rw [← IntermediateField.le_iff_le]
    unfold HE.adjRoots
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro h hh
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hh
    clear hh
    have hgx : g x = x := hg x hx
    have hinv : g⁻¹ x = x := by
      conv_lhs => rw [← hgx]
      exact AlgEquiv.symm_apply_apply g x
    induction k using Int.induction_on with
    | zero => rfl
    | succ k ih => rw [zpow_add_one, AlgEquiv.mul_apply, hgx, ih]
    | pred k ih => rw [zpow_sub_one, AlgEquiv.mul_apply, hinv, ih]
  exact hz (Subgroup.mem_zpowers g)

theorem pow_apply_root_of_unity_eq_pow_pow {K : Type} [Field K] (p N : ℕ) (ph : HE.GK K)
    (hact : ∀ (ω : HE.Cl K) (M : ℕ), 0 < M → Nat.Coprime M p → ω ^ M = 1 → ph ω = ω ^ N)
    (k : ℕ) : ∀ (ω : HE.Cl K) (M : ℕ), 0 < M → Nat.Coprime M p → ω ^ M = 1 →
      (ph ^ k) ω = ω ^ (N ^ k) := by
  induction k with
  | zero => intro ω _ _ _ _; simp
  | succ k ih =>
    intro ω M hM hc hω
    have hω' : (ω ^ N) ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω, one_pow]
    rw [pow_succ, AlgEquiv.mul_apply, hact ω M hM hc hω, ih _ M hM hc hω', ← pow_mul, pow_succ']

theorem apply_mem_kSet {K : Type} [Field K] (p : ℕ) (g : HE.GK K) (y : HE.Cl K)
    (hy : y ∈ HE.kSet (K := K) p) : g y ∈ HE.kSet (K := K) p := by
  obtain ⟨n, hn, h⟩ := hy
  exact ⟨n, hn, by rw [← map_pow, h]⟩

theorem root_of_unity_pow_mem_algebraicConstants {K : Type} [Field K] (p l : ℕ) (D : HE.Datum K) (hp : p.Prime)
    (hl : l.Prime) (hpl : p ≠ l) (io : D.Om → HE.Cl K) (hio : HE.IsEquivariantConstantEmbedding p D io) (ζ : D.Om)
    (hζ : ζ ^ l = 1) : ∀ k, ζ ^ k ∈ HE.algebraicConstants p D ∧ io (ζ ^ k) = io ζ ^ k := by
  have hcop : Nat.Coprime p l := (Nat.coprime_primes hp hl).2 hpl
  have hmod : p ^ (l - 1) % l = 1 := by
    have h1 := Nat.ModEq.pow_totient hcop
    rw [Nat.totient_prime hl] at h1
    rw [h1]
    exact Nat.mod_eq_of_lt hl.one_lt
  have hl1 : 1 ≤ l - 1 := by have := hl.two_le; omega
  have hmem : ∀ k, ζ ^ k ∈ HE.algebraicConstants p D := by
    intro k
    refine ⟨l - 1, hl1, ?_⟩
    rw [← pow_mul, mul_comm, pow_mul]
    congr 1
    rw [← Nat.div_add_mod (p ^ (l - 1)) l, hmod, pow_add, pow_mul, hζ, one_pow, one_mul, pow_one]
  have hz1 : ζ ∈ HE.algebraicConstants p D := by simpa using hmem 1
  intro k
  refine ⟨hmem k, ?_⟩
  induction k with
  | zero => simpa using hio.2.2.1
  | succ k ih =>
    rw [pow_succ, (hio.2.2.2.1 _ (hmem k) _ hz1).2, ih, pow_succ]

theorem commutatorOffKummerKernel_of_frobenius_of_lte (hC1 : ExistsFrobeniusOnRootsOfUnity) (hC2 : LiftingTheExponentStep) (hC3 : KummerCharacterOnCommutator) :
    CommutatorOffKummerKernel := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m m' hmm h hh w hw hw0 ζ hζ hhw
  have hClp : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have hOmp : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have : Fact l.Prime := ⟨hl⟩
  have hOm : HE.OmAx l D := hR.2.1
  obtain ⟨ph, hph, n, hn, hact⟩ := hC1 p l hp hl hpl ka K hK D hR io ch hKo m'
  obtain ⟨z, hz0, hz⟩ := hOm.2.2.2.2.2.2.2.2.2
  have hzm : z ∈ D.Km m' := (hOm.2.2.2.2.2.2.1 : Monotone D.Km) (Nat.zero_le m') hz0
  have hmodulusPos : 0 < (if l = 2 then 4 else l) := by
    split_ifs
    · norm_num
    · exact hl.pos
  have hmodulusCoprime : Nat.Coprime (if l = 2 then 4 else l) p := by
    split_ifs with hl2
    · subst hl2
      have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hpl)
      exact Nat.Coprime.pow_left 2 h2
    · exact (Nat.coprime_primes hl hp).2 (Ne.symm hpl)
  have hphz : ph z = z := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hph z hzm
  have hzp : z ^ (p ^ n) = z := by
    rw [← hact z _ hmodulusPos hmodulusCoprime hz.pow_eq_one]; exact hphz
  have hx2 : 2 ≤ p ^ n := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hzx : z ^ (p ^ n - 1) = 1 := by
    have hz0' : z ≠ 0 := hz.ne_zero hmodulusPos.ne'
    have h1 : z ^ (p ^ n - 1) * z = 1 * z := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul]; exact hzp
    exact mul_right_cancel₀ hz0' h1
  have hyp203 := hz.dvd_of_pow_eq_one _ hzx
  have hlte := hC2 l (p ^ n) hl hx2 hyp203
  have hb : 1 ≤ padicValNat l (p ^ n - 1) + 1 := by omega
  have hxl : 1 < (p ^ n) ^ l := Nat.one_lt_pow hl.ne_zero (by omega)
  have hxl1 : (p ^ n) ^ l - 1 ≠ 0 := by omega
  have hlbdvd : l ^ (padicValNat l (p ^ n - 1) + 1) ∣ (p ^ n) ^ l - 1 := by
    rw [← hlte]; exact pow_padicValNat_dvd
  have hγact := pow_apply_root_of_unity_eq_pow_pow p (p ^ n) ph hact l
  have hγK : ph ^ l ∈ (D.Km m').fixingSubgroup := Subgroup.pow_mem _ hph l
  have hγG : ph ^ l ∈ HE.GLa l D m' (padicValNat l (p ^ n - 1) + 1) := by
    unfold HE.GLa
    rw [IntermediateField.fixingSubgroup_sup]
    refine ⟨hγK, mem_adjRoots_fixing_of_fixes_roots l _ _ fun y hy => ?_⟩
    rw [hγact y _ (pow_pos hl.pos _)
      (Nat.Coprime.pow_left _ ((Nat.coprime_primes hl hp).2 (Ne.symm hpl))) hy]
    obtain ⟨k, hk⟩ := hlbdvd
    rw [show (p ^ n) ^ l = ((p ^ n) ^ l - 1) + 1 by omega, pow_succ, hk, pow_mul, hy, one_pow,
      one_mul]
  obtain ⟨hQPositive, hQdvd⟩ := prime_pow_dvd_Qb_sub_one p l D hp hl hpl hOm _ hb
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (io ζ) hQPositive
  have hchv := hC3 p l hp hl hpl ka K hK D hR io ch hKo m m' _ hmm hb h hh w hw hw0 ζ hζ hhw
    (ph ^ l) hγG v hv
  refine ⟨ph ^ l, hγK, fun hKK => ?_⟩
  have hNorm : (D.Km m').fixingSubgroup.Normal := by
    have : Normal K (D.Km m') := (hOm.2.2.2.2.2.2.2.1 m').2.to_normal
    rw [← IntermediateField.restrictNormalHom_ker]
    exact MonoidHom.normal_ker _
  have hcK : h⁻¹ * ph ^ l * h * (ph ^ l)⁻¹ ∈ (D.Km m').fixingSubgroup := by
    have h1 := hNorm.conj_mem _ hγK h⁻¹
    rw [inv_inv] at h1
    exact Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ hγK)
  have hhy : ∀ y ∈ HE.kSet (K := K) p, h y = y := hh.2
  have hhinv : ∀ y ∈ HE.kSet (K := K) p, h⁻¹ y = y := fun y hy => by
    conv_lhs => rw [← hhy y hy]
    exact AlgEquiv.symm_apply_apply h y
  have hck : ∀ y ∈ HE.kSet (K := K) p, (h⁻¹ * ph ^ l * h * (ph ^ l)⁻¹) y = y := by
    intro y hy
    simp only [AlgEquiv.mul_apply]
    have hy1 : (ph ^ l)⁻¹ y ∈ HE.kSet (K := K) p := apply_mem_kSet p _ y hy
    rw [hhy _ hy1, show (ph ^ l) ((ph ^ l)⁻¹ y) = y from AlgEquiv.apply_symm_apply _ y]
    exact hhinv y hy
  have hcore := (kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m' _ hb w hw hw0 _
    ⟨hcK, hck⟩).1 ((kummerKerAtLevel_iff p l D m' w _).1 hKK _ hb)
  rw [hchv] at hcore
  have hz1 : ζ ∈ HE.algebraicConstants p D := by
    simpa using (root_of_unity_pow_mem_algebraicConstants p l D hp hl hpl io hKo.1 ζ hζ.pow_eq_one 1).1
  have hio1 := (root_of_unity_pow_mem_algebraicConstants p l D hp hl hpl io hKo.1 ζ hζ.pow_eq_one l).2
  have hiol : io ζ ^ l = 1 := by rw [← hio1, hζ.pow_eq_one, hKo.1.2.2.1]
  have hvM : v ^ (l * (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1)) = 1 := by
    rw [mul_comm, pow_mul, hv, hiol]
  have hv0 : v ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.mul_ne_zero hl.ne_zero hQPositive.ne')] at hvM
    exact zero_ne_one hvM
  have hpQ : p ∣ HE.Qb l D (padicValNat l (p ^ n - 1) + 1) := by
    have := finite_rootsField_of_one_le p l D hp hl hpl _ hb
    have : Fintype (HE.rootsField D.Om l (padicValNat l (p ^ n - 1) + 1)) := Fintype.ofFinite _
    have h0 := FiniteField.cast_card_eq_zero (K := HE.rootsField D.Om l (padicValNat l (p ^ n - 1) + 1))
    have h1 : ((Fintype.card (HE.rootsField D.Om l (padicValNat l (p ^ n - 1) + 1)) : ℕ) : D.Om) = 0 := by
      have h2 := congrArg (HE.rootsField D.Om l (padicValNat l (p ^ n - 1) + 1)).subtype h0
      rw [map_natCast, map_zero] at h2
      exact h2
    unfold HE.Qb
    rw [Nat.card_eq_fintype_card]
    exact (CharP.cast_eq_zero_iff D.Om p _).1 h1
  have hQcop : Nat.Coprime (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1) p := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have h1 := Nat.dvd_sub hpQ hd
    rw [Nat.sub_sub_self (by omega)] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.1 h1)
  have hMcop : Nat.Coprime (l * (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1)) p :=
    Nat.Coprime.mul_left ((Nat.coprime_primes hl hp).2 (Ne.symm hpl)) hQcop
  have hγv := hγact v _ (Nat.mul_pos hl.pos hQPositive) hMcop hvM
  rw [hγv] at hcore
  have hQeq := Nat.mul_div_cancel' (pow_padicValNat_dvd (p := l)
    (n := HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1))
  have hy1 : (v ^ ((HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1) /
      l ^ padicValNat l (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1))) ^ ((p ^ n) ^ l - 1) = 1 := by
    have h1 : v ^ ((p ^ n) ^ l) / v = v ^ ((p ^ n) ^ l - 1) := by
      rw [pow_sub₀ _ hv0 (by omega), pow_one, div_eq_mul_inv]
    rw [h1, ← pow_mul, mul_comm, pow_mul] at hcore
    exact hcore
  have hy2 : (v ^ ((HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1) /
      l ^ padicValNat l (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1))) ^
      (l ^ (padicValNat l (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1) + 1)) = 1 := by
    rw [← pow_mul, pow_succ, ← mul_assoc, mul_comm _ (l ^ _), hQeq, pow_mul, hv, hiol]
  have hg := (pow_gcd_eq_one).2 ⟨hy2, hy1⟩
  obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hl).1 (Nat.gcd_dvd_left
    (l ^ (padicValNat l (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1) + 1)) ((p ^ n) ^ l - 1))
  have hkV : k ≤ padicValNat l (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1) := by
    by_contra hkV
    have hk' : k = padicValNat l (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1) + 1 := by omega
    have hd : l ^ (padicValNat l (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1) + 1) ∣
        (p ^ n) ^ l - 1 := by
      rw [← hk', ← hkeq]; exact Nat.gcd_dvd_right _ _
    have h1 := (padicValNat_dvd_iff_le hxl1).1 hd
    have h2 := (padicValNat_dvd_iff_le hQPositive.ne').1 hQdvd
    omega
  rw [hkeq] at hg
  have hyV : (v ^ ((HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1) /
      l ^ padicValNat l (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1))) ^
      (l ^ padicValNat l (HE.Qb l D (padicValNat l (p ^ n - 1) + 1) - 1)) = 1 := by
    have key : ∀ (y : HE.Cl K) (k V : ℕ), y ^ (l ^ k) = 1 → k ≤ V → y ^ (l ^ V) = 1 := by
      intro y k V hy hkV
      rw [show l ^ V = l ^ k * l ^ (V - k) by rw [← pow_add, Nat.add_sub_cancel' hkV], pow_mul,
        hy, one_pow]
    exact key _ k _ hg hkV
  rw [← pow_mul, mul_comm, hQeq, hv] at hyV
  have h1mem : (1 : D.Om) ∈ HE.algebraicConstants p D := ⟨1, le_rfl, one_pow _⟩
  have hζ1 : ζ = 1 := hKo.1.1 hz1 h1mem (by rw [hyV, hKo.1.2.2.1])
  exact hζ.ne_one hl.one_lt hζ1

end G
end PadicSections
