import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.Statement
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.InertiaFixesConstants
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.CharacterPowers
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.LevelDivisibility
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaKummerVanishing.CoefficientLevel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section

namespace PadicSections
namespace G

open HE

theorem inertiaKummerVanishing_of_sylow_parts (hS1 : ProLPartModOpenSubgroup) (hS2 : InertialMemSylowClosure) (hS3 : CharacterTrivialOfConstantValue) :
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D → ∀ io ch, HE.EmbeddingWithCharacters p l D io ch →
    ∀ m, ∀ t ∈ D.Omm m, t ∉ HE.algebraicConstants p D → ∀ e1 MD, HE.IsCorrespondenceDatum p l D io ch t m e1 MD →
    (∀ (r : ℕ) [Fact r.Prime], r ≠ p → PowerConjugateInInertia p (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → ProPrimeFixesAtMostOnePlace (RatFunc (ZMod p)) r) →
    (∀ r : ℕ, r.Prime → r ≠ p → CentralizerFixesFixedPlaces (RatFunc (ZMod p)) r) →
    ProLInertiaInProcyclicClosure (K := K) p l → KummerClassZeroOfUnramified p l D →
    (∀ s : ValuationSubring (Cl K), s ≠ ⊤ → ∃ ta, IsInertiaSylowGenerator l D m s ta) →
    (∀ s ta, IsInertiaSylowGenerator l D m s ta →
      ((∀ x ∈ CorrespondenceFibre₂ (PartnerPairLimitSetLevelZero p D e1 t m) ta, x = 1) ∧
        ∀ m' b e, m ≤ m' → 1 ≤ b → ta ^ e ∈ GLa l D m' b →
          ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ LevelConstants p l D m' b ∧ Q.coeff n ∈ LevelConstants p l D m' b) →
            P.eval t ≠ 0 → Q.eval t ≠ 0 → COneLPart l (ch m' b (P.eval t / Q.eval t) (ta ^ e)) 1) ∨
      ∃ W, CServes p l D e1 t m ta W) →
    (∀ m', m ≤ m' → ∀ P Q : Polynomial D.Om, (∀ n, P.coeff n ∈ algebraicConstants p D ∧ Q.coeff n ∈ algebraicConstants p D) →
      P.eval t ≠ 0 → Q.eval t ≠ 0 → P.eval t / Q.eval t ∈ D.Omm m' →
      (∀ s ta W, IsInertiaSylowGenerator l D m s ta → CServes p l D e1 t m ta W → ∃ c, CValAt p D e1 W P Q c) →
      KummerClassVanishes p l D m' (P.eval t / Q.eval t)) := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKO m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3
    hSyl hD m' hmm' P Q hPQ hP0 hQ0 hhm hserve
  have hp : p.Prime := Fact.out
  have h0 : P.eval t / Q.eval t ≠ 0 := div_ne_zero hP0 hQ0
  have : CharP D.Om p := (CharP.charP_iff_prime_eq_zero hp).2 (datum_natCast_char_eq_zero (ka := ka) D hR)
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (Cl K) p := charP_of_injective_algebraMap (algebraMap K (Cl K)).injective p
  have hO : OmAx l D := hR.2.1
  apply hK3 m' _ hhm h0
  intro s y hy hys
  apply kummer_map_kills_of_trivial_lPart p l hp hl hpl ka K hK D hR io ch hKO m' _ hhm h0 y hy
  intro b' hb'
  have hL : ∀ a c, m' ≤ a → P.eval t / Q.eval t ∈ LevelCompositumField l D a c := fun a c ha =>
    (le_sup_left : D.Omm a ≤ LevelCompositumField l D a c) (hO.2.1 ha hhm)
  have hone : ∀ a c, m' ≤ a → 1 ≤ c → ch a c (P.eval t / Q.eval t) 1 = 1 := fun a c ha hc =>
    levelCharacter_one p l D io ch hp hl hpl hO hKO hc (hL a c ha) h0
  by_cases hs : s = ⊤
  · subst hs
    rw [eq_one_of_inertAt_top hys, hone m' b' le_rfl hb']
    exact ⟨1, Nat.coprime_one_left l, by simp⟩
  obtain ⟨ta0, hta0⟩ := hSyl s hs
  obtain ⟨m'', hm'm'', hcoef⟩ := exists_level_forall_coeff_mem l D hO m' P Q
  set e0 := (Module.finrank K (D.Km m'')).factorial with hyp386
  have he0 : e0 ≠ 0 := Nat.factorial_ne_zero _
  obtain ⟨b'', hb'b'', hdiv⟩ := exists_level_pow_dvd_card_sub_one_div p l D hp hl hpl hO b' hb' (padicValNat l (e0 * e0))
  have hb'' : 1 ≤ b'' := le_trans hb' hb'b''
  set h := P.eval t / Q.eval t with hdef
  have hyG : y ∈ GLa l D m' b'' := mem_levelGroup_of_mem_barPart p l D hp hl hpl m' b'' hb'' y hy
  have hlev1 := hKO.2.2.2.2.1 m' b' m' b'' hb' le_rfl hb'b'' h (hL m' b' le_rfl) h0 y hyG
  rw [← hlev1]
  apply trivial_lPart_pow_of_padicValNat_dvd hl (e0 * e0) _ (mul_ne_zero he0 he0) _ hdiv
  have hyp521 := pow_mem_geometric_subgroup_level p l D hO hy m''
  have hy0G : y ^ e0 ∈ GLa l D m'' b'' := mem_levelGroup_of_mem_barPart p l D hp hl hpl m'' b'' hb'' _ hyp521
  have hy0s : InertAt (y ^ e0) s := absGaloisInertiaSubgroup_pow hys e0
  have hQPositive := (prime_pow_dvd_Qb_sub_one p l D hp hl hpl hO b'' hb'').1
  have hζ0 : ch m'' b'' h (y ^ e0) = ch m' b'' h y ^ e0 := by
    have h1 := hKO.2.2.2.2.1 m' b'' m'' b'' hb'' hm'm'' le_rfl h (hL m' b'' le_rfl) h0 _ hy0G
    rw [Nat.div_self hQPositive, pow_one] at h1
    rw [h1, levelCharacter_pow p l D io ch hKO hb'' (hL m' b'' le_rfl) h0 (hone m' b'' le_rfl hb'') hyG]
  obtain ⟨N, hNo, hNt⟩ := (hKO.2.1 m'' b'' hb'' h (hL m'' b'' hm'm'') h0).2.1
  obtain ⟨z, hzc, hzl, k, hk, hkz⟩ := hS1 K l hl (y ^ e0) N hNo.2.1
  have hzbar := geometricFixingSubgroup_closure p (D.Km m'') hyp521 hzc
  have hzs : InertAt z s := absGaloisInertiaSubgroup_closure hy0s hzc
  have hzG : z ∈ GLa l D m'' b'' := mem_levelGroup_of_mem_barPart p l D hp hl hpl m'' b'' hb'' z hzbar
  have hzKm : z ∈ (D.Km m).fixingSubgroup :=
    IntermediateField.fixingSubgroup_antitone (hO.2.2.2.2.2.2.1 (le_trans hmm' hm'm'')) hzbar.1
  obtain ⟨ta, hta, hzta⟩ := hS2 K l D m s ta0 hta0 z hzKm hzs hzl
  obtain ⟨j, hj⟩ := exists_inv_mul_zpow_mem_of_mem_closure hzta N hNo.2.1
  have hNle := hNo.1
  have hLh := hL m'' b'' hm'm''
  have h1'' := hone m'' b'' hm'm'' hb''
  have hchz : ch m'' b'' h z = ch m'' b'' h (y ^ e0) ^ k := by
    have hy0k : (y ^ e0) ^ k ∈ GLa l D m'' b'' := (GLa l D m'' b'').pow_mem hy0G k
    calc ch m'' b'' h z = ch m'' b'' h ((y ^ e0) ^ k * (((y ^ e0) ^ k)⁻¹ * z)) := by
          rw [mul_inv_cancel_left]
      _ = ch m'' b'' h ((y ^ e0) ^ k) * ch m'' b'' h (((y ^ e0) ^ k)⁻¹ * z) :=
          levelCharacter_mul₂ p l D io ch hKO hb'' hLh h0 hy0k (hNle hkz)
      _ = ch m'' b'' h (y ^ e0) ^ k := by
          rw [hNt _ hkz, mul_one, levelCharacter_pow p l D io ch hKO hb'' hLh h0 h1'' hy0G]
  have htajG : ta ^ j ∈ GLa l D m'' b'' := by
    have : ta ^ j = z * (z⁻¹ * ta ^ j) := by rw [mul_inv_cancel_left]
    rw [this]; exact (GLa l D m'' b'').mul_mem hzG (hNle hj)
  have hchta : ch m'' b'' h (ta ^ j) = ch m'' b'' h z := by
    calc ch m'' b'' h (ta ^ j) = ch m'' b'' h (z * (z⁻¹ * ta ^ j)) := by rw [mul_inv_cancel_left]
      _ = ch m'' b'' h z * ch m'' b'' h (z⁻¹ * ta ^ j) :=
          levelCharacter_mul₂ p l D io ch hKO hb'' hLh h0 hzG (hNle hj)
      _ = ch m'' b'' h z := by rw [hNt _ hj, mul_one]
  have htae : ta ^ e0 ∈ GLa l D m'' b'' := inertial_pow_factorial_mem_level p l hp hl hpl D hO hta.2.1 m'' b'' hb''
  have hcoefLa : ∀ n, P.coeff n ∈ LevelConstants p l D m'' b'' ∧ Q.coeff n ∈ LevelConstants p l D m'' b'' := fun n =>
    ⟨⟨(le_sup_left : D.Omm m'' ≤ LevelCompositumField l D m'' b'') (hcoef n).1, (hPQ n).1⟩,
     ⟨(le_sup_left : D.Omm m'' ≤ LevelCompositumField l D m'' b'') (hcoef n).2, (hPQ n).2⟩⟩
  have hω : COneLPart l (ch m'' b'' h (ta ^ e0)) 1 := by
    rcases hD s ta hta with ⟨_, hin⟩ | ⟨W, hW⟩
    · exact hin m'' b'' e0 (le_trans hmm' hm'm'') hb'' htae P Q hcoefLa hP0 hQ0
    · obtain ⟨c, hc⟩ := hserve s ta W hta hW
      have := hS3 p l hl hpl ka K hK D hR io ch hKO m t ht htc e1 MD hC hN1 hN2 hNc hN4 hK3
        s ta W hta hW m'' b'' (le_trans hmm' hm'm'') hb'' htae P Q hcoefLa hP0 hQ0 c hc
      rw [this]
      exact ⟨1, Nat.coprime_one_left l, by simp⟩
  have hpow : (ta ^ e0) ^ j = (ta ^ j) ^ e0 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hfin : ch m' b'' h y ^ (e0 * e0 * k) = ch m'' b'' h (ta ^ e0) ^ j := by
    rw [← levelCharacter_zpow p l D io ch hKO hb'' hLh h0 h1'' htae, hpow,
      levelCharacter_pow p l D io ch hKO hb'' hLh h0 h1'' htajG, hchta, hchz, hζ0, ← pow_mul, ← pow_mul]
    congr 1; ring
  apply trivial_lPart_of_pow_mul_coprime l (e0 * e0) k hk
  rw [hfin]
  exact trivial_lPart_zpow l hω j

end G
end PadicSections

end
