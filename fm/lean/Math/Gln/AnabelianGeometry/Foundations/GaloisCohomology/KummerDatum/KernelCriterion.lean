import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.KummerDatum.Construction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.CompatibleSystem
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CompatibleCharacters.SecondClause

noncomputable section

namespace PadicSections
namespace G

open KummerCharacterFamilies

theorem div_pow_eq_div_pow_mul_pow_sub (A l c v : ℕ) (hl : 0 < l) (hcv : c ≤ v) (hv : l ^ v ∣ A) :
    A / l ^ c = A / l ^ v * l ^ (v - c) := by
  obtain ⟨t, rfl⟩ := hv
  have e : l ^ v = l ^ c * l ^ (v - c) := by rw [← pow_add, Nat.add_sub_cancel' hcv]
  rw [Nat.mul_div_cancel_left _ (pow_pos hl v), e, mul_assoc,
    Nat.mul_div_cancel_left _ (pow_pos hl c), mul_comm]

theorem kummerClassVanishes_iff_primaryPartCharacterFamily_mem (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) (io : D.Om → HE.Cl K)
    (ch : ℕ → ℕ → D.Om → HE.GK K → HE.Cl K) (hKo : HE.EmbeddingWithCharacters p l D io ch) (m : ℕ) (x : D.Om)
    (hx : x ∈ D.Omm m) (hx0 : x ≠ 0) :
    HE.KummerClassVanishes p l D m x ↔ primaryPartCharacterFamily l D ch m x ∈ LocallyTorsionFamilies K p l := by
  have : CharP (HE.Cl K) p := HE.charP_algClosure_of_algebra (ka := ka) p
  have : CharP D.Om p := HE.charP_of_evaluation hp hR.1 hR.2.2.1
  have : Fact l.Prime := ⟨hl⟩
  have hO := hR.2.1
  have := (hO.2.2.2.2.2.2.2.1 m).1
  have hQ := KummerTwistRatio.hasCoprimeFieldSizes_of_charP p l hp hl hpl D hR
  have hUm : IsOpen ((D.Km m).fixingSubgroup : Set (HE.GK K)) :=
    IntermediateField.fixingSubgroup_isOpen _
  have hdv : ∀ b, 1 ≤ b → 0 < HE.Qb l D b - 1 ∧ l ^ b ∣ HE.Qb l D b - 1 :=
    fun b hb => prime_pow_dvd_Qb_sub_one p l D hp hl hpl hO b hb
  have hbar : ∀ g, g ∈ (D.Km m).fixingSubgroup → g ∈ HE.barPart (K := K) p ⊤ →
      g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup := fun g h1 h2 => ⟨h1, h2.2⟩
  constructor
  · intro hz
    refine ⟨1, le_rfl, _, hUm, one_mem _, fun b hb g hg hgb => ?_⟩
    have hgB := hbar g hg hgb
    have h1 := (kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m b hb x hx hx0 g hgB).1
      (hz g hgB b hb)
    rw [pow_one]
    show KummerCharacterFamilies.guard l (ch m b x g ^ lpE l D b) = 1
    rw [lpE, h1]; exact KummerTwistRatio.guard_one l
  · rintro ⟨n, hn, U, hU, h1U, hf⟩
    obtain ⟨E, hEfin, hEU⟩ := (krullTopology_mem_nhds_one_iff K (HE.Cl K) U).1 (hU.mem_nhds h1U)
    let U' : Subgroup (HE.GK K) := E.fixingSubgroup ⊓ (D.Km m).fixingSubgroup
    have hU' : IsOpen (U' : Set (HE.GK K)) := E.fixingSubgroup_isOpen.inter hUm
    have hgl : ∀ b, 1 ≤ b → ∀ g, g ∈ HE.barPart (K := K) p (D.Km m).fixingSubgroup →
        g ∈ HE.GLa l D m b := fun b hb g hg => mem_levelGroup_of_mem_barPart p l D hp hl hpl m b hb g hg
    have hhL : ∀ b, x ∈ HE.LevelCompositumField l D m b := fun b => (le_sup_left : D.Omm m ≤ HE.LevelCompositumField l D m b) hx
    have hchF := fun b (hb : 1 ≤ b) => hKo.2.1 m b hb x (hhL b) hx0
    have hXi : IsCompatibleGeometricCharSystem p l (D.Km m).fixingSubgroup (LevelPowerExponents.xi l D ch m x) := by
      intro c
      refine ⟨?_, ?_, ?_⟩
      · intro g hg hgb g' hg' hgb'
        simp only [LevelPowerExponents.xi]
        rw [(hchF (c + 1) (by omega)).1 g (hgl _ (by omega) g (hbar g hg hgb)) g'
          (hgl _ (by omega) g' (hbar g' hg' hgb')), mul_pow]
      · intro g hg hgb
        have hgB := hbar g hg hgb
        refine ⟨?_, ?_⟩
        · simp only [LevelPowerExponents.xi]
          rw [← pow_mul, Nat.div_mul_cancel (dvd_trans (pow_dvd_pow l (Nat.le_succ c))
            (hdv (c + 1) (by omega)).2)]
          exact (hchF (c + 1) (by omega)).2.2.1 g (hgl _ (by omega) g hgB)
        · simp only [LevelPowerExponents.xi]
          rw [← pow_mul, LevelPowerExponents.divMulL _ l c hl.pos (dvd_trans (pow_dvd_pow l (Nat.le_succ (c + 1)))
            (hdv (c + 1 + 1) (by omega)).2),
            LevelPowerExponents.levPow hp hl hpl hO hKo (b := c + 1) (b' := c + 1 + 1) (by omega) (by omega)
              hx hx0 hgB (dvd_trans (pow_dvd_pow l (Nat.le_succ c)) (hdv (c + 1) (by omega)).2)]
      · obtain ⟨N, hN, hN1⟩ := (hchF (c + 1) (by omega)).2.1
        refine ⟨N, hN.2.1, fun g hgN _ _ => ?_⟩
        simp only [LevelPowerExponents.xi]
        rw [hN1 g hgN, one_pow]
    obtain ⟨a, n', hn'l, hneq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) l hl.ne_one
    have htriv : ∀ c, ∀ g ∈ U', g ∈ HE.barPart (K := K) p ⊤ → LevelPowerExponents.xi l D ch m x c g = 1 := by
      intro c g hg hgb
      have hgU : g ∈ U := hEU hg.1
      have hgB := hbar g hg.2 hgb
      set b' := c + a + 1 with hb'
      have hdb := hdv b' (by omega)
      set v' := padicValNat l (HE.Qb l D b' - 1) with hv'
      have hbv : b' ≤ v' := (padicValNat_dvd_iff_le hdb.1.ne').1 hdb.2
      have hpv : l ^ v' ∣ HE.Qb l D b' - 1 := pow_padicValNat_dvd
      simp only [LevelPowerExponents.xi]
      rw [LevelPowerExponents.levPow hp hl hpl hO hKo (b := c + 1) (b' := b') (by omega) (by omega) hx hx0 hgB
        (dvd_trans (pow_dvd_pow l (Nat.le_succ c)) (hdv (c + 1) (by omega)).2),
        div_pow_eq_div_pow_mul_pow_sub _ l c v' hl.pos (by omega) hpv, pow_mul]
      obtain ⟨V0, Vl, Vv⟩ := KummerTwistRatio.primaryPartCharacterFamily_val p l hl D hKo hQ (by omega : 1 ≤ b') (hhL b') hx0
        (hgl b' (by omega) g hgB)
      have hVn : (ch m b' x g ^ lpE l D b') ^ n = 1 := by
        have h := hf b' (by omega) g hgU hgb
        have h' := congrArg (fun z : LR K l => ((z : (HE.Cl K)ˣ) : HE.Cl K)) h
        simp only [SubmonoidClass.coe_pow, Units.val_pow_eq_pow_val, Vv] at h'
        simpa using h'
      set V := ch m b' x g ^ lpE l D b'
      have hW : V ^ (l ^ a) = 1 := by
        have hcop : Nat.Coprime n' (l ^ v') :=
          Nat.Coprime.pow_right _ ((Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).2 hn'l)))
        have h2 : (V ^ (l ^ a)) ^ n' = 1 := by rw [← pow_mul, ← hneq]; exact hVn
        have h3 : (V ^ (l ^ a)) ^ (l ^ v') = 1 := by rw [← pow_mul, mul_comm, pow_mul, Vl, one_pow]
        have := pow_gcd_eq_one.2 ⟨h2, h3⟩
        rwa [hcop, pow_one] at this
      have e : l ^ (v' - c) = l ^ a * l ^ (v' - c - a) := by rw [← pow_add]; congr 1; omega
      rw [e, pow_mul]
      show (V ^ (l ^ a)) ^ _ = 1
      rw [hW, one_pow]
    have hall := charSystemRestrictionInjective_holds p l hl K (D.Km m).fixingSubgroup U' hU' inf_le_right _ hXi htriv
    intro g hg b hb
    refine (kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m b hb x hx hx0 g hg).2 ?_
    have hbv : b ≤ padicValNat l (HE.Qb l D b - 1) :=
      (padicValNat_dvd_iff_le (hdv b hb).1.ne').1 (hdv b hb).2
    have hv : l ^ (padicValNat l (HE.Qb l D b - 1)) ∣ HE.Qb l D b - 1 := pow_padicValNat_dvd
    rw [LevelPowerExponents.levPow hp hl hpl hO hKo hb (b' := padicValNat l (HE.Qb l D b - 1) + 1) (by omega)
      hx hx0 hg hv]
    exact hall _ g hg.1 ⟨Subgroup.mem_top g, hg.2⟩

end G
end PadicSections
