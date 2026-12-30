import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.CompatibleSystem

noncomputable section

namespace PadicSections
namespace G

open HE

theorem KummerCompatibleSystemReduction.main (hK3 : EquivariantCharSystemTrivial) (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (hK : B.IsFunField ka K) (D : Datum K) (hR : DensityEvaluationRootConditions p l D) (io : D.Om → Cl K)
    (ch : ℕ → ℕ → D.Om → GK K → Cl K) (hKo : EmbeddingWithCharacters p l D io ch) : KummerClassZeroOfUnramified p l D := by
  intro m' h hh h0 hin
  have : CharP (Cl K) p := charP_algClosure_of_algebra₂ p ka
  have : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  have : Fact l.Prime := ⟨hl⟩
  have hO := hR.2.1
  have := (hO.2.2.2.2.2.2.2.1 m').1
  have hU : IsOpen ((D.Km m').fixingSubgroup : Set (GK K)) :=
    IntermediateField.fixingSubgroup_isOpen _
  have hbar : ∀ g, g ∈ (D.Km m').fixingSubgroup → g ∈ barPart (K := K) p ⊤ →
      g ∈ barPart (K := K) p (D.Km m').fixingSubgroup := fun g h1 h2 => ⟨h1, h2.2⟩
  have hdv : ∀ b, 1 ≤ b → 0 < Qb l D b - 1 ∧ l ^ b ∣ Qb l D b - 1 :=
    fun b hb => prime_pow_dvd_Qb_sub_one p l D hp hl hpl hO b hb
  have hgl : ∀ b, 1 ≤ b → ∀ g, g ∈ barPart (K := K) p (D.Km m').fixingSubgroup → g ∈ GLa l D m' b :=
    fun b hb g hg => mem_levelGroup_of_mem_barPart p l D hp hl hpl m' b hb g hg
  have hhL : ∀ b, h ∈ LevelCompositumField l D m' b := fun b => (le_sup_left : D.Omm m' ≤ LevelCompositumField l D m' b) hh
  have hchF := fun b (hb : 1 ≤ b) => hKo.2.1 m' b hb h (hhL b) h0
  have hXi : IsCompatibleGeometricCharSystem p l (D.Km m').fixingSubgroup (LevelPowerExponents.xi l D ch m' h) := by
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
        rw [← pow_mul, LevelPowerExponents.divMulL _ l c hl.pos (dvd_trans (pow_dvd_pow l (Nat.le_succ (c + 1))) (hdv (c + 1 + 1) (by omega)).2),
          LevelPowerExponents.levPow hp hl hpl hO hKo (b := c + 1) (b' := c + 1 + 1) (by omega) (by omega)
            hh h0 hgB (dvd_trans (pow_dvd_pow l (Nat.le_succ c)) (hdv (c + 1) (by omega)).2)]
    · obtain ⟨N, hN, hN1⟩ := (hchF (c + 1) (by omega)).2.1
      refine ⟨N, hN.2.1, fun g hgN _ _ => ?_⟩
      simp only [LevelPowerExponents.xi]
      rw [hN1 g hgN, one_pow]
  have heqv : ∀ c, ∀ s ∈ (D.Km m').fixingSubgroup, ∀ g ∈ (D.Km m').fixingSubgroup,
      g ∈ barPart (K := K) p ⊤ →
      LevelPowerExponents.xi l D ch m' h c (s * g * s⁻¹) = s (LevelPowerExponents.xi l D ch m' h c g) := by
    intro c s hs g hg hgb
    simp only [LevelPowerExponents.xi]
    have e := hKo.2.2.2.1 m' (c + 1) (by omega) h (hhL _) h0 s g (hgl _ (by omega) g (hbar g hg hgb))
    rw [hO.2.2.2.2.2.2.2.2.1 m' s hs h hh] at e
    rw [e, map_pow]
  have hinert : ∀ c, ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ g ∈ (D.Km m').fixingSubgroup,
      g ∈ barPart (K := K) p ⊤ → InertAt g w → LevelPowerExponents.xi l D ch m' h c g = 1 := by
    intro c w _ g hg hgb hI
    have hgB := hbar g hg hgb
    have hk := hin w g hgB hI
    have h1 := (kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m' (c + 1) (by omega) h hh h0 g
      hgB).1 (hk (c + 1) (by omega))
    simp only [LevelPowerExponents.xi]
    have hv : l ^ (padicValNat l (Qb l D (c + 1) - 1)) ∣ Qb l D (c + 1) - 1 := pow_padicValNat_dvd
    have hcv : c ≤ padicValNat l (Qb l D (c + 1) - 1) := by
      have := (padicValNat_dvd_iff_le (hdv (c + 1) (by omega)).1.ne').1 (hdv (c + 1) (by omega)).2
      omega
    exact LevelPowerExponents.powOne h1 (arith_b _ l c _ hcv hv hl.pos)
  have hall := hK3 p l hp hl hpl ka K hK _ hU _ hXi heqv hinert
  intro g hg b hb
  refine (kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKo m' b hb h hh h0 g hg).2 ?_
  have hbv : b ≤ padicValNat l (Qb l D b - 1) :=
    (padicValNat_dvd_iff_le (hdv b hb).1.ne').1 (hdv b hb).2
  have hv : l ^ (padicValNat l (Qb l D b - 1)) ∣ Qb l D b - 1 := pow_padicValNat_dvd
  rw [LevelPowerExponents.levPow hp hl hpl hO hKo hb (b' := padicValNat l (Qb l D b - 1) + 1) (by omega)
    hh h0 hg hv]
  exact hall _ g hg.1 ⟨Subgroup.mem_top g, hg.2⟩

theorem placeCorrespondence_of_equivariantCharSystemTrivial (hK3 : EquivariantCharSystemTrivial) : FunctionFieldPlaceCondition := by
  intro p l ka K _ _ _ _ _ hK hl hpl D hR io ch hKo
  exact KummerCompatibleSystemReduction.main hK3 p l (CharP.char_is_prime ka p) hl hpl ka K hK D hR io ch hKo

end G
end PadicSections

end
