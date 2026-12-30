import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main02
import Gln.AnabelianGeometry.Foundations.Statements.FrobeniusCorrespondence.Conclusions
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes

noncomputable section

namespace PadicSections
namespace G

open HE

theorem pow_primeToL_part_eq_one {E : Type} [Field E] (l Q : ℕ) (z : E) (hQ : z ^ (Q - 1) = 1)
    (hz : COneLPart l z 1) : z ^ ((Q - 1) / l ^ padicValNat l (Q - 1)) = 1 := by
  obtain ⟨k, hk, hk1⟩ := hz
  rw [div_one] at hk1
  have hg : z ^ (Nat.gcd k (Q - 1)) = 1 := pow_gcd_eq_one.2 ⟨hk1, hQ⟩
  have hcop : Nat.Coprime (Nat.gcd k (Q - 1)) (l ^ padicValNat l (Q - 1)) :=
    Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hk)
  have hdvd : Nat.gcd k (Q - 1) ∣ (Q - 1) / l ^ padicValNat l (Q - 1) := by
    have hsplit : l ^ padicValNat l (Q - 1) * ((Q - 1) / l ^ padicValNat l (Q - 1)) = Q - 1 :=
      Nat.mul_div_cancel' pow_padicValNat_dvd
    have h2 : Nat.gcd k (Q - 1) ∣ l ^ padicValNat l (Q - 1) * ((Q - 1) / l ^ padicValNat l (Q - 1)) := by
      rw [hsplit]; exact Nat.gcd_dvd_right _ _
    exact hcop.dvd_of_dvd_mul_left h2
  obtain ⟨c, hc⟩ := hdvd
  rw [hc, pow_mul, hg, one_pow]

theorem kummer_map_kills_of_trivial_lPart (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type)
    [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K)
    (D : Datum K) (hR : DensityEvaluationRootConditions p l D) (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K)
    (hKO : EmbeddingWithCharacters p l D io ch) (m : ℕ) (x : D.Om) (hx : x ∈ D.Omm m) (hx0 : x ≠ 0)
    (g : GK K) (hg : g ∈ barPart (K := K) p (D.Km m).fixingSubgroup)
    (hc : ∀ b, 1 ≤ b → COneLPart l (ch m b x g) 1) : InKummerKernel p l D m x g := by
  intro b hb
  have hgla : g ∈ GLa l D m b := mem_levelGroup_of_mem_barPart p l D hp hl hpl m b hb g hg
  have hxL : x ∈ LevelCompositumField l D m b := (le_sup_left : D.Omm m ≤ LevelCompositumField l D m b) hx
  have hQ : ch m b x g ^ (Qb l D b - 1) = 1 := (hKO.2.1 m b hb x hxL hx0).2.2.1 g hgla
  exact (kummerKerIffCharacterPow_holds p l hp hl hpl ka K hK D hR io ch hKO m b hb x hx hx0 g hg).2
    (pow_primeToL_part_eq_one l (Qb l D b) _ hQ (hc b hb))

end G
end PadicSections

end
