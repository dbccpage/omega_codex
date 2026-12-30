import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.CompatibleDegree
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.Main
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.KummerForm
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.FrobeniusNormalization.TrivialCharacter
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Monotone
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.ConstantsEmbeddingPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.DegreeTrivialityCriterion

namespace PadicSections
namespace G

open HE

theorem degreeUpgradesToCompatible_holds₂ : DegreeUpgradesToCompatible := by
  intro p l hp hl hpl ka K _ _ _ _ _ hK D hR hD
  haveI : CharP (Cl K) p := charP_algClosure_of_algebra (ka := ka) p
  haveI : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  obtain ⟨io, ch, hKO⟩ := blockK_holds p l hp hl hpl ka K hK D hR
  obtain ⟨m, xs, hxs, -, hlast⟩ := hD
  have hO := hR.2.1
  have hlA : ∀ b, l ^ b ∣ Qb l D b - 1 := fun b => (TameCharacterTriviality.Qb_sub_one_pos_coprime_dvd hp hl hpl hO b).2.2
  have hdvd : ∀ b b', b ≤ b' → Qb l D b - 1 ∣ Qb l D b' - 1 :=
    fun b b' h => card_rootsField_sub_one_dvd p l hp hl hpl (F := D.Om) h
  have hgla : ∀ b, ∀ g ∈ barPart (K := K) p (D.Km m).fixingSubgroup, g ∈ GLa l D m b :=
    fun b g hg => geometricPart_levelGroup hp hl hpl hg
  refine ⟨m, xs, hxs, ?_, hlast⟩
  intro x hx
  obtain ⟨hxm, hx0⟩ := hxs x hx
  have hxL : ∀ b, x ∈ LevelCompositumField l D m b := fun b => by
    show x ∈ D.Omm m ⊔ rootsField D.Om l b
    exact (le_sup_left : D.Omm m ≤ D.Omm m ⊔ rootsField D.Om l b) hxm
  have hF : ∀ b, 1 ≤ b → IsFiniteOrderGaloisCharacter p l D io m b x (ch m b x) :=
    fun b hb => hKO.2.1 m b hb x (hxL b) hx0
  have hcb : ∀ c, l ^ c ∣ Qb l D (max c 1) - 1 :=
    fun c => dvd_trans (pow_dvd_pow l (le_max_left c 1)) (hlA _)
  refine ⟨fun c g => ch m (max c 1) x g ^ ((Qb l D (max c 1) - 1) / l ^ c), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c g hg
    exact torsion_pow_div_pow_pow_eq_one ((hF _ (le_max_right c 1)).2.2.1 g (hgla _ g hg)) (hcb c)
  · intro c g hg
    have hb : max (c + 1) 1 = c + 1 := max_eq_left (Nat.le_add_left 1 c)
    have hle : max c 1 ≤ c + 1 := max_le (Nat.le_succ c) (Nat.le_add_left 1 c)
    show (ch m (max (c + 1) 1) x g ^ ((Qb l D (max (c + 1) 1) - 1) / l ^ (c + 1))) ^ l =
      ch m (max c 1) x g ^ ((Qb l D (max c 1) - 1) / l ^ c)
    rw [hb]
    exact pow_div_pow_succ_pow_eq hl.pos (hdvd _ _ hle) (hcb c) (hlA (c + 1))
      (hKO.2.2.2.2.1 m (max c 1) m (c + 1) (le_max_right c 1) le_rfl hle x (hxL _) hx0 g
        (hgla _ g hg))
  · intro c g hg h hh
    show ch m (max c 1) x (g * h) ^ _ = ch m (max c 1) x g ^ _ * ch m (max c 1) x h ^ _
    rw [(hF _ (le_max_right c 1)).1 g (hgla _ g hg) h (hgla _ h hh), mul_pow]
  · intro c
    obtain ⟨N, hN, hN1⟩ := (hF _ (le_max_right c 1)).2.1
    refine ⟨N, hN.2.1, fun g _ hgN => ?_⟩
    show ch m (max c 1) x g ^ _ = 1
    rw [hN1 g hgN, one_pow]
  · intro c s hs g hg
    have hsx : (s : GK K) • x = x := hO.2.2.2.2.2.2.2.2.1 m s hs x hxm
    have h1 := hKO.2.2.2.1 m (max c 1) (le_max_right c 1) x (hxL _) hx0 s g (hgla _ g hg)
    rw [hsx] at h1
    show ch m (max c 1) x (s * g * s⁻¹) ^ _ = s (ch m (max c 1) x g ^ _)
    rw [h1, map_pow]
  · intro g hg
    rw [kummerKernelCharacterCriterion_holds p l hp hl hpl ka K hK D hR io ch hKO m x hxm hx0 g hg]
    have h2 := forall_pow_div_padicValNat_eq_one_iff hl (fun b => ch m b x g) (fun b => Qb l D b - 1) hdvd hlA
      (fun b b' hb hbb => hKO.2.2.2.2.1 m b m b' hb le_rfl hbb x (hxL b) hx0 g (hgla b' g hg))
    refine h2.trans (forall_congr' fun c => forall_congr' fun hc => ?_)
    show ch m c x g ^ _ = 1 ↔ ch m (max c 1) x g ^ _ = 1
    rw [max_eq_left hc]

end G
end PadicSections
