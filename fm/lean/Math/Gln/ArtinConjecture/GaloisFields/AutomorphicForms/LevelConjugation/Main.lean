import Gln.ArtinConjecture.GaloisFields.Statements.Occurrence.LevelConjugation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.CompactSubgroupConjugate
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.TranslationOnCohomology
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LevelConjugation.TranslationOfCuspForms
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelConjugation₂
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem exists_level_conj_le_maximalCompact {B : Base} (D : Datum B) {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (GL (Fin D.N) D.K) V) (U : Subgroup (FiniteAdelicGL₁₁ D))
    (Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))) (S : Set (RamanujanSelberg.Pl D.K))
    (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hL : Lev D U Uw S) :
    ∃ U' Uw', Lev D U' Uw' S ∧ (∀ w, Uw' w ≤ RamanujanSelberg.KO w D.N) ∧ (∀ w ∉ S, Uw' w = Uw w) ∧
      (∀ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥ ↔ GeneralisedHeckeEigenspace₂ D U' σ S A i ≠ ⊥) ∧
      ∀ (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N), (∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U, ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g) →
        ∃ ψ ∈ SatakeSpan (hn ▸ f.φ), ψ ≠ 0 ∧ ∀ u ∈ U', ∀ h g, IsFinPartA D u h → ψ (g * h) = ψ g := by
  obtain ⟨⟨hP, -⟩, hS, hout, hoc, htf⟩ := hL
  choose x hx using fun w : RamanujanSelberg.Pl D.K => exists_conj w (Uw w) (hoc w).2
  obtain ⟨g, hg⟩ := exists_glue D hS.toFinset x
  have hg1 : ∀ w ∉ S, ArithmeticGroupCohomology.localComponentGL w g = 1 := fun w hw => by rw [hg, if_neg (by simpa using hw)]
  let U' := U.comap (MulAut.conj g⁻¹).toMonoidHom
  let Uw' : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K)) := fun w =>
    (Uw w).comap (MulAut.conj (ArithmeticGroupCohomology.localComponentGL w g)⁻¹).toMonoidHom
  have mU : ∀ u, u ∈ U' ↔ g⁻¹ * u * g ∈ U := fun u => by simp [U']
  have mW : ∀ w u, u ∈ Uw' w ↔ (ArithmeticGroupCohomology.localComponentGL w g)⁻¹ * u * ArithmeticGroupCohomology.localComponentGL w g ∈ Uw w := fun w u => by simp [Uw']
  have hcmp : ∀ (u : FiniteAdelicGL₁₁ D) (w : RamanujanSelberg.Pl D.K) (H : Subgroup (GL (Fin D.N) (w.adicCompletion D.K))),
      (∃ h ∈ H, h.val = comp D u w) ↔ ArithmeticGroupCohomology.localComponentGL w u ∈ H := fun u w H =>
    ⟨fun ⟨h, hh, e⟩ => by rwa [show ArithmeticGroupCohomology.localComponentGL w u = h from Units.ext e.symm], fun h => ⟨_, h, rfl⟩⟩
  have hw1 : ∀ w ∉ S, Uw' w = Uw w := fun w hw => by
    ext u
    rw [mW, hg1 w hw, inv_one, one_mul, mul_one]
  have h : ∀ u ∈ U', g⁻¹ * u * g ∈ U := fun u hu => (mU u).1 hu
  have h' : ∀ u ∈ U, g⁻¹⁻¹ * u * g⁻¹ ∈ U' := fun u hu => by
    rw [mU]
    simpa [mul_assoc] using hu
  have h'' : ∀ u ∈ U', g⁻¹⁻¹⁻¹ * u * g⁻¹⁻¹ ∈ U := fun u hu => by rw [inv_inv]; exact h u hu
  refine ⟨U', Uw', ⟨⟨fun u => ?_, ?_⟩, hS, fun w hw => (hw1 w hw).trans (hout w hw), fun w => ?_, ?_⟩, fun w => ?_, hw1,
    fun i => ⟨ge_ne D σ g h h' S hg1 A i, ge_ne D σ g⁻¹ h' h'' S (fun w hw => by rw [map_inv, hg1 w hw, inv_one]) A i⟩, ?_⟩
  · rw [mU, hP]
    refine forall_congr' fun w => ?_
    rw [hcmp, hcmp, mW, map_mul, map_mul, map_inv]
  · exact hS.compl_mem_cofinite |> fun hc => Filter.mem_of_superset hc fun w hw => (hw1 w hw).trans (hout w hw)
  · have e : (Uw' w : Set (GL (Fin D.N) (w.adicCompletion D.K))) =
        ((Homeomorph.mulLeft (ArithmeticGroupCohomology.localComponentGL w g)⁻¹).trans (Homeomorph.mulRight (ArithmeticGroupCohomology.localComponentGL w g))) ⁻¹' (Uw w : Set _) := by
      ext u
      exact mW w u
    rw [e, Homeomorph.isOpen_preimage, Homeomorph.isCompact_preimage]
    exact hoc w
  · obtain ⟨w, hw⟩ := htf
    refine ⟨w, fun k hk m hm hkm => ?_⟩
    have hc : ((ArithmeticGroupCohomology.localComponentGL w g)⁻¹ * k * ArithmeticGroupCohomology.localComponentGL w g) ^ m = 1 := by
      have := conj_pow (i := m) (a := (ArithmeticGroupCohomology.localComponentGL w g)⁻¹) (b := k)
      rw [inv_inv] at this
      rw [this, hkm, mul_one, inv_mul_cancel]
    have := hw _ ((mW w k).1 hk) m hm hc
    rwa [mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right] at this
  · by_cases hw : w ∈ S
    · intro u hu
      have := hx w _ ((mW w u).1 hu)
      rw [show ArithmeticGroupCohomology.localComponentGL w g = x w by rw [hg, if_pos (by simpa using hw)]] at this
      simpa [mul_assoc] using this
    · rw [hw1 w hw, hout w hw]
  · rintro f hn ⟨ψ, hψ, h0, hinv⟩
    refine ⟨fun y => ψ (y * finG D g), right_stability D S hS _ g hg1 (fun _ _ => finiteAdelicGL_ext₃ D) hψ, fun e => h0 (funext fun y => ?_), ?_⟩
    · simpa using congrFun e (y * (finG D g)⁻¹)
    · intro u hu k y hk
      have := hinv _ (h u hu) _ (y * finG D g) (isFinPart_finitePartLift D _)
      rw [fin_uniq D hk (isFinPart_finitePartLift D u)]
      simpa [map_mul, mul_assoc] using this
end ArtinGaloisProofs.LevelConjugation₂

theorem ArtinGalois.CuspidalOccurrence.levConj_holds : ArtinGalois.CuspidalOccurrence.LevConj := by
  unfold ArtinGalois.CuspidalOccurrence.LevConj
  intro B D V _ _ σ U Uw S A hL
  exact ArtinGaloisProofs.LevelConjugation₂.exists_level_conj_le_maximalCompact D σ U Uw S A hL
