import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaComponents.FlickerTheorem
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanExtensions.ArchimedeanEmbedding
set_option autoImplicit false
open NumberField Filter IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PeriodConjugateSelfDual

abbrev ccA (k : DworkFamily.St.Fld) [NumberField k] [IsCMField k] : 𝓞 k →+* 𝓞 k :=
  RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem complexConj_algebraMap_realIntegers (y : 𝓞 (maximalRealSubfield k)) :
    ccA k (algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k) y) = algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k) y := by
  apply RingOfIntegers.ext
  show IsCMField.complexConj k ((algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k) y : 𝓞 k) : k) = _
  have : ((algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k) y : 𝓞 k) : k) =
      algebraMap (maximalRealSubfield k) k (y : maximalRealSubfield k) := rfl
  rw [this]
  exact IsCMField.complexConj_apply_eq_self (K := k) (y : maximalRealSubfield k)

theorem conj_mem {w w' : RamanujanSelberg.Pl k} (h : UnitaryTraceFormula.IsConjugatePlace w w') (x : 𝓞 k) : x ∈ w.asIdeal ↔ ccA k x ∈ w'.asIdeal :=
  h x (ccA k x) rfl

theorem under_conj {w w' : RamanujanSelberg.Pl k} (h : UnitaryTraceFormula.IsConjugatePlace w w') :
    w'.under (𝓞 (maximalRealSubfield k)) = w.under (𝓞 (maximalRealSubfield k)) := by
  apply HeightOneSpectrum.ext
  ext y
  show algebraMap _ (𝓞 k) y ∈ w'.asIdeal ↔ algebraMap _ (𝓞 k) y ∈ w.asIdeal
  rw [conj_mem h, complexConj_algebraMap_realIntegers]

theorem xSp : ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodSelfDuality.XSp := by
  intro k _ _ P Q hP hQ
  have h2 : Module.finrank (maximalRealSubfield k) k = 2 := Algebra.IsQuadraticExtension.finrank_eq_two _ _
  obtain ⟨E⟩ := CyclicBaseChange.embAll (maximalRealSubfield k) k h2
  have hA : {v : RamanujanSelberg.Pl (maximalRealSubfield k) | ¬ (P v ∧ (CMBaseChange.Spl k v ∨ CMBaseChange.Ine k v))}.Finite :=
    Filter.eventually_cofinite.1 (hP.and E.ae)
  have hB : {w : RamanujanSelberg.Pl k | ¬ Q w}.Finite := Filter.eventually_cofinite.1 hQ
  have hC := hA.union (hB.image fun w : RamanujanSelberg.Pl k => w.under (𝓞 (maximalRealSubfield k)))
  rw [Filter.eventually_cofinite]
  refine (hC.biUnion fun v _ => (AutomorphicRepresentationsGL.placesOver₃ k v).finite_toSet).subset ?_
  intro w hw
  simp only [Set.mem_ofPred_eq] at hw
  simp only [Set.mem_iUnion, Finset.mem_coe]
  by_contra hno
  apply hw
  intro w' hc hne
  have hwv : w ∈ AutomorphicRepresentationsGL.placesOver₃ k (w.under (𝓞 (maximalRealSubfield k))) := CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.2 rfl
  have hw'v : w' ∈ AutomorphicRepresentationsGL.placesOver₃ k (w.under (𝓞 (maximalRealSubfield k))) := CMBaseChange.AsaiHolomorphy.mem_placesOver_iff_under_eq.2 (under_conj hc)
  have hgood : P (w.under (𝓞 (maximalRealSubfield k))) ∧
      (CMBaseChange.Spl k (w.under (𝓞 (maximalRealSubfield k))) ∨ CMBaseChange.Ine k (w.under (𝓞 (maximalRealSubfield k)))) := by
    by_contra hb
    exact hno ⟨_, Or.inl hb, hwv⟩
  have hQ' : Q w' := by
    by_contra hq
    refine hno ⟨w'.under (𝓞 (maximalRealSubfield k)), Or.inr ⟨w', hq, rfl⟩, ?_⟩
    rw [under_conj hc]; exact hwv
  refine ⟨hQ', _, hgood.1, ?_, hwv, hw'v⟩
  rcases hgood.2 with hs | hi
  · exact hs
  · exact absurd (Finset.card_le_one.1 hi.1.le w hwv w' hw'v) hne
end ArtinGaloisProofs.PeriodConjugateSelfDual
