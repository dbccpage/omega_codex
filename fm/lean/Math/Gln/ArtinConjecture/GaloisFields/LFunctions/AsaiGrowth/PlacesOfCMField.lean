import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open DworkFamily.St ArtinGalois.PW

variable {k : Fld} [NumberField k] [IsCMField k]

abbrev cc (k : Fld) [NumberField k] [IsCMField k] : 𝓞 k →+* 𝓞 k :=
  RingOfIntegers.mapRingHom (IsCMField.complexConj k).toRingEquiv.toRingHom

theorem cc_alg (y : 𝓞 (maximalRealSubfield k)) :
    cc k (algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k) y) = algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k) y := by
  apply RingOfIntegers.ext
  show IsCMField.complexConj k ((algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k) y : 𝓞 k) : k) = _
  have : ((algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k) y : 𝓞 k) : k) = algebraMap (maximalRealSubfield k) k (y : maximalRealSubfield k) := rfl
  rw [this]
  exact IsCMField.complexConj_apply_eq_self (K := k) (y : maximalRealSubfield k)

theorem mem_conj_place_iff₂ (w : RamanujanSelberg.Pl k) (x : 𝓞 k) : x ∈ (AutomorphicTensorProduct.cv w).asIdeal ↔ cc k x ∈ w.asIdeal :=
  AutomorphicTensorProduct.mem_below _ w x

theorem under_conj_place (w : RamanujanSelberg.Pl k) :
    (AutomorphicTensorProduct.cv w).under (𝓞 (maximalRealSubfield k)) = w.under (𝓞 (maximalRealSubfield k)) := by
  apply HeightOneSpectrum.ext
  ext y
  show algebraMap _ (𝓞 k) y ∈ (AutomorphicTensorProduct.cv w).asIdeal ↔ algebraMap _ (𝓞 k) y ∈ w.asIdeal
  rw [mem_conj_place_iff₂, cc_alg]

theorem under_eq (w w' : RamanujanSelberg.Pl k)
    (h : w'.under (𝓞 (maximalRealSubfield k)) = w.under (𝓞 (maximalRealSubfield k))) : w' = w ∨ w' = AutomorphicTensorProduct.cv w := by
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hm : ∀ u : RamanujanSelberg.Pl k, u.asIdeal.IsMaximal := fun u => u.isMaximal
  have n1 : ¬ w'.asIdeal ≤ w.asIdeal := fun hle =>
    h1 (HeightOneSpectrum.ext ((hm w').eq_of_le (hm w).ne_top hle))
  have n2 : ¬ w'.asIdeal ≤ (AutomorphicTensorProduct.cv w).asIdeal := fun hle =>
    h2 (HeightOneSpectrum.ext ((hm w').eq_of_le (hm _).ne_top hle))
  have hsub : ¬ ((w'.asIdeal : Set (𝓞 k)) ⊆ (w.asIdeal : Set (𝓞 k)) ∪ (AutomorphicTensorProduct.cv w).asIdeal) := by
    rw [Ideal.subset_union]; tauto
  obtain ⟨x, hx, hxn⟩ := Set.not_subset.1 hsub
  have hx1 : x ∉ w.asIdeal := fun h => hxn (Or.inl h)
  have hx2 : x ∉ (AutomorphicTensorProduct.cv w).asIdeal := fun h => hxn (Or.inr h)
  have hfix : IsCMField.complexConj k ((x * cc k x : 𝓞 k) : k) = ((x * cc k x : 𝓞 k) : k) := by
    have e2 : ((x * cc k x : 𝓞 k) : k) = (x : k) * IsCMField.complexConj k (x : k) := by
      exact map_mul (algebraMap (𝓞 k) k) x (cc k x)
    rw [e2, map_mul, IsCMField.complexConj_apply_apply, mul_comm]
  obtain ⟨z, hz⟩ := (IsCMField.RingOfIntegers.complexConj_eq_self_iff k (x * cc k x)).1 hfix
  have hz' : algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k) z = x * cc k x := RingOfIntegers.ext hz
  have hmemQ : z ∈ (w'.under (𝓞 (maximalRealSubfield k))).asIdeal := by
    show algebraMap _ (𝓞 k) z ∈ w'.asIdeal
    rw [hz']; exact w'.asIdeal.mul_mem_right _ hx
  rw [h] at hmemQ
  have hmemP : x * cc k x ∈ w.asIdeal := by rw [← hz']; exact hmemQ
  rcases w.isPrime.mem_or_mem hmemP with h3 | h3
  · exact hx1 h3
  · exact hx2 ((mem_conj_place_iff₂ w x).2 h3)

theorem exists_over (v : RankinSelbergTheory.Pl (maximalRealSubfield k)) : ∃ w : RamanujanSelberg.Pl k, w.under (𝓞 (maximalRealSubfield k)) = v := by
  have hm := v.isMaximal
  have hker : RingHom.ker (algebraMap (𝓞 (maximalRealSubfield k)) (𝓞 k)) ≤ v.asIdeal := by
    intro x hx
    have : x = 0 := (FaithfulSMul.algebraMap_injective (𝓞 (maximalRealSubfield k)) (𝓞 k)) (by simpa using hx)
    rw [this]; exact v.asIdeal.zero_mem
  obtain ⟨Q, hQm, hQ⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral v.asIdeal hker
  have hne : Q ≠ ⊥ := by
    intro h; rw [h, Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)] at hQ
    exact v.ne_bot hQ.symm
  exact ⟨⟨Q, hQm.isPrime, hne⟩, HeightOneSpectrum.ext hQ⟩

def ch (w : (places k).V) : RankinSelbergTheory.Pl (maximalRealSubfield k) := w.1.under (𝓞 (maximalRealSubfield k))

theorem ch_injective₃ : Function.Injective (ch (k := k)) := by
  intro w w' h
  rcases under_eq w.1 w'.1 h.symm with e | e
  · exact Subtype.ext e.symm
  · have hc : conjOf w.1 = w'.1 := by rw [ArtinGaloisProofs.g1true.conjOf_eq, e]
    have h2 : Chosen (conjOf w.1) := hc ▸ w'.2
    have h3 := ArtinGaloisProofs.g1true.conjOf_of_chosen w.2 h2
    exact Subtype.ext (h3.symm.trans hc)

theorem ch_surjective : Function.Surjective (ch (k := k)) := by
  intro v
  obtain ⟨w, hw⟩ := exists_over v
  rcases ArtinGaloisProofs.g1true.chosen_or w with h | h
  · exact ⟨⟨w, h⟩, hw⟩
  · refine ⟨⟨conjOf w, h⟩, ?_⟩
    show (conjOf w).under _ = v
    rw [ArtinGaloisProofs.g1true.conjOf_eq, under_conj_place, hw]

end ArtinGaloisProofs.a12_as
