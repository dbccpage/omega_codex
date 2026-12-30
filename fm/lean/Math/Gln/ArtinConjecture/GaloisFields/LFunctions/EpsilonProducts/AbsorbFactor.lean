import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.LocalValuesWithConstant
set_option autoImplicit false
open NumberField
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
namespace ArtinGaloisProofs.LocalValueAbsorption

theorem places_nonempty₂ (k : Fld) [NumberField k] [IsCMField k] : Nonempty (places k).V := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (RingOfIntegers k)
  let w : IsDedekindDomain.HeightOneSpectrum (RingOfIntegers k) :=
    IsDedekindDomain.HeightOneSpectrum.mk m hm.isPrime
      (Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField k))
  have hwf := (@WellOrderingRel.isWellOrder (RamanujanSelberg.Pl k)).wf
  obtain ⟨a, -, ha⟩ := hwf.has_min Set.univ ⟨w, Set.mem_univ _⟩
  exact ⟨⟨a, ha _ (Set.mem_univ _)⟩⟩

theorem absorb {ι V C : Type*} {X : C → Type*} [∀ c, TopologicalSpace (X c)] [Nonempty V]
    (Av : V → ∀ c, X c → ℂ) (εv : ι → V → ∀ c, X c → ℂ) (G : ι → ∀ c, X c → ℂ)
    (hA : ∀ v c t, Av v c t ≠ 0) (hAc : ∀ v c, Continuous (Av v c)) (hEc : ∀ i v c, Continuous (εv i v c))
    (hZ : ∀ c, ∃ κ : X c → ℂ, (∀ t, κ t ≠ 0) ∧ Continuous κ ∧ ∀ i, ∃ Z : Finset V,
      (∀ v ∉ Z, ∀ t, εv i v c t = 1) ∧ ∀ t, ∏ v ∈ Z, εv i v c t = κ t * G i c t)
    (Q : (ι → V → ∀ c, X c → ℂ) → Prop) (hQ : Q fun i v c t => Av v c t * εv i v c t) :
    ∃ (Av' : V → ∀ c, X c → ℂ) (εv' : ι → V → ∀ c, X c → ℂ),
      (∀ v c t, Av' v c t ≠ 0) ∧ (∀ v c, Continuous (Av' v c)) ∧ (∀ i v c, Continuous (εv' i v c)) ∧
      (∀ i c, ∃ Z : Finset V, (∀ v ∉ Z, ∀ t, εv' i v c t = 1) ∧ ∀ t, ∏ v ∈ Z, εv' i v c t = G i c t) ∧
      Q fun i v c t => Av' v c t * εv' i v c t := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  choose κ hκ0 hκc hκZ using hZ
  refine ⟨fun v c t => if v = v₀ then Av v c t * κ c t else Av v c t,
    fun i v c t => if v = v₀ then εv i v c t / κ c t else εv i v c t, ?_, ?_, ?_, ?_, ?_⟩
  · intro v c t
    dsimp only
    split_ifs
    · exact mul_ne_zero (hA v c t) (hκ0 c t)
    · exact hA v c t
  · intro v c
    dsimp only
    split_ifs
    · exact (hAc v c).mul (hκc c)
    · exact hAc v c
  · intro i v c
    dsimp only
    split_ifs
    · exact (hEc i v c).div (hκc c) (hκ0 c)
    · exact hEc i v c
  · intro i c
    obtain ⟨Z, hZ1, hZ2⟩ := hκZ c i
    refine ⟨insert v₀ Z, fun v hv t => ?_, fun t => ?_⟩
    · have hv0 : v ≠ v₀ := fun h => hv (h ▸ Finset.mem_insert_self _ _)
      show (if v = v₀ then εv i v c t / κ c t else εv i v c t) = 1
      rw [if_neg hv0]
      exact hZ1 v (fun h => hv (Finset.mem_insert_of_mem h)) t
    · have hsplit : ∏ v ∈ insert v₀ Z, (if v = v₀ then εv i v c t / κ c t else εv i v c t) =
          (∏ v ∈ insert v₀ Z, εv i v c t) / κ c t := by
        rw [Finset.prod_ite, Finset.filter_eq' (insert v₀ Z) v₀, if_pos (Finset.mem_insert_self _ _),
          Finset.prod_singleton]
        have hfil : (insert v₀ Z).filter (fun v => ¬ v = v₀) = Z.erase v₀ := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
          tauto
        rw [hfil, ← Finset.prod_erase_mul _ _ (Finset.mem_insert_self v₀ Z)]
        rw [Finset.erase_insert_eq_erase]
        ring
      have hins : ∏ v ∈ insert v₀ Z, εv i v c t = ∏ v ∈ Z, εv i v c t := by
        by_cases h0 : v₀ ∈ Z
        · rw [Finset.insert_eq_of_mem h0]
        · rw [Finset.prod_insert h0, hZ1 v₀ h0 t, one_mul]
      rw [hsplit, hins, hZ2 t]
      field_simp [hκ0 c t]
  · have hfun : (fun i v c t => (if v = v₀ then Av v c t * κ c t else Av v c t) *
        (if v = v₀ then εv i v c t / κ c t else εv i v c t)) = fun i v c t => Av v c t * εv i v c t := by
      funext i v c t
      split_ifs
      · field_simp [hκ0 c t]
      · rfl
    exact hfun ▸ hQ

end ArtinGaloisProofs.LocalValueAbsorption
