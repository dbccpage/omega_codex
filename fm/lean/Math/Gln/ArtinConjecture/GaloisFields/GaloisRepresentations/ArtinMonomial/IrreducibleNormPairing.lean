import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinMonomial.FamilyData
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinFiniteLevels
set_option linter.unusedSectionVars false
open DworkFamily.St (Qb AbsGaloisRat Fld Gal Zb)
open ArtinGalois.Aut ArtinGalois.Par ArtinGalois.Pair ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)
open ArtinGaloisProofs.BaseChangeFibres (HasPowerSaving pair_left pair_right pair_symm pair_sum hasPowerSaving_sum hasPowerSaving_ind conv_sum)

section gen
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem pair_ind (hadj : Adj) {b : Dat K} {a : Dat F} {c : ℂ} (h : Pair b (res K a) c) (ha : Conv a) :
    Pair (ind F b) a c := by
  refine ⟨((hadj F K).2.1 b 1 h.1 one_pos).1, ha, h.2.2.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [ArtinGaloisProofs.e_adj.ind_Z h.1 ha (by simpa using Set.mem_Ioi.1 hx)]

theorem conv_smul (z : ℂ) {a : Dat F} (ha : Conv a) : Conv (fun v m => z * a v m) := by
  intro x hx
  refine ((ha x hx).mul_left (‖z‖ * ‖z‖)).congr fun p => ?_
  simp only [term, norm_div, norm_mul, norm_star]
  ring

theorem pair_smul (z : ℂ) {a b : Dat F} {c : ℂ} (h : Pair a b c) : Pair (fun v m => z * a v m) b (z * c) := by
  refine ⟨conv_smul z h.1, h.2.1, (h.2.2.const_mul z).congr fun x => ?_⟩
  rw [← mul_div_assoc]
  congr 1
  unfold Z
  rw [← tsum_mul_left]
  exact tsum_congr fun p => by simp only [term]; ring

theorem gb_const_mul (z : ℂ) {a : Dat F} (ha : HasPowerSaving a) : HasPowerSaving (fun v m => z * a v m) := by
  obtain ⟨ϑ, h0, C, hC⟩ := ha
  refine ⟨ϑ, h0, ‖z‖ * C, fun v m hm => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC v m hm) (norm_nonneg z)

end gen

variable {F L : Fld} [FiniteDimensional ℚ L] [NumberField F] {n : ℕ}

theorem avg_star (f : AbsGaloisRat → ℂ) : avg F L (fun g => star (f g)) = star (avg F L f) := by
  haveI := lev_fin F L
  haveI := Fintype.ofFinite (Gal F ⧸ lev F L)
  simp only [avg, finsum_eq_sum_of_fintype, star_div₀, star_sum, star_natCast]

theorem pair_one (hM : Main) (hO : OpsEx) {a₀ : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a₀ ε r)
    (hG : CharactersWithLocalConditions.GalOver F L) {η η' : AbsGaloisRat → GL (Fin 1) ℂ} (h : ArtinRep F η) (h' : ArtinRep F η')
    (h1 : ∀ g ∈ Gal L, η g = 1) (h1' : ∀ g ∈ Gal L, η' g = 1) {b b' : Dat F} (hb : IsBoundedArtinDatum F η b) (hb' : IsBoundedArtinDatum F η' b') :
    Pair b b' (avg F L fun g => chi η g * star (chi η' g)) := by
  obtain ⟨f, -, hs, hP⟩ := (hM.cft F).1 η h
  obtain ⟨c, hc, hform⟩ := hP a₀ ε r hL
  obtain ⟨f', -, hs', hP'⟩ := (hM.cft F).1 η' h'
  obtain ⟨c', hc', hform'⟩ := hP' a₀ ε r hL
  have d := (artin_datum_of_rank_one_form hM hO hL hform hc).1
  have d' := (artin_datum_of_rank_one_form hM hO hL hform' hc').1
  have hiff : ArtinGalois.Pair.Near f f' ↔ ∀ g ∈ Gal F, chi η g = chi η' g :=
    ⟨fun e => character_eq_of_artin_datum_ae_eq hG h h' h1 h1' d d' e, fun e => artin_datum_ae_eq_of_character_eq hM e d d'⟩
  have hp : Pair (cuspFormDatum f) (cuspFormDatum f') (if ArtinGalois.Pair.Near f f' then 1 else 0) := (hM.orth F f f' hs hs').2
  have key : Pair (cuspFormDatum f) (cuspFormDatum f') (avg F L fun g => chi η g * star (chi η' g)) := by
    rw [orth_one hG h h' h1 h1']
    by_cases e : ArtinGalois.Pair.Near f f'
    · rw [if_pos (hiff.1 e)]; rwa [if_pos e] at hp
    · rw [if_neg (mt hiff.2 e)]; rwa [if_neg e] at hp
  exact pair_right (pair_left key (artin_datum_ae_eq_of_character_eq hM (fun _ _ => rfl) d hb) d.1 hb.1 d'.1)
    (artin_datum_ae_eq_of_character_eq hM (fun _ _ => rfl) d' hb') hb.1 d'.1 hb'.1

theorem decomp (hM : Main) (hO : OpsEx) (hK : OpsKeep) (hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility) {a₀ : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a₀ ε r) (hG : CharactersWithLocalConditions.GalOver F L) {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) (h1 : ∀ g ∈ Gal L, ρ g = 1)
    {a : Dat F} (ha : IsBoundedArtinDatum F ρ a) :
    ∃ (m : ℕ) (k : Fin m → ℤ) (E : Fin m → Fld) (_ : ∀ i, NumberField (E i)) (η : Fin m → AbsGaloisRat → GL (Fin 1) ℂ)
      (b : ∀ i, Dat (E i)) (hle : ∀ i, F ≤ E i), (∀ i, E i ≤ L ∧ ArtinRep (E i) (η i) ∧ (∀ g ∈ Gal L, η i g = 1) ∧
        IsBoundedArtinDatum (E i) (η i) (b i)) ∧
      (EqAtAlmostAllPlaces a fun v j => ∑ i, (k i : ℂ) * (letI := ArtinGalois.Top.alg (hle i); ind F (b i)) v j) ∧
      ∀ f, Cls F L f → avg F L (fun g => chi ρ g * f g) = ∑ i, (k i : ℂ) * avg (E i) L (fun g => chi (η i) g * f g) := by
  obtain ⟨m, k, E, η, s, h, he, hf⟩ := brauer hM.brauer hG ρ hρ h1
  haveI := fun i => nf_of_le (h i).2.1
  choose χ c θ ρ₀ hn hsph hform hc hind h₀ hA₀ htr using
    fun i => piece hM hO hAI hL (h i).1 (h i).2.2.1 (h i).2.2.2.2.1 (h i).2.2.2.2.2
  have hd := fun i => artin_datum_of_rank_one_form hM hO hL (hform i) (hc i)
  refine ⟨m, k, E, inferInstance, η, fun i => cuspFormDatum (χ i), fun i => (h i).1,
    fun i => ⟨(h i).2.1, (h i).2.2.1, (h i).2.2.2.1, (hd i).1⟩, ?_, hf⟩
  obtain ⟨-, A, hA, hda⟩ := ha
  have hdi : ∀ i, HasDat (θ i) (letI := ArtinGalois.Top.alg (h i).1; ind F (cuspFormDatum (χ i))) := fun i => by
    letI := ArtinGalois.Top.alg (h i).1
    exact ((hK a₀ ε r hL F (E i)).1 (c i) (θ i) (hind i)).2.2.2 _ (hd i).2
  filter_upwards [hda, eventually_all.2 hdi] with v hv hv' j hj
  obtain ⟨w, hw⟩ := ArtinGaloisProofs.GaloisClosureInductionLayers.exists_deg hM.llc (lf (F := F) v) j
  obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex (F := F) v
  obtain ⟨g, hg, hgF⟩ := ArtinGaloisProofs.e_loc3.img_ex hi w
  rw [← hv w j hw hj, ofArtin_trace_eq hA hi hg]
  refine (he g hgF).trans (Finset.sum_congr rfl fun i' _ => ?_)
  rw [← hv' i' w j hw hj, ofArtin_trace_eq (hA₀ i') hi hg, ← htr i' g hgF]
  rfl

theorem pair_comb (hB : ArtinGalois.BaseChangeIntermediate.Base) {m : ℕ} (k : Fin m → ℤ) (E : Fin m → Fld) [∀ i, NumberField (E i)]
    (hle : ∀ i, F ≤ E i) {b : ∀ i, Dat (E i)} (hb : ∀ i, HasPowerSaving (b i)) {a x : Dat F} (ha : HasPowerSaving a) (hx : HasPowerSaving x) (hxc : Conv x)
    (hae : EqAtAlmostAllPlaces a fun v j => ∑ i, (k i : ℂ) * (letI := ArtinGalois.Top.alg (hle i); ind F (b i)) v j) {c : Fin m → ℂ}
    (hp : ∀ i, letI := ArtinGalois.Top.alg (hle i); Pair (b i) (res (E i) x) (c i)) :
    Pair a x (∑ i, (k i : ℂ) * c i) := by
  have hp' : ∀ i, Pair (fun v j => (k i : ℂ) * (letI := ArtinGalois.Top.alg (hle i); ind F (b i)) v j) x ((k i : ℂ) * c i) :=
    fun i => by
      letI := ArtinGalois.Top.alg (hle i)
      exact pair_smul _ (pair_ind hB.adj (hp i) hxc)
  refine pair_left (pair_sum (fun i => (hp' i).1) hxc hp') (ae_symm' hae) (hasPowerSaving_sum fun i => ?_) ha hx
  letI := ArtinGalois.Top.alg (hle i)
  exact gb_const_mul _ (hasPowerSaving_ind (hb i))
where
  ae_symm' {p q : Dat F} (h : EqAtAlmostAllPlaces p q) : EqAtAlmostAllPlaces q p := h.mono fun _ hv j hj => (hv j hj).symm

theorem pair_char (hM : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (hO : OpsEx) (hK : OpsKeep) (hA : ArtinFamiliesStable) (hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility)
    {a₀ : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a₀ ε r) (hG : CharactersWithLocalConditions.GalOver F L)
    {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) (h1 : ∀ g ∈ Gal L, ρ g = 1) {η : AbsGaloisRat → GL (Fin 1) ℂ} (hη : ArtinRep F η)
    (h1' : ∀ g ∈ Gal L, η g = 1) {a x : Dat F} (ha : IsBoundedArtinDatum F ρ a) (hx : IsBoundedArtinDatum F η x) :
    Pair a x (avg F L fun g => chi ρ g * star (chi η g)) := by
  obtain ⟨m, k, E, _, η', b, hle, h, hae, hf⟩ := decomp hM hO hK hAI hL hG hρ h1 ha
  rw [hf _ (cls_star (chi_cls η hη hG h1'))]
  refine pair_comb hB k E hle (fun i => (h i).2.2.2.1) ha.1 hx.1 (pair_one hM hO hL hG hη hη h1' h1' hx hx).1 hae
    fun i => ?_
  letI := ArtinGalois.Top.alg (hle i)
  exact pair_one hM hO hL (galOver_mono (hle i) (h i).1 hG) (h i).2.1 (artin_mono (hle i) hη) (h i).2.2.1 h1'
    (h i).2.2.2 (artin_datum_restrict hO hK hA hL (hle i) hη hx)

theorem convergent_of_artin_datum (hM : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (hO : OpsEx) (hK : OpsKeep) (hA : ArtinFamiliesStable) (hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility)
    {a₀ : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a₀ ε r) (hG : CharactersWithLocalConditions.GalOver F L)
    {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) (h1 : ∀ g ∈ Gal L, ρ g = 1) {a : Dat F} (ha : IsBoundedArtinDatum F ρ a) : Conv a := by
  let e : AbsGaloisRat → GL (Fin 1) ℂ := fun _ => 1
  have he : ArtinRep F e := artin_of_inv hG.1 e (fun _ _ _ _ => (one_mul 1).symm) fun _ _ => rfl
  obtain ⟨f, -, -, hP⟩ := (hM.cft F).1 e he
  obtain ⟨c, hc, hform⟩ := hP a₀ ε r hL
  exact (pair_char hM hB hO hK hA hAI hL hG hρ h1 he (fun _ _ => rfl) ha (artin_datum_of_rank_one_form hM hO hL hform hc).1).1

theorem pair_irr (hM : Main) (hB : ArtinGalois.BaseChangeIntermediate.Base) (hO : OpsEx) (hK : OpsKeep) (hA : ArtinFamiliesStable) (hAI : ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility)
    {a₀ : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a₀ ε r) (hG : CharactersWithLocalConditions.GalOver F L)
    {ρ : AbsGaloisRat → GL (Fin n) ℂ} (hρ : ArtinRep F ρ) (h1 : ∀ g ∈ Gal L, ρ g = 1) (hirr : ArtinIrr F ρ)
    {a : Dat F} (ha : IsBoundedArtinDatum F ρ a) : Pair a a 1 := by
  obtain ⟨m, k, E, _, η, b, hle, h, hae, hf⟩ := decomp hM hO hK hAI hL hG hρ h1 ha
  rw [← norm_one hM.brauer hG hρ h1 hirr, hf _ (cls_star (chi_cls ρ hρ hG h1))]
  refine pair_comb hB k E hle (fun i => (h i).2.2.2.1) ha.1 ha.1 (convergent_of_artin_datum hM hB hO hK hA hAI hL hG hρ h1 ha) hae
    fun i => ?_
  letI := ArtinGalois.Top.alg (hle i)
  have hp := pair_symm (pair_char hM hB hO hK hA hAI hL (galOver_mono (hle i) (h i).1 hG) (artin_mono (hle i) hρ) h1
    (h i).2.1 (h i).2.2.1 (artin_datum_restrict hO hK hA hL (hle i) hρ ha) (h i).2.2.2)
  rw [← avg_star] at hp
  simpa only [star_mul, star_star, mul_comm] using hp

end ArtinGaloisProofs.ArtinFiniteLevels
end
