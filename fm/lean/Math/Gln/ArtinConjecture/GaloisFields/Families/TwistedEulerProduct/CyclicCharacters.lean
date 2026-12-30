import Gln.ArtinConjecture.GaloisFields.Families.TwistedEulerProduct.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.CharacterTwists
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.BaseChangeOfWeak
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralBaseChange.PrimeDegreeTower
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ParametersAboveP.Conclusion
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomials₂
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine IsFrob Rep cyc)

section gal
variable {K K' : Fld} [NumberField K] [NumberField K'] {f : ℕ}

theorem pow_mem (hc : ArtinGalois.Data.CycExt f K K') {g : AbsGaloisRat} (hg : g ∈ Gal K) : g ^ f ∈ Gal K' := by
  let H : Subgroup (Gal K) := (Gal K').subgroupOf (Gal K)
  haveI : H.Normal := ⟨fun h hh k => by
    rw [Subgroup.mem_subgroupOf] at hh ⊢
    exact ArtinGaloisProofs.b1_b91.gal_conj hc k.2 hh⟩
  have h1 := Subgroup.pow_index_mem H ⟨g, hg⟩
  have h2 : H.index = f := ArtinGaloisProofs.b1_b91.relIndex_cyc hc
  rw [h2, Subgroup.mem_subgroupOf] at h1
  simpa using h1

theorem character_pow_degree_eq_one (hc : ArtinGalois.Data.CycExt f K K') (η : ArtinGalois.Fam.TwistedEulerPolynomials₂.ChK K K') (g : Gal K) : η.1 g ^ f = 1 := by
  rw [← map_pow]
  exact η.2 _ (by simpa using pow_mem hc g.2)

theorem finite_cyclic_characters (hc : ArtinGalois.Data.CycExt f K K') (hf : f ≠ 0) : Finite (ArtinGalois.Fam.TwistedEulerPolynomials₂.ChK K K') := by
  let H : Subgroup (Gal K) := (Gal K').subgroupOf (Gal K)
  have hi : H.index = f := ArtinGaloisProofs.b1_b91.relIndex_cyc hc
  haveI : H.FiniteIndex := ⟨by rw [hi]; exact hf⟩
  haveI : Finite (Gal K ⧸ H) := Subgroup.finite_quotient_of_finiteIndex
  haveI : NeZero f := ⟨hf⟩
  haveI : Finite ((Gal K ⧸ H) → rootsOfUnity f ℂ) := Pi.finite
  let F : ArtinGalois.Fam.TwistedEulerPolynomials₂.ChK K K' → (Gal K ⧸ H) → rootsOfUnity f ℂ :=
    fun η q => ⟨η.1 q.out, (mem_rootsOfUnity _ _).2 (character_pow_degree_eq_one hc η _)⟩
  refine Finite.of_injective F fun η₁ η₂ he => Subtype.ext (MonoidHom.ext fun g => ?_)
  have hq : (QuotientGroup.mk g : Gal K ⧸ H).out⁻¹ * g ∈ H := QuotientGroup.leftRel_apply.1
    (Quotient.exact (Quotient.out_eq (QuotientGroup.mk g : Gal K ⧸ H)))
  have h1 : η₁.1 (QuotientGroup.mk g : Gal K ⧸ H).out = η₂.1 (QuotientGroup.mk g : Gal K ⧸ H).out :=
    congrArg Subtype.val (congrFun he (QuotientGroup.mk g))
  generalize (QuotientGroup.mk g : Gal K ⧸ H).out = o at hq h1
  have hm : o * (o⁻¹ * g) = g := by group
  have e1 : η₁.1 g = η₁.1 o * η₁.1 (o⁻¹ * g) := by rw [← map_mul, hm]
  have e2 : η₂.1 g = η₂.1 o * η₂.1 (o⁻¹ * g) := by rw [← map_mul, hm]
  rw [e1, e2, η₁.2 _ (Subgroup.mem_subgroupOf.1 hq), η₂.2 _ (Subgroup.mem_subgroupOf.1 hq)]
  exact congrArg (· * 1) h1

theorem ker_open (η : ArtinGalois.Fam.TwistedEulerPolynomials₂.ChK K K') : IsOpen (η.1.ker : Set (Gal K)) := by
  have hO : IsOpen (((Gal K').subgroupOf (Gal K) : Subgroup (Gal K)) : Set (Gal K)) :=
    (IntermediateField.fixingSubgroup_isOpen K').preimage continuous_subtype_val
  refine Subgroup.isOpen_mono (fun g hg => ?_) hO
  rw [MonoidHom.mem_ker]
  exact η.2 g (Subgroup.mem_subgroupOf.1 hg)

theorem exists_out (hc : ArtinGalois.Data.CycExt f K K') (hf : f ≠ 1) : ∃ s ∈ Gal K, s ∉ Gal K' := by
  by_contra hn
  push Not at hn
  have h1 : (Gal K').relIndex (Gal K) = 1 := Subgroup.relIndex_eq_one.2 hn
  have h3 : (Gal K').relIndex (Gal K) = f := ArtinGaloisProofs.b1_b91.relIndex_cyc hc
  rw [h3] at h1
  exact hf h1

theorem eq_of_gal_le (hc : ArtinGalois.Data.CycExt f K K') (h : Gal K ≤ Gal K') : K' = K := by
  have h1 : (Gal K').relIndex (Gal K) = 1 := Subgroup.relIndex_eq_one.2 h
  have h3 : (Gal K').relIndex (Gal K) = f := ArtinGaloisProofs.b1_b91.relIndex_cyc hc
  rw [h3] at h1
  have h2 := hc.2.2.1
  rw [h1, one_mul] at h2
  exact (IntermediateField.eq_of_le_of_finrank_eq hc.1 h2.symm).symm

theorem one_of_le (h : Gal K ≤ Gal K') (η : ArtinGalois.Fam.TwistedEulerPolynomials₂.ChK K K') : η.1 = 1 :=
  MonoidHom.ext fun g => η.2 g (h g.2)

end gal

theorem absNorm_of_eq {K K' : Fld} [NumberField K] [NumberField K'] (hK : K' = K) {w : RamanujanSelberg.Pl K} {w' : RamanujanSelberg.Pl K'}
    (h : PlaceLiesAbove w' w) : Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal := by
  subst hK
  obtain ⟨P, -, h1, h2⟩ := h
  rw [← h1, ← h2]

theorem liesOver_unique₂ {A B : Fld} [NumberField A] [NumberField B] (h : A ≤ B) {w : RamanujanSelberg.Pl B} {v₁ v₂ : RamanujanSelberg.Pl A}
    (h₁ : PlaceLiesAbove w v₁) (h₂ : PlaceLiesAbove w v₂) : v₁ = v₂ :=
  (ArtinGaloisProofs.CyclicTowerPrimeRefinement.under_of_over₂ h h₁).symm.trans (ArtinGaloisProofs.CyclicTowerPrimeRefinement.under_of_over₂ h h₂)

theorem off_const {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) (hw : ∀ v, PlaceLiesAbove w v → v ∉ D.S0) :
    Off D (fun _ => w) := by
  have hfin : {n : ℕ | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}.Subsingleton := by
    intro n₁ hn₁ n₂ hn₂
    obtain ⟨v₁, hv₁, ho₁⟩ := hn₁
    obtain ⟨v₂, hv₂, ho₂⟩ := hn₂
    have e := liesOver_unique₂ D.hFK ho₁ ho₂
    subst e
    have key : ∀ n, v₁ ∈ D.AuxiliaryPlaceSet₂ n → ∃ i, D.q i n = v₁ := by
      intro n h
      unfold Datum.AuxiliaryPlaceSet₂ at h
      split_ifs at h with hz
      · exact absurd h (Set.notMem_empty _)
      · exact h
    rcases hv₁ with h | h
    · exact absurd h (hw _ ho₁)
    rcases hv₂ with h' | h'
    · exact absurd h' (hw _ ho₁)
    obtain ⟨i, hi⟩ := key n₁ h
    obtain ⟨i', hi'⟩ := key n₂ h'
    have := @D.hq (i, n₁) (i', n₂) (hi.trans hi'.symm)
    exact (Prod.ext_iff.1 this).2
  have : {n : ℕ | D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w}ᶜ ∈ (Filter.cofinite : Filter ℕ) :=
    (Set.Subsingleton.finite hfin).compl_mem_cofinite
  exact Filter.hyperfilter_le_cofinite this

theorem isTotallyComplex_K {B : Base} (D : Datum B) : IsTotallyComplex D.K := ArtinGaloisProofs.CyclicTowerPrimeRefinement.totCx_of_le D.hEK

end ArtinGaloisProofs.TwistedEulerPolynomials₂
