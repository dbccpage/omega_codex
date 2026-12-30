import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.AllPrimesStatements
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelAbove

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped NumberField Classical Pointwise
open NumberField ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G

namespace ArtinAllFieldsLemmas.ReciprocityGaloisCharacter

variable {p : ℕ} [Fact p.Prime]

theorem inertia_mem_galKer (K : IntermediateField ℚ Qb) [NumberField K] {S : Set QPlace}
    (hS : IsFinitePlaceSet K.fixingSubgroup S) {v : QPlace} (hv : v ∉ S) (i : K.fixingSubgroup) (hi : (i : GQ) ∈ v.I) :
    i ∈ galKer K (levelOf K S) := by
  refine Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_right (Subgroup.subset_normalClosure ⟨v, ?_, hi⟩))
  rintro w ⟨v', hv', hw⟩ e
  have := v.isMaximal.isPrime
  have := v'.isMaximal.isPrime
  obtain ⟨g, hg, he⟩ := ArtinAllFieldsLemmas.ExtensionFieldLevel.trans_primes K v'.ideal v.ideal (hw.trans e.symm)
  have h : g • v' = v := QPlace.ext ((QPlace.smul_ideal g v').trans he.symm)
  exact hv (h ▸ hS.stable g hg v' hv')

theorem charOfRec : CharOfRec (p := p) := by
  intro K _ S hS rec hrec χ hχ
  let f : K.fixingSubgroup → ℂ_[p] := fun g => (χ (rec.symm (QuotientGroup.mk g)) : ℂ_[p])
  let χ' : GQ → ℂ_[p] := fun g => if h : g ∈ K.fixingSubgroup then f ⟨g, h⟩ else 1
  have hval : ∀ g : K.fixingSubgroup, χ' g = f g := fun g => dif_pos g.2
  have hcont : Continuous f := 
    Continuous.comp (f := fun g : K.fixingSubgroup => rec.symm (QuotientGroup.mk g)) (g := fun x => (χ x : ℂ_[p]))
      hχ (hrec.2.1.comp continuous_quotient_mk')
  have hchar : IsChar K.fixingSubgroup S χ' := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      have : Set.domRestrict (K.fixingSubgroup : Set GQ) χ' = f := funext fun g => hval g
      rw [this]
      exact hcont
    · exact (hval 1).trans (by simp [f])
    · intro a ha b hb
      have hmul : ∀ x y : K.fixingSubgroup, f (x * y) = f x * f y := fun x y => by
        simp only [f, QuotientGroup.mk_mul, map_mul, Units.val_mul]
      have := (hval (⟨a, ha⟩ * ⟨b, hb⟩)).trans (hmul _ _)
      rwa [← hval, ← hval] at this
    · intro v hv i hiG hi
      have h0 : (QuotientGroup.mk ⟨i, hiG⟩ : K.fixingSubgroup ⧸ galKer K (levelOf K S)) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (inertia_mem_galKer K hS hv ⟨i, hiG⟩ hi)
      exact (hval ⟨i, hiG⟩).trans (by simp [f, h0])
  refine ⟨χ', hchar, fun g => ?_⟩
  show (χ g : ℂ_[p]) = χ' ((rec g).out : GQ)
  rw [hval]
  simp [f]

end ArtinAllFieldsLemmas.ReciprocityGaloisCharacter

theorem ArtinAllFieldsProofs.Z.G.charOfRecAll_holds : ArtinAllFieldsProofs.Z.G.CharOfRecAll := by
  unfold ArtinAllFieldsProofs.Z.G.CharOfRecAll
  intro p _
  exact ArtinAllFieldsLemmas.ReciprocityGaloisCharacter.charOfRec
