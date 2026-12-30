import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.GaloisToAdelicCharacter
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} {S : Set QPlace} {χ' : GQ → ℂ_[p]}

def resUnits (h : IsChar K.fixingSubgroup S χ') : K.fixingSubgroup →* ℂ_[p]ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun g => χ' (g : GQ)
      map_one' := h.one
      map_mul' := fun a b => h.mul a a.2 b b.2 }

theorem resUnits_val (h : IsChar K.fixingSubgroup S χ') (g : K.fixingSubgroup) :
    (resUnits h g : ℂ_[p]) = χ' (g : GQ) := rfl

theorem resUnits_continuous (h : IsChar K.fixingSubgroup S χ') :
    Continuous fun g => (resUnits h g : ℂ_[p]) :=
  h.cont.domRestrict

theorem resUnits_ker_isClosed (h : IsChar K.fixingSubgroup S χ') :
    IsClosed ((resUnits h).ker : Set K.fixingSubgroup) := by
  have e : ((resUnits h).ker : Set K.fixingSubgroup) = (fun g => (resUnits h g : ℂ_[p])) ⁻¹' {1} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_singleton_iff, Units.val_eq_one]
  rw [e]
  exact isClosed_singleton.preimage (resUnits_continuous h)

theorem exists_under [NumberField K] (v : QPlace) : ∃ w : ArtinAllFieldsProofs.Z.FinitePlaceType K, v.ideal.under (𝓞 K) = w.asIdeal := by
  have : Algebra.IsIntegral (𝓞 K) AlgebraicIntegers₃ := Algebra.IsIntegral.tower_top (R := ℤ)
  have hm : (v.ideal.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) v.ideal
  exact ⟨⟨_, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField K)⟩, rfl⟩

theorem galKer_le_ker [NumberField K] (h : IsChar K.fixingSubgroup S χ') :
    galKer K (levelOf K S) ≤ (resUnits h).ker := by
  unfold galKer
  refine Subgroup.topologicalClosure_minimal _ ?_ (resUnits_ker_isClosed h)
  refine sup_le (Abelianization.commutator_subset_ker _) (Subgroup.normalClosure_le_normal ?_)
  rintro g ⟨v, hv, hg⟩
  have hS : v ∉ S := fun hmem => by
    obtain ⟨w, hw⟩ := exists_under (K := K) v
    exact hv w ⟨v, hmem, hw⟩ hw
  exact MonoidHom.mem_ker.2 (Units.ext (h.unr v hS g g.2 hg))

theorem brChar : AdelicCharOfGaloisChar (p := p) := by
  intro K _ S rec hrec χ' h
  let ψ : (K.fixingSubgroup ⧸ galKer K (levelOf K S)) →* ℂ_[p]ˣ :=
    QuotientGroup.lift _ (resUnits h) (galKer_le_ker h)
  have hval : ∀ q, (ψ q : ℂ_[p]) = χ' (q.out : GQ) := fun q => by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  have hψ : Continuous fun q => (ψ q : ℂ_[p]) := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    exact resUnits_continuous h
  exact ⟨ψ.comp rec.toMonoidHom, hψ.comp hrec.1, fun g => hval (rec g)⟩

end ArtinAllFieldsLemmas.GaloisToAdelicCharacter

theorem ArtinAllFieldsProofs.Z.G.adelicCharOfGaloisCharAllPrimes_holds : ArtinAllFieldsProofs.Z.G.AdelicCharOfGaloisCharAllPrimes := by
  intro p _
  exact ArtinAllFieldsLemmas.GaloisToAdelicCharacter.brChar
