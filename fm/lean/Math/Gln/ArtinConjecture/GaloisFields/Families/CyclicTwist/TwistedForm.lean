import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.FormStatement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ToralForms.UnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PlacesAndFrobenius
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.RamifiedPlaces

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TwistedFormLevel
open ArtinGalois.Fam
open DworkFamily.St (Fld Gal IsFrob Zb AbsGaloisRat)

theorem embeddingParameter_of_complexParameter {K : Fld} [NumberField K] {m : ℕ} {φ : RamanujanSelberg.G K m → ℂ} {w : InfinitePlace K} (hw : w.IsComplex)
    {P : Multiset (ℤ × ℂ)} (h : ArtinGalois.Aut.HasComplexLocalParameter w hw φ P) : HasEmbeddingParameter w.embedding φ P := by
  intro w' hw'
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have e : w = w' := by rw [← InfinitePlace.mk_embedding w, he, InfinitePlace.mk_embedding]
    subst e
    exact h
  · have e : w = w' := by
      rw [← InfinitePlace.mk_embedding w, he, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding]
    subst e
    exact absurd (ComplexEmbedding.isReal_iff.2 he.symm) (InfinitePlace.isComplex_iff.1 hw)

variable {B : Base} {D : Datum B}

theorem complexParameter_of_embeddingParameter_imp {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} (hp : ∀ e P, HasEmbeddingParameter e φ P → HasEmbeddingParameter e φ' P) {w : InfinitePlace D.K}
    (hw : w.IsComplex) {P : Multiset (ℤ × ℂ)} (h : ArtinGalois.Aut.HasComplexLocalParameter w hw φ P) : ArtinGalois.Aut.HasComplexLocalParameter w hw φ' P :=
  (hp _ _ (embeddingParameter_of_complexParameter hw h) w hw).1 rfl

theorem unr_tw {n : ℕ} {η : Gal D.K →* ℂˣ} {φ φ' : RamanujanSelberg.G D.K D.N → ℂ} (hoff : ArtinGalois.Fam.TwistedLimitPoints.Off D n φ)
    (ht : ArtinGalois.Fam.TwistedLimitPoints.IsTwist D n η φ φ') {w : RamanujanSelberg.Pl D.K} (hw : ¬ D.LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w) : UnrAt w φ' := by
  obtain ⟨a, ha⟩ := hoff w hw
  obtain ⟨P, hP⟩ := ArtinGaloisProofs.DescentsExistUnique.exists_lies w
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.DescentsExistUnique.ex_frob hP
  exact ⟨_, (ht.2.2.2 w hw P ⟨f, hf.1⟩ hP hf _).2 ⟨a, ha, rfl⟩⟩

theorem twist_form (hI : AutomorphicInputs) {n : ℕ} (hn : n ≠ 0) {η : Gal D.K →* ℂˣ} {χ : Arith D} {φ φ' : RamanujanSelberg.G D.K D.N → ℂ}
    (hF : IsForm n χ φ) (hoff : ArtinGalois.Fam.TwistedLimitPoints.Off D n φ) (ht : ArtinGalois.Fam.TwistedLimitPoints.IsTwist D n η φ φ') :
    IsForm n χ φ' := by
  obtain ⟨hC, hpar, hloc, -⟩ := id ht
  refine ⟨hC.1, hF.2.1, fun w hw τ => ⟨fun h => complexParameter_of_embeddingParameter_imp hpar hw ((hF.2.2.1 w hw τ).1 h),
    fun h => complexParameter_of_embeddingParameter_imp hpar hw ((hF.2.2.1 w hw τ).2 h)⟩, fun w hw => ?_, ?_, fun v w ho => ?_, fun i w hn' ho => ?_⟩
  · obtain ⟨a, ψ, h1, h2, h3⟩ := unr_tw hoff ht (w := w)
      fun ⟨v, hv, ho⟩ => hw ⟨v, hv.imp (fun hv => ArtinGaloisProofs.LevelSubgroupCompactOpen.P_sub hv) id, ho⟩
    exact ⟨hC.2, ψ, h1, h2, a, h3⟩
  · have hN : 0 < D.N := by show 0 < B.p; have := B.h7; omega
    obtain ⟨ψ, hψ, hCψ, hsat⟩ := (hI.smo D.K D.N φ' hN hC).2.2
    refine ⟨ψ, hψ, hCψ.1.ne, fun w hw k hk g => ?_⟩
    have hw' : ¬ D.LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w := fun ⟨v', hv', ho'⟩ => by
      obtain ⟨v, hv, ho⟩ := hw
      obtain rfl := ArtinGaloisProofs.LocalLevelHeckeOperator.liesOver_unique₃ D ho ho'
      rcases hv' with hv' | hv'
      · exact hv.2 hv'
      · rw [Datum.AuxiliaryPlaceSet₂, if_neg hn] at hv'
        obtain ⟨i, rfl⟩ := hv'
        exact D.qS i n hv.1
    obtain ⟨a, ha⟩ := unr_tw hoff ht hw'
    exact (hsat w a ha).2.1 k (ArtinGaloisProofs.F8B_lev.congruenceSet_subset_integralPoints w hk) g
  · intro a ε r hL V V' hV
    exact hF.2.2.2.2.2.1 v w ho a ε r hL V V' ((hloc w ⟨v.1, Or.inl v.2, ho⟩ a ε r hL V).1 hV)
  · intro a ε r hL V V' hV
    refine hF.2.2.2.2.2.2 i w hn' ho a ε r hL V V' ((hloc w ⟨D.q i n, Or.inr ?_, ho⟩ a ε r hL V).1 hV)
    rw [Datum.AuxiliaryPlaceSet₂, if_neg hn]
    exact ⟨i, rfl⟩

end ArtinGaloisProofs.TwistedFormLevel

theorem ArtinGalois.Fam.TwistedLimitPoints.twForm_holds : ArtinGalois.Fam.TwistedLimitPoints.TwForm := by
  unfold ArtinGalois.Fam.TwistedLimitPoints.TwForm
  intro _ _ hI _ _ B D c A φ0 _ K1 K2 _ _ h1 h12 h2 l _ _ η _ _ _ n χ φ hn _ hF hoff φ' ht
  exact ArtinGaloisProofs.TwistedFormLevel.twist_form hI hn hF hoff ht
