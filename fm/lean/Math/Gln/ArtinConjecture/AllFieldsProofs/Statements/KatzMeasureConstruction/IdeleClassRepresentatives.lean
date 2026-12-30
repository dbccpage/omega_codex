import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.GlobalTateIntegral
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def HeadData : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
    ∃ (Uw : ∀ w : FinitePlaceType K, Subgroup (GL (Fin 1) (w.adicCompletion K))) (U : Subgroup (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1)),
      IsOpenIn U ∧ (∀ x, x ∈ U ↔ ∀ w, ArtinGalois.Z.cpt w x ∈ Uw w) ∧ (∀ w, w ∉ S → Uw w = RamanujanSelberg.KO w 1) ∧
      ∃ A : Finset (ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1), (∀ a ∈ A, ∀ w ∈ S, ArtinGalois.Z.cpt w a = 1) ∧
        Set.BijOn (fun a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 => (QuotientGroup.mk a : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1 ⧸ ((ArtinGalois.Z.iK K 1).range ⊔ U))) A Set.univ ∧
      ∃ (n : ℕ) (u : Fin n → Kˣ), n + 1 = ArtinSoluble.L.Op.top K 1 ∧
        (∀ i, ∃ v : (𝓞 K)ˣ, ((v : 𝓞 K) : K) = (u i : K)) ∧ Function.Injective (fun v : Fin n → ℤ => ∏ i, u i ^ v i) ∧
        Subgroup.closure (Set.range u) = U.comap ((ArtinGalois.Z.iK K 1).comp gl1)

end ArtinAllFieldsProofs.Z.X
