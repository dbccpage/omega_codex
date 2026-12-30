import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Layers
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FixedPrimes
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.Main.LayerFamilies
open Filter Polynomial NumberField
open ArtinGalois.Fam (Coef Datum Lies DatumLiesOver DatumOf WeightDiamondIwasawaAlgebra SrW Off IsCuspidalBaseChange₃ IsFamilyBaseChangeMap PowRoots)
open DworkFamily.St (Gal)
open PadicHodge (Qp)
variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : Coef B} {G G' G'' : Ground Δ c} {Bz : Z.Base B.p} {K K' : LimitField B.p}
  {X : Z.Family Bz K G.fam.HeckeRingScalarExtension} {X' : Z.Family Bz K' G'.fam.HeckeRingScalarExtension}

theorem _root_.ArtinSoluble.Main.Partner.coherent (G : Ground Δ c) (low : G.D.F = Δ.d9.F) : ∃ (I : Type) (E : I → Datum B), (∀ i, DatumOf Δ.d11 (E i)) ∧
    (∀ F, ArtinGalois.Data.Ground Δ.d9.F Δ.d10.Ω F → ∃ i, (E i).F = F) ∧ (∀ i, Nonempty (DatumLiesOver G.D (E i))) ∧
    ∀ i j, ArtinGalois.Fam.Reach (E i).F (E j).F → Nonempty (DatumLiesOver (E i) (E j)) := by
  obtain ⟨I, ⟨s⟩⟩ := @ArtinGalois.ReciprocityTheoremAssembly.n_K_sk_holds _ ArtinSoluble.L.Fix.fIn B ⟨Δ.d1, Δ.d2, Δ.d3, Δ.d4, Δ.d5, Δ.d6, Δ.d7, Δ.d8, Δ.d9, Δ.d10, Δ.d11, Δ.base, Δ.toC⟩
    G.D G.A ⟨G.datumOf, G.initialFamilyOf, G.isOmega₂⟩ low
  exact ⟨I, s.D, fun i => (s.gr i).1, s.all, s.ov, s.coh⟩

end ArtinSoluble.Main.LayerFamilies
