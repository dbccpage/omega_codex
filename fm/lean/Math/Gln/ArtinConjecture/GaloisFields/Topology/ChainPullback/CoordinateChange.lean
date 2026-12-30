import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.TypeChangePullback
import Gln.ArtinConjecture.GaloisFields.Topology.ChainPullback.ComplexConjugation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CoordinateChangeLabels
open ArtinGalois.Z ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X Y : Setup K N)

theorem phi_eq : ArtinGalois.FundamentalChainPullback.phi X Y = ArtinGaloisProofs.z4phi.phi X Y := rfl

theorem phi_phi (x : X.H) : ArtinGalois.FundamentalChainPullback.phi Y X (ArtinGalois.FundamentalChainPullback.phi X Y x) = x := ArtinGaloisProofs.z4phi.phi_phi X Y x

theorem phi_cone (x : X.H) : ArtinGalois.FundamentalChainPullback.phi X Y x ∈ Y.cone ↔ x ∈ X.cone := ArtinGaloisProofs.z4phi.phi_cone X Y x

theorem detProduct_phi (x : X.H) : Y.detProduct₂ (ArtinGalois.FundamentalChainPullback.phi X Y x) = X.detProduct₂ x := ArtinGaloisProofs.z4phi.detProduct_phi_eq X Y x

theorem vectorLength_phi (x : X.H) (v : Fin N → K) : Y.columnLength (ArtinGalois.FundamentalChainPullback.phi X Y x) v = X.columnLength x v :=
  ArtinGaloisProofs.z4phi.vectorLength_phi_eq X Y x v

theorem phi_act (g : GL (Fin N) K) (x : X.H) :
    ArtinGalois.FundamentalChainPullback.phi X Y (X.act g x) = Y.act g (ArtinGalois.FundamentalChainPullback.phi X Y x) := ArtinGaloisProofs.z4phi.phi_act X Y g x

theorem card_Φ : Fintype.card Y.Φ = Fintype.card X.Φ := ArtinGaloisProofs.z4phi.card_Φ X Y
end ArtinGaloisProofs.CoordinateChangeLabels
