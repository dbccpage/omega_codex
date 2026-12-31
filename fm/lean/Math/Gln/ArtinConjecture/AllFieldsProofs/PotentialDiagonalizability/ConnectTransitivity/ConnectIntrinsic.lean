import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.KisinCrystallineRing.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ConnectTransitive
open CharactersWithLocalConditions AutomorphyLiftingStatement

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem conn_of {k : Fld} {P : Ideal Zb} {h : LocalLiftingRing.HodgeTateWeightFamily p} {E : LocalLiftingRing.Cf p} {R : LocalLiftingRing.CompleteNoetherianLocalAlgebra E}
    {ρ : Rep n R.R} {I : Ideal R.R} {σ₁ σ₂ : Rep n (Ol p)} (hA : ArtinGalois.Loc.IsPadicPlace p k P)
    (r : ∀ g ∈ loc k P, red σ₁ g = 1) (c : ArtinGalois.Loc.CrysRing E k P h R ρ I)
    (o : LocalLiftingRing.OnQuot (loc k P) R ρ I σ₁ σ₂) : LocalLiftingRing.Conn (loc k P) (LocalLiftingRing.PH.S PadicHodge.D k k P h) σ₁ σ₂ :=
  ((LocalLiftingRing.bridge LocalLiftingRing.A.alg p n E (loc k P) σ₁ σ₂ R ρ c.fd (LocalLiftingRing.goodLoc p k P Fact.out hA.1 hA.2.1)
    (c.univ.congr fun g hg => (r g hg).symm)).2.2 _ I c.quot).1 o

theorem of_conn {k : Fld} {P : Ideal Zb} {h : LocalLiftingRing.HodgeTateWeightFamily p} {E : LocalLiftingRing.Cf p} {σ₁ σ₂ : Rep n (Ol p)}
    (hA : ArtinGalois.Loc.IsPadicPlace p k P) (fE : FiniteDimensional ℚ_[p] E) (lE : LocalLiftingRing.Large E k P)
    (r₁ : ∀ g ∈ loc k P, red σ₁ g = 1) (r₂ : ∀ g ∈ loc k P, red σ₂ g = 1)
    (c : LocalLiftingRing.Conn (loc k P) (LocalLiftingRing.PH.S PadicHodge.D k k P h) σ₁ σ₂) : ArtinGalois.Loc.Connect k P σ₁ σ₂ := by
  obtain ⟨⟨R, ρ, I, cr⟩, -⟩ := ArtinGalois.Loc.kisinCrystallineLiftingRings_holds p n k P h E hA fE lE
  unfold ArtinGalois.Loc.Connect
  refine ⟨fun g hg => ⟨r₁ g hg, r₂ g hg⟩, h, E, R, ρ, I, cr, c.S₁, c.S₂, ?_⟩
  exact ((LocalLiftingRing.bridge LocalLiftingRing.A.alg p n E (loc k P) σ₁ σ₂ R ρ fE (LocalLiftingRing.goodLoc p k P Fact.out hA.1 hA.2.1)
    (cr.univ.congr fun g hg => (r₁ g hg).symm)).2.2 _ I cr.quot).2 c

theorem conn_ht {k : Fld} {P : Ideal Zb} {h h' : LocalLiftingRing.HodgeTateWeightFamily p} {σ' σ'' : Rep n (Ol p)}
    (hA : ArtinGalois.Loc.IsPadicPlace p k P) (s : LocalLiftingRing.PH.S PadicHodge.D k k P h σ')
    (c : LocalLiftingRing.Conn (loc k P) (LocalLiftingRing.PH.S PadicHodge.D k k P h') σ' σ'') :
    LocalLiftingRing.Conn (loc k P) (LocalLiftingRing.PH.S PadicHodge.D k k P h) σ' σ'' := by
  have e := (PadicHodge.laws'.uniq n p k P σ' h' h hA c.rep₁ c.S₁.1).1 s.1
  exact c.mono fun τ r t => ⟨(PadicHodge.laws'.uniq n p k P τ h' h hA r t.1).2 e, t.2⟩

theorem conn_trans {k : Fld} {P : Ideal Zb} {h : LocalLiftingRing.HodgeTateWeightFamily p} {σ₁ σ₂ σ₃ : Rep n (Ol p)}
    (hA : ArtinGalois.Loc.IsPadicPlace p k P) (c₁ : LocalLiftingRing.Conn (loc k P) (LocalLiftingRing.PH.S PadicHodge.D k k P h) σ₁ σ₂)
    (c₂ : LocalLiftingRing.Conn (loc k P) (LocalLiftingRing.PH.S PadicHodge.D k k P h) σ₂ σ₃) :
    LocalLiftingRing.Conn (loc k P) (LocalLiftingRing.PH.S PadicHodge.D k k P h) σ₁ σ₃ :=
  (LocalLiftingRing.connEq LocalLiftingRing.A.alg LocalLiftingRing.goodLoc LocalLiftingRing.largeEx BreuilKisin.kisin_potentially_crystalline_lifting_rings n p k k P h σ₁ σ₂ hA le_rfl hA.1 c₁).1 σ₃ c₂

end ArtinAllFieldsProofs.ConnectTransitive
