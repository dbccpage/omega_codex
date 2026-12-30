import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.LocalLanglandsBridge
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGalois.Fam.F8B_lev
open DworkFamily.St (Fld)
open LocalCorrespondence (lf)

def PrincipalCongruenceSet₃ {x : LocalCorrespondence.LF} (n : ℕ) (I : Set x.K) : Set (GL (Fin n) x.K) :=
  {k | (∀ i j, Valued.v (k.val i j) ≤ 1) ∧ (∀ i j, Valued.v (k⁻¹.val i j) ≤ 1) ∧
    ∀ i j, ∃ c ∈ I, Valued.v (k.val i j - if i = j then 1 else 0) ≤ Valued.v c}

def Triv {x : LocalCorrespondence.LF} {n : ℕ} (a : LocalCorrespondence.ArtinMapFamily) (U : Fin n → LocalCorrespondence.WD x 1) (I : Set x.K) : Prop :=
  ∀ (u : x.W) (j : Fin n), (∃ c ∈ I, Valued.v (((a x u : x.Kˣ) : x.K) - 1) ≤ Valued.v c) → LocalCorrespondence.LF.deg u = 0 →
    (U j).ρ u 0 0 = 1

def LevSet {x : LocalCorrespondence.LF} (I : Set x.K) : Prop := (∃ c ∈ I, c ≠ 0) ∧ ∀ c ∈ I, Valued.v c ≤ 1

def LevDn : Prop := LocalCorrespondence.LLC → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (V : LocalCorrespondence.WD x n) (U : Fin n → LocalCorrespondence.WD x 1) (I : Set x.K),
    LevSet I → LocalCorrespondence.WD.Iso (r x n σ) V → LocalCorrespondence.WD.IsSum U 0 V →
    (∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ PrincipalCongruenceSet₃ n I, σ.π k y = y) → Triv a U I

def LevUp : Prop := LocalCorrespondence.LLC → ∀ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec), LocalCorrespondence.IsLocalLanglandsData a ε r →
  ∀ (x : LocalCorrespondence.LF) (n : ℕ) (σ : LocalCorrespondence.Irr x n) (V : LocalCorrespondence.WD x n) (U : Fin n → LocalCorrespondence.WD x 1) (I : Set x.K),
    LevSet I → (∀ c ∈ I, Valued.v c < 1) → LocalCorrespondence.WD.Iso (r x n σ) V → LocalCorrespondence.WD.IsSum U 0 V → Triv a U I →
    ∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ PrincipalCongruenceSet₃ n I, σ.π k y = y

def LocalComponentIsotypic : Prop := ∀ (K : Fld) [NumberField K] (n : ℕ) (φ ψ : RamanujanSelberg.G K n → ℂ) (w : RamanujanSelberg.Pl K) (σ : LocalCorrespondence.Irr (lf w) n),
  0 < n → ArtinGalois.Fam.IsAlmostSphericalCuspForm φ → ArtinGalois.Aut.Loc w φ σ → ψ ∈ ArtinGalois.Aut.SatakeSpan φ → ψ ≠ 0 →
  (∀ S : ∀ w' : RamanujanSelberg.Pl K, Set (GL (Fin n) (w'.adicCompletion K)), (∀ w', S w' ⊆ RamanujanSelberg.KO w' n) →
    (∀ w', w' ≠ w → ∀ k ∈ S w', ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w' k) = ψ g) →
    ∃ j : σ.V →ₗ[ℂ] (RamanujanSelberg.G K n → ℂ), Function.Injective j ∧ (∀ h y g, j (σ.π h y) g = j y (g * RamanujanSelberg.finitePlaceEmbedding w h)) ∧
      ∀ y, j y ∈ ArtinGalois.Aut.SatakeSpan φ ∧ ∀ w', w' ≠ w → ∀ k ∈ S w', ∀ g, j y (g * RamanujanSelberg.finitePlaceEmbedding w' k) = j y g) ∧
  ∀ S : Set (GL (Fin n) (w.adicCompletion K)), S ⊆ RamanujanSelberg.KO w n → (∀ k ∈ S, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding w k) = ψ g) →
    ∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ S, σ.π k y = y

def N_join : Prop := LevDn → LevUp → LocalComponentIsotypic → N_InLev
def IsotypicOfSameSpace : Prop := NonzeroMembersCuspidalSameSpace → LocalComponentIsotypic
end ArtinGalois.Fam.F8B_lev
