import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Spaces.CyclicTowerDefs
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinAllFields.Tr
open CategoryTheory ArtinSoluble Iwasawa

variable {W R Γ : Type} [CommRing W] [CommRing R] [CommGroup Γ] [TopologicalSpace Γ]

def IsFunctions (φ : W →+* R) (L : Set Γ) (E : ModuleCat.{0} (Iwasawa W Γ)) : Prop :=
  ∃ e : E →+ (Γ → R), Function.Injective e ∧ Set.range e = {f | IsLocallyConstant f ∧ ∀ l ∈ L, ∀ x, f (l * x) = f x} ∧
    ∀ (w : W) (γ x : Γ) (v : E), e ((algebraMap W (Iwasawa W Γ) w * of W γ) • v) x = φ w * e v (γ * x)

def tor {A : Type} [CommRing A] (E : ModuleCat.{0} A) (I : Ideal A) (i : ℕ) : ModuleCat.{0} A := ((Tor _ i).obj E).obj (.of A (A ⧸ I))

variable {p n : ℕ} [Fact p.Prime] {κ Λ : Type} [Field κ] [CharP κ p] [PerfectRing κ p] [CommGroup Λ] {σ : MulAut Λ}

def Tower.IsLayer (T : Tower p κ n σ) (φ : WittVector p κ →+* R) (k : ℕ) (ν : Λ → Γ) (L : Set Γ)
    (I : Ideal (Iwasawa (WittVector p κ) Γ)) : Prop :=
  ∃ (E : _) (d : ℕ), IsFunctions φ L E ∧ (∀ i < d, Subsingleton (T.H φ k i)) ∧ ∀ i, ∃ e : T.H φ k (i + d) ≃+ tor E I i,
    ∀ (b : κˣ) (t : Λ) (x : T.H φ k (i + d)), e (MonoidAlgebra.single t (φ (teich p κ b)) • x) =
      (algebraMap _ (Iwasawa (WittVector p κ) Γ) (teich p κ b) * of _ (ν t)) • e x

end ArtinAllFields.Tr
