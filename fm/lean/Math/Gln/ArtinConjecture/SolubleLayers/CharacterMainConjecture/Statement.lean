import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.StatementOrdinary
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.AlmostPrimitiveConditions

noncomputable section
namespace ArtinSoluble.C
open Z Filter Topology Lines

variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {ν : Type} [Fintype ν] [DecidableEq ν]

variable (B L) in
def locGroup (g : GQ) : Subgroup (PadicHodge.Γ p) := Subgroup.closure {s | ofAbsGaloisRat p (B.loc g s) ∈ L}

variable (B L) in
def localElementInGaloisGroup (g : GQ) (s : PadicHodge.Γ p) : L.toSubgroup := inK _ (ofAbsGaloisRat p (B.loc g s))

variable (F : Flip B) (τ : GQ) (V : MatRep L.toSubgroup ν (PadicAlgCl p)) (S : Set (Place p))

def strict : Set (Place p) := S \ (above p (B.P false) ∪ F.mix)

structure LocCond (g : GQ) (c : PadicHodge.Γ p → ν → PadicAlgCl p) : Prop where
  cocycle : c ∈ P.Z1 (locGroup B L g) (P.ofMatrix (V ∘ localElementInGaloisGroup B L g))
  ker : g ∈ F.embeddingsOver₂ τ → P.KerExpStar (locGroup B L g) (P.ofMatrix (V ∘ localElementInGaloisGroup B L g)) (P.idem p (Z.resDeg F.k F.v) 0) c
  im : g ∈ F.embeddingsOver₂ (Qb.conj * τ) → P.ImExp (locGroup B L g) (P.ofMatrix (V ∘ localElementInGaloisGroup B L g)) (P.idem p (Z.resDeg F.k F.v) 0) c

structure Regular (B : Base p) : Prop where
  atP : ∀ g ∈ B.type false, P.Generic (locGroup B L g) (P.ofMatrix (V ∘ localElementInGaloisGroup B L g))
  atPbar : ∀ g ∈ B.type true, ¬ P.HasBePeriod (locGroup B L g) (P.ofMatrix (V ∘ localElementInGaloisGroup B L g))
  tame : ∀ w ∈ S \ pPlaces p, localInv V.lin w = ⊥

def flipCocycles (T : Set (Place p)) : Set (L.toSubgroup → ν → PadicAlgCl p) :=
  {h | h ∈ V.selmerCocyclesTrivialOn ℤ_[p] T (strict F S) ∧ ∀ g, LocCond F τ V g (h ∘ localElementInGaloisGroup B L g)}

variable (p) in
abbrev IntegersOfPadicAlgCl : Type := integralClosure ℤ_[p] (PadicAlgCl p)

structure IsInduced (π : ℕ → Form) (ρ : MatRep L.toSubgroup ν (PadicAlgCl p)) (χ : Twist L) (α : Form)
    (ψ : GQ → ℂ_[p]) : Prop where
  mu : ∀ g ∈ L, (p : ℤ_[p]) ∣ eps p g - 1
  isPadicAvatar₃ : α.IsPadicAvatar B.ι ψ
  ind : ∀ᶠ m in NatHyperfilter, (π m).IsInd α ∧ (π m).N = Fintype.card ν
  basis : ∃ s : ν → L.toSubgroup, ∀ g i j, (ρ g i j : ℂ_[p]) = Set.indicator α.G ψ (toAbsoluteGalois p ↑((s i)⁻¹ * g * s j))
  pro_ψ : ∀ g ∈ α.G, ‖ψ g - 1‖ < 1
  pro_χ : ∀ g, ‖(χ g : PadicAlgCl p) - 1‖ < 1
  centre : ∀ g ∈ F.embeddingsOver₂ τ, ∀ i ∈ α.wt g, ∀ j ∈ α.wt (Qb.conj * g), (i + j : ℤ) + B.wt χ g + B.wt χ (Qb.conj * g) = 1

structure IsTame {σ : Type} (t : Coords L σ) : Prop where
  unr : UnrOut S t
  triv : ∀ w ∈ pPlaces p, TrivOn t.toMonoidHom w.D

structure IsDepth (n : ℕ) (θ : Twist L) : Prop where
  unr : UnrOut S θ
  finite : ∃ k : ℕ, ∀ g, θ g ^ p ^ k = 1
  cyclotomic : ∀ w ∈ pPlaces p, ∃ c : ℤ_[p]ˣ →* (PadicAlgCl p)ˣ,
    (∀ u : ℤ_[p]ˣ, (p : ℤ_[p]) ∣ u - 1 → (c u = 1 ↔ (p : ℤ_[p]) ^ n ∣ u - 1)) ∧
    ∀ g : L.toSubgroup, ↑g ∈ w.I → θ g = c (eps p g)

def FlippedChartCorollary (𝒞 : Coeffs B) (F : Flip B) : Prop :=
  ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A) k (Θ : Flipped X 𝒞 F k) (y : A →+* 𝒞.C),
    𝒞.emb.comp y ∈ X.pts →
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (ρ : MatRep L.toSubgroup ν (PadicAlgCl p)) τ S χ α ψ,
    IsInduced F τ (X.π (𝒞.emb.comp y)) ρ χ α ψ → IsLevel L S → X.S₀ ⊆ S → F.MemTwistComponent k τ S χ →
  ∀ V, V = ρ.twist χ.toMonoidHom → Regular V S B →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : ι → Marked p) (ℓ : ι → ν → PadicAlgCl p) (t : Coords L (ι ⊕ ι)),
    IsNew L S Q → (∀ i, IsLineMat 1 (V (inK _ (Q i).φ)) (ℓ i) 0 0) → IsTame (S ∪ primes L Q) t →
    (∀ i, t (inK _ (Q i).τ) = .ofAdd (Pi.single (.inl i) 1) ∧ t (inK _ (Q i).φ) = .ofAdd (Pi.single (.inr i) 1)) →
    ∃ D : Finset ι → 𝒞.C, Expansion.HasExpansion MvPowerSeries.constantCoeff (Θ.series y τ (S ∪ primes L Q) χ t)
        (fun i => MvPowerSeries.X (.inl i)) (fun i => -MvPowerSeries.X (.inr i)) D ∧
      (∀ J, D J ≠ 0 ↔ ∀ h ∈ flipCocycles F τ V S (S ∪ primes L Q), (∀ i, sf L Q ℓ h (Charts.sel J i) = 0) →
        h ∈ LinearMap.range (cobd V.lin)) ∧
      ∀ h : ι → L.toSubgroup → ν → PadicAlgCl p, (∀ j, h j ∈ flipCocycles F τ V S (S ∪ primes L Q)) → ∀ J J',
        (Matrix.of fun i j => sf L Q ℓ (h j) (Charts.sel J' i)).det • D J =
          (Matrix.of fun i j => sf L Q ℓ (h j) (Charts.sel J i)).det • D J'

structure BigChar (M : LimitField p) (S : Set (Place p)) where
  A : Type
  [ring : CommRing A]
  [cnl : CA.IsCNL A]
  [alg : Algebra ℤ_[p] A]
  ρ : MatRep M.toSubgroup Unit A
  rep : ρ.IsRep A S

attribute [instance] BigChar.ring BigChar.cnl BigChar.alg

def IsTwistedSelmerDeterminant {M : LimitField p} {O ι σ : Type} [CommRing O] [Algebra ℤ_[p] O] [Fintype ι] [DecidableEq ι] (r : MatRep M.toSubgroup Unit O)
    (T Z : Set (Place p)) (z : Place p) (c : ι → 𝔾 p →₀ O) (t : Coords L σ) (ξ : MvPowerSeries σ O) : Prop :=
  ∃ (Λ : BigChar M T) (Δ : _) (f : Λ.A →ₐ[ℤ_[p]] MvPowerSeries σ O), Gal.IsGal Λ.A Λ.ρ T Z z Δ ∧
    (∀ (g : M.toSubgroup) m, (f (Λ.ρ g () ())).coeff m =
      r g () () * algebraMap ℤ_[p] O (m.prod fun i k => Ring.choose ((t (inK _ g)).toAdd i) k)) ∧
    ξ = Gal.app (f ∘ Δ) fun i => (c i).mapRange MvPowerSeries.C (map_zero _)

def HasForms {M : LimitField p} {S : Set (Place p)} {I C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] {r : ℕ}
    (Λ : BigChar M S) (Z : Set (Place p)) (z : Place p) (w : Fin r → Place p) (𝓕 : Filter I) (χ : I → M.toSubgroup → ℂ_[p])
    (Θ : I → Set (Place p) → (L.toSubgroup → PadicAlgCl p) → C) : Prop :=
  ∃ (f : I → Λ.A →ₐ[ℤ_[p]] IntegersOfPadicAlgCl p) (c : I → Fin r → 𝔾 p →₀ IntegersOfPadicAlgCl p) (a : I → IntegersOfPadicAlgCl p), Tendsto (fun i => ‖(a i).1‖) 𝓕 (𝓝 1) ∧
    (∀ᶠ i in 𝓕, (∀ g, ((f i (Λ.ρ g () ())).1 : ℂ_[p]) = χ i g) ∧ (Λ.ρ.map (f i).toRingHom).IsRep ℤ_[p] S ∧
      Gal.IsPrim ℤ_[p] (Λ.ρ.map (f i).toRingHom) w (c i) (a i)) ∧
    ∀ T, IsLevel L T → S ⊆ T → ∀ (σ : Type) [Fintype σ] (t : Coords L σ), IsTame T t →
      ∃ u : I → MvPowerSeries σ C, Tendsto (fun i => ‖(u i).constantCoeff‖) 𝓕 (𝓝 1) ∧
        ∀ᶠ i in 𝓕, ∃ ξ, IsTwistedSelmerDeterminant (Λ.ρ.map (f i).toRingHom) T (Z ∪ T \ S) z (c i) t ξ ∧
          ∀ m, Θ i T (binom t m) = (u i * ξ.map ((algebraMap (PadicAlgCl p) C).comp (algebraMap _ _))).coeff m

def CriticalTwistCharacterTheorem (𝒞 : Coeffs B) (F : Flip B) : Prop :=
  ∀ τ (M : LimitField p) S, F.Induces τ → IsLevel M S → ∃ (r : ℕ) (w : Fin r → Place p) (Λ : BigChar M S),
  ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A) k (Θ : Flipped X 𝒞 F k) (y : A →+* 𝒞.C),
    𝒞.emb.comp y ∈ X.pts →
  ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (ρ : MatRep L.toSubgroup ν (PadicAlgCl p)) χ α ψ,
    IsInduced F τ (X.π (𝒞.emb.comp y)) ρ χ α ψ → M ≤ L → (∀ g, g ∈ M ↔ toAbsoluteGalois p g ∈ α.G) → IsLevel L S → X.S₀ ⊆ S →
  ∀ S' π' (e : ℕ), IsSetSeq S S' → F.IsCrit τ (X.π (𝒞.emb.comp y)) S' χ π' →
    (∀ᶠ m in NatHyperfilter, (e : ℤ) = ∑ᶠ (σ : GQ ⧸ (π' m).G) (_ : σ.out ∈ F.embeddingsOver₂ (Qb.conj * τ)), ∑ k ∈ (π' m).wt σ.out, (2 * k - 1)) →
  ∀ z ∈ S \ pPlaces p, Gal.Defect M S (strict F S) z r ∧ Gal.Placed M (S \ strict F S) w ∧
  ∀ (𝓕 : Filter ℕ) (n : ℕ → ℕ) (θ : ℕ → Twist L), Tendsto n 𝓕 atTop → (∀ᶠ i in 𝓕, IsDepth S (n i) (θ i)) →
    HasForms Λ (strict F S) z w 𝓕 (fun i g => ψ (toAbsoluteGalois p g) * (((χ * θ i) (inK _ g) : PadicAlgCl p) : ℂ_[p]))
      fun i T f => (p : 𝒞.C) ^ (n i * e) * Θ.val y τ T (χ * θ i) f

end ArtinSoluble.C
