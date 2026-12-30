import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defs
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Galois.Defs

noncomputable section
namespace ArtinSoluble.C.Mix
open Z Filter PadicHodge Lines
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p}

abbrev fixedGrp (K : LimitField p) : Subgroup GQ := K.toSubgroup.comap (ofAbsGaloisRat p)

structure IsAlgSeq (B : Base p) (T : Set (Place p)) (χ : Twist K) (k : GQ → ℤ) (S : ℕ → Set QPlace) (χ' : ℕ → GQ → ℂ_[p]) : Prop where
  level : IsSetSeq T S
  lim : IsFnSeq (fun g => emb (χ g : Qp p)) χ'
  alg : ∀ᶠ m in NatHyperfilter, Z.IsChar (fixedGrp K) (S m) (χ' m) ∧ IsAlg B (fixedGrp K) (χ' m) k
  const : ∃ n > 0, ∃ χ₀ : GQ → ℂ_[p], ∀ᶠ m in NatHyperfilter, ∀ g ∈ fixedGrp K, χ' m g ^ n = χ₀ g

def IsMonomial (H : Subgroup (Γ p)) (μ : Γ p → (Qp p)ˣ) : Prop :=
  ∃ (L : IntermediateField ℚ_[p] (Qp p)) (_ : FiniteDimensional ℚ_[p] L) (k : Rec.Emb p L → ℤ), L.fixingSubgroup = H ∧
    ∀ (U : Rec.Unif p L) g, Rec.IsSymbol U g → ((μ g : Qp p) : ℂ_[p]) = Rec.algChar k U.π

structure IsWtUnit (u : (GQ → ℤ) → ℂ_[p]) : Prop where
  norm : ∀ k, ‖u k‖ = 1
  add : ∀ k l, u (k + l) * u 0 = u k * u l

namespace Frame
variable (fr : Frame t K) (z : P.Roots p)

structure IsStar (χ : Twist K) (c : fr.Vec (𝕌 p)) : Prop where
  mem : ∀ i, ∀ g ∈ (c i).support, g ∈ (fr.place i).D ⊓ K.toSubgroup
  val : ∀ i (h : 𝔾 p → Qp p), h ∘ decAt B (fr.base i) ∈ P.Z1 (fr.H i) (P.ofChar (fr.loc χ i)) →
    Gal.val (c i) (emb ∘ h) = algebraMap ℂ_[p] _ (expStar z (fr.loc χ i) (fr.s i) (h ∘ decAt B (fr.base i)))

variable (W : Type) [CommRing W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)]

def den (a b : Fin fr.n → K.toSubgroup) (T : Set (Place p)) : Iwasawa W (Cl K.toSubgroup T) :=
  ∏ i, (Iwasawa.of W (toCl _ T (a i)) - 1) * (Iwasawa.of W (toCl _ T (b i)) - algebraMap W _ (algebraMap ℤ_[p] W (ArtinSoluble.eps p (b i))))

variable {W} in
structure IsZeta (u : (GQ → ℤ) → ℂ_[p]) {T : Set (Place p)} (d : Iwasawa W (Cl K.toSubgroup T)) (F : fr.Form T W) : Prop where
  form : fr.IsForm F
  val : ∀ χ k S χ' c, IsPt T χ → t.Crit k → IsAlgSeq B T χ k S χ' → fr.IsStar z χ c → ev T W χ d ≠ 0 →
    (k 1 + k Qb.conj = 0 → ∀ i, ¬ IsMonomial (fr.H i) (fr.loc χ i)) →
    Ultra.HasLim (fun m => u k * t.val (fixedGrp K) (S m) t.conn (χ' m) /
      ∏ i, ((-k (toAbsoluteGalois p (B.dec 1 (fr.s i) * fr.base i))).toNat.factorial : ℂ_[p])) (Mix.val F χ c / ev T W χ d)

structure HasZeta (u : (GQ → ℤ) → ℂ_[p]) (T₀ : Set (Place p)) : Prop where
  unit : IsWtUnit u
  level : IsLevel K T₀
  deep : ∀ w ∈ T₀ \ pPlaces p, w.IsDeep K
  ex : ∀ a b : Fin fr.n → K.toSubgroup, (∀ i, ↑(a i) ∈ (fr.place i).D ∧ ↑(b i) ∈ (fr.place i).D) →
    ∃ N > 0, ∀ T, IsLevel K T → T₀ ⊆ T → ∃ F, fr.IsZeta z u (fr.den W a b T ^ N) F

end Frame
end ArtinSoluble.C.Mix
