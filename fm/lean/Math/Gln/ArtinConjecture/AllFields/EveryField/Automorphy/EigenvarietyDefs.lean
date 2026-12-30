import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.SolutionDefs
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.LocalPathDefs
noncomputable section
namespace ArtinAllFields.EF.EveryFieldAutomorphy
open ArtinSoluble ArtinSoluble.L Gal
open RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {n : ℕ} {R : Type}

abbrev InV : Type := {v : WildPrime D.K // v.1.place ∈ D.V}
abbrev PrimeOutsideSet : Type := {v : WildPrime D.K // v.1.place ∉ D.V}

variable {D} in
def side {v : D.K.Prime} (c : Dec v → Mat n R) (g : Dec v) : Mat n R := if up v then c g else (c g⁻¹).transpose

def IsPin {𝒦 : PField p} {v : D.K.Prime} (e : 𝒦.fixingSubgroup ≃ₜ* Dec v) : Prop :=
  ∃ g, D.B.place g = v.place ∧ D.Moves g ∧ D.𝒦 g = 𝒦 ∧ ∀ s, (e s).1.1 = D.B.dec g s

abbrev Chars (R : Type) : Type := ∀ v : PrimeOutsideSet D, Dec v.1.1 → Fin D.N → R
variable {D} in
def IsChars [CommRing R] (δ : Chars D R) : Prop := ∀ v i, RankInduction₂.IsChar (δ v · i) ∧ ∀ g, ¬ IsUnit (δ v g i - 1)

abbrev Sup₂ : Type := Chars D (PadicAlgCl p) → (D.K.G → Mat (2 * D.b) (PadicAlgCl p)) → (TamePrime D.K → Fin D.N → PadicAlgCl p) → Prop
abbrev Sup₁ : Type := PadicAlgCl p → (InV D → Fin D.N → PadicAlgCl p) → Sup₂ D

variable {D} in
def Sup₂.SupportContains (Φ : Sup₂ D) (δ : Chars D R) (P : Sol D.K (2 * D.b) R) (f : R → PadicAlgCl p) : Prop :=
  Φ (fun v g i => f (δ v g i)) (P.map f).x (P.map f).η

variable (S : D.K.Lev) (E₀ : PField p) (Φ : Sup₁ D)

structure Pins (Y : Set (𝔾 p)) (𝒦 : PField p) where
  e : ∀ v : InV D, 𝒦.fixingSubgroup ≃ₜ* Dec v.1.1
  pin : ∀ v, IsPin D (e v)
  mem : ∀ v, ∃ g ∈ Y, ∀ s, (e v s).1.1 = D.B.dec g s
  stable : ∀ g ∈ Y, ∀ γ ∈ D.F, g * γ ∈ Y
  π : InV D → InV D

structure CritAt {Y} {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦] (U : Pins D Y 𝒦) (z : Sol D.K (2 * D.b) (PadicAlgCl p)) : Prop where
  par : IsParPt D S z
  tri : ∀ v, IsTriQ (z.c v)
  ord : ∃ V₀ : MatrixFunctionTuple D.toConst 𝒦 (InV D), (∀ u, IsOrd D.toConst (V₀ u)) ∧ ∀ (v : InV D) s, side (z.c v) (U.e v s) = V₀ (U.π v) s
  mem : ∀ E ≥ E₀, ∀ (B : Dom E) (P : Sol D.K (2 * D.b) B) (w : B) (ρ : InV D → 𝒦.fixingSubgroup → Mat (2 * D.b) B)
    (m : InV D → Fin D.N → B.Pt → PadicAlgCl p) (b₀ : B.Pt),
    IsSol S P → DetTrivialOnTorsion P.c → (∀ u i, B.IsMark (m u i)) → P.map b₀.f = z → b₀.f w = 0 → (∀ v : PrimeOutsideSet D, IsTri (P.c v)) →
    (∀ (v : InV D) s, side (P.c v) (U.e v s) = ρ (U.π v) s) → (∀ u, TrueAt D.toConst b₀ w (ρ u) (m u)) →
    ∀ b : B.Pt, (Φ (b.f w) fun v i => m (U.π v) i b).SupportContains (fun v g i => P.c v g i i) P b.f

def Closed : Prop := ∀ E ≥ E₀, ∀ (B : Dom E) (P : Sol D.K (2 * D.b) B) (w : B) (m : InV D → Fin D.N → B.Pt → PadicAlgCl p) (δ : Chars D B),
  IsSol S P → ¬ IsUnit w → (∀ v i, B.IsMark (m v i)) → IsChars δ →
  B.Dense (fun b => (Φ (b.f w) (m · · b)).SupportContains δ P b.f) → ∀ b : B.Pt, (Φ (b.f w) (m · · b)).SupportContains δ P b.f

structure Classical' (w₁ : ℕ) (Ψ : Sup₂ D) (Aut : (D.K.G → Mat (2 * D.b) (PadicAlgCl p)) → Prop) : Prop where
  closed : Closed D S E₀ fun _ _ => Ψ
  control : ∃ c < (1 : ℝ), ∀ m, (∀ v i, m v i ≠ 0) →
    (∀ v, c < ‖m v (Fin.last _)‖ / (p : ℝ) ^ (v.1.1.place.resDeg D.K.G * (2 * D.b * D.κ))) → ∀ δ x η, Φ w₁ m δ x η → Ψ δ x η
  auto : ∀ δ x, IsLiftQ x → (∀ g ∈ inertiaOff D.K.G (pPlaces p), x g = 1) →
    (∀ v g, g.1.1 ∈ v.1.1.place.I → ∀ i, δ v g i = toQ (D.K.ε g.1) ^ if up v.1.1 then D.h i else -D.h i) → Ψ δ x 0 → Aut x

structure Fits (𝒦 : PField p) (V : PadicAbsoluteGaloisGroup₂ p → Mat (2 * D.b) (PadicAlgCl p)) (r : 𝔾 p → Mat (2 * D.b) (PadicAlgCl p)) : Prop where
  rep : IsLiftQ fun g : D.K.G => r g
  unr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ D.K.G, r g = 1
  span : Submodule.span (PadicAlgCl p) (r '' D.Γ) = ⊤
  ord : ∀ v : PrimeOutsideSet D, ∃ c : Dec v.1.1 → Mat (2 * D.b) _, IsTriQ c ∧ Conj (fun g => r g.1) c ∧
    ∀ g, g.1.1 ∈ v.1.1.place.I → ∀ i, c g i i = toQ (D.K.ε g.1) ^ if up v.1.1 then D.h i else -D.h i
  deep : ∃ Y, Nonempty (Pins D Y 𝒦) ∧ ∀ (U : Pins D Y 𝒦) (v), Conj (fun s => side (fun g => r g.1) (U.e v s)) fun s => V s

end ArtinAllFields.EF.EveryFieldAutomorphy
