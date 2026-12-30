import Gln.ArtinConjecture.AllFields.Lifts.WordSequenceDefs
noncomputable section
namespace ArtinAllFields.GaloisLifts
open ArtinSoluble Fld Iwasawa CyclicPatchedModules Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {O κ : Type} [CommRing O] [IsCoef p O] [Field κ]

def tan {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] (I : Ideal (Stalk p κ Γ)) (X : Set Γ) : Submodule κ (Γ → κ) :=
  .span κ {η | (∀ t ∈ X, η t = 0) ∧ ∃ f : Stalk p κ Γ →+* DualNumber κ, I ≤ RingHom.ker f ∧
    (∀ w, f (algebraMap _ _ w) = .inl (WittVector.constantCoeff (p := p) w)) ∧ ∀ t, f (of _ t) = 1 + .inr (η t)}

structure Tower (L : ℕ → Fld E) (S : (L 0).Lev) (n M : ℕ) where
  le : ∀ k, L k ≤ L 0
  ψ : (L 0).G → ZMod (p ^ M)
  hom : ψ ∈ S.homs _
  prec : n ≤ M
  mem_iff : ∀ k ≤ n, ∀ g : (L 0).G, ↑g ∈ (L k).G ↔ (p : ZMod (p ^ M)) ^ k ∣ ψ g
  normal : ∀ g : (L 0).G, ∀ a ∈ (L n).G, (g : 𝔾 p) * a * (g : 𝔾 p)⁻¹ ∈ (L n).G
  f1 : ∀ k ≤ n, (L k).F1
  ample : ∀ k ≤ n, (S.above (le k)).Ample
  B : Finset (L 0).Prime
  R : Finset (L 0).Prime
  R_le : R ⊆ B
  B_le : B ⊆ S.primes
  split : ∀ v ∈ S.primes \ B, v.place ∉ pPlaces p ∧ ∀ g : (L 0).G, ↑g ∈ v.place.D → ψ g = 0
  nonsplit : ∀ v ∈ B, ¬ v.place.IsDeep (L 0).G ∧ ∃ g : (L 0).G, ↑g ∈ v.place.D ∧ ψ g = 1
  ram : ∀ v ∈ R, v.place ∉ pPlaces p ∧ ∃ g : (L 0).G, ↑g ∈ v.place.I ∧ ψ g = 1
  tors : ∀ v ∈ B \ R, ∀ g : (L 0).G, ↑g ∈ v.place.D → IsOfFinOrder (cl v.D Set.univ g) → ψ g = 0
  φ : (L 0).Prime → 𝔾 p
  frob : ∀ v ∈ R, v.place.IsFrob (L n).G (φ v)
  v₀ : (L 0).Prime
  v₀_mem : v₀ ∈ B \ R
  g₀ : (L 0).G
  g₀_mem : ↑g₀ ∈ v₀.place.D
  ψ_g₀ : ψ g₀ = 1
  tame : ∃ w ∈ S, w ∉ pPlaces p

namespace Tower
variable {L : ℕ → Fld E} {S : (L 0).Lev} {n M N : ℕ} (T : Tower L S n M)

variable (N) in
abbrev Tor (k : ℕ) : Type := TorOf T.le S (N + 1) k

open Classical in
def norm (j k : ℕ) : T.Tor N j →ₜ* T.Tor N k := if h : L j ≤ L k then (S.above (T.le j)).toTor (S.above (T.le k)) _ h else 1

def gal : T.Tor N n →ₜ* T.Tor N n := torMap _ ((S.above (T.le n)).levelConjugationHom (S.above (T.le n)) T.g₀ (T.normal _))

def torsOff (V : Finset (L 0).Prime) (k : ℕ) : Set (T.Tor N k) :=
  {t | IsOfFinOrder t ∧ ∀ i, (S.above (T.le k)).part {v | (L 0).prime v.1.place ∈ V} (t i) = 1}

def lam (k : ℕ) : Option (T.R × Fin (N + 1)) → T.Tor N k
  | none => Pi.mulSingle 0 ((S.above (T.le k)).loc T.v₀.place ((T.g₀ : 𝔾 p) ^ p ^ k))
  | some (v, i) => T.norm n k (Pi.mulSingle i ((S.above (T.le n)).loc v.1.place (T.φ v)))

structure Bounded (b : ℕ) : Prop where
  card : T.B.card ≤ b
  tors : ∀ v ∈ T.B \ T.R, Nat.card (CommGroup.torsion v.H) ≤ b

structure H2 (I : ∀ k, Ideal (Stalk p κ (T.Tor N k))) (e k : ℕ) : Prop where
  flat : TorsFlat (S.above (T.le k)) (of (WittVector p κ)) (I k)
  dim : ringKrullDim (_ ⧸ I k) = (p ^ k * e + 2 : ℕ)
  smooth : finrank κ (tan (I k) (T.torsOff ∅ k ∪ .range (T.lam k))) + T.R.card * (N + 1) ≤ p ^ k * e
  gen : tan (I k) (.range (T.norm n k) ∪ .range (T.lam k)) = ⊥
  stable : ∀ η ∈ tan (I n) (T.torsOff ∅ n ∪ .range (T.lam n)), η ∘ T.gal ∈ tan (I n) ∅
  cores : ∀ η ∈ tan (I n) (T.torsOff ∅ n ∪ .range (T.lam n)), ∃ η' ∈ tan (I k) (T.torsOff T.R k ∪ .range (T.lam k)),
    ∀ t, η' (T.norm n k t) = ∑ i ∈ Finset.range (p ^ (n - k)), η (T.gal^[p ^ k * i] t)
  fixed : finrank κ (tan (I n) (T.norm n k ⁻¹' T.torsOff T.R k ∪ .range (T.lam n))) ≤ p ^ k * e

end Tower

def ModP (Pa : Patched E O) : Prop :=
  ∀ {L : ℕ → Fld E} {S : (L 0).Lev} {n M N : ℕ} (T : Tower L S n M) {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [IsCoef p (WittVector p κ)]
    (I : ∀ k, Ideal (Stalk p κ (T.Tor N k))), H1 n Pa I → (∀ k ≤ n, IsCM (_ ⧸ I k) ∧ Reg (I k) p) →
    ∀ k < n, (I (k + 1)).map (push (WittVector p κ) (T.norm (k + 1) k)) ≤ I k ⊔ Ideal.span {(p : Stalk p κ (T.Tor N k))}

def GalStable (Pa : Patched E O) : Prop :=
  ∀ {L : ℕ → Fld E} {S : (L 0).Lev} {n M N : ℕ} (T : Tower L S n M) {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [IsCoef p (WittVector p κ)]
    (I : ∀ k, Ideal (Stalk p κ (T.Tor N k))), H1 n Pa I → (∀ k ≤ n, IsCM (_ ⧸ I k) ∧ Reg (I k) p) → ∀ η ∈ tan (I n) ∅, η ∘ T.gal ∈ tan (I n) ∅

def PointChange (Pa : Patched E O) : Prop :=
  ∀ N a b : ℕ, ∃ n ≥ 1, ∃ M₀, ∀ M ≥ M₀, ∀ {L : ℕ → Fld E} {S : (L 0).Lev} (T : Tower L S n M), T.Bounded b →
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [IsCoef p (WittVector p κ)] (I : ∀ k, Ideal (Stalk p κ (T.Tor N k))) (e : ℕ),
    H1 n Pa I → (∀ k ≤ n, T.H2 I e k) →
  ∀ {R : Type} [CommRing R] [Algebra (WittVector p κ) R] (ω : CommGroup.torsion (T.Tor N 0) →* R), (∀ t, ω t ^ p ^ b = 1) →
    (∀ t : CommGroup.torsion (T.Tor N 0), (↑t ∈ T.torsOff (N := N) T.B 0 ∨ ∃ u ∈ (S.above (T.le 0)).U, t.1 = fun _ => u) → ω t = 1) →
  ∃ (x : Stalk p κ (T.Tor N 0) →ₐ[WittVector p κ] R) (x₁ : Stalk p κ (T.Tor N 1) →ₐ[WittVector p κ] R ⧸ Ideal.span {(p : R) ^ a}),
    I 0 ≤ RingHom.ker x ∧ I 1 ≤ RingHom.ker x₁ ∧ (∀ t, x (of _ t.1) = ω t) ∧
    ∀ t ∈ Set.range (T.norm n 1) ∪ .range (T.lam 1), x₁ (of _ t) = Ideal.Quotient.mk _ (x (of _ (T.norm 1 0 t)))

end ArtinAllFields.GaloisLifts
