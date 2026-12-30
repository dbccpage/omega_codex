import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.Complexes.Statement
import Gln.ArtinConjecture.AllFields.RigidSpaces.Defs
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing MvPolynomial
variable {p : ℕ} [Fact p.Prime]

section
variable {W Γ₀ Γ₁ Γₙ : Type} [CommRing W] [IsLocalRing W] [PComplete p W] [CommGroup Γ₀] [TopologicalSpace Γ₀] [IsFiniteZpModule p Γ₀]
  [CommGroup Γ₁] [TopologicalSpace Γ₁] [IsFiniteZpModule p Γ₁] [CommGroup Γₙ] [TopologicalSpace Γₙ] [IsFiniteZpModule p Γₙ]

def TraceCongr (k D : ℕ) (ν₀ : Γₙ → Γ₀) (ν₁ : Γₙ → Γ₁) (g : Γₙ → Γₙ) (I₀ : Ideal (Iwasawa W Γ₀)) (I₁ : Ideal (Iwasawa W Γ₁))
    (Iₙ : Ideal (Iwasawa W Γₙ)) : Prop :=
  ∃ (s : ℕ) (t : Fin s → Γₙ), Dense (Subgroup.closure (Set.range t) : Set Γₙ) ∧
    ∀ f : Fin D → MvPolynomial (Fin s) W, (∀ j, MvPolynomial.eval 1 (f j) = 0) →
      maximalIdeal _ ≤ (Iₙ ⊔ Ideal.span {(p : Iwasawa W Γₙ)} ⊔
        Ideal.span (Set.range fun x : ℕ × Fin D => aeval (fun i => of W (g^[x.1] (t i))) (f x.2))).radical →
      maximalIdeal _ ≤ (I₀ ⊔ Ideal.span {(p : Iwasawa W Γ₀)} ⊔
        Ideal.span (Set.range fun j => aeval (fun i => of W (ν₀ (t i))) (f j))).radical →
      ∃ (f' : Fin D → Iwasawa W Γ₀) (M : ℕ), (∀ j, (p : Iwasawa W Γ₀) ∣ f' j - aeval (fun i => of W (ν₀ (t i))) (f j)) ∧
        ∀ h : MvPolynomial (Fin s) W, aeval (fun i => of W (ν₁ (t i))) h ∈ I₁ ⊔ maximalIdeal _ ^ M →
          (p : W) ^ k ∣ Algebra.trace W _ (Ideal.Quotient.mk (I₀ ⊔ Ideal.span (Set.range f')) (aeval (fun i => of W (ν₀ (t i))) h))
end

variable {E : ImagQuad p} {F F' : Fld E} (S : F.Lev) {O R W κ : Type} [CommRing O] [PComplete p O] [CommRing R] [CommRing W]
  [Field κ] {N : ℕ}

def lam (ψ : F.G → ℤ_[p]) (w₀ : Place p) (N : ℕ) : Set (S.Tor (N + 1)) :=
  {t | ∃ (i : _) (w : _) (g : F.G), t = S.emb i (S.loc w g) ∧ w.IsDeep F.G ∧ ¬ Van ψ w ∧ (ψ g = 0 ∨ i = 0 ∧ w = w₀)}

open Classical in
def inertRank (ψ : F.G → ℤ_[p]) : ℕ := {v ∈ S.primes | v.place.IsDeep F.G ∧ ¬ Van ψ v.place}.card

def IsAdapted (x : Pt O (S.Tor N) κ) (f : Fin N → F.G → ℤ_[p]) : Prop :=
  ∀ j, S.int (∏ i, (x.pull (S.glob i / S.glob j)).zp.taylor S.zeta) (f j) ≠ 0 ∧
    ∀ μ ∈ S.J κ, S.int (μ * ∏ i ∈ Finset.Ioi j, (x.pull (S.glob i / S.glob j)).zp.taylor S.zeta) (f j) = 0

variable {S}
abbrev bc (x : Pt O (S.Tor N) R) (h : F' ≤ F) : Pt O ((S.above h).Tor N) R := x.pull ((S.above h).toTor S N h)

def stalkT (Th : Theory E O) [IsLocalRing R] [PComplete p R] (x : Pt O (S.Tor N) R) (y : R →+* W) : Ideal (Iwasawa W (S.Tor N)) :=
  (Th.T x.taylor).map (mapCoeff _ y)

structure IsTowerFor (ψ : F.G → ℤ_[p]) (x : Pt O (S.Tor N) κ) : Prop where
  hom : ψ ∈ S.homs ℤ_[p]
  loc : ∀ w ∈ S, Van ψ w ∨ ¬ Van (bar ψ) w ∧ (w ∈ pPlaces p ∨ w.IsDeep F.G)
  layer : ∀ (F' : Fld E) n (ψ' : F'.G → ℤ_[p]) (h : IsLayer ψ n ψ'),
    F'.F1 ∧ F'.q = F.q ∧ (S.above h.le).Large ∧ (S.above h.le).IsSeedPt (bc x h.le).centre
  probe : ∀ n : ℕ, ∃ φ ∈ S.homs ℤ_[p], (∀ g, (p : ℤ_[p]) ^ n ∣ φ g - ψ g) ∧ ∃ m : Fin N → ℕ,
    ∀ (F' : Fld E), ∀ k ≤ n, ∀ (φ' : F'.G → ℤ_[p]) (h : IsLayer φ k φ'),
      IsAdapted (S.above h.le) (bc x h.le) fun j g => Ring.choose (φ' g) (m j)

def _root_.ArtinAllFields.Theory.Congruence (Th : Theory E O) : Prop :=
  ∀ {F : Fld E} {S : F.Lev} {N : ℕ} {R : Type} [CommRing R] [CA.IsCNL R] [PComplete p R] [FFinite p R] (x : Pt O (S.Tor (N + 1)) R),
    S.Near x → PEtale p x → ∀ ψ, IsTowerFor ψ (x.map (residue R)) →
  ∀ w₀ ∈ S, w₀.IsDeep F.G → ∀ g₀ : F.G, ↑g₀ ∈ w₀.D → ψ g₀ = 1 →
  ∀ {κ : Type} [Field κ] [IsAlgClosed κ] [CharP κ p] [IsCoef p (WittVector p κ)] (y : R →+* WittVector p κ),
    (∀ t, y (x.chr t) = WittVector.teichmuller p (WittVector.constantCoeff (y (x.chr t)))) →
    (∀ (F' : Fld E) n (ψ' : F'.G → ℤ_[p]) (h : IsLayer ψ n ψ'),
      (S.above h.le).IsInterior ((bc x h.le).map (WittVector.constantCoeff.comp y)).chr) →
    IsCM (_ ⧸ stalkT Th x y) → ∀ D : ℕ, ringKrullDim (_ ⧸ stalkT Th x y) = (D + (N + 1) * inertRank S ψ + 2 : ℕ) →
  ∀ (F₁ : Fld E) (ψ₁ : F₁.G → ℤ_[p]) (h₁ : IsLayer ψ 1 ψ₁) (k : ℕ), ∃ n ≥ 1,
  ∀ (Fₙ : Fld E) (ψₙ : Fₙ.G → ℤ_[p]) (hₙ : IsLayer ψ n ψₙ) (le : Fₙ ≤ F₁) (hg : ∀ a ∈ Fₙ.G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ Fₙ.G),
    TraceCongr k D ((S.above hₙ.le).toTor S _ hₙ.le) ((S.above hₙ.le).toTor (S.above h₁.le) _ le)
      (torMap _ ((S.above hₙ.le).levelConjugationHom (S.above hₙ.le) g₀ hg))
      (stalkT Th x y ⊔ augIdeal _ (lam S ψ w₀ N))
      (stalkT Th (bc x h₁.le) y ⊔ augIdeal _ (lam _ ψ₁ w₀ N))
      (stalkT Th (bc x hₙ.le) y ⊔ augIdeal _ (lam _ ψₙ w₀ N))

end ArtinAllFields.BaseChange₃
