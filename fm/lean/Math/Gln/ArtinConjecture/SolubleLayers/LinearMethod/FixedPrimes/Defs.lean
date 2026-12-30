import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.KolyvaginClassDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Defs
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
noncomputable section
namespace ArtinSoluble.L.Fix
open Lines Polynomial IsLocalRing
variable {p : ℕ} [Fact p.Prime]

structure Lev (K : LimitField p) where
  S : Set (Place p)
  level : IsLevel K.toSubgroup S

variable (B : Base p) {K K' : LimitField p} [B.Over K.toSubgroup] [B.Over K'.toSubgroup]
  (Λ : Type) {Λ' R : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ'] [CommRing R]

instance (S : Lev K) : Fact (IsLevel K.toSubgroup S.S) := ⟨S.level⟩
abbrev Lev.up (S : Lev K) (h : K' ≤ K) : Lev K' :=
  ⟨S.S, ⟨fun g hg => S.level.stable g (h hg), S.level.finite⟩, S.level.pPlaces_subset⟩
abbrev Lev.edge (S : Lev K) := B.edge (toTorus K.toSubgroup S.S)
abbrev 𝔸 (S : Lev K) : Type := (S.edge B).𝔸 Λ
def univ (S : Lev K) : K.toSubgroup →* (𝔸 B Λ S)ˣ := ((S.edge B).univ Λ).comp (toTorus K.toSubgroup S.S).toMonoidHom

variable {Λ}
def at' (S : Lev K) (g : K.toSubgroup) : Λ[X] →ₐ[Λ] 𝔸 B Λ S := aeval (univ B Λ S g : 𝔸 B Λ S)

theorem isHom {S : Lev K} {T : Lev K'} (hK : K' ≤ K) (h : S.S ⊆ T.S) :
    (T.edge B).IsHom (S.edge B) (Torus.map (Cl.map (K := K.toSubgroup) (L := K'.toSubgroup) hK h)) := by
  have key (g : K'.toSubgroup) : Torus.map (Cl.map (K := K.toSubgroup) (L := K'.toSubgroup) hK h) (toTorus _ _ g) =
      toTorus _ _ ⟨g, hK g.2⟩ := by
    rw [Torus.map_toTorus, ← Torus.ofCl_toCl]
    exact congrArg (fun x => Torus.ofCl _ _ (toCl K.toSubgroup S.S x)) (Subtype.ext (by simp))
  refine ⟨fun d hd => ?_, fun d _ => ?_⟩
  · refine (iSup₂_le fun w hw => ?_ : unitsIn (toTorus K'.toSubgroup T.S) (pPlaces p) ≤
      (unitsIn (toTorus K.toSubgroup S.S) (pPlaces p)).comap (Torus.map (Cl.map hK h)).toMonoidHom) hd
    rintro _ ⟨g, hg, rfl⟩
    exact Subgroup.mem_iSup_of_mem w (Subgroup.mem_iSup_of_mem hw ⟨⟨g, hK g.2⟩, hg, (key g).symm⟩)
  · obtain ⟨g, rfl⟩ := toTorus_surjective d
    rw [key, Base.edge_ℓ, Base.edge_ℓ, Base.HasEll.ellOn_apply, Base.HasEll.ellOn_apply]

def push (T : Lev K') (S : Lev K) (hK : K' ≤ K) (h : S.S ⊆ T.S) (b : Λ' →+* Λ) [IsLocalHom b] : 𝔸 B Λ' T →+* 𝔸 B Λ S :=
  Edge.map (isHom B hK h) b
abbrev lower {S T : Lev K} (h : S.S ⊆ T.S) : 𝔸 B Λ T →+* 𝔸 B Λ S := push B T S le_rfl h (.id Λ)
abbrev down (S : Lev K) (hK : K' ≤ K) (b : Λ' →+* Λ) [IsLocalHom b] : 𝔸 B Λ' (S.up hK) →+* 𝔸 B Λ S :=
  push B (S.up hK) S hK subset_rfl b

variable {B} (D : ArtinSoluble.R.Setting p) [B.Over D.K.toSubgroup] (Θ : ∀ S : Lev D.K, 𝔸 B Λ S) (H : Place p → Λ[X])

def chi {S : Lev K} (x : 𝔸 B Λ S →+* R) : K.toSubgroup →* Rˣ := (Units.map x.toMonoidHom).comp (univ B Λ S)

structure NormRel (η : D.GK →* Λˣ) : Prop where
  coeff_zero : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → (H w).coeff 0 = 1
  lower_eq : ∀ (S T : Lev D.K) (h : S.S ⊆ T.S), D.IsGoodModulus S.S → D.IsGoodModulus T.S → ∀ w ∉ S.S,
    T.S = S.S ∪ w.prime D.K → ∀ φ : D.GK, w.IsFrob D.K φ →
    lower B h (Θ T) = at' B S φ ((H w).comp (C (η φ : Λ) * X)) * Θ S

def Through : Prop := ∀ 𝓛, IsPrimeSet D.K.toSubgroup 𝓛 → Disjoint D.pR 𝓛 →
  ∃ S : Lev D.K, D.IsGoodModulus S.S ∧ Disjoint S.S 𝓛 ∧ ∃ 𝔫 : Ideal (𝔸 B Λ S), 𝔫.IsPrime ∧ (S.edge B).𝕀 Λ ≤ 𝔫 ∧
    (∀ w ∈ 𝓛, ∀ g : D.GK, (g : 𝔾 p) ∈ w.D → (univ B Λ S g : 𝔸 B Λ S) - 1 ∈ 𝔫) ∧ Θ S ∉ 𝔫

structure Wide (S : Lev D.K) (a : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p]) : Prop where
  dec : ∀ w ∈ S.S, ∃ g : D.GK, (g : 𝔾 p) ∈ w.D ∧ a (toCl _ _ g) ≠ 1
  ram : ∃ v ∈ S.S \ D.pR, ∃ g : D.GK, (g : 𝔾 p) ∈ v.I ∧ a (toCl _ _ g) ≠ 1

def Generic {S : Lev D.K} (x : 𝔸 B Λ S →+* R) : Prop :=
  ∃ a, Wide D S a ∧ ∀ g, a (toCl _ _ g) ≠ 1 → ∀ P : Λ[X], P.coeff 0 = 1 → IsUnit (x (at' B S g P))

def IsFirst {S : Lev D.K} (x : 𝔸 B Λ S →+* R) (q : Marked p) (d : R) : Prop :=
  ∀ (T : Lev D.K) (h : S.S ⊆ T.S), D.IsGoodModulus T.S → q.w ∈ T.S →
    (∀ w ∈ T.S \ (S.S ∪ q.w.prime D.K), ∀ φ : D.GK, w.IsFrob D.K φ → IsUnit (x (at' B S φ (H w)))) →
    ∃ (s u v : 𝔸 B Λ T) (c : Rˣ), s * Θ T = u * (univ B Λ T (inK D.K q.τ) - 1) + v * (1 - univ B Λ T (inK D.K q.φ)) ∧
      x (lower B h u) = c * d ∧ x (lower B h v) = c * x (Θ S)

variable (B) in
structure IsPivot {T : Type} [CommRing T] (ρ : Det D.GK (ZMod p) T) (γ : D.GK) : Prop where
  good : D.IsNontrivialInGamma γ
  eps : eps p γ = 1
  ell : B.ell γ = 0
  root : (ρ.poly γ).eval 1 = 0

def KolyvaginClassOrigin (ρ : Det D.GK (ZMod p) Λ) (γ : D.GK) : Prop :=
  ∀ S : Lev D.K, D.IsGoodModulus S.S →
  ∀ (A R : Type) [CommRing A] [CA.IsCNL A] [CommRing R] [IsLocalRing R] [Algebra A R]
    (j : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* A) [IsLocalHom j] (x : 𝔸 B Λ S →+* R),
    (∀ a, x (algebraMap _ _ a) = algebraMap A R (j a)) → Generic D x →
  ∀ r : MatRep D.GK (ZMod p) R, ρ.map (x.comp (algebraMap Λ _)) = .of r → (Det.of r).Irreducible →
  ∀ ℓ, IsLineMat 1 (r γ) ℓ 0 0 →
  ∀ (n : ℕ) (Q : Fin n → Marked p), IsNew D.K S.S Q →
    (∀ i, (Q i).w.I ≤ D.K ∧ (γ : 𝔾 p)⁻¹ * (Q i).φ ∈ ramKer D.K D.pR ∧ chi x (inK D.K (Q i).φ) = 1) → chi x γ = 1 →
  ∃ κ, IsKolyvaginClasses A (r.twist (chi x)) S.S Q (fun _ => ℓ) (x (Θ S)) κ ∧
    ∀ i, IsFirst D Θ H x (Q i) (ℓ ⬝ᵥ κ i (inK D.K (Q i).φ))

structure Cyclic (D' : ArtinSoluble.R.Setting p) (f : ℕ) (Z : Set (Place p)) (γ : D.GK) : Prop where
  le : D'.K ≤ D.K
  pow : ∃ n, f = p ^ n
  char : ∃ π : D.GK →* Multiplicative (ZMod f), π γ = .ofAdd 1 ∧ ∀ g : D.GK, π g = 1 ↔ (g : 𝔾 p) ∈ D'.K
  c : D.c⁻¹ * D'.c ∈ D.K
  R : D'.R = D.R
  primeSet : IsPrimeSet D.K.toSubgroup Z
  tame : ∀ z ∈ Z, z.IsFixed ∧ z ∉ pPlaces p
  unr : UnramOutside D.K D'.K Z

variable {D}
structure Disc {S : Lev K} (ord : AddValuation (𝔸 B Λ S) ℕ∞) (φ : K.toSubgroup) where
  C : Type
  [commRing : CommRing C]
  [isLocalRing : IsLocalRing C]
  [isNoetherianRing : IsNoetherianRing C]
  [algebra : Algebra Λ C]
  x : 𝔸 B Λ S →ₐ[Λ] C
  flat : (x.comp (at' B S φ)).toRingHom.Flat
  v : AddValuation C ℕ∞
  v_x : ∀ a, v (x a) = ord a
  v_top : ∀ c, v c = ⊤ ↔ c ∈ (maximalIdeal Λ).map (algebraMap Λ C)
  v_zero : ∀ c, v c = 0 ↔ IsUnit c
attribute [instance] Disc.commRing Disc.isLocalRing Disc.isNoetherianRing Disc.algebra

variable (B D) in
structure Arc (S : Lev D.K) (φ γ : D.GK) where
  ord : ∀ (Λ : Type) [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ], AddValuation (𝔸 B Λ S) ℕ∞
  ord_push : ∀ (Λ' Λ : Type) [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing Λ'] [CA.IsCNL Λ'] [PComplete p Λ']
    (b : Λ' →+* Λ) [IsLocalHom b] (y), ord Λ (push B S S le_rfl subset_rfl b y) = ord Λ' y
  ord_φ : ∀ (Λ : Type) [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ], ord Λ (univ B Λ S φ - 1) = 1
  a : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p]
  wide : Wide D S a
  ord_poly : ∀ (Λ : Type) [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] (g), a (toCl _ _ g) ≠ 1 →
    ∀ P : Λ[X], P.coeff 0 = 1 → ord Λ (at' B S g P) = 0
  disc : ∀ (Λ : Type) [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] (ζ : Λ) (n : ℕ), ζ ^ p ^ n = 1 →
    ∃ d : Disc (ord Λ) φ, d.x (univ B Λ S γ) = algebraMap Λ _ ζ

end ArtinSoluble.L.Fix
