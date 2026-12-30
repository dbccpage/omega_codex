import Gln.ArtinConjecture.AllFields.PatchedComplexes.Points.InitialPointDefs
import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
noncomputable section
namespace ArtinAllFields.GaloisLifts
open CategoryTheory ArtinSoluble ArtinSoluble.CA Fld Iwasawa IsLocalRing CyclicPatchedModules RingTheory.Sequence

section Labels
variable {A R α : Type} [CommRing A] [CommRing R] [IsCNL R] (x : A →+* R) {Y : OperatorCalculus.Cx A} (Z : α → (Y ⟶ Y))

abbrev coh (i : ℤ) : OperatorCalculus.Cx A ⥤ ModuleCat.{0} R := (OperatorCalculus.hat x).cx ⋙ HomologicalComplex.homologyFunctor _ _ i

def act (i : ℤ) : FreeAlgebra R α →ₐ[R] Module.End R ((coh x i).obj Y) := FreeAlgebra.lift R fun a => ((coh x i).map (Z a)).hom

def Occurs (M : Type) [AddCommGroup M] [Module (FreeAlgebra R α) M] : Prop := ∃ i, ∀ z, act x Z i z = 0 → ∀ m : M, z • m = 0

structure Part (j : ℤ) (I : Ideal R) (v : FreeAlgebra R α → R) : Prop where
  off : ∀ i ≠ j, ∃ z, IsUnit (v z) ∧ act x Z i z = 0
  top : ∃ e ξ, act x Z j e ξ = ξ ∧ (∀ h, act x Z j e h ∈ R ∙ ξ) ∧ (∀ r : R, r • ξ = 0 ↔ r ∈ I) ∧ ∀ f, act x Z j (e * f) ξ = v f • ξ

end Labels

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S₀ S : F.Lev} {N m : ℕ} {O Γ R : Type} [CommRing O] [IsCoef p O]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] [CommRing R] (Pa : Patched E O) (δ : S.Tor N →ₜ* Γ)

variable (O) in
def dl (w : Place p) (g : 𝔾 p) (i : Fin N) : Iwasawa O Γ := of O (δ (S.emb i (S.loc w g)))

structure InChart (x : Pt O Γ R) : Prop where
  field : ∀ g, toAbsoluteGalois p g = 1 → g ∈ F.G
  char : (p : R) = 0
  chart : ∀ v ∈ S.primes, v.place.IsFixed ∨ v.place.IsDeep F.G ∧ ∃ (φ τ : 𝔾 p) (η : Polynomial (Iwasawa O Γ)),
    v.place.IsFrob F.G φ ∧ v.place.IsTau F.G τ ∧ (∀ k, ¬ IsUnit (η.coeff k)) ∧
    (∀ i, x (dl O δ v.place τ i) = x (1 + η.eval (dl O δ v.place φ i))) ∧
    Pairwise fun i j => IsUnit (x (dl O δ v.place φ i - dl O δ v.place φ j))

variable (O) in
def sigmaIdeal (v : F.Prime) : Ideal (Iwasawa O Γ) :=
  Ideal.span {(p : Iwasawa O Γ)} ⊔ augIdeal O {g | ∃ (i : Fin N) (t : v.H), t ^ F.q = 1 ∧ g = δ (S.emb i (S.incl v t))}

def Intertwines (v : S.primes) (s : Equiv.Perm (Fin N)) (𝔟 : Ideal (Iwasawa O Γ)) (c : Iwasawa O Γ) : Prop :=
  let C := Pa.ch δ
  let C' := Pa.ch (δ.comp (S.perm v s))
  ∀ 𝒮, S.IsSupport 𝒮 → S.Ignores 𝒮 v →
  ∃ (α : Mat (C'.Y 𝒮) (C.Y 𝒮)) (β : Mat (C.Y 𝒮) (C'.Y 𝒮)), IsChainMapMod 𝔟 0 α ∧ IsChainMapMod 𝔟 0 β ∧
    (∀ a : Name S S _, Inter 𝔟 0 α (C'.op _ a) (C.op _ a) ∧ Inter 𝔟 0 β (C.op _ a) (C'.op _ a)) ∧
    Null (sigmaIdeal O δ v) 0 (β ∘[0] α - c • mat (𝟙 (C'.Y 𝒮))) ∧ Null (sigmaIdeal O δ v) 0 (α ∘[0] β - c • mat (𝟙 (C.Y 𝒮)))

variable (S O Γ) in
abbrev Letter : Type := {l : S.LevelClassGroup → Iwasawa O Γ // IsLetter l}

abbrev levelZetaOperators (T : F.Lev) (l : Letter T O Γ) := (Pa.ch δ).Z .univ T l.1

variable (S₀ m) in
structure Slots where
  w : Fin m → Place p
  φ : Fin m → F.G
  τ : Fin m → F.G
  χ : Fin m → Fin N → S.LevelClassGroup →ₜ* Γ
  η : Fin m → F.G → ZMod p
  inj : Function.Injective (F.prime ∘ w)
  new : ∀ a, w a ∉ S₀ ∧ (w a).IsFixed
  mem : ∀ u, u ∈ S ↔ u ∈ S₀ ∨ ∃ a, F.prime u = F.prime (w a)
  frob : ∀ a, (w a).IsFrob F.G (φ a)
  tau : ∀ a, (w a).IsTau F.G (τ a)
  big : ∀ a, F.q < orderOf (S.loc (w a) (τ a))
  χ_loc : ∀ a i, χ a i (S.toCl (φ a)) = δ (S.emb i (S.loc (w a) (φ a))) ∧ χ a i (S.toCl (τ a)) = 1
  η_loc : ∀ a, η a ∈ S.homs (ZMod p) ∧ η a (φ a) = 0 ∧ η a (τ a) = 1

namespace Slots
variable {δ} (V : Slots S₀ m δ) (x : Pt O Γ R)

def u (a : Fin m) (i : Fin N) : R := x (dl O δ (V.w a) (V.φ a) i)
def X (a : Fin m) (i : Fin N) : R := x (dl O δ (V.w a) (V.τ a) i) - 1

def _root_.ArtinAllFields.GaloisLifts.table (f : Fin m → Fin N → R) : List R := (List.ofFn fun a => List.ofFn (f a)).flatten

def Flat (I : Ideal R) : Prop :=
  ∃ f : AddMonoidAlgebra (ZMod p) (∀ a, Fin N → ZMod (orderOf (S.loc (V.w a) (V.τ a)) / F.q)) →+* R ⧸ I,
    f.Flat ∧ ∀ a i, f (.single (Pi.single a (Pi.single i 1)) 1) = Ideal.Quotient.mk I (1 + V.X x a i)

def roots (θ : Fin m → ℕ → R) : List R := table fun a (k : Fin N) => θ a (k + 1) - (∏ i, (1 - Polynomial.C (V.u x a i) * .X)).coeff (k + 1)

def sphericalOperators := Sum.elim (levelZetaOperators Pa (δ.comp (S₀.toTor S N le_rfl)) S) fun t : Fin m × ℕ => (Pa.ch (δ.comp (S₀.toTor S N le_rfl))).hecke .univ (F.prime (V.w t.1)) t.2

def subst : FreeAlgebra R (Letter S O Γ ⊕ Fin m × ℕ) →ₐ[R] FreeAlgebra R (Letter S O Γ) :=
  FreeAlgebra.lift R (Sum.elim (FreeAlgebra.ι R) fun t => algebraMap R _ ((∏ i, (1 - Polynomial.C (V.u x t.1 i) * .X)).coeff t.2))

variable [IsCNL R]

structure IsFlatPt (j : ℤ) (I₀ 𝔭 : Ideal R) (v₀ : FreeAlgebra R (Letter S O Γ) → R) (θ : Fin m → ℕ → R) (a : Fin m → Fin N → Letter S O Γ) : Prop where
  chart : InChart δ (x.map (residue R))
  flat : V.Flat x ⊥
  flat₀ : V.Flat x I₀
  part : ∃ v, Part x (V.sphericalOperators Pa) j I₀ v ∧ (∀ f, v (FreeAlgebra.lift R (fun l => FreeAlgebra.ι R (.inl l)) f) = v₀ f) ∧
    ∀ w k, v (FreeAlgebra.ι R (.inr (w, k))) = θ w k
  roots : IsRegular (R ⧸ I₀ ⊔ Ideal.ofList (table (V.X x))) (V.roots x θ)
  eq : 𝔭 = I₀ ⊔ Ideal.ofList (table (V.X x)) ⊔ Ideal.ofList (V.roots x θ)
  prime : 𝔭.IsPrime
  cm : IsCM (R ⧸ 𝔭)
  coords : ∃ c : Fin m → Fin N → R, IsRegular (R ⧸ 𝔭) (table (V.u x - c)) ∧ ∀ w i k, c w i = c w k ∨ IsUnit (c w i - c w k)
  ramified : ∀ w i, (a w i).1 = divBy O (V.χ w i) (fun g => (V.η w g).val) ∧ IsUnit (v₀ (FreeAlgebra.ι R (a w i)))

structure Ihara (j : ℤ) (𝔭 : Ideal R) (v₀ : FreeAlgebra R (Letter S O Γ) → R) (a : Fin m → Fin N → Letter S O Γ) : Prop where
  old : ∃ b : Fin m → Fin N → Letter S O Γ, (∀ w i f g, v₀ (f * FreeAlgebra.ι R (b w i) * g) ∈ 𝔭) ∧
    ∀ (M : Type) [AddCommGroup M] [Module (FreeAlgebra R (Letter S O Γ)) M] [IsSimpleModule (FreeAlgebra R (Letter S O Γ)) M],
      Occurs x (levelZetaOperators Pa δ S) M → (∃ i, ∀ z, act x (V.sphericalOperators Pa) i z = 0 → ∀ y : M, V.subst x z • y = 0) ∨
        ∃ (w i : _) (μ : R), ∀ y : M, (FreeAlgebra.ι R (a w i) + μ • FreeAlgebra.ι R (b w i)) • y = 0
  cyclic : ∀ h : Fin m → Fin N → R,
    (∀ w i, ∃ z, v₀ z ∉ 𝔭 ∧ ∃ s ∉ 𝔭, ∃ r ∈ 𝔭 ^ 2, (s * (V.X x w i - ∑ k, h w k * V.u x w i ^ k.1) - r) • act x (levelZetaOperators Pa δ S) j z = 0) →
    ∃ I v, Part x (levelZetaOperators Pa δ S) j I v ∧ (∀ f, v f - v₀ f ∈ 𝔭) ∧ 𝔭 = I ⊔ Ideal.ofList (table h) ∧ V.Flat x I ∧ IsCM (R ⧸ I) ∧
      ringKrullDim (R ⧸ I) = ringKrullDim (R ⧸ 𝔭) ∧
      ∀ c : Fin m → Fin N → R, ∑ w, ∑ k, c w k * h w k ∈ I ⊔ 𝔭 ^ 2 → ∀ w k, c w k ∈ 𝔭

end Slots

def Integral : Prop :=
  ∀ {R Γ₀ : Type} [CommRing R] [CommGroup Γ₀] [TopologicalSpace Γ₀] [IsFiniteZpModule p Γ₀] (x : Pt O Γ R) (ι : Γ₀ →ₜ* Γ) (δ₀ : S.Tor N →ₜ* Γ₀),
    (∀ v ∈ S.primes, (v.place.IsFixed → v.place ∈ pPlaces p) → ∀ i t, ι (δ₀ (S.emb i (S.incl v t))) = δ (S.emb i (S.incl v t))) →
    InChart δ₀ (x.pull ι) → ∀ t i, ∃ f : Polynomial (Iwasawa O Γ₀), f.Monic ∧
      OperatorCalculus.RankAt x (f.eval₂ (push O ι).toRingHom (of O (δ t)) • 𝟙 ((Pa.ch δ).Y .univ)) i 0

structure TameAt : Prop where
  finite : ∀ {R : Type} [CommRing R] (x : Pt O Γ R), InChart δ x → ∀ i, ∃ r, OperatorCalculus.RankAt x (𝟙 ((Pa.ch δ).Y .univ)) i r
  integral : Integral Pa δ
  bounded : ∀ {R : Type} [CommRing R] [IsCNL R] (x : Pt O Γ R), x.Flat → InChart δ (x.map (residue R)) →
    ∃ b : ℤ, ∀ i, b < |i| → Subsingleton ((coh x i).obj ((Pa.ch δ).Y .univ))
  swap : ∀ v : S.primes, v.1.place.IsFixed → v.1.place ∉ pPlaces p → ∀ s, Intertwines Pa δ v s (sigmaIdeal O δ v) 1
  inter : ∀ v : S.primes, v.1.place.IsFixed → v.1.place ∉ pPlaces p → ∀ φ, v.1.place.IsFrob F.G φ → ∀ i j : Fin N, i ⋖ j →
    ∃ k : ℕ, Intertwines Pa δ v (.swap i j) ⊥ ((dl O δ v.1.place φ i - dl O δ v.1.place φ j) ^ k)
  zero : ∀ v : S.primes, v.1.place.IsFixed → v.1.place ∉ pPlaces p → ∀ (i : Fin N) (χ : S.LevelClassGroup →ₜ* Γ),
    Null (sigmaIdeal O δ v ⊔ augIdeal O (.range fun t => χ (S.art (S.incl v t)) / δ (S.emb i (S.incl v t)))) 0
      (mat ((Pa.ch δ).Z .univ S (divBy O χ 1)))
  ihara : ∀ {R : Type} [CommRing R] [IsCNL R] [IsAlgClosed (ResidueField R)] (x : Pt O Γ R) {S₀ m} (V : Slots S₀ m δ) j I₀ 𝔭 v₀ θ a,
    S₀.Ample → V.IsFlatPt Pa x j I₀ 𝔭 v₀ θ a → V.Ihara Pa x j 𝔭 v₀ a

def Tame : Prop := ∀ {F : Fld E} {S : F.Lev}, S.Ample → ∀ {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {n : ℕ}
  (δ : S.Tor (n + 1) →ₜ* Γ), IsPar δ → TameAt Pa δ

end ArtinAllFields.GaloisLifts
