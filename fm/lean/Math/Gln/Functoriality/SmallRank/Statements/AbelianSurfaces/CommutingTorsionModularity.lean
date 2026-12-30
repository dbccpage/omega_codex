import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open CategoryTheory AlgebraicGeometry Polynomial NumberField
open scoped MonObj Obj
attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
noncomputable section
namespace AbelianSurfaceEndomorphismCase

abbrev Qbar := AlgebraicClosure ℚ
abbrev bc {R K : Type} [CommRing R] [CommRing K] (f : R →+* K) : Over (Spec (.of R)) ⥤ Over (Spec (.of K)) :=
  Over.pullback (Spec.map (CommRingCat.ofHom f))

structure IsAbSurf {S : Scheme} (X : Over S) : Prop where
  smooth : SmoothOfRelativeDimension 2 X.hom
  proper : IsProper X.hom
  conn : GeometricallyConnected X.hom

instance instFactPrimeValNat_functoriality (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
abbrev IntLocalizedAt (p : Nat.Primes) : Subring ℚ := (Rat.padicValuation (p : ℕ)).integer

def Good (A : Over (Spec (.of ℚ))) [GrpObj A] (p : Nat.Primes) : Prop :=
  ∃ (X : Over (Spec (.of (IntLocalizedAt p)))) (_ : GrpObj X) (e : (bc (IntLocalizedAt p).subtype).obj X ≅ A),
    IsAbSurf X ∧ IsMonHom e.hom

abbrev SpecQbar : Over (Spec (.of ℚ)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ Qbar)))
abbrev Pts (A : Over (Spec (.of ℚ))) := SpecQbar ⟶ A

def gal {A : Over (Spec (.of ℚ))} (σ : Qbar ≃ₐ[ℚ] Qbar) (x : Pts A) : Pts A :=
  Over.homMk (U := SpecQbar) (V := SpecQbar) (Spec.map (CommRingCat.ofHom (σ : Qbar →+* Qbar))) (by
    simp only [SpecQbar, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext a; simp) ≫ x

def IsFrob (p : Nat.Primes) (σ : Qbar ≃ₐ[ℚ] Qbar) : Prop :=
  ∃ P : Ideal (𝓞 Qbar), P.IsPrime ∧ ((p : ℕ) : 𝓞 Qbar) ∈ P ∧ ∀ x : 𝓞 Qbar, σ • x - x ^ (p : ℕ) ∈ P

def IsFrobPoly (A : Over (Spec (.of ℚ))) [GrpObj A] (p : Nat.Primes) (f : ℤ[X]) : Prop :=
  ∀ n : ℕ, n.Coprime p → ∃ ψ : (Fin 4 → ZMod n) → Pts A, Function.Injective ψ ∧
    (∀ u v, ψ (u + v) = ψ u * ψ v) ∧ (∀ x : Pts A, x ^ n = 1 ↔ x ∈ Set.range ψ) ∧
    ∀ σ, IsFrob p σ → ∀ M : Matrix (Fin 4) (Fin 4) (ZMod n), (∀ v, gal σ (ψ v) = ψ (M.mulVec v)) →
      M.charpoly = f.map (Int.castRingHom (ZMod n))

abbrev rootsC (f : ℤ[X]) : Multiset ℂ := (f.map (Int.castRingHom ℂ)).roots

def eulerFactor (p : ℕ) (f : ℤ[X]) (s : ℂ) : ℂ :=
  ((rootsC f).map fun α => 1 - α * (p : ℂ) ^ (-s)).prod⁻¹

def CommutingTorsion (A : Over (Spec (.of ℚ))) [GrpObj A] : Prop :=
  ∃ L : IntermediateField ℚ Qbar, FiniteDimensional ℚ L ∧ ∀ σ τ : Qbar ≃ₐ[ℚ] Qbar,
    (∀ y ∈ L, σ y = y) → (∀ y ∈ L, τ y = y) →
    ∀ (x : Pts A) (n : ℕ), 0 < n → x ^ n = 1 → gal σ (gal τ x) = gal τ (gal σ x)

def BigRealEnd (A : Over (Spec (.of ℚ))) [GrpObj A] : Prop :=
  ∃ g : (bc (algebraMap ℚ ℝ)).obj A ⟶ (bc (algebraMap ℚ ℝ)).obj A, IsMonHom g ∧ ∀ m : ℤ, g ≠ 𝟙 _ ^ m

def Modular (A : Over (Spec (.of ℚ))) [GrpObj A] : Prop :=
  {p : Nat.Primes | ¬ Good A p}.Finite ∧
  ∃ (S : RamanujanSelberg.RealIsobaricSum ℚ) (f : Nat.Primes → ℤ[X]), S.rank = 4 ∧ S.Unitary ∧
    (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, 1 / 2, -1 / 2, -1 / 2}) ∧
    (∀ p, Good A p → IsFrobPoly A p (f p) ∧ ∀ v : RamanujanSelberg.Pl ℚ, Ideal.absNorm v.asIdeal = (p : ℕ) →
      ∃ a, S.HasIsobaricSatakeParameters v a ∧ a.map (· * ((√((p : ℕ) : ℝ) : ℝ) : ℂ)) = rootsC (f p)) ∧
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ ∀ s : ℂ, 3 / 2 < s.re →
      HasProd (fun p : {p : Nat.Primes // Good A p} => eulerFactor p.1 (f p.1) s) (Λ s)

def Statement : Prop := ∀ (A : Over (Spec (.of ℚ))) [GrpObj A], IsAbSurf A →
  CommutingTorsion A ∨ BigRealEnd A → Modular A

end AbelianSurfaceEndomorphismCase
