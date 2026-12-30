import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
open CategoryTheory AlgebraicGeometry NumberField Polynomial Filter
open scoped MonObj Obj
noncomputable section
namespace AbelianSurfaceDefinitions

abbrev Qbar := AlgebraicClosure ℚ
abbrev S : Scheme := Spec (.of ℚ)
abbrev GalQ := Qbar ≃ₐ[ℚ] Qbar
abbrev specOver (K : Type) [CommRing K] [Algebra ℚ K] : Over S :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℚ K)))

structure IsAbelianSurface (A : Over S) [GrpObj A] : Prop where
  smooth : SmoothOfRelativeDimension 2 A.hom
  proper : IsProper A.hom
  connected : GeometricallyConnected A.hom

variable (A : Over S) [GrpObj A]

abbrev Pt := specOver Qbar ⟶ A

variable {A}

def gal (σ : GalQ) (x : Pt A) : Pt A :=
  Over.homMk (U := specOver Qbar) (V := specOver Qbar) (Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)) (by
    simp only [Over.mk_hom, Over.mk_left]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact σ.toAlgHom.comp_algebraMap) ≫ x

def IsTorsion (x : Pt A) : Prop := ∃ n : ℕ, 0 < n ∧ x ^ n = 1

def IsFrob (v : RamanujanSelberg.Pl ℚ) (σ : GalQ) : Prop := ∃ P : Ideal (𝓞 Qbar), P.IsPrime ∧ P.under (𝓞 ℚ) = v.asIdeal ∧
  ∀ x : 𝓞 Qbar, σ • x - x ^ Ideal.absNorm v.asIdeal ∈ P

def CharpolyOnTorsion (A : Over S) [GrpObj A] (n : ℕ) (σ : GalQ) (f : (ZMod n)[X]) : Prop :=
  ∃ (ψ : (Fin 4 → ZMod n) → Pt A) (M : Matrix (Fin 4) (Fin 4) (ZMod n)), Function.Injective ψ ∧
    (∀ u w, ψ (u + w) = ψ u * ψ w) ∧ (∀ x : Pt A, x ^ n = 1 ↔ x ∈ Set.range ψ) ∧
    (∀ u, gal σ (ψ u) = ψ (M.mulVec u)) ∧ M.charpoly = f

def Modular (A : Over S) [GrpObj A] : Prop :=
  ∃ R : RamanujanSelberg.RealIsobaricSum ℚ, R.rank = 4 ∧ R.Unitary ∧ ∀ᶠ v : RamanujanSelberg.Pl ℚ in cofinite, ∃ a : Multiset ℂ, R.HasIsobaricSatakeParameters v a ∧
    ∃ P : ℤ[X], P.map (Int.castRingHom ℂ) =
        (a.map fun z => (X - C (((√(RamanujanSelberg.q v) : ℝ) : ℂ) * z) : ℂ[X])).prod ∧
      ∀ n : ℕ, 0 < n → n.Coprime (Ideal.absNorm v.asIdeal) → ∀ σ, IsFrob v σ →
        CharpolyOnTorsion A n σ (P.map (Int.castRingHom (ZMod n)))

def CommutingOver (A : Over S) [GrpObj A] (L : IntermediateField ℚ Qbar) : Prop :=
  ∀ σ ∈ L.fixingSubgroup, ∀ τ ∈ L.fixingSubgroup, ∀ x : Pt A, IsTorsion x → gal σ (gal τ x) = gal τ (gal σ x)

def S3 : Prop := ∀ (A : Over S) [GrpObj A], IsAbelianSurface A →
  (∃ L : IntermediateField ℚ Qbar, FiniteDimensional ℚ L ∧ CommutingOver A L) → Modular A

abbrev baseChange (L : Type) [Field L] [Algebra ℚ L] (A : Over S) : Over (Spec (.of L)) :=
  (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℚ L)))).obj A

def NonIntegerEnd (L : Type) [Field L] [Algebra ℚ L] (A : Over S) [GrpObj A]
    (f : baseChange L A ⟶ baseChange L A) : Prop :=
  IsMonHom f ∧ ∀ m : ℤ, f ≠ (𝟙 (baseChange L A) : baseChange L A ⟶ baseChange L A) ^ m

def S4 : Prop := ∀ (A : Over S) [GrpObj A], IsAbelianSurface A →
  (∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : L →+* ℝ) (f : baseChange L A ⟶ baseChange L A),
    NonIntegerEnd L A f) → Modular A

end AbelianSurfaceDefinitions
