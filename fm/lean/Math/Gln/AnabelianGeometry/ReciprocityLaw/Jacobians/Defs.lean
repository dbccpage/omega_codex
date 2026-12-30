import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Words.Words
import Gln.Results.Clauses.AbelianVarieties.Statements.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open CategoryTheory AlgebraicGeometry MonObj Matrix AbelianCuspForms

variable {K : Type} [Field K] (A : AbelianVariety K)

instance isCommMonObj : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev Point (R : Type) [CommRing R] [Algebra K R] : Type := specAlong (algebraMap K R) ⟶ A.X

def specHom {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) :
    specAlong (algebraMap K S) ⟶ specAlong (algebraMap K R) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (f : R →+* S))) (by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, f.comp_algebraMap])

def mapPoint {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) :
    Point A R →* Point A S :=
  MonoidHom.mk' (specHom f ≫ ·) (MonObj.comp_mul _)

section curve
variable {k F : Type} [Field k] [Field F] [Algebra K k] [Algebra k F] [Algebra K F]

def HasValue (V : ProPGrothendieck.FW.Pl k F) (x : Point A F) (y : Point A k) : Prop :=
  ∃ (z : Spec (.of V.1) ⟶ A.X.left) (r : V.1 →+* k), (∀ c, r ⟨_, V.2.1 c⟩ = c) ∧
    Spec.map (CommRingCat.ofHom V.1.subtype) ≫ z = x.left ∧
    Spec.map (CommRingCat.ofHom r) ≫ z = y.left

def SumsTo (a : ProPGrothendieck.FW.Pl k F → Point A k) (x : ProPGrothendieck.FW.To k F) (y : Point A k) : Prop :=
  ∃ D : ProPGrothendieck.FW.Pl k F →₀ ℤ, x.1 = D ∧ D.prod (fun V n => a V ^ n) = y

structure IsJacobian [IsScalarTower K k F] (α : Point A F) (a : ProPGrothendieck.FW.Pl k F → Point A k) :
    Prop where
  value : ∀ V, HasValue A V α (a V)
  abel : ∀ D : ProPGrothendieck.FW.Pl k F →₀ ℤ,
    (D : ProPGrothendieck.FW.Pic k F) = 0 ↔ D.sum (fun _ n => n) = 0 ∧ D.prod (fun V n => a V ^ n) = 1
  jacobi : ∀ y, ∃ D : ProPGrothendieck.FW.Pl k F →₀ ℤ, D.sum (fun _ n => n) = 0 ∧ D.prod (fun V n => a V ^ n) = y
  generates : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra k Ω]
    [IsScalarTower K k Ω], Subgroup.closure (Set.range (mapPoint A (IsScalarTower.toAlgHom K k Ω)) ∪
      Set.range fun e : F →ₐ[k] Ω => mapPoint A (e.restrictScalars K) α) = ⊤

end curve

def JacobianExists : Prop :=
  ∀ (K k F₀ F : Type) [Field K] [CharZero K] [Field k] [Field F₀] [Field F] [Algebra K k]
    [IsAlgClosure K k] [Algebra K F₀] [Algebra K F] [Algebra k F] [Algebra F₀ F]
    [IsScalarTower K k F] [IsScalarTower K F₀ F] [Algebra.IsPushout K k F₀ F], ProPGrothendieck.FW.Fn K F₀ →
    (∃ V : ProPGrothendieck.FW.Pl K F₀, ∀ x ∈ V.1, ∃ c : K, V.1.valuation (x - algebraMap K F₀ c) < 1) →
    ∃ (J : AbelianVariety K) (α : Point J F₀) (a : ProPGrothendieck.FW.Pl k F → Point J k),
      IsJacobian J (mapPoint J (IsScalarTower.toAlgHom K F₀ F) α) a ∧
      ∀ (A : AbelianVariety K) (β : Point A F₀), ∃ (f : J.X ⟶ A.X) (c : Point A K), IsMonHom f ∧
        β = (α ≫ f) * mapPoint A (Algebra.ofId K F₀) c

structure Faltings (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] : Prop where
  tate : ∀ A : AbelianVariety K, Nonempty (Tate ℓ A)
  semisimple : ∀ (A : AbelianVariety K) (T : Tate ℓ A), Semisimple T.ρ
  hom : ∀ (A B : AbelianVariety K) (T : Tate ℓ A) (U : Tate ℓ B)
    (N : Matrix (Fin U.N) (Fin T.N) ℚ_[ℓ]), (∀ σ, N * (T.ρ σ).val = (U.ρ σ).val * N) →
    N ∈ Submodule.span ℚ_[ℓ] {M : Matrix (Fin U.N) (Fin T.N) ℚ_[ℓ] | ∃ f : A.X ⟶ B.X, IsMonHom f ∧
      ∀ x, U.p (.ofAdd (M *ᵥ x)) = T.p (.ofAdd x) ≫ f}

def FaltingsHolds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime], Faltings K ℓ

def OntoSimple : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (J A : AbelianVariety K)
    (U : Tate ℓ J) (T : Tate ℓ A) (f : J.X ⟶ A.X), IsMonHom f → f ≠ 1 → A.Simple →
    ∃ q : Matrix (Fin T.N) (Fin U.N) ℚ_[ℓ], Function.Surjective q.mulVec ∧
      ∀ σ, q * (U.ρ σ).val = (T.ρ σ).val * q

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
