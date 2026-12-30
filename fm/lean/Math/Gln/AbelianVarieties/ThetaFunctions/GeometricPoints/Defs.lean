import Gln.AbelianVarieties.ThetaFunctions.Reduction.AbelianVarietyDefs

namespace ThetaGeometricPoints

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Five
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMap (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMap i)

noncomputable def specHom {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (specMap ψ) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def AdditiveValuedPoints (A : AbVar F) (i : F →+* R) : Type := Additive (spec i ⟶ A.X)

open MonObj in
noncomputable instance (A : AbVar F) (i : F →+* R) : AddCommGroup (AdditiveValuedPoints A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec i ⟶ A.X)))

def AdditiveValuedPoints.hom {A : AbVar F} {i : F →+* R} (P : AdditiveValuedPoints A i) : spec i ⟶ A.X := Additive.toMul P

noncomputable def AdditiveValuedPoints.mor {A : AbVar F} {i : F →+* R} (P : AdditiveValuedPoints A i) : Spec (.of R) ⟶ A.X.left :=
  P.hom.left

theorem AdditiveValuedPoints.ext {A : AbVar F} {i : F →+* R} {P Q : AdditiveValuedPoints A i} (h : P.mor = Q.mor) : P = Q :=
  Over.OverMorphism.ext (f := P.hom) (g := Q.hom) h

noncomputable def AdditiveValuedPoints.map (A : AbVar F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : AdditiveValuedPoints A i →+ AdditiveValuedPoints A i' where
  toFun P := Additive.ofMul (specHom ψ h ≫ P.hom)
  map_zero' := MonObj.comp_one (specHom ψ h)
  map_add' P Q := MonObj.comp_mul (specHom ψ h) P.hom Q.hom

noncomputable def dim (A : AbVar F) : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : Fld}

abbrev Geo (A : AbVar K) : Type := AdditiveValuedPoints A (algebraMap K Qb)

theorem fix_comp (g : Gal K) : (g.1 : Qb →+* Qb).comp (algebraMap K Qb) = algebraMap K Qb :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : AbVar K) : DistribMulAction (Gal K) (Geo A) where
  smul g P := AdditiveValuedPoints.map A (g.1 : Qb →+* Qb) (fix_comp g) P
  one_smul P := by
    apply AdditiveValuedPoints.ext
    show specMap (RingHom.id Qb) ≫ P.mor = _
    simp [specMap]
  mul_smul g h P := by
    apply AdditiveValuedPoints.ext
    show specMap ((g.1 : Qb →+* Qb).comp (h.1 : Qb →+* Qb)) ≫ P.mor =
      specMap (g.1 : Qb →+* Qb) ≫ specMap (h.1 : Qb →+* Qb) ≫ P.mor
    simp [specMap]
  smul_zero g := map_zero (AdditiveValuedPoints.map A _ (fix_comp g))
  smul_add g := map_add (AdditiveValuedPoints.map A _ (fix_comp g))

abbrev FinitePrime₄ (K : Fld) := HeightOneSpectrum (𝓞 K)

structure Emb (w : FinitePrime₄ K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : Qb →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : Qb)‖ < 1

attribute [instance] Emb.prime

def PlaceDivides₂ (w : FinitePrime₄ K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def nm (w : FinitePrime₄ K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def Inert (w : FinitePrime₄ K) (g : Gal K) : Prop := ∃ E : Emb w, IsFrob E.e 1 g.1

variable [NumberField K]
end ThetaGeometricPoints
