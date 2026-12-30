import Mathlib

namespace AbelianVarietyPoints

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Height
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def Fix (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev Qb := AlgebraicClosure ℚ

abbrev Fld := IntermediateField ℚ Qb

noncomputable abbrev Gal (k : Fld) := Fix (k : Set Qb)

def IsFrob {p : ℕ} [Fact p.Prime] (e : Qb →+* PadicAlgCl p) (q : ℕ) (g : RingAut Qb) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure AbVar (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] AbVar.grp AbVar.proper AbVar.integral

section Rings
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev specMap (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (specMap i)

noncomputable def specHom {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (specMap ψ) (by
    simp only [Over.mk_hom, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Rings

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : AbVar F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def AdditivePoints₂ (A : AbVar F) (i : F →+* R) : Type := Additive (spec i ⟶ A.X)

open MonObj in
noncomputable instance (A : AbVar F) (i : F →+* R) : AddCommGroup (AdditivePoints₂ A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec i ⟶ A.X)))

def AdditivePoints₂.hom {A : AbVar F} {i : F →+* R} (P : AdditivePoints₂ A i) : spec i ⟶ A.X := Additive.toMul P

noncomputable def AdditivePoints₂.mor {A : AbVar F} {i : F →+* R} (P : AdditivePoints₂ A i) : Spec (.of R) ⟶ A.X.left :=
  P.hom.left

theorem AdditivePoints₂.ext {A : AbVar F} {i : F →+* R} {P Q : AdditivePoints₂ A i} (h : P.mor = Q.mor) : P = Q :=
  Over.OverMorphism.ext (f := P.hom) (g := Q.hom) h

noncomputable def AdditivePoints₂.map (A : AbVar F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : AdditivePoints₂ A i →+ AdditivePoints₂ A i' where
  toFun P := Additive.ofMul (specHom ψ h ≫ P.hom)
  map_zero' := MonObj.comp_one (specHom ψ h)
  map_add' P Q := MonObj.comp_mul (specHom ψ h) P.hom Q.hom

noncomputable def dim (A : AbVar F) : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K : Fld}

abbrev Geo (A : AbVar K) : Type := AdditivePoints₂ A (algebraMap K Qb)

theorem fix_comp (g : Gal K) : (g.1 : Qb →+* Qb).comp (algebraMap K Qb) = algebraMap K Qb :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : AbVar K) : DistribMulAction (Gal K) (Geo A) where
  smul g P := AdditivePoints₂.map A (g.1 : Qb →+* Qb) (fix_comp g) P
  one_smul P := by
    apply AdditivePoints₂.ext
    show specMap (RingHom.id Qb) ≫ P.mor = _
    simp [specMap]
  mul_smul g h P := by
    apply AdditivePoints₂.ext
    show specMap ((g.1 : Qb →+* Qb).comp (h.1 : Qb →+* Qb)) ≫ P.mor =
      specMap (g.1 : Qb →+* Qb) ≫ specMap (h.1 : Qb →+* Qb) ≫ P.mor
    simp [specMap]
  smul_zero g := map_zero (AdditivePoints₂.map A _ (fix_comp g))
  smul_add g := map_add (AdditivePoints₂.map A _ (fix_comp g))
abbrev FinitePrime₃ (K : Fld) := HeightOneSpectrum (𝓞 K)

structure Emb (w : FinitePrime₃ K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : Qb →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : Qb)‖ < 1

attribute [instance] Emb.prime

def PlaceDividesInt (w : FinitePrime₃ K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

def Inert (w : FinitePrime₃ K) (g : Gal K) : Prop := ∃ E : Emb w, IsFrob E.e 1 g.1

def FixTor (A : AbVar K) (w : FinitePrime₃ K) (g : Gal K) : Prop :=
  ∀ (n : ℕ) (P : Geo A), ¬ PlaceDividesInt w n → n • P = 0 → g • P = P

def GoodAt (A : AbVar K) (w : FinitePrime₃ K) : Prop := ∀ g, Inert w g → FixTor A w g

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure IsExp {F : Fld} {X : AbVar F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ AdditivePoints₂ X σ) : Prop where
  surj : Function.Surjective u
  hol : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).mor ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).mor V s) {z | ⊤ ≤ (u z).mor ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).mor ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).mor U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

end AbelianVarietyPoints
