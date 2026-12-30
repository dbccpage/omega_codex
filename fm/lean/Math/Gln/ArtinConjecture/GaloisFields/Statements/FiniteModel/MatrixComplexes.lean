import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.FibreComparison
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam
open DworkFamily.St (Ql)

section core
variable {R : Type} [CommRing R] {rk rk' : ℕ → ℕ}

def IsCM (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R)
    (F : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R) : Prop :=
  ∀ i, d' i * F i = F (i + 1) * d i

def MatrixFamiliesHomotopic (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R)
    (F G : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R) : Prop :=
  ∃ h : ∀ i, Matrix (Fin (rk' i)) (Fin (rk (i + 1))) R,
    (F 0 - G 0 = h 0 * d 0) ∧ ∀ i, F (i + 1) - G (i + 1) = d' i * h i + h (i + 1) * d (i + 1)

abbrev Cy (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (i : ℕ) : Submodule R (Fin (rk i) → R) :=
  LinearMap.ker (d i).mulVecLin

def Bd (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) : ∀ i : ℕ, Submodule R (Fin (rk i) → R)
  | 0 => ⊥
  | i + 1 => LinearMap.range (d i).mulVecLin

abbrev MatrixComplexCohomology (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R) (i : ℕ) : Type :=
  ↥(Cy d i) ⧸ (Bd d i).comap (Cy d i).subtype

variable {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R}
  {F : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) R}

theorem mulVec_mem_matrixComplexCycles (hF : IsCM d d' F) (i : ℕ) (x : Fin (rk i) → R) (hx : x ∈ Cy d i) : F i *ᵥ x ∈ Cy d' i := by
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
  rw [Matrix.mulVec_mulVec, hF i, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]

theorem bd_map (hF : IsCM d d' F) (i : ℕ) (x : Fin (rk i) → R) (hx : x ∈ Bd d i) : F i *ᵥ x ∈ Bd d' i := by
  cases i with
  | zero =>
    simp only [Bd, Submodule.mem_bot] at hx ⊢
    rw [hx, Matrix.mulVec_zero]
  | succ i =>
    simp only [Bd, LinearMap.mem_range, Matrix.mulVecLin_apply] at hx ⊢
    obtain ⟨y, rfl⟩ := hx
    exact ⟨F i *ᵥ y, by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hF i]⟩

def cohomologyMapOfChainMap (hF : IsCM d d' F) (i : ℕ) : MatrixComplexCohomology d i →ₗ[R] MatrixComplexCohomology d' i :=
  Submodule.mapQ _ _ ((F i).mulVecLin.restrict (p := Cy d i) (q := Cy d' i) (fun x hx => mulVec_mem_matrixComplexCycles hF i x hx))
    (by
      intro x hx
      simp only [Submodule.mem_comap, Submodule.coe_subtype] at hx ⊢
      exact bd_map hF i _ hx)

theorem IsCM.map {A : Type} [CommRing A] {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A}
    {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) A} {F : ∀ i, Matrix (Fin (rk' i)) (Fin (rk i)) A}
    (h : IsCM d d' F) (φ : A →+* R) :
    IsCM (fun i => (d i).map φ) (fun i => (d' i).map φ) (fun i => (F i).map φ) := by
  intro i
  simp only
  rw [← Matrix.map_mul, ← Matrix.map_mul, h i]
end core


set_option maxHeartbeats 800000 in
def LimIso : Prop := ∀ (B : Base) (A : Subring (Ql B.p)) (I : ℕ → Ideal A) (rankAtPoint rkZ : ℕ → ℕ)
  (dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) A) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) A)
  (ι κ τ : Type) (uZ : ι → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A) (nZ : κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)
  (tY : τ → ∀ i, Matrix (Fin (rankAtPoint i)) (Fin (rankAtPoint i)) A) (tZ : τ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A)
  (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (_htY : ∀ t, IsCM dY dY (tY t))
  (htZ : ∀ t, IsCM dZ dZ (tZ t)),
  (∀ i, dY (i + 1) * dY i = 0) → (∀ i, dZ (i + 1) * dZ i = 0) →
  (∃ m0, ∀ i, m0 < i → rankAtPoint i = 0 ∧ rkZ i = 0) →
  (∀ a : A, ‖(a : Ql B.p)‖ ≤ 1) → (∀ a : A, ‖(a : Ql B.p)‖ = 1 → IsUnit a) →
  (∀ (m : ℕ) (a : A), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) → (∀ m, Finite (A ⧸ I m)) →
  (∀ s : ℕ → A, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) →
  (∀ x y : (ι ⊕ κ) ⊕ τ, ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
    (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) →
  (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) (A ⧸ I m))
      (hF : IsCM (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
    (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
      LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
        ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
    ∀ t, MatrixFamiliesHomotopic (fun i => (dY i).map (Ideal.Quotient.mk (I m))) (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
      (fun i => F i * (tY t i).map (Ideal.Quotient.mk (I m))) (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) →
  ∀ i, ∃ g : (Fin (rankAtPoint i) → Ql B.p) →ₗ[Ql B.p] MatrixComplexCohomology (fun i => (dZ i).map A.subtype) i,
    (∀ x ∈ Cy (fun i => (dY i).map A.subtype) i, g x = 0 ↔ x ∈ Bd (fun i => (dY i).map A.subtype) i) ∧
    (Cy (fun i => (dY i).map A.subtype) i).map g =
      (⨅ j, unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map A.subtype) i)) ⊓
        ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap ((hnZ k).map A.subtype) i) ∧
    ∀ t, ∀ x ∈ Cy (fun i => (dY i).map A.subtype) i,
      g ((tY t i).map A.subtype *ᵥ x) = cohomologyMapOfChainMap ((htZ t).map A.subtype) i (g x)



set_option maxHeartbeats 800000 in
def IntModel : Prop := OpsIn2 → GalStabIn → IwasawaCompleteForOpenIdeals → OpenFin →
  ∀ (B : Base) (D : Datum B) (c : Coef B) (W0 : BasicWeightData D) (C : Cx D c (RamifiedHeckeFunction D c W0)),
  D.Neat → D.LevelSupportedAwayFromP → C.Spec2 W0 → ∀ (n : ℕ) (χ : Arith D) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (φ : RamanujanSelberg.G D.K D.N → ℂ),
    IsOfFinOrder χ.μ → (∀ τ, χ.m τ = 0) → χ.Lev n → RamanujanSelberg.IsCuspForm φ → ArtinGalois.Aut.Sph φ → EvF n χ φ f →
    ∃ πU : ∀ w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}, w.1.adicCompletion D.K, (∀ w, IsUnif (D := D) (πU w)) ∧
      ∃ c0 : ℕ, ∀ cc, c0 ≤ cc → ∀ (o : LevelOperatorChoice W0 f cc πU),
      ∃ (I : ℕ → Ideal (chS f).range) (rkZ : ℕ → ℕ)
        (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) (chS f).range)
        (ι κ : Type) (uZ : ι → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (nZ : κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (tZ : PlaceOutsideLevel D n × Fin D.N → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) (chS f).range)
        (huZ : ∀ j, IsCM dZ dZ (uZ j)) (hnZ : ∀ k, IsCM dZ dZ (nZ k)) (htZ : ∀ t, IsCM dZ dZ (tZ t)),
        (∀ i, dZ (i + 1) * dZ i = 0) ∧ (∃ m0, ∀ i, m0 < i → rkZ i = 0) ∧
        (∀ a : (chS f).range, ‖(a : Ql B.p)‖ ≤ 1) ∧ (∀ a : (chS f).range, ‖(a : Ql B.p)‖ = 1 → IsUnit a) ∧
        (∀ (m : ℕ) (a : (chS f).range), a ∈ I m ↔ ‖(a : Ql B.p)‖ ≤ ‖((B.p : ℕ) : Ql B.p)‖ ^ m) ∧
        (∀ m, Finite ((chS f).range ⧸ I m)) ∧
        (∀ s : ℕ → (chS f).range, (∀ m, s (m + 1) - s m ∈ I m) → ∃ a, ∀ m, a - s m ∈ I m) ∧
        (∀ x y : (ι ⊕ κ) ⊕ (PlaceOutsideLevel D n × Fin D.N),
          ChainHomotopic dZ (fun i => Sum.elim (Sum.elim uZ nZ) tZ x i * Sum.elim (Sum.elim uZ nZ) tZ y i)
            (fun i => Sum.elim (Sum.elim uZ nZ) tZ y i * Sum.elim (Sum.elim uZ nZ) tZ x i)) ∧
        (∀ m, ∃ (F : ∀ i, Matrix (Fin (rkZ i)) (Fin (C.rk n i)) ((chS f).range ⧸ I m))
            (hF : IsCM (fun i => ((C.d n i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m))) F),
          (∀ i, Function.Injective (cohomologyMapOfChainMap hF i) ∧
            LinearMap.range (cohomologyMapOfChainMap hF i) = (⨅ j, fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i)) ⊓
              ⨅ k, fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i)) ∧
          ∀ t : PlaceOutsideLevel D n × Fin D.N,
            MatrixFamiliesHomotopic (fun i => ((C.d n i).map (chS f).rangeRestrict).map (Ideal.Quotient.mk (I m)))
              (fun i => (dZ i).map (Ideal.Quotient.mk (I m)))
              (fun i => F i * ((C.opT n (T D c n t.1 (t.2.val + 1)) i).map (chS f).rangeRestrict).map
                (Ideal.Quotient.mk (I m)))
              (fun i => (tZ t i).map (Ideal.Quotient.mk (I m)) * F i)) ∧
        ∃ e : ∀ i, MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i ≃ₗ[Ql B.p] TwistedPadicCohomology W0 f cc i,
          ∀ i, ((⨅ j, unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map (chS f).range.subtype) i)) ⊓
              ⨅ k, nilPart (B := B) (cohomologyMapOfChainMap ((hnZ k).map (chS f).range.subtype) i)).map (e i).toLinearMap = P3 o i ∧
            ∀ (w : PlaceOutsideLevel D n) (j : Fin D.N) (z : MatrixComplexCohomology (fun i => (dZ i).map (chS f).range.subtype) i),
              e i (cohomologyMapOfChainMap ((htZ (w, j)).map (chS f).range.subtype) i z) = cohomologyEndomorphism i (cochainMapOfHom D (o.T w j)) (e i z)


def FibreComparisonOfLimitIso : Prop := IntModel → LimIso → FibreComparisonOfOperators
end ArtinGalois.Fam
