import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.IntertwinedEndomorphisms
import Gln.ArtinConjecture.GaloisFields.Statements.HidaComplexes.MatrixComplexes
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHomotopyLifting
variable {A : Type} [CommRing A] {a b e : ℕ → ℕ}

abbrev GradedMatrixMaps (a b : ℕ → ℕ) (A : Type) := ∀ i, Matrix (Fin (b i)) (Fin (a i)) A
abbrev MatrixDifferentials (a : ℕ → ℕ) (A : Type) := ∀ i, Matrix (Fin (a (i + 1))) (Fin (a i)) A

def IsMatrixChainMap₂ (d : MatrixDifferentials a A) (d' : MatrixDifferentials b A) (u : GradedMatrixMaps a b A) : Prop := ∀ i, d' i * u i = u (i + 1) * d i
def MatrixHomotopic (d : MatrixDifferentials a A) (d' : MatrixDifferentials b A) (u v : GradedMatrixMaps a b A) : Prop :=
  ∃ h : ∀ i, Matrix (Fin (b i)) (Fin (a (i + 1))) A,
    (u 0 - v 0 = h 0 * d 0) ∧ ∀ i, u (i + 1) - v (i + 1) = d' i * h i + h (i + 1) * d (i + 1)

theorem MatrixHomotopic.mh_of_chainHomotopic {d : MatrixDifferentials a A} {u v : GradedMatrixMaps a a A} (h : ChainHomotopic d u v) : MatrixHomotopic d d u v := h

theorem MatrixHomotopic.refl {d : MatrixDifferentials a A} {d' : MatrixDifferentials b A} (u : GradedMatrixMaps a b A) : MatrixHomotopic d d' u u :=
  ⟨fun _ => 0, by simp, fun i => by simp⟩

theorem MatrixHomotopic.symm {d : MatrixDifferentials a A} {d' : MatrixDifferentials b A} {u v : GradedMatrixMaps a b A} : MatrixHomotopic d d' u v → MatrixHomotopic d d' v u := by
  rintro ⟨h, h0, hs⟩
  refine ⟨fun i => -h i, ?_, fun i => ?_⟩
  · rw [← neg_sub, h0, Matrix.neg_mul]
  · rw [← neg_sub, hs, Matrix.neg_mul, Matrix.mul_neg, neg_add]

theorem MatrixHomotopic.trans {d : MatrixDifferentials a A} {d' : MatrixDifferentials b A} {u v w : GradedMatrixMaps a b A} : MatrixHomotopic d d' u v → MatrixHomotopic d d' v w → MatrixHomotopic d d' u w := by
  rintro ⟨h, h0, hs⟩ ⟨k, k0, ks⟩
  refine ⟨fun i => h i + k i, ?_, fun i => ?_⟩
  · rw [← sub_add_sub_cancel _ (v 0), h0, k0, Matrix.add_mul]
  · rw [← sub_add_sub_cancel _ (v (i + 1)), hs, ks, Matrix.add_mul, Matrix.mul_add]
    abel

theorem MatrixHomotopic.add {d : MatrixDifferentials a A} {d' : MatrixDifferentials b A} {u v u' v' : GradedMatrixMaps a b A} : MatrixHomotopic d d' u v → MatrixHomotopic d d' u' v' →
    MatrixHomotopic d d' (fun i => u i + u' i) (fun i => v i + v' i) := by
  rintro ⟨h, h0, hs⟩ ⟨k, k0, ks⟩
  refine ⟨fun i => h i + k i, ?_, fun i => ?_⟩
  · simp only [add_sub_add_comm, h0, k0, Matrix.add_mul]
  · simp only [add_sub_add_comm, hs, ks, Matrix.add_mul, Matrix.mul_add]
    abel

theorem MatrixHomotopic.mul_left {d : MatrixDifferentials a A} {d' : MatrixDifferentials b A} {d'' : MatrixDifferentials e A} {u v : GradedMatrixMaps a b A} (g : GradedMatrixMaps b e A) (hg : IsMatrixChainMap₂ d' d'' g) :
    MatrixHomotopic d d' u v → MatrixHomotopic d d'' (fun i => g i * u i) (fun i => g i * v i) := by
  rintro ⟨h, h0, hs⟩
  refine ⟨fun i => g i * h i, ?_, fun i => ?_⟩
  · simp only [← Matrix.mul_sub, h0, Matrix.mul_assoc]
  · simp only [← Matrix.mul_sub, hs, Matrix.mul_add, ← Matrix.mul_assoc, hg i]

theorem MatrixHomotopic.mul_right {d₀ : MatrixDifferentials e A} {d : MatrixDifferentials a A} {d' : MatrixDifferentials b A} {u v : GradedMatrixMaps a b A} (g : GradedMatrixMaps e a A) (hg : IsMatrixChainMap₂ d₀ d g) :
    MatrixHomotopic d d' u v → MatrixHomotopic d₀ d' (fun i => u i * g i) (fun i => v i * g i) := by
  rintro ⟨h, h0, hs⟩
  refine ⟨fun i => h i * g (i + 1), ?_, fun i => ?_⟩
  · simp only [← Matrix.sub_mul, h0, Matrix.mul_assoc, hg 0]
  · simp only [← Matrix.sub_mul, hs, Matrix.add_mul, Matrix.mul_assoc, hg (i + 1)]

variable {d : MatrixDifferentials a A} {d' : MatrixDifferentials b A} {hd : ∀ i, d (i + 1) * d i = 0} {hd' : ∀ i, d' (i + 1) * d' i = 0}

def mx (φ : toCC a d hd ⟶ toCC b d' hd') : GradedMatrixMaps a b A :=
  fun i => LinearMap.toMatrix' (show (Fin (a i) → A) →ₗ[A] (Fin (b i) → A) from ev φ i)

theorem matrixOfChainMap_mulVec (φ : toCC a d hd ⟶ toCC b d' hd') (i : ℕ) (x : Fin (a i) → A) : mx φ i *ᵥ x = ev φ i x :=
  LinearMap.toMatrix'_mulVec _ x

theorem differential_toCochainComplex (i : ℕ) (x : Fin (a i) → A) : dd (toCC a d hd) i (i + 1) x = d i *ᵥ x := by
  simp [dd, toCC]
  rfl

theorem isCh_mx (φ : toCC a d hd ⟶ toCC b d' hd') : IsMatrixChainMap₂ d d' (mx φ) := by
  refine fun i => Matrix.ext_of_mulVec_single fun j => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, matrixOfChainMap_mulVec, matrixOfChainMap_mulVec]
  exact (differential_toCochainComplex i _).symm.trans ((ev_d φ i (i + 1) (Pi.single j 1)).trans (congrArg _ (differential_toCochainComplex i _)))

theorem mh_mx_of_hq {φ ψ : toCC a d hd ⟶ toCC b d' hd'} : Hq φ ψ → MatrixHomotopic d d' (mx φ) (mx ψ) := by
  rintro ⟨h, e⟩
  refine ⟨fun i => LinearMap.toMatrix' (show (Fin (a (i + 1)) → A) →ₗ[A] (Fin (b i) → A) from nx h i), ?_, fun i => ?_⟩
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [Matrix.sub_mulVec, matrixOfChainMap_mulVec, matrixOfChainMap_mulVec, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    refine (e 0 (Pi.single j 1)).trans ?_
    refine (congrArg₂ (· + ·) (d_self _ _) (congrArg (nx h 0) (differential_toCochainComplex 0 _))).trans ?_
    exact zero_add _
  · refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [Matrix.sub_mulVec, matrixOfChainMap_mulVec, matrixOfChainMap_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact (e (i + 1) (Pi.single j 1)).trans (congrArg₂ (· + ·) (differential_toCochainComplex i _) (congrArg (nx h (i + 1)) (differential_toCochainComplex (i + 1) _)))

theorem matrixOfChainMap_comp {c : ℕ → ℕ} {d'' : MatrixDifferentials c A} {hd'' : ∀ i, d'' (i + 1) * d'' i = 0} (φ : toCC a d hd ⟶ toCC b d' hd')
    (ψ : toCC b d' hd' ⟶ toCC c d'' hd'') (i : ℕ) : mx (φ ≫ ψ) i = mx ψ i * mx φ i := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← Matrix.mulVec_mulVec, matrixOfChainMap_mulVec, matrixOfChainMap_mulVec, matrixOfChainMap_mulVec]
  rfl

theorem mx_id_eq_one (i : ℕ) : mx (𝟙 (toCC a d hd)) i = 1 := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [matrixOfChainMap_mulVec, Matrix.one_mulVec]
  rfl

theorem mx_toCCHom_apply (t : GradedMatrixMaps a a A) (ht : IsChain d t) (i : ℕ) : mx (toCCHom a d hd t ht) i = t i := by
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [matrixOfChainMap_mulVec]
  rfl

theorem det_unit {k : ℕ} (M : Matrix (Fin k) (Fin k) A) (h : ∀ i j, IsNilpotent ((M - 1) i j)) : IsUnit M.det := by
  let q := Ideal.Quotient.mk (nilradical A)
  have e : q.mapMatrix M = 1 := by
    rw [← sub_eq_zero, ← map_one q.mapMatrix, ← map_sub]
    ext i j
    exact Ideal.Quotient.eq_zero_iff_mem.2 (mem_nilradical.2 (h i j))
  have h1 : q M.det = 1 := by rw [RingHom.map_det, e, Matrix.det_one]
  have h2 : IsNilpotent (M.det - 1) := mem_nilradical.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by
    change q (M.det - 1) = 0
    rw [map_sub, h1, map_one, sub_self]))
  simpa using h2.isUnit_add_one

theorem isNilpotent_sub_of_matrixHomotopic {d : MatrixDifferentials a A} (hn : ∀ i x y, IsNilpotent (d i x y)) {u v : GradedMatrixMaps a a A} (h : MatrixHomotopic d d u v) (i : ℕ)
    (x y : Fin (a i)) : IsNilpotent ((u i - v i) x y) := by
  obtain ⟨k, k0, ks⟩ := h
  cases i with
  | zero =>
    rw [k0, Matrix.mul_apply]
    exact isNilpotent_sum fun j _ => Commute.isNilpotent_mul_left (Commute.all _ _) (hn _ _ _)
  | succ i =>
    rw [ks, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    exact Commute.isNilpotent_add (Commute.all _ _)
      (isNilpotent_sum fun j _ => Commute.isNilpotent_mul_right (Commute.all _ _) (hn _ _ _))
      (isNilpotent_sum fun j _ => Commute.isNilpotent_mul_left (Commute.all _ _) (hn _ _ _))

theorem iso_of_equiv (hn : ∀ i x y, IsNilpotent (d i x y)) (hn' : ∀ i x y, IsNilpotent (d' i x y))
    {G : GradedMatrixMaps a b A} {G' : GradedMatrixMaps b a A} (h : MatrixHomotopic d d (fun i => G' i * G i) (fun _ => 1))
    (h' : MatrixHomotopic d' d' (fun i => G i * G' i) (fun _ => 1)) : ∃ H : GradedMatrixMaps b a A, ∀ i, G i * H i = 1 ∧ H i * G i = 1 := by
  refine ⟨fun i => (G' i * G i)⁻¹ * G' i, fun i => ?_⟩
  have u := det_unit _ (isNilpotent_sub_of_matrixHomotopic hn h i)
  have u' := det_unit _ (isNilpotent_sub_of_matrixHomotopic hn' h' i)
  have l : (G' i * G i)⁻¹ * G' i * G i = 1 := by rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u]
  have r : G i * (G' i * (G i * G' i)⁻¹) = 1 := by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ u']
  refine ⟨?_, l⟩
  calc G i * ((G' i * G i)⁻¹ * G' i) = G i * ((G' i * G i)⁻¹ * G' i * (G i * (G' i * (G i * G' i)⁻¹))) := by
        rw [r, Matrix.mul_one]
    _ = G i * ((G' i * G i)⁻¹ * G' i * G i * (G' i * (G i * G' i)⁻¹)) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [l, Matrix.one_mul, r]

theorem rank_eq [Nontrivial A] {m k : ℕ} {G : Matrix (Fin k) (Fin m) A} {H : Matrix (Fin m) (Fin k) A}
    (h : G * H = 1) (h' : H * G = 1) : k = m := by
  have e : (Fin m → A) ≃ₗ[A] (Fin k → A) :=
    LinearEquiv.ofLinear G.mulVecLin H.mulVecLin (by rw [← Matrix.mulVecLin_mul, h, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, h', Matrix.mulVecLin_one])
  simpa using e.finrank_eq.symm

end ArtinGaloisProofs.CochainHomotopyLifting
