import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
import Gln.AnabelianGeometry.Foundations.LFunctions.GroupRingDeterminant.GaussianElimination
noncomputable section
open Classical Matrix Polynomial MonoidAlgebra
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.LeadingCoefficient
open GaussianElimination
variable {O G : Type} [CommRing O] [Group G]
theorem ev {O' R d : Type} [CommRing O'] [CommRing R] [Algebra O R] [Algebra O' R] [Fintype d] [DecidableEq d] (e : O →+* O')
    (he : ∀ c, algebraMap O' R (e c) = algebraMap O R c) (ρ : MonoidAlgebra O G →ₐ[O] Matrix d d R) (x : MonoidAlgebra O G) :
    ((mapRingHom G e x).coeff.sum fun g c => c • ρ (of O G g)) = ρ x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by simp [add_smul]), ha, hb, map_add]
  | single g c =>
    rw [mapRingHom_single, coeff_single, Finsupp.sum_single_index (by simp), ← MonoidAlgebra.smul_of, map_smul, ← algebraMap_smul R, he, algebraMap_smul]
theorem det_powerSeries_block_matrix_eq_one (h : DworkTheory.GroupRingSeriesDetEqOne) (k : Type) [Field k] [CharZero k] [IsAlgClosed k] [Algebra O k] (hi : Function.Injective (algebraMap O k)) [Finite G]
    (D : ℕ) (u : ℕ → Matrix (Fin D) (Fin D) (MonoidAlgebra O G)) (h0 : u 0 = 1)
    (H : ∀ d (τ : MonoidAlgebra O G →ₐ[O] Matrix (Fin d) (Fin d) k), (Matrix.of fun a b : Fin D × Fin d => PowerSeries.mk fun n => τ (u n a.1 b.1) a.2 b.2).det = 1)
    (R : Type) [CommRing R] [Algebra O R] (d : ℕ) (ρ : MonoidAlgebra O G →ₐ[O] Matrix (Fin d) (Fin d) R) :
    (Matrix.of fun a b : Fin D × Fin d => PowerSeries.mk fun n => ρ (u n a.1 b.1) a.2 b.2).det = 1 := by
  let e : O ≃+* (algebraMap O k).range := RingEquiv.ofBijective (algebraMap O k).rangeRestrict
    ⟨fun a b h => hi (congrArg Subtype.val h), (algebraMap O k).rangeRestrict_surjective⟩
  let _ : Algebra (algebraMap O k).range R := ((algebraMap O R).comp e.symm.toRingHom).toAlgebra
  have := h k (algebraMap O k).range G D (fun n => (u n).map (mapRingHom G e.toRingHom)) (by simp [h0]) (fun d τ => ?_) R d
    (ρ.toMonoidHom.comp (of O G)).toHomUnits
  · rw [← this]; congr 1; ext a b n
    simp only [PowerSeries.coeff_mk, Matrix.of_apply]
    rw [← ev e.toRingHom (fun c => congrArg (algebraMap O R) (e.symm_apply_apply c)) ρ]; rfl
  · rw [← H d (lift O _ G ((Units.coeHom _).comp τ))]; congr 1; ext a b n
    simp only [PowerSeries.coeff_mk, Matrix.of_apply]
    rw [← ev e.toRingHom (fun c => rfl) (lift O _ G ((Units.coeHom _).comp τ))]
    simp only [lift_of]; rfl
def Tm {R : Type} [CommRing R] (P : R[X]) (n : ℕ) (t : R) : Prop := P.natDegree = n ∧ P.leadingCoeff = t ∧ IsUnit t
theorem Tm.mul {R : Type} [CommRing R] [Nontrivial R] {P Q : R[X]} {n m t s} (h : Tm P n t) (h' : Tm Q m s) : Tm (P * Q) (n + m) (t * s) := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨rfl, rfl, h'⟩ := h'
  exact ⟨natDegree_mul' (h.mul h').ne_zero, leadingCoeff_mul' (h.mul h').ne_zero, h.mul h'⟩
theorem tm_expand_charpolyRev {R d : Type} [CommRing R] [Nontrivial R] [Fintype d] [DecidableEq d] (B : Matrix d d R) (hB : IsUnit (-B).det) (r : ℕ) (hr : 1 ≤ r) :
    Tm (expand R r B.charpolyRev) (Fintype.card d * r) (-B).det := by
  have e : B.charpoly.coeff 0 = (-B).det := by
    rw [det_neg, det_eq_sign_charpoly_coeff, ← mul_assoc, ← mul_pow]; simp
  have z : B.charpoly.natTrailingDegree = 0 := natTrailingDegree_eq_zero.2 (Or.inr (e ▸ hB.ne_zero))
  rw [← reverse_charpoly]
  refine ⟨by rw [natDegree_expand, reverse_natDegree, z, charpoly_natDegree_eq_dim]; rfl, ?_, hB⟩
  rw [leadingCoeff_expand hr, reverse_leadingCoeff, trailingCoeff, z, e]
theorem su (g : G) (c : Oˣ) : IsUnit (single g c.val) :=
  ⟨⟨_, single g⁻¹ c⁻¹.val, by simp [single_mul_single, one_def], by simp [single_mul_single, one_def]⟩, rfl⟩
theorem den {ι : Type} (T : Finset ι) (dg : ι → ℕ) (h : ∀ o ∈ T, 1 ≤ dg o) (g : ι → G) (c : ι → Oˣ) (r : ℕ) (hr : 1 ≤ r) (F : G) (a : Oˣ) : ∃ (n : ℕ) (g' : G) (c' : Oˣ),
    ∀ (R : Type) [CommRing R] [Nontrivial R] d (ρ : MonoidAlgebra O G →+* Matrix (Fin d) (Fin d) R),
    Tm (expand R r (ρ (single F a.val)).charpolyRev * ∏ o ∈ T, expand R (dg o) (ρ (single (g o) (c o).val)).charpolyRev) (d * n) (ρ (single g' c'.val)).det := by
  have k : ∀ (r : ℕ) (hr : 1 ≤ r) (F : G) (a : Oˣ) (R : Type) [CommRing R] [Nontrivial R] d (ρ : MonoidAlgebra O G →+* Matrix (Fin d) (Fin d) R),
      Tm (expand R r (ρ (single F a.val)).charpolyRev) (d * r) (ρ (single F (-a).val)).det := fun r hr F a R _ _ d ρ => by
    have := tm_expand_charpolyRev (ρ (single F a.val)) ((isUnit_iff_isUnit_det _).1 ((su F a).map ρ).neg) r hr
    rwa [Fintype.card_fin, ← map_neg, ← MonoidAlgebra.single_neg] at this
  induction T using Finset.induction_on with
  | empty => exact ⟨r, F, -a, by simpa only [Finset.prod_empty, mul_one] using k r hr F a⟩
  | insert o T ho ih =>
    obtain ⟨n, g', c', H⟩ := ih fun o ho => h o (by simp [ho])
    refine ⟨dg o + n, g o * g', -c o * c', fun R _ _ d ρ => ?_⟩
    rw [Finset.prod_insert ho, mul_left_comm, mul_add, Units.val_mul, ← single_mul_single, map_mul, det_mul]
    exact (k _ (h o (by simp)) _ _ R d ρ).mul (H R d ρ)
theorem top {Λ : Type} [Ring Λ] [Algebra O Λ] (ε : Λ →ₐ[O] O) (hε : ∀ x, ε x = 0 → x ∈ (⊥ : Ideal Λ).jacobson) (m : ℕ) (A : Matrix (Fin m) (Fin m) Λ)
    (hA : IsUnit (A.map ε)) (i : Λ →ₐ[O] MonoidAlgebra O G) {ι : Type} (T : Finset ι) (dg : ι → ℕ) (h : ∀ o ∈ T, 1 ≤ dg o) (g : ι → G) (c : ι → Oˣ)
    (r : ℕ) (hr : 1 ≤ r) (F : G) (a : Oˣ) : ∃ (n : ℤ) (k : G) (u : Λ), IsUnit (ε u) ∧
    ∀ (R : Type) [CommRing R] [Nontrivial R] [Algebra O R] d (ρ : MonoidAlgebra O G →ₐ[O] Matrix (Fin d) (Fin d) R) (P Q : R[X]),
    P = expand R r (bm ρ.toRingHom (Matrix.of fun b b' => single F a.val * i (A b b'))).charpolyRev →
    Q = expand R r (ρ (single F a.val)).charpolyRev * ∏ o ∈ T, expand R (dg o) (ρ (single (g o) (c o).val)).charpolyRev →
    IsUnit P.leadingCoeff ∧ IsUnit Q.leadingCoeff ∧ d * n = P.natDegree - Q.natDegree ∧
      P.leadingCoeff = (ρ (i u)).det * (ρ (of O G k)).det * Q.leadingCoeff := by
  obtain ⟨n, g', c', H⟩ := den T dg h g c r hr F a
  obtain ⟨u, u1, u2, H'⟩ := gauss ε hε m A hA
  refine ⟨m * r - n, F ^ m * g'⁻¹, ((-a) ^ m * c'⁻¹).val • u, by rw [map_smul]; exact (Units.isUnit _).mul u1, fun R _ _ _ d ρ P Q hP hQ => ?_⟩
  have q : Tm Q (d * n) (ρ (single g' c'.val)).det := hQ ▸ H R d ρ.toRingHom
  have e : (-bm ρ.toRingHom (Matrix.of fun b b' => single F a.val * i (A b b'))).det = (ρ (i u * single (F ^ m) ((-a) ^ m).val)).det := by
    have : -(Matrix.of fun b b' => single F a.val * i (A b b')) = diagonal (fun _ => single F (-a).val) * A.map i := by
      ext1 b b'; simp [MonoidAlgebra.single_neg]
    rw [← bm_map_neg, this, blockMatrix_mul₉, det_mul, det_bm_diagonal, map_mul, det_mul, mul_comm, Units.val_pow_eq_pow_val, ← single_pow, map_pow, det_pow]
    congr 1
    · exact H' R _ (ρ.comp i)
    · simp
  have p := tm_expand_charpolyRev _ (e ▸ (isUnit_iff_isUnit_det _).1 (((u2.map i).mul (su _ _)).map ρ)) r hr
  rw [← hP, e] at p
  rw [p.1, p.2.1, q.1, q.2.1]
  refine ⟨p.2.2, q.2.2, by simp; ring, ?_⟩
  rw [← det_mul, ← det_mul, ← map_mul, ← map_mul, map_smul, smul_mul_assoc, ← mul_smul_comm, MonoidAlgebra.smul_of, mul_assoc, single_mul_single]
  simp
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.LeadingCoefficient
