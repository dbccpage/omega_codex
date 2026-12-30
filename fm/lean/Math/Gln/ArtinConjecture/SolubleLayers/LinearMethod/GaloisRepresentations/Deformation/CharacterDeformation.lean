import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.FamilyExistence
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice.MatrixLemmas
import Gln.ArtinConjecture.SolubleLayers.Algebra.Determinants.Amitsur
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.ExpansionLemmas
noncomputable section
namespace ArtinSoluble.L.Rep.CharacterDeformation
variable {Λ k ν σ τ ι : Type} [CommRing Λ] [Field k] [Fintype ν] [DecidableEq ν]
section
open Polynomial Matrix

def Simple (P : Λ[X]) : Prop := P.eval 1 = 0 ∧ P.derivative.eval 1 ≠ 0

theorem simple_map {P : Λ[X]} {f : Λ →+* k} (h : Function.Injective f) : Simple (P.map f) ↔ Simple P := by
  simp only [Simple, derivative_map, eval_one_map, Ne, map_eq_zero_iff f h]

theorem simple_reflect {P : Λ[X]} {n : ℕ} (h : P.natDegree ≤ n) : Simple (P.reflect n) ↔ Simple P := by
  have : (P.reflect n).eval 1 = P.eval 1 ∧ (P.reflect n).derivative.eval 1 = n * P.eval 1 - P.derivative.eval 1 := by
    refine induction_with_natDegree_le (fun P : Λ[X] => (P.reflect n).eval 1 = P.eval 1 ∧
      (P.reflect n).derivative.eval 1 = n * P.eval 1 - P.derivative.eval 1) n (by simp) (fun m r _ l => ?_) (fun f g _ _ a b => ?_) P h
    · simp [revAt_le l, derivative_X_pow, Nat.cast_sub l]; ring
    · simp [a, b]; ring
  rw [Simple, this.1, this.2]
  exact and_congr_right fun e => by simp [e]

theorem Simple.of_mul [IsDomain Λ] {P : Λ[X]} {c} (h : Simple (.C c * P)) : Simple P := by
  simp only [Simple, derivative_C_mul, eval_mul, Ne, mul_eq_zero] at h ⊢; tauto

theorem line_iff {M : Matrix ν ν k} : (∃ ℓ, IsLineMat 1 M ℓ 0 0) ↔ Simple M.charpolyRev := by
  rw [← reverse_charpoly, Polynomial.reverse, simple_reflect le_rfl]
  refine ⟨fun ⟨ℓ, h⟩ => ?_, fun h => D.FamilyExistence₇.exists_line h.1 h.2.isUnit⟩
  obtain ⟨e, h1, h2⟩ := h.exists_fixed
  have u := h.isUnit h1
  rw [add_zero, one_smul] at u
  have a : (M.map Polynomial.C) * (vecMulVec e ℓ).map Polynomial.C = (vecMulVec e ℓ).map Polynomial.C := by
    rw [← Matrix.map_mul, mul_vecMulVec, h2]
  have b : (vecMulVec e ℓ).map Polynomial.C * (vecMulVec e ℓ).map Polynomial.C = (vecMulVec e ℓ).map Polynomial.C := by
    rw [← Matrix.map_mul, vecMulVec_mul_vecMulVec, h1, one_smul]
  have c : (1 - (X : k[X]) • (vecMulVec e ℓ).map Polynomial.C).det = 1 - X := by
    convert det_one_add_replicateCol_mul_replicateRow (ι := Unit) (-(X : k[X]) • (Polynomial.C ∘ e)) (Polynomial.C ∘ ℓ) using 1
    · congr 1; refine Matrix.ext fun i j => ?_
      simp [Matrix.mul_apply, vecMulVec_apply]; ring
    · rw [dotProduct_smul, ← RingHom.map_dotProduct, h1]; simp [sub_eq_add_neg]
  set B := (X : k[X]) • 1 - M.map Polynomial.C - (X : k[X]) • (vecMulVec e ℓ).map Polynomial.C with hB
  have d : M.charpoly = B.det * (1 - X) := by
    rw [← c, ← det_mul, charpoly, charmatrix, scalar_apply, ← smul_one_eq_diagonal]
    congr 1
    simp only [hB, mul_sub, sub_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, a, b, one_mul, RingHom.mapMatrix_apply]
    module
  have n : B.det.eval 1 ≠ 0 := by
    rw [← coe_evalRingHom, RingHom.map_det]
    convert ((isUnit_iff_isUnit_det _).1 u.neg).ne_zero using 2
    ext i j; simp [hB, one_apply, apply_ite (eval (1 : k))]; ring
  simpa [Simple, d] using n

theorem eval_ne_zero {z : MvPowerSeries σ k} (h : z.constantCoeff = 1) (n : z ≠ 1) {P : k[X]} (hP : P ≠ 0) :
    P.eval₂ MvPowerSeries.C z ≠ 0 := by
  obtain ⟨Q, e, q⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 1
  rw [e, eval₂_mul, eval₂_pow]
  refine mul_ne_zero (pow_ne_zero _ (by simpa [sub_eq_zero])) fun e => q (dvd_iff_isRoot.2 ?_)
  simpa [hom_eval₂, h] using congrArg MvPowerSeries.constantCoeff e

theorem det_ne_zero {z : MvPowerSeries σ k} (h : z.constantCoeff = 1) (n : z ≠ 1) {f : MvPowerSeries σ k →+* Λ}
    (hf : Function.Injective f) (M : Matrix ν ν k) : (1 - f z • M.map (f.comp MvPowerSeries.C)).det ≠ 0 := by
  rw [← Amitsur.eval₂_charpolyRev, ← hom_eval₂, map_ne_zero_iff _ hf]
  exact eval_ne_zero h n fun e => by simpa using congrArg (eval 0) e
end

theorem dvd_of_forall [IsDomain Λ] [IsNoetherianRing Λ] [IsIntegrallyClosed Λ] {u v c : Λ} (hv : v ≠ 0) (hc : c ≠ 0)
    (h : ∀ n : ℕ, v ^ n ∣ u ^ n * c) : v ∣ u := by
  have v0 : algebraMap Λ (FractionRing Λ) v ≠ 0 := by simpa
  have : IsAlmostIntegral Λ (algebraMap Λ (FractionRing Λ) u / algebraMap _ _ v) := ⟨c, mem_nonZeroDivisors_of_ne_zero hc, fun n =>
    (h n).imp fun a e => by
      have := congrArg (algebraMap Λ (FractionRing Λ)) e
      simp only [map_mul, map_pow] at this
      rw [Algebra.smul_def, div_pow]; field_simp; linear_combination -this⟩
  obtain ⟨a, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 this.isIntegral
  exact ⟨a, IsFractionRing.injective Λ (FractionRing Λ) (by rw [map_mul, e, mul_div_cancel₀ _ v0])⟩

open MvPowerSeries
variable (Λ σ τ) in
def kill : MvPowerSeries (σ ⊕ τ) Λ →+* MvPowerSeries σ Λ := (killCompl (R := Λ) Function.Embedding.inl).toRingHom

theorem coeff_kill (f d) : coeff d (kill Λ σ τ f) = coeff (d.embDomain .inl) f := coeff_killCompl ..
@[simp] theorem kill_C (a) : kill Λ σ τ (.C a) = .C a := killCompl_C a
@[simp] theorem kill_X (i) : kill Λ σ τ (X (.inr i)) = 0 := killCompl_X_eq_zero (by simp)
@[simp] theorem const_kill (f) : (kill Λ σ τ f).constantCoeff = f.constantCoeff := by simpa using coeff_kill f 0
theorem kill_map {R : Type} [CommRing R] (i : Λ →+* R) (f) : kill R σ τ (map i f) = map i (kill Λ σ τ f) := by
  ext; simp [coeff_kill]
instance : IsLocalHom (kill Λ σ τ) := ⟨fun f => by simp [isUnit_iff_constantCoeff]⟩

theorem kill_free [Fintype ι] [DecidableEq ι] {c : Finset ι → MvPowerSeries (σ ⊕ ι ⊕ ι) k}
    (h : Expansion.form c (fun i => X (.inr (.inl i))) (fun i => -X (.inr (.inr i))) = 0) (J) : kill _ _ _ (c J) = 0 := by
  classical
  let a : σ ⊕ ι ⊕ ι → k := Sum.elim 1 (Sum.elim (if · ∈ J then 1 else 0) (if · ∈ J then 0 else 1))
  have x (s) : rescale a (X s) = a s • X s := by
    ext d; by_cases e : d = .single s 1 <;> simp [coeff_X, e]
  have n (s) : (X s : MvPowerSeries (σ ⊕ ι ⊕ ι) k) ≠ 0 := fun e => by simpa using congrArg (coeff (.single s 1)) e
  have := congrArg (rescale a) h
  rw [Expansion.map_form, Expansion.form_eq_single _ J (by intro i h; rw [x]; simp [a, h])
    (by intro i h; rw [map_neg, x]; simp [a, h]), map_zero] at this
  simp only [map_neg, x] at this
  have := (mul_eq_zero.1 this).resolve_right (mul_ne_zero (Finset.prod_ne_zero_iff.2 (by simp +contextual [a, n]))
    (Finset.prod_ne_zero_iff.2 (by simp +contextual [a, n])))
  ext d
  simpa [coeff_kill, Finsupp.prod_embDomain, a] using congrArg (coeff (d.embDomain .inl)) this

theorem exists_deform {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] Λ] [Fintype τ] {G : Type} [Group G] (η : G →* (MvPowerSeries σ Λ)ˣ)
    (g : τ → G) (h : ∀ i, η (g i) = 1) (a : τ → G →* Multiplicative ℤ_[p]) (h1 : ∀ i, a i (g i) = .ofAdd 1)
    (h0 : ∀ i, ∀ j ≠ i, a i (g j) = 1) :
    ∃ η' : G →* (MvPowerSeries (σ ⊕ τ) Λ)ˣ, (∀ x, kill _ _ _ (η' x).1 = η x) ∧ ∀ i, (η' (g i)).1 = 1 + X (.inr i) := by
  let b (i x) : MvPowerSeries (σ ⊕ τ) Λ := (PowerSeries.binomialSeries Λ (a i x).toAdd).toMvPowerSeries (.inr i)
  have hb (i x) : kill _ _ _ (b i x) = 1 := by
    unfold b
    rw [PowerSeries.eq_X_mul_shift_add_const (PowerSeries.binomialSeries Λ _)]
    simp
  refine ⟨MonoidHom.toHomUnits ⟨⟨fun x => rename Function.Embedding.inl (η x).1 * ∏ i, b i x, by simp [b]⟩,
    fun x y => by simp [b, Finset.prod_mul_distrib]; ring⟩, fun x => ?_, fun i => ?_⟩
  · simp only [MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [map_mul, map_prod, Finset.prod_eq_one fun i _ => hb i x, mul_one]
    exact killCompl_rename_app _
  · simp only [MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk]
    have := PowerSeries.binomialSeries_nat (R := ℤ_[p]) (A := Λ) 1
    rw [Nat.cast_one] at this
    rw [Fintype.prod_eq_single i fun j n => by simp [b, h0 j i n.symm]]
    simp [h, b, h1, this]

end ArtinSoluble.L.Rep.CharacterDeformation
