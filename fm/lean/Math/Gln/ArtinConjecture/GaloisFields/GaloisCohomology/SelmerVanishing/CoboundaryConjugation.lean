import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerVanishing.AdjointAtLevels
set_option autoImplicit false
open scoped Matrix Classical Pointwise
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing
variable {p : ℕ} [Fact p.Prime]

section dual
variable {K : Type} [Field K]

theorem mat_fst_mul (A B : Matrix (Fin p) (Fin p) (DualNumber K)) :
    (A * B).map TrivSqZeroExt.fst = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.fst := by
  ext i j; simp [Matrix.mul_apply, TrivSqZeroExt.fst_sum]

theorem mat_snd_mul (A B : Matrix (Fin p) (Fin p) (DualNumber K)) :
    (A * B).map TrivSqZeroExt.snd = A.map TrivSqZeroExt.fst * B.map TrivSqZeroExt.snd +
      A.map TrivSqZeroExt.snd * B.map TrivSqZeroExt.fst := by
  ext i j; simp [Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib, mul_comm]

theorem mat_ext (A B : Matrix (Fin p) (Fin p) (DualNumber K)) (h1 : A.map TrivSqZeroExt.fst = B.map TrivSqZeroExt.fst)
    (h2 : A.map TrivSqZeroExt.snd = B.map TrivSqZeroExt.snd) : A = B := by
  exact Matrix.ext fun i j => TrivSqZeroExt.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem mul_inr (y y' : Matrix (Fin p) (Fin p) K) :
    y.map (TrivSqZeroExt.inr (R := K)) * y'.map (TrivSqZeroExt.inr (R := K)) = 0 := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply]
  exact Finset.sum_eq_zero fun k _ => TrivSqZeroExt.inr_mul_inr _ _ _

def oneEps (y : Matrix (Fin p) (Fin p) K) : GL (Fin p) (DualNumber K) :=
  ⟨1 + y.map TrivSqZeroExt.inr, 1 - y.map TrivSqZeroExt.inr, by simp [mul_sub, add_mul, mul_inr],
    by simp [sub_mul, mul_add, mul_inr]⟩

theorem fst_one_add (v : Matrix (Fin p) (Fin p) K) :
    (1 + v.map (TrivSqZeroExt.inr (R := K))).map TrivSqZeroExt.fst = 1 := by
  refine Matrix.ext fun i j => ?_; by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem snd_one_add (v : Matrix (Fin p) (Fin p) K) :
    (1 + v.map (TrivSqZeroExt.inr (R := K))).map TrivSqZeroExt.snd = v := by
  refine Matrix.ext fun i j => ?_; by_cases h : i = j <;> simp [Matrix.one_apply, h]
theorem fst_inl (M : Matrix (Fin p) (Fin p) K) :
    (M.map (TrivSqZeroExt.inl (M := K))).map TrivSqZeroExt.fst = M := by
  refine Matrix.ext fun i j => ?_; simp
theorem snd_inl (M : Matrix (Fin p) (Fin p) K) :
    (M.map (TrivSqZeroExt.inl (M := K))).map TrivSqZeroExt.snd = 0 := by
  refine Matrix.ext fun i j => ?_; simp

def twE (δ : Qb) (g : G) (v : Matrix (Fin p) (Fin p) K) : Matrix (Fin p) (Fin p) K :=
  if g δ = δ then v else -vᵀ

theorem th_val (δ : Qb) (g : G) (y : Matrix (Fin p) (Fin p) K) :
    (th (chi δ g) ((oneEps y)⁻¹ : GL (Fin p) (DualNumber K))).val =
      1 + (-twE δ g y).map (TrivSqZeroExt.inr (R := K)) := by
  have hv : (oneEps y).val = 1 + y.map (TrivSqZeroExt.inr (R := K)) := rfl
  have hv' : ((oneEps y)⁻¹ : GL (Fin p) (DualNumber K)).val = 1 - y.map (TrivSqZeroExt.inr (R := K)) := rfl
  have hinv : ∀ X : GL (Fin p) (DualNumber K), (inverseTranspose₆ X).val = (X⁻¹).valᵀ := fun _ => rfl
  unfold th chi twE
  by_cases h : g δ = δ
  · rw [if_pos h, if_pos rfl, if_pos h, hv', sub_eq_add_neg]
    congr 1
    exact Matrix.ext fun i j => by simp
  · rw [if_neg h, if_neg (by decide), if_neg h, hinv, inv_inv, hv, neg_neg, Matrix.transpose_add,
      Matrix.transpose_one]
    rfl

end dual

theorem adjointAction_map_toE (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (g : G) (x : Matrix (Fin p) (Fin p) (OE E)) :
    (adA δ r₀ g x).map (toE E) = (r₀ g).val.map (toE E) * twE δ g (x.map (toE E)) * ((r₀ g)⁻¹).val.map (toE E) := by
  refine Matrix.ext fun i j => ?_
  simp only [adA, AddMonoidHom.mk'_apply, adM, Matrix.map_apply, Matrix.mul_apply, twE, map_sum, smul_eq_mul,
    map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases h : g δ = δ
  · simp only [if_pos h, Matrix.map_apply]; ring
  · simp only [if_neg h, map_neg, Matrix.neg_apply, Matrix.transpose_apply, Matrix.map_apply]; ring

theorem conj_of_cob (E : Cf p) (δ : Qb) (F : Fld) (r₀ : Rep p (OE E)) (ρ : Rep p (DualNumber E))
    (hfst : ∀ g ∈ Gal F, (ρ g).val.map TrivSqZeroExt.fst = (r₀ g).val.map fun o => (⟨o, o.2.1⟩ : E))
    (k N : ℕ) (hN : N ≠ 0) (z : G → Matrix (Fin p) (Fin p) (OE E))
    (hzρ : ∀ g ∈ Gal F, (p : E) ^ k • (ρ g).val.map TrivSqZeroExt.snd = (z g).map (toE E) * (r₀ g).val.map (toE E))
    (x : Matrix (Fin p) (Fin p) (OE E)) (hx : ∀ g ∈ Gal F, N • z g = aO E δ r₀ g x - x) :
    ∃ X : GL (Fin p) (DualNumber E), X.val.map TrivSqZeroExt.fst = 1 ∧ ∀ g ∈ Gal F,
      (ρ g).val = X.val * (r₀ g).val.map (fun o => algebraMap E (DualNumber E) ⟨o, o.2.1⟩) *
        (th (chi δ g) X⁻¹).val := by
  have hc0 : ((N : E) * (p : E) ^ k) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 hN) (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  set c : E := ((N : E) * (p : E) ^ k)⁻¹
  set xE := x.map (toE E)
  refine ⟨oneEps (-(c • xE)), fst_one_add _, fun g hg => ?_⟩
  set RE := (r₀ g).val.map (toE E)
  set RinvE := ((r₀ g)⁻¹).val.map (toE E)
  have hRR : RinvE * RE = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
  have hRd : (r₀ g).val.map (fun o => algebraMap E (DualNumber E) ⟨o, o.2.1⟩) = RE.map (TrivSqZeroExt.inl (M := E)) :=
    Matrix.ext fun i j => by simp [RE, TrivSqZeroExt.algebraMap_eq_inl]; rfl
  have hS : ((N : E) * (p : E) ^ k) • (ρ g).val.map TrivSqZeroExt.snd = RE * twE δ g xE - xE * RE := by
    rw [mul_smul, hzρ g hg, ← Matrix.smul_mul]
    have e1 : (N : E) • (z g).map (toE E) = (N • z g).map (toE E) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.smul_apply, Matrix.map_apply]
      rw [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    rw [e1, hx g hg, aO]
    have e2 : ((adA δ r₀ g) x - x).map (toE E) = (adA δ r₀ g x).map (toE E) - xE := by
      refine Matrix.ext fun i j => ?_; simp [xE]
    rw [e2, adjointAction_map_toE, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hRR, Matrix.mul_one]
  have hS' : (ρ g).val.map TrivSqZeroExt.snd = c • (RE * twE δ g xE - xE * RE) := by
    rw [← hS, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have htw : twE δ g (-(c • xE)) = -(c • twE δ g xE) := by
    unfold twE; split_ifs <;> simp [Matrix.transpose_smul]
  have hv : (oneEps (-(c • xE))).val = 1 + (-(c • xE)).map (TrivSqZeroExt.inr (R := E)) := rfl
  rw [hRd, th_val, hv]
  apply mat_ext
  · rw [hfst g hg, mat_fst_mul, mat_fst_mul, fst_one_add, fst_one_add, fst_inl, one_mul, mul_one]; rfl
  · rw [mat_snd_mul, mat_fst_mul, mat_snd_mul, fst_one_add, snd_one_add, fst_inl, snd_inl, fst_one_add,
      snd_one_add, hS', htw]
    simp only [one_mul, mul_zero, zero_add, mul_one, neg_neg, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      Matrix.neg_mul]
    abel

end ArtinGaloisProofs.AdjointSelmerVanishing
