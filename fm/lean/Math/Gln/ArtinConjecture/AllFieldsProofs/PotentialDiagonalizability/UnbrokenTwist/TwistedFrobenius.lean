import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.TorsionFreeQuotient
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.CongruenceRelation.CentralCharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CyclotomicTwistFrobenius
open PadicHodge
open scoped TensorProduct Matrix Classical

section charpoly
open Polynomial
variable {K : Type} [Field K] {n : ℕ}

theorem charpoly_smul (A : Matrix (Fin n) (Fin n) K) (c : K) (hc : c ≠ 0) :
    (c • A).charpoly = C (c ^ n) * A.charpoly.comp (C c⁻¹ * X) := by
  have hcc : C c * C c⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  have h1 : Matrix.charmatrix (c • A) =
      C c • (compRingHom (C c⁻¹ * X)).mapMatrix (Matrix.charmatrix A) := by
    refine Matrix.ext fun i j => ?_
    by_cases h : i = j
    · subst h
      simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
        Matrix.map_apply, coe_compRingHom_apply, sub_comp, X_comp, C_comp, C_mul]
      linear_combination (-(X : K[X])) * hcc
    · simp only [Matrix.charmatrix_apply_ne _ _ _ h, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply,
        Matrix.map_apply, coe_compRingHom_apply, neg_comp, C_comp, C_mul]
      ring
  rw [Matrix.charpoly, h1, Matrix.det_smul, Fintype.card_fin, ← RingHom.map_det, coe_compRingHom_apply,
    ← C_pow]
  rfl

theorem roots_charpoly_smul [IsAlgClosed K] (A : Matrix (Fin n) (Fin n) K) (c : K) (hc : c ≠ 0) :
    (c • A).charpoly.roots = A.charpoly.roots.map fun x => c * x := by
  have hcc : C c * C c⁻¹ = (1 : K[X]) := by rw [← C_mul, mul_inv_cancel₀ hc, C_1]
  have hcard : A.charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hP : (A.charpoly.roots.map fun a => X - C a).prod = A.charpoly :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic A)
      (IsAlgClosed.card_roots_eq_natDegree)
  generalize A.charpoly.roots = R at hcard hP ⊢
  have key : (c • A).charpoly = ((R.map fun x => c * x).map fun a => X - C a).prod := by
    rw [charpoly_smul A c hc, ← hP, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
    have e : ∀ a : K, ((fun p : K[X] => p.comp (C c⁻¹ * X)) ∘ fun a => X - C a) a =
        C c⁻¹ * ((fun a => X - C a) ∘ fun x => c * x) a := fun a => by
      simp only [Function.comp_apply, sub_comp, X_comp, C_comp, C_mul]
      linear_combination (C a : K[X]) * hcc
    rw [Multiset.map_congr rfl fun a _ => e a, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
      hcard, ← mul_assoc, ← C_pow, ← C_mul, ← mul_pow, mul_inv_cancel₀ hc, one_pow, C_1,
      one_mul]
  rw [key, roots_multiset_prod_X_sub_C]

end charpoly

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem tmul_one (x : Qp p) : x ⊗ₜ[ℤ_[p]] (1 : Bcris p) = algebraMap (Qp p) (PeriodModule.CrisCyclotomicPeriodFrobenius.BQ' p) x := rfl

theorem frobenius_matrix_cyclotomic_inv (H : Subgroup (Γ p)) (f : ℕ) :
    EichlerShimuraIwahori.HasFrobeniusMatrix H (dgL fun _ : Fin 1 => fun g => (epsL g)⁻¹) f (Matrix.scalar (Fin 1) ((p : Qp p) ^ f)) := by
  obtain ⟨u, hu⟩ := PeriodModule.CrisCyclotomicPeriodFrobenius.lt_unit (p := p)
  let W : GL (Fin 1) (EichlerShimuraIwahori.BQ p) :=
    Units.map (Matrix.scalar (Fin 1) : EichlerShimuraIwahori.BQ p →+* Matrix (Fin 1) (Fin 1) (EichlerShimuraIwahori.BQ p)).toMonoidHom u
  have hW : ∀ g ∈ H, act σB (dgL fun _ : Fin 1 => fun g => (epsL g)⁻¹) g W.val = W.val := by
    intro g _
    ext i j
    fin_cases i; fin_cases j
    simp [W, act, dgL, Matrix.mul_apply]
    rw [hu, PeriodModule.CrisCyclotomicPeriodFrobenius.lt_sig, ← mul_assoc, tmul_one, ← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one, one_mul]
  refine ⟨W, hW, ?_⟩
  ext i j
  fin_cases i; fin_cases j
  simp [W, Matrix.mul_apply]
  rw [← AlgHom.coe_pow, hu, PeriodModule.CrisCyclotomicPeriodFrobenius.pow_phi, mul_comm, tmul_one]

theorem frobenius_matrix_cyclotomic_twist_inv (H : Subgroup (Γ p)) (V : LRep p n) (f : ℕ) (A : Matrix (Fin n) (Fin n) (Qp p)) (hA : EichlerShimuraIwahori.HasFrobeniusMatrix H V f A)
    (k : ℕ) : EichlerShimuraIwahori.HasFrobeniusMatrix H (fun g => (Units.map (Matrix.scalar (Fin n)).toMonoidHom (ArtinAllFieldsProofs.PotentialDiagonalisability.epsPow k g)⁻¹) * V g) f
      ((((p : Qp p) ^ f)) ^ k • A) := by
  induction k with
  | zero =>
    have e : (fun g => (Units.map (Matrix.scalar (Fin n)).toMonoidHom (ArtinAllFieldsProofs.PotentialDiagonalisability.epsPow 0 g)⁻¹) * V g) = V := by
      funext g; simp [ArtinAllFieldsProofs.PotentialDiagonalisability.epsPow]
    rw [e, pow_zero, one_smul]
    exact hA
  | succ k ih =>
    have h := (EichlerShimuraIwahori.laws_holds p).tw n H _ (fun g => (Units.map (Matrix.scalar (Fin n)).toMonoidHom
      (ArtinAllFieldsProofs.PotentialDiagonalisability.epsPow (k + 1) g)⁻¹) * V g) (dgL fun _ : Fin 1 => fun g => (epsL g)⁻¹) f _ ((p : Qp p) ^ f) ?_ ih
      (frobenius_matrix_cyclotomic_inv H f)
    · rwa [smul_smul, ← pow_succ'] at h
    · intro g _
      have e : ArtinAllFieldsProofs.PotentialDiagonalisability.epsPow (k + 1) g = epsL g * ArtinAllFieldsProofs.PotentialDiagonalisability.epsPow k g := by
        simp only [ArtinAllFieldsProofs.PotentialDiagonalisability.epsPow, pow_succ']
        congr 1
      have e' : (((ArtinAllFieldsProofs.PotentialDiagonalisability.epsPow (k + 1) g)⁻¹ : (Qp p)ˣ) : Qp p) =
          (((epsL g)⁻¹ : (Qp p)ˣ) : Qp p) * (((ArtinAllFieldsProofs.PotentialDiagonalisability.epsPow k g)⁻¹ : (Qp p)ˣ) : Qp p) := by
        rw [e, mul_inv_rev, mul_comm, Units.val_mul]
      simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe, dgL,
        Matrix.diagonal_apply_eq, e', Matrix.smul_eq_diagonal_mul]
      rw [Matrix.scalar_apply, Matrix.scalar_apply, ← Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]

end ArtinAllFieldsProofs.CyclotomicTwistFrobenius
