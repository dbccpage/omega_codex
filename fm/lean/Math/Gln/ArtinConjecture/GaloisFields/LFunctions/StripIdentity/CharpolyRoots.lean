import Gln.ArtinConjecture.GaloisFields.Statements.LocalMeans.StripIdentity
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.PowersInOpenSubgroup
set_option autoImplicit false
open Complex Polynomial Matrix
open scoped ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.StripRatioFactors
open ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue

theorem prod_bind_comm {M : ℕ} (ts : Multiset ℂ) (A : Fin M → Multiset ℂ) (F : Fin M → ℂ → ℂ → ℂ) :
    (ts.map fun t => ∏ b, ((A b).map fun α => F b α t).prod).prod =
      ∏ b, ((A b).bind fun α => ts.map fun t => F b α t).prod := by
  have h1 : ∀ t, ∏ b, ((A b).map fun α => F b α t).prod =
      ((Finset.univ.val).map fun b => ((A b).map fun α => F b α t).prod).prod := fun t => rfl
  simp_rw [h1]
  rw [Multiset.prod_map_prod_map]
  show ((Finset.univ.val).map fun b => _).prod = ((Finset.univ.val).map fun b => _).prod
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun b _ => ?_)
  rw [Multiset.prod_bind, Multiset.prod_map_prod_map]

theorem numeratorDet_eq_prod_pairDeterminant {x : LocalCorrespondence.LF} {m M : ℕ} (V : LocalCorrespondence.WD x m) (Φ : x.W) (ts : Multiset ℂ) (s : ℂ)
    (A : Fin M → Multiset ℂ) (tt : Fin M → ℝ) (Qc : ℂ) (hq : ((x.q : ℕ) : ℂ) = Qc)
    (h : ∀ X : ℂ, LocalCorrespondence.detOn (1 - X • V.ρ Φ) V.inertiaInvariantsKerMonodromy =
      ∏ b, ((A b).map fun α => 1 - α * Qc ^ (-(tt b * I)) * X).prod) :
    frobeniusDetProduct V Φ ts s = ∏ b, pairEulerPolynomial₂ (A b) ts (Qc ^ (-(tt b * I)) * Qc ^ (-s)) := by
  unfold frobeniusDetProduct pairEulerPolynomial₂
  simp_rw [h, hq]
  rw [prod_bind_comm ts A (fun b α t => 1 - α * Qc ^ (-(tt b * I)) * (t * Qc ^ (-s)))]
  refine Finset.prod_congr rfl fun b _ => ?_
  refine congrArg Multiset.prod (congrArg (Multiset.bind (A b)) (funext fun α => ?_))
  exact Multiset.map_congr rfl fun t _ => by ring

theorem denominatorDet_eq_prod_pairDeterminant {x : LocalCorrespondence.LF} {m M : ℕ} (Vd : LocalCorrespondence.WD x m) (Φ : x.W) (ts : Multiset ℂ) (s : ℂ)
    (A : Fin M → Multiset ℂ) (tt : Fin M → ℝ) (Qc : ℂ) (hq : ((x.q : ℕ) : ℂ) = Qc)
    (h : ∀ X : ℂ, LocalCorrespondence.detOn (1 - X • Vd.ρ Φ) Vd.inertiaInvariantsKerMonodromy =
      ∏ b, ((A b).map fun α => 1 - α * Qc ^ (tt b * I) * X).prod) :
    dualFrobeniusDetProduct Vd Φ ts s = ∏ b, pairEulerPolynomial₂ (A b) (ts.map (·⁻¹)) (Qc ^ (tt b * I) * Qc ^ (-(1 - s))) := by
  unfold dualFrobeniusDetProduct pairEulerPolynomial₂
  simp_rw [h, hq]
  rw [prod_bind_comm ts A (fun b α t => 1 - α * Qc ^ (tt b * I) * (t⁻¹ * Qc ^ (-(1 - s))))]
  refine Finset.prod_congr rfl fun b _ => ?_
  refine congrArg Multiset.prod (congrArg (Multiset.bind (A b)) (funext fun α => ?_))
  rw [Multiset.map_map]
  exact Multiset.map_congr rfl fun t _ => by simp only [Function.comp]; ring

theorem eig_unit {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin N) ℂ) {t : ℂ}
    (ht : t ∈ Z.charpoly.roots) : (starRingEnd ℂ) t * t = 1 := by
  have hr : Z.charpoly.IsRoot t := (Polynomial.mem_roots (Matrix.charpoly_monic Z).ne_zero).1 ht
  have hdet : (Matrix.scalar (Fin N) t - Z).det = 0 := by
    rw [← Matrix.eval_charpoly]; exact hr
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hZv : Z *ᵥ v = t • v := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hv
    rw [← hv]; simp [Matrix.scalar_apply]
  have hu : star Z * Z = 1 := Matrix.mem_unitaryGroup_iff'.1 hZ
  have key : star (Z *ᵥ v) ⬝ᵥ (Z *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.star_eq_conjTranspose, hu,
      Matrix.vecMul_one]
  have hd : star v ⬝ᵥ v ≠ 0 := fun h => hv0 (dotProduct_star_self_eq_zero.1 h)
  rw [hZv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul] at key
  have : (star t * t - 1) * (star v ⬝ᵥ v) = 0 := by rw [sub_mul, key, one_mul, sub_self]
  have := (mul_eq_zero.1 this).resolve_right hd
  exact sub_eq_zero.1 this

theorem root_ne {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin N) ℂ) {t : ℂ}
    (ht : t ∈ Z.charpoly.roots) : t ≠ 0 := by
  intro h0; have := eig_unit Z hZ ht; rw [h0, mul_zero] at this; exact zero_ne_one this

theorem card_roots {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) : Z.charpoly.roots.card = N := by
  exact UnitaryBaseChange.Sy.card_roots Z

theorem roots_conj {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) :
    (Z.map (starRingEnd ℂ)).charpoly.roots = Z.charpoly.roots.map (starRingEnd ℂ) := by
  rw [Matrix.charpoly_map]
  refine ((Matrix.charpoly_monic Z).roots_map_of_card_eq_natDegree _ ?_).symm
  rw [card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem roots_inv_eq {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    Z.charpoly.roots.map (·⁻¹) = (Z.map (starRingEnd ℂ)).charpoly.roots := by
  rw [roots_conj]
  exact Multiset.map_congr rfl fun t ht => (eq_inv_of_mul_eq_one_left (eig_unit Z hZ ht)).symm

theorem psum_roots {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) (m : ℕ) : psum Z.charpoly.roots m = (Z ^ m).trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly, ArtinGaloisProofs.SlopeUniqueness.roots_pow]; rfl

theorem prod_roots {N : ℕ} (Z : Matrix (Fin N) (Fin N) ℂ) : Z.charpoly.roots.prod = Z.det :=
  (Matrix.det_eq_prod_roots_charpoly Z).symm

end ArtinGaloisProofs.StripRatioFactors
