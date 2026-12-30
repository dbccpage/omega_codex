import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Parts.Part04
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.S
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical MumfordTateTateForms.AH
open JetTheory (NameSampleSpace Ren coord iv nm FZ finsetBoxSum sN Loc)
open MumfordTateTateForms.V (UniversalCover₂)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.AW MvPolynomial
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
section
variable {𝔞 𝔟 R ι μ : Type} [CommRing 𝔞] [CommRing 𝔟] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] (r : 𝔞 →+* Matrix μ μ R)
def blockMatrixSubstitutionHom : Matrix ι ι 𝔞 →+* Matrix (ι × μ) (ι × μ) R := (compRingEquiv ι μ R).toRingHom.comp r.mapMatrix
theorem blockSubst_eq_blockMatrixSubstitutionHom (t : Matrix ι ι 𝔞) : thr r t = blockMatrixSubstitutionHom r t := rfl
theorem blockSubst_mul (s t : Matrix ι ι 𝔞) : thr r (s * t) = thr r s * thr r t := map_mul (blockMatrixSubstitutionHom r) s t
theorem blockSubst_one : thr r (1 : Matrix ι ι 𝔞) = 1 := map_one (blockMatrixSubstitutionHom r)
theorem isUnit_blockSubst {t : Matrix ι ι 𝔞} (h : IsUnit t) : IsUnit (thr r t) := h.map (blockMatrixSubstitutionHom r)
omit [Fintype ι] [DecidableEq ι]
theorem blockSubst_map (f : 𝔟 →+* 𝔞) (t : Matrix ι ι 𝔟) : thr r (t.map f) = thr (r.comp f) t := rfl
theorem map_blockSubst (f : R →+* 𝔟) (t : Matrix ι ι 𝔞) : (thr r t).map f = thr (f.mapMatrix.comp r) t := rfl
theorem blockSubst_intCast_eq_kronecker (t : Matrix ι ι ℤ) : thr r (t.map (Int.castRingHom 𝔞)) = t.map (Int.castRingHom R) ⊗ₖ (1 : Matrix μ μ R) := by
  ext y z; simp [thr, ← diagonal_intCast, diagonal_apply, one_apply]
theorem blockSubst_scalar_eq_kronecker (t : Matrix ι ι R) : thr (scalar μ) t = t ⊗ₖ (1 : Matrix μ μ R) := by
  ext y z; simp [thr, diagonal_apply, one_apply]
end
section
variable {σ R R' : Type} [Fintype σ] [CommRing R] [CommRing R'] {q w ν : ℕ} [hq : Fact q.Prime] {τ τ' : Pu w σ R →ₐ[R] Pu w σ R}
@[simp] theorem Pm.weightedExponent_apply (e : Pm σ q w ν) (y) : e.mo y = e.1 y := rfl
theorem Pm.weightedExponent_inj {d e : Pm σ q w ν} : d.mo = e.mo ↔ d = e :=
  ⟨fun h => Subtype.ext (funext fun y => Fin.ext (DFunLike.congr_fun h y)), congrArg _⟩
theorem wt_eq (s : σ × Fin w →₀ ℕ) : Finsupp.weight (wt q w) s = ∑ y, q ^ (y.2 : ℕ) * s y := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp [wt, mul_comm]
theorem Pm.wt_le (e : Pm σ q w ν) : Finsupp.weight (wt q w) e.mo ≤ ν := (wt_eq _).trans_le e.2
theorem Pm.ex {s : σ × Fin w →₀ ℕ} (h : Finsupp.weight (wt q w) s ≤ ν) : ∃ e : Pm σ q w ν, e.mo = s := by
  rw [wt_eq] at h
  exact ⟨⟨fun y => ⟨s y, Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left _ (pow_pos hq.out.pos _)).trans
    ((Finset.single_le_sum (f := fun y => q ^ (y.2 : ℕ) * s y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ y)).trans h))⟩, h⟩, Finsupp.ext fun _ => rfl⟩
theorem sum_coeff_smul_weightedMonomial {p : Pu w σ R} (h : weightedTotalDegree (wt q w) p ≤ ν) : ∑ e : Pm σ q w ν, p.coeff e.mo • monomial e.mo (1 : R) = p := by
  ext s
  simp only [coeff_sum, coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases z : ∃ e : Pm σ q w ν, e.mo = s
  · obtain ⟨e, rfl⟩ := z; simp [Pm.weightedExponent_inj]
  · rw [Finset.sum_eq_zero fun e _ => if_neg fun a => z ⟨e, a⟩]
    exact (by_contra fun a => z (Pm.ex ((le_weightedTotalDegree _ (mem_support_iff.2 a)).trans h)) : p.coeff s = 0).symm
variable (q) in
def PreservesWeight (τ : Pu w σ R →ₐ[R] Pu w σ R) : Prop := ∀ p, weightedTotalDegree (wt q w) (τ p) ≤ weightedTotalDegree (wt q w) p
theorem PreservesWeight.mo (h : PreservesWeight q τ) (e : Pm σ q w ν) : weightedTotalDegree (wt q w) (τ (monomial e.mo 1)) ≤ ν :=
  (h _).trans ((mem_weightedDegreeSubgroup.1 (monomial_mem_weightedDegreeSubgroup _ _ _)).trans e.wt_le)
theorem PreservesWeight.sum (h : PreservesWeight q τ) {B : Type} [AddCommMonoid B] [Module R B] (L : Pu w σ R →ₗ[R] B) (e : Pm σ q w ν) :
    ∑ d, matP q ν τ d e • L (monomial d.mo 1) = L (τ (monomial e.mo 1)) := by
  conv_rhs => rw [← sum_coeff_smul_weightedMonomial (h.mo e), map_sum]
  simp only [map_smul, matP]
theorem substMatrix_comp (h : PreservesWeight q τ) : matP q ν (τ'.comp τ) = matP q ν τ' * matP q ν τ := by
  ext d e
  exact (h.sum (lcoeff R d.mo ∘ₗ τ'.toLinearMap) e).symm.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
theorem substMatrix_id [DecidableEq (Pm σ q w ν)] : matP q ν (AlgHom.id R (Pu w σ R)) = 1 := by
  ext d e; simp [matP, coeff_monomial, Pm.weightedExponent_inj, one_apply, eq_comm]
omit hq in
theorem substMatrix_map₂ {f : R →+* R'} {τ' : Pu w σ R' →ₐ[R'] Pu w σ R'} (h : ∀ p, MvPolynomial.map f (τ p) = τ' (MvPolynomial.map f p)) : (matP q ν τ).map f = matP q ν τ' := by
  ext d e; simp [matP, ← coeff_map, h]
theorem weightPreserving_affine (g : ℕ → Matrix σ σ R) (a) : PreservesWeight q (aff w g a) := weightedTotalDegree_aeval_le _ _ fun y => add_mem (sum_mem fun e _ => by
    rw [one_mul, ← zero_add (wt q w y)]; exact (isFiltration_weightedDegreeSubgroup _).2.2 _ _ _ (C_mem_weightedDegreeSubgroup _ _) _ (X_mem_weightedDegreeSubgroup (wt q w) (e, y.2))) ((isFiltration_weightedDegreeSubgroup _).1 (Nat.zero_le _) (C_mem_weightedDegreeSubgroup _ _))
theorem weightPreserving_wittAffine [DecidableEq σ] (c : Matrix σ σ (WittVector q R)) (b) : PreservesWeight q (MumfordTateTateForms.AW.tau q w c b) := tau_wt c b
theorem weightPreserving_gamma [DecidableEq σ] : PreservesWeight q (gam q w σ R) := (ghostStatement_holds σ R).1
theorem aff_comp (g g' : ℕ → Matrix σ σ R) (a a') : (aff w g' a').comp (aff w g a) = aff w (g * g') fun l => g l *ᵥ a' l + a l :=
  algHom_ext fun y => by
    simp only [aff, AlgHom.comp_apply, aeval_X, map_add, map_sum, map_mul, algHom_C, algebraMap_eq, Pi.mul_apply, mul_apply, Pi.add_apply, mulVec, dotProduct,
      mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib, mul_assoc, add_assoc]
    rw [Finset.sum_comm]
theorem aff_map (f : R →+* R') (g : ℕ → Matrix σ σ R) (a p) :
    MvPolynomial.map f (aff w g a p) = aff w (fun l => (g l).map f) (fun l e => f (a l e)) (MvPolynomial.map f p) :=
  DFunLike.congr_fun (ringHom_ext (f := (MvPolynomial.map f).comp (aff w g a).toRingHom)
    (g := (aff w (fun l => (g l).map f) fun l e => f (a l e)).toRingHom.comp (MvPolynomial.map f)) (by simp) (by simp [aff])) p
end
variable {m n k l : ℕ} {Δ : Fam m n k} {A : Arith} {T : Δ.Tower l} {x : UniversalCover₂ Δ.x} {R R' : Type} [CommRing R] [CommRing R']
section
variable {J : ℕ} (h h' : BlockAffineMaps n J R)
theorem big_mul : big (h * h') = big h * big h' := by simp [big, ← mul_kronecker_mul]
theorem big_one : big (1 : BlockAffineMaps n J R) = 1 := one_kronecker_one
theorem big_b : (fun e : Le n J × Co J => (h * h').b e.1 e.2) = big h *ᵥ (fun e => h'.b e.1 e.2) + fun e => h.b e.1 e.2 := by
  ext e; simp [big, mulVec, dotProduct, mul_apply, Fintype.sum_prod_type (f := fun y : Le n J × Co J => _), one_apply]
theorem big_map (f : R →+* R') : big (Aff.map f h) = (big h).map f := by
  ext y z; simp [big, Aff.map, one_apply, apply_ite f]
end
namespace Cx
variable {c : Cx A T x} (v : Win c.F) (j : ℕ)
theorem affM_mul (g g' : ℕ → BlockAffineMaps n (c.J j) R) : affM v j (g * g') = affM v j g' * affM v j g := by
  simp only [affM, ← substMatrix_comp (weightPreserving_affine _ _), aff_comp, Pi.mul_apply, big_mul, ← big_b]; rfl
theorem affM_congr {g g' : ℕ → BlockAffineMaps n (c.J j) R} (h : ∀ r < 2 * k, g r = g' r) : affM v j g = affM v j g' :=
  congrArg (matP _ _) (algHom_ext fun y => by simp only [aff, aeval_X, h _ y.2.2])
theorem affM_one : affM v j (1 : ℕ → BlockAffineMaps n (c.J j) R) = 1 :=
  (congrArg (matP _ _) (algHom_ext fun y => by simp [aff, big_one, one_apply, apply_ite C])).trans substMatrix_id
theorem affM_map (f : R →+* R') (g : ℕ → BlockAffineMaps n (c.J j) R) : (affM v j g).map f = affM v j fun r => Aff.map f (g r) :=
  substMatrix_map₂ fun p => by simp only [aff_map, big_map]; rfl
theorem affM_unit {g : ℕ → BlockAffineMaps n (c.J j) R} (h : IsUnit g) : IsUnit (affM v j g) := let ⟨u, e⟩ := h
  .of_mul_eq_one (affM v j u.inv) (by rw [← affM_mul, ← e, u.inv_val, affM_one])
theorem tauM_mul (h h' : BlockAffineMaps n (c.J j) (Wt v j R)) : tauM v j (h * h') = tauM v j h' * tauM v j h := by
  simp only [tauM, ← substMatrix_comp (weightPreserving_wittAffine _ _), tau_comp, big_mul, big_b]
theorem tauM_one : tauM v j (1 : BlockAffineMaps n (c.J j) (Wt v j R)) = 1 := (congrArg (matP _ _) (by rw [big_one]; exact tau_one)).trans substMatrix_id
theorem tauM_map (f : R →+* R') (h : BlockAffineMaps n (c.J j) (Wt v j R)) : (tauM v j h).map f = tauM v j (Aff.map (WittVector.map f) h) :=
  substMatrix_map₂ fun p => by simp only [tau_map, big_map]; rfl
theorem tauM_congr {h h' : BlockAffineMaps n (c.J j) (Wt v j R)} (a : ∀ y z, h.a y z - h'.a y z ∈ VI _ R (2 * k)) (b : ∀ y z, h.b y z - h'.b y z ∈ VI _ R (2 * k)) :
    tauM v j h = tauM v j h' := congrArg (matP _ _) (tau_congr (fun y z => by
  simp only [big, kroneckerMap_apply, ← sub_mul]; exact Ideal.mul_mem_right _ _ (a _ _)) fun _ => b _ _)
theorem gamM_map (f : R →+* R') : (gamM v j R).map f = gamM v j R' := substMatrix_map₂ ((ghostStatement_holds _ R).2.2.1 R' f)
theorem tauM_gamM (h : BlockAffineMaps n (c.J j) (Wt v j R)) : tauM v j h * gamM v j R = gamM v j R * affM v j fun r => Aff.map (WittVector.ghostComponent r) h := by
  simp only [tauM, gamM, affM, ← substMatrix_comp weightPreserving_gamma, ← substMatrix_comp (weightPreserving_affine _ _), tau_gam, big_map]; rfl
theorem jet_map (f : R →+* R') : (jet v j R).map f = jet v j R' := by
  ext d e; simp [jet, ← coeff_map, tau_map]
theorem evM_map (f : R →+* R') : (evM v j R).map f = evM v j R' := by ext d e; simp [evM]
end Cx

end JetModuleSystems.S
