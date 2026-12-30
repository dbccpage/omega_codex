import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.Completion
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.RanksAndConjugates
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a s q : ℕ}

noncomputable def ccf (c : Fin s → OE E) (τ : Equiv.Perm (Fin s)) : ℕ → OE E :=
  fun j => if h : j < s then c (τ ⟨j, h⟩) else 1
theorem map_prod_X_sub_C (c : Fin s → OE E) {K : Type} [CommRing K] (f : OE E →+* K) (I : Finset (Fin s)) :
    (∏ j ∈ I, (X - C (c j))).map f = ∏ j ∈ I, (X - C (f (c j))) := by
  simp [Polynomial.map_prod]
variable (ν : Sh a) (n : Fin s → ℕ) (τ : Equiv.Perm (Fin s)) (hlev : ∀ x, ν.lev x < s)
  (hcnt : ∀ j : Fin s, #{x | ν.lev x = j} = n (τ j)) (c : Fin s → OE E)
include hlev hcnt
theorem cc_charpoly : (ν.M (ccf c τ)).charpoly = ∏ i, (X - C (c i)) ^ n i := by
  classical
  rw [Sh.charpoly_M, ← Equiv.prod_comp τ (fun i => (X - C (c i)) ^ n i)]
  rw [← prod_fiberwise_of_maps_to (g := fun x => (⟨ν.lev x, hlev x⟩ : Fin s)) (t := univ)
    (fun x _ => mem_univ _)]
  refine prod_congr rfl fun j _ => ?_
  rw [← hcnt j]
  have e : ∀ x ∈ univ.filter (fun x => (⟨ν.lev x, hlev x⟩ : Fin s) = j),
      X - C (ccf c τ (ν.lev x)) = X - C (c (τ j)) := fun x hx => by
    have : ν.lev x = j := by simpa [Fin.ext_iff] using (mem_filter.1 hx).2
    simp [ccf, this, j.2]
  rw [prod_congr rfl e, prod_const]
  congr 2
  ext x; simp [Fin.ext_iff]
theorem cc_kill : aeval (ν.M (ccf c τ)) (∏ i, (X - C (c i))) = 0 := by
  have e1 : ∏ i, (X - C (c i)) = ∏ j ∈ Ico 0 s, (X - C (ccf c τ j)) := by
    rw [← range_eq_Ico, ← Fin.prod_univ_eq_prod_range, ← Equiv.prod_comp τ (fun i => X - C (c i))]
    exact prod_congr rfl fun j _ => by simp [ccf, j.2]
  rw [e1]
  ext i k
  have := congrFun (ν.F_kill (ccf c τ) s (Pi.single k 1) fun x hx => absurd hx (not_le.2 (hlev x))) i
  simpa [Sh.F, mulVec_single] using this
theorem cc_mapped : let f := algebraMap (OE E) (Ql l)
    ((ν.M (ccf c τ)).map f).charpoly = ∏ i, (X - C (f (c i))) ^ n i ∧
    aeval ((ν.M (ccf c τ)).map f) (∏ i, (X - C (f (c i)))) = 0 := by
  intro f
  constructor
  · rw [Matrix.charpoly_map, cc_charpoly ν n τ hlev hcnt c]; simp [Polynomial.map_prod]
  · rw [← map_prod_X_sub_C c f univ, ← Sh.aeval_map, cc_kill ν n τ hlev hcnt c, Matrix.map_zero _ (map_zero f)]
theorem cc_pow (hc : IsRegularTameRootsOfUnity q c) (hq1 : 1 ≤ q) : (ν.M (ccf c τ)) ^ q = ν.M (ccf c τ) := by
  classical
  set f := algebraMap (OE E) (Ql l)
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨-, hk⟩ := cc_mapped ν n τ hlev hcnt c
  refine Matrix.map_injective hf ?_
  show (ν.M (ccf c τ) ^ q).map f = (ν.M (ccf c τ)).map f
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
  rcases eq_or_lt_of_le hq1 with h1 | h1
  · rw [← h1, pow_one]
  have hne : (X ^ q - X : (Ql l)[X]) ≠ 0 := fun h => by
    have := congrArg natDegree h
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; omega),
      natDegree_X_pow, natDegree_zero] at this
    omega
  have hdvd : ∏ i, (X - C (f (c i))) ∣ (X ^ q - X : (Ql l)[X]) := by
    have e : ∏ i, (X - C (f (c i))) = ((univ.val.map (f ∘ c)).map fun x => X - C x).prod := by
      rw [Multiset.map_map]; rfl
    rw [e, Multiset.prod_X_sub_C_dvd_iff_le_roots hne, Multiset.le_iff_subset
      (Multiset.Nodup.map (hf.comp hc.1) univ.nodup)]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    rw [mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X, Function.comp, ← map_pow, (hc.2 i).1, sub_self]
  obtain ⟨r, hr⟩ := hdvd
  have := congrArg (aeval ((ν.M (ccf c τ)).map f)) hr
  rw [map_mul, hk, zero_mul, map_sub, map_pow, aeval_X] at this
  exact sub_eq_zero.1 this
theorem typeIdeal_jordanModel_eq_bot (hc : IsRegularTameRootsOfUnity q c) : tyI n c (ν.M (ccf c τ)) = ⊥ := by
  set f := algebraMap (OE E) (Ql l)
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨h1, hk⟩ := cc_mapped ν n τ hlev hcnt c
  rw [tyI, Ideal.span_eq_bot]
  rintro x (⟨i, rfl⟩ | ⟨I, f', g', rfl⟩)
  · rw [cc_charpoly ν n τ hlev hcnt c, sub_self, coeff_zero]
  · have h2 := chiRk (Ql l) a s n (f ∘ c) _ (hf.comp hc.1) h1 hk I
    have h3 := (rkLe_iff _).2 h2 f' g'
    simp only [Function.comp] at h3
    rw [← map_prod_X_sub_C c f I, ← Sh.aeval_map, det_map] at h3
    exact hf (by rw [h3, map_zero])
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial Finset

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a s : ℕ} {R : CompleteNoetherianLocalAlgebra E}

theorem map_matrix_pow {T : Type} [CommRing T] (f : R.R →+* T) (M : Matrix (Fin a) (Fin a) R.R) (j : ℕ) :
    (M ^ j).map f = (M.map f) ^ j := by
  rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
theorem minIn_iff (Q : Ideal R.R) [Q.IsPrime] (M : Matrix (Fin a) (Fin a) R.R) (r : ℕ) :
    (∀ f g : Fin (r + 1) → Fin a, (M.submatrix f g).det ∈ Q) ↔ (M.map (rq Q)).rank ≤ r := by
  rw [← rkLe_iff]
  refine forall₂_congr fun f g => ?_
  rw [show M.map (rq Q) = M.map ((rq Q : R.R →+* FractionRing (R.R ⧸ Q))) from rfl, det_map,
    ← RingHom.mem_ker]
  have hk : RingHom.ker (rq Q : R.R →+* FractionRing (R.R ⧸ Q)) = Q := ker_residueMap_eq_prime Q
  rw [hk]
theorem rank_pt {K : Type} [Field K] (φ : R.R →+* K) (M : Matrix (Fin a) (Fin a) R.R) (r : ℕ)
    (h : ∀ f g : Fin (r + 1) → Fin a, (M.submatrix f g).det ∈ RingHom.ker φ) : (M.map φ).rank ≤ r := by
  rw [← rkLe_iff]
  intro f' g'
  rw [det_map]; exact h f' g'
theorem J1_gen {σ : Matrix (Fin a) (Fin a) R.R} (n : Fin s → ℕ) (I : Finset (Fin s))
    (f g : Fin (a - ∑ j ∈ I, n j + 1) → Fin a) :
    (((σ - 1) ^ I.card).submatrix f g).det ∈ TypeIdealOfEigenvalues n (fun _ => 1) R σ := by
  have e : aeval σ (∏ j ∈ I, (X - C (algebraMap (OE E) R.R 1))) = (σ - 1) ^ I.card := by
    rw [map_one, map_one, prod_const, map_pow, map_sub, aeval_X, map_one]
  rw [← e]
  exact Ideal.subset_span (Or.inr ⟨I, f, g, rfl⟩)
theorem J1_coeff {σ : Matrix (Fin a) (Fin a) R.R} (n : Fin s → ℕ) (i : ℕ) :
    (σ.charpoly - ∏ j, (X - C (algebraMap (OE E) R.R 1)) ^ n j).coeff i ∈ TypeIdealOfEigenvalues n (fun _ => 1) R σ :=
  Ideal.subset_span (Or.inl ⟨i, rfl⟩)
theorem charpoly_of_unipotent {T : Type} [CommRing T] [IsDomain T] (M : Matrix (Fin a) (Fin a) T) (h : (M - 1) ^ a = 0) :
    M.charpoly = (X - 1) ^ a := by
  have h1 : (M - 1).charpoly = X ^ a := by
    have := isNilpotent_charpoly_sub_pow_of_isNilpotent (M := M - 1) ⟨a, h⟩
    rw [Fintype.card_fin] at this
    exact sub_eq_zero.1 (IsNilpotent.eq_zero this)
  have h2 := charpoly_sub_scalar M 1
  rw [map_one, h1] at h2
  have h3 := congrArg (fun p => p.comp (X - C 1)) h2
  simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, X_pow_comp] at h3
  rw [← h3, map_one]
theorem unipotent_of_typeIdeal_le_ker {σ : Matrix (Fin a) (Fin a) R.R} {T : Type} [CommRing T] (f : R.R →+* T) (n : Fin s → ℕ)
    (hn : ∑ j, n j = a) (hJ : TypeIdealOfEigenvalues n (fun _ => 1) R σ ≤ RingHom.ker f) : (σ.map f - 1) ^ a = 0 := by
  have h2 : (σ.map f).charpoly = (X - 1) ^ a := by
    suffices hh : (σ.map f).charpoly = ∏ j, (X - 1) ^ n j by rw [hh, prod_pow_eq_pow_sum, hn]
    rw [Matrix.charpoly_map]
    have : (σ.charpoly - ∏ j, (X - C (algebraMap (OE E) R.R 1)) ^ n j).map f = 0 := by
      ext i; rw [coeff_map, coeff_zero]; exact hJ (J1_coeff n i)
    rw [Polynomial.map_sub, sub_eq_zero] at this
    rw [this, Polynomial.map_prod]
    refine prod_congr rfl fun j _ => ?_
    simp
  have h3 := aeval_self_charpoly (σ.map f)
  rwa [h2, map_pow, map_sub, aeval_X, map_one] at h3
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Polynomial Matrix Finset IsLocalRing

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {a s : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem coeff_charpoly_sub_prod_map (f : A →+* B) (n : Fin s → ℕ) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A) (i : ℕ) :
    ((σ.map f).charpoly - ∏ j, (X - C ((f ∘ c) j)) ^ n j).coeff i =
      f ((σ.charpoly - ∏ j, (X - C (c j)) ^ n j).coeff i) := by
  have e : (σ.map f).charpoly - ∏ j, (X - C ((f ∘ c) j)) ^ n j =
      (σ.charpoly - ∏ j, (X - C (c j)) ^ n j).map f := by
    simp [Polynomial.map_sub, Polynomial.map_prod, Polynomial.map_pow, Matrix.charpoly_map]
  rw [e, coeff_map]
theorem minor_aeval_prod_map (f : A →+* B) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A) (I : Finset (Fin s)) {r : ℕ}
    (u v : Fin r → Fin a) :
    ((aeval (σ.map f) (∏ j ∈ I, (X - C ((f ∘ c) j)))).submatrix u v).det =
      f ((aeval σ (∏ j ∈ I, (X - C (c j)))).submatrix u v).det := by
  have e : aeval (σ.map f) (∏ j ∈ I, (X - C ((f ∘ c) j))) = (aeval σ (∏ j ∈ I, (X - C (c j)))).map f := by
    rw [Sh.aeval_map]; simp [Polynomial.map_prod]
  rw [e, det_map]
theorem typeIdeal_map₂ (f : A →+* B) (n : Fin s → ℕ) (c : Fin s → A) (σ : Matrix (Fin a) (Fin a) A) :
    (tyI n c σ).map f = tyI n (f ∘ c) (σ.map f) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_)
  · rintro r (⟨i, rfl⟩ | ⟨I, u, v, rfl⟩)
    · rw [SetLike.mem_coe, Ideal.mem_comap, ← coeff_charpoly_sub_prod_map]
      exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, Ideal.mem_comap, ← minor_aeval_prod_map]
      exact Ideal.subset_span (Or.inr ⟨I, u, v, rfl⟩)
  · rintro r (⟨i, rfl⟩ | ⟨I, u, v, rfl⟩)
    · rw [coeff_charpoly_sub_prod_map]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
    · rw [minor_aeval_prod_map]
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨I, u, v, rfl⟩))
theorem aeval_conj {g N : Matrix (Fin a) (Fin a) A} (hg : IsUnit g.det) (p : A[X]) :
    aeval (g * N * g⁻¹) p = g * aeval N p * g⁻¹ := by
  induction p using Polynomial.induction_on' with
  | add p p' h h' => rw [map_add, map_add, h, h', mul_add, add_mul]
  | monomial m c =>
    rw [aeval_monomial, aeval_monomial, cpow hg, ← Algebra.smul_def, ← Algebra.smul_def,
      Matrix.mul_smul, Matrix.smul_mul]
theorem typeIdeal_conj_eq_bot {D : Type} [CommRing D] [IsDomain D] (n : Fin s → ℕ) (c : Fin s → D)
    (N g : Matrix (Fin a) (Fin a) D) (hg : IsUnit g.det) (h : tyI n c N = ⊥) :
    tyI n c (g * N * g⁻¹) = ⊥ := by
  have hz : ∀ r, r ∈ tyI n c N → r = 0 := fun r hr => by rw [h] at hr; exact hr
  let f : D →+* FractionRing D := algebraMap D (FractionRing D)
  have inj : Function.Injective f := IsFractionRing.injective D (FractionRing D)
  refine eq_bot_iff.2 (Ideal.span_le.2 ?_)
  rintro r (⟨i, rfl⟩ | ⟨I, u, v, rfl⟩)
  · have hu : IsUnit g := (isUnit_iff_isUnit_det _).2 hg
    obtain ⟨U, rfl⟩ := hu
    rw [SetLike.mem_coe, Ideal.mem_bot, Matrix.charpoly_units_conj]
    exact hz _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  · rw [SetLike.mem_coe, Ideal.mem_bot, aeval_conj hg]
    set Y := aeval N (∏ j ∈ I, (X - C (c j)))
    have h1 : RkLe (Y.map f) (a - ∑ j ∈ I, n j) := fun u' v' => by
      rw [det_map, hz _ (Ideal.subset_span (Or.inr ⟨I, u', v', rfl⟩)), map_zero]
    have h2 := (rkLe_iff _).1 h1
    have hd : IsUnit (g.map f).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hg.map f
    have hd' : IsUnit ((g⁻¹).map f).det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (isUnit_nonsing_inv_det _ hg).map f
    have e : (g * Y * g⁻¹).map f = g.map f * Y.map f * (g⁻¹).map f := by
      simp only [← RingHom.mapMatrix_apply, map_mul]
    have h3 : ((g * Y * g⁻¹).map f).rank ≤ a - ∑ j ∈ I, n j := by
      rw [e, rank_mul_eq_left_of_isUnit_det _ _ hd', rank_mul_eq_right_of_isUnit_det _ _ hd]
      exact h2
    have h4 := (rkLe_iff _).2 h3 u v
    rw [det_map] at h4
    exact inj (h4.trans (map_zero f).symm)

variable {Λ : Type} [CommRing Λ] [IsDomain Λ] (μ : Sh a)
theorem det_gP_ne_zero : (gP μ Λ).det ≠ 0 := fun h => by
  have := congrArg (MvPolynomial.eval (fun v : ConjugationVariables μ => match v with
    | .inl (i, j) => if i = j then (1 : Λ) else 0 | .inr _ => 0)) h
  rw [RingHom.map_det, map_zero] at this
  have e : (RingHom.mapMatrix (MvPolynomial.eval (fun v : ConjugationVariables μ => match v with
    | .inl (i, j) => if i = j then (1 : Λ) else 0 | .inr _ => 0))) (gP μ Λ) = 1 := by
    ext i j; simp [gP, one_apply]
  rw [e, det_one] at this
  exact one_ne_zero this
theorem SL_dom : IsDomain (SL μ Λ) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors (det_gP_ne_zero (Λ := Λ) μ))
theorem SL_inj : Function.Injective (algebraMap Λ (SL μ Λ)) := by
  rw [IsScalarTower.algebraMap_eq Λ (MvPolynomial (ConjugationVariables μ) Λ) (SL μ Λ)]
  exact (IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors (det_gP_ne_zero (Λ := Λ) μ))).comp
    (MvPolynomial.C_injective _ _)
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable (ν : Sh a) (ha : a < l) (hq : q ≡ 1 [MOD l])

theorem cj_smul_of_conj_jordan {K : Type} [Field K] (t : K) (ht : t ≠ 0) (G W : Matrix (Fin a) (Fin a) K)
    (hG : IsUnit G.det) (hW : W = G * ν.J K 1 * G⁻¹) : IsConjugateToJordanModel ν (t • W) := by
  refine conj_jordan_of_rank_pow_eq ν _ fun m => ?_
  have e : (t • W) ^ m = (Matrix.scalar (Fin a) (t ^ m)) * G * ν.J K m * G⁻¹ := by
    rw [_root_.smul_pow, hW, cpow hG, ν.J_pow]
    simp [Matrix.mul_assoc, Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have hs : IsUnit (Matrix.scalar (Fin a) (t ^ m)).det := by
    simp [Matrix.scalar_apply, det_diagonal, ht]
  rw [e, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_nonsing_inv_det _ hG), Matrix.mul_assoc,
    rank_mul_eq_right_of_isUnit_det _ _ hs, rank_mul_eq_right_of_isUnit_det _ _ hG, ν.rank_J]

theorem map_cone {S T : Type} [CommRing S] [CommRing T] (ι : S[X] →+* T) (w : Matrix (Fin a) (Fin a) S) :
    (1 + (X : S[X]) • w.map C).map ι = 1 + ι X • w.map (ι.comp C) := by
  ext i j
  by_cases hij : i = j
  · simp [Matrix.add_apply, Matrix.smul_apply, hij]
    exact mul_comm _ _
  · simp [Matrix.add_apply, Matrix.smul_apply, hij]
    exact mul_comm _ _

theorem psi_aux {T : Type} [Field T] [Algebra (OE E) T] (ι : (Sk E ν)[X] →ₐ[OE E] T)
    (hinj : Function.Injective ι) (cc : ℕ → OE E) (hcc : ∀ j, cc j - 1 ∈ maximalIdeal (OE E))
    (h : (1 : Matrix (Fin a) (Fin a) (OE E)) * ν.M cc = ν.M cc ^ q * 1) :
    RingHom.ker (psi q z ν cc 1 h) ≤ RingHom.ker (th' ν ha hq (z := z)) := by
  let ev : TameRelationRing q z a →ₐ[OE E] T := ι.comp (th' ν ha hq)
  have hc : ∀ j, (algebraMap (OE E) T) (cc j) = 1 := fun j => by
    have h0 : algebraMap (OE E) (kO E) (cc j - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (hcc j)
    have h1 : algebraMap (OE E) T (cc j - 1) = 0 := by
      rw [← ι.commutes, IsScalarTower.algebraMap_apply (OE E) (Sk E ν) (Sk E ν)[X],
        IsScalarTower.algebraMap_apply (OE E) (kO E) (Sk E ν), h0, map_zero, map_zero, map_zero]
    rw [map_sub, map_one, sub_eq_zero] at h1
    exact h1
  let ιC : Sk E ν →+* T := (ι : (Sk E ν)[X] →+* T).comp C
  set G := (gS ν (kO E)).map ιC with hGd
  have hd := isUnit_det_gS ν (kO E)
  have hG : IsUnit G.det := by
    rw [hGd, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hd.map ιC
  have hGi : ((gS ν (kO E))⁻¹).map ιC = G⁻¹ := by
    have e := congrArg ιC.mapMatrix (nonsing_inv_mul _ hd)
    rw [map_mul, map_one, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at e
    exact (Matrix.inv_eq_left_inv e).symm
  set W := (wN ν E).map ιC with hWd
  have hW : W = G * ν.J T 1 * G⁻¹ := by
    rw [hWd, wN, ← RingHom.mapMatrix_apply, map_mul, map_mul, RingHom.mapMatrix_apply,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hGi, ν.J_map]
  set t := ι X with htd
  have ht : t ≠ 0 := fun e => X_ne_zero (hinj (e.trans (map_zero ι).symm))
  have hN : (aσ q z a).map ev = 1 + t • W := by
    have e1 : (aσ q z a).map ev = ((aσ q z a).map (th' ν ha hq)).map ι := by
      rw [Matrix.map_map]; rfl
    rw [e1, (th'_spec ν ha hq).2, tσ]
    exact map_cone (ι : (Sk E ν)[X] →+* T) _
  obtain ⟨g₀, hgu, hg₀⟩ := cj_smul_of_conj_jordan ν t ht G W hG hW
  have hσ : (aσ q z a).map ev * g₀ = g₀ * ν.M (fun _ => 1) := by
    rw [hN, Sh.M_one, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hg₀]
  obtain ⟨κ, hκ⟩ := psi_fac ν cc 1 h (T := T) (algebraMap (OE E) T) (fun o => rfl) hc
    (by simp) ev g₀ ((isUnit_iff_isUnit_det _).1 hgu) hσ
  intro p hp
  have h0 : ι (th' ν ha hq p) = 0 := by
    show ev p = 0
    rw [← hκ, AlgHom.comp_apply, RingHom.mem_ker.1 hp, map_zero]
  exact hinj (h0.trans (map_zero ι).symm)
theorem psi_ker (cc : ℕ → OE E) (hcc : ∀ j, cc j - 1 ∈ maximalIdeal (OE E))
    (h : (1 : Matrix (Fin a) (Fin a) (OE E)) * ν.M cc = ν.M cc ^ q * 1) :
    RingHom.ker (psi q z ν cc 1 h) ≤ RingHom.ker (th' ν ha hq (z := z)) :=
  psi_aux ν ha hq (T := FractionRing (Sk E ν)[X]) (IsScalarTower.toAlgHom (OE E) _ _)
    (IsFractionRing.injective (Sk E ν)[X] _) cc hcc h
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
theorem regularTypePointsOnContainedPrimes : RegularTypePointsOnContainedPrimes₂ := by
  intro l _ E a q s z n R Φ σ hS c hc ν cc hcc hM hty
  have hU := hS.univ
  have fd := hS.fd
  have h1 : (1 : Matrix (Fin a) (Fin a) (OE E)) * ν.M cc = ν.M cc ^ q * 1 := by
    rw [Matrix.one_mul, Matrix.mul_one, hM]
  have : IsDomain (SL ν (OE E)) := SL_dom ν
  set ψ := psi q z ν cc 1 h1 with hψ
  let P : Ideal (TameRelationRing q z a) := RingHom.ker ψ
  have : P.IsPrime := RingHom.ker_isPrime _
  let cA : Fin s → TameRelationRing q z a := fun j => algebraMap (OE E) _ (c j)
  have hJ : tyI n cA (aσ q z a) ≤ P := by
    have h2 : (tyI n cA (aσ q z a)).map (ψ : TameRelationRing q z a →+* SL ν (OE E)) = ⊥ := by
      rw [typeIdeal_map₂]
      have e1 : (aσ q z a).map (ψ : TameRelationRing q z a →+* SL ν (OE E)) = gS ν (OE E) *
          (ν.M cc).map (algebraMap (OE E) (SL ν (OE E))) * (gS ν (OE E))⁻¹ := by
        rw [Sh.M_map]; exact (psi_spec ν cc 1 h1).2
      have e2 : (ψ : TameRelationRing q z a →+* SL ν (OE E)) ∘ cA = algebraMap (OE E) (SL ν (OE E)) ∘ c :=
        funext fun j => ψ.commutes _
      rw [e1, e2]
      refine typeIdeal_conj_eq_bot n _ _ _ (isUnit_det_gS ν _) ?_
      rw [← typeIdeal_map₂, hty, Ideal.map_bot]
    exact fun p hp => (Ideal.map_eq_bot_iff_le_ker _).1 h2 hp
  have hl : (l : TameRelationRing q z a) ∉ P := fun h => by
    have h2 : algebraMap (OE E) (SL ν (OE E)) (l : OE E) = 0 := by
      rw [map_natCast]
      have := RingHom.mem_ker.1 h
      rwa [map_natCast] at this
    have h3 : (l : OE E) = 0 := SL_inj ν (h2.trans (map_zero _).symm)
    have h4 := norm_natCast_coefficientRing_lt_one (E := E)
    have h5 : ((l : OE E) : Ql l) = (l : Ql l) := by simp
    exact l_ne (by rw [← h5, h3]; rfl)
  have hle : P ≤ (H ν hS.la hS.hq hU fd).comap (phi hU) := fun p hp =>
    Ideal.mem_comap.2 (le_H hU fd ν hS.la hS.hq (Ideal.mem_map_of_mem _ (psi_ker ν hS.la hS.hq cc hcc h1 hp)))
  obtain ⟨Q, hQH, hQp, hQc⟩ := going_down_phi hU fd P (H ν hS.la hS.hq hU fd) hle
  have hlQ : (l : R.R) ∉ Q := fun h => hl (by
    rw [← hQc, Ideal.mem_comap, map_natCast]; exact h)
  have hJc : TypeIdealOfEigenvalues n c R σ ≤ Q := by
    have e1 := typeIdeal_map₂ (phi hU : TameRelationRing q z a →+* R.R) n cA (aσ q z a)
    rw [show (aσ q z a).map (phi hU : TameRelationRing q z a →+* R.R) = σ from (phi_spec hU).2] at e1
    have e2 : (fun j => algebraMap (OE E) R.R (c j)) = (phi hU : TameRelationRing q z a →+* R.R) ∘ cA :=
      funext fun j => ((phi hU).commutes _).symm
    rw [TypeIdealOfEigenvalues, e2, ← e1, Ideal.map_le_iff_le_comap]
    exact hJ.trans hQc.ge
  intro r hr
  refine hQH ?_
  by_contra hrQ
  obtain ⟨x, hx, hxr⟩ := dens_a fd R Q hQp hlQ r hrQ
  simp only [PolarisedDeformation.van, Ideal.mem_iInf] at hr
  exact hxr (hr x (hJc.trans hx))
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable (μ : Sh a)

theorem det_genericConjugator_ne_zero : (gP μ (OE E)).det ≠ 0 := fun h => det_gP_kO_ne_zero (E := E) μ (by rw [← reduction_det_genericConjugator (E := E) μ, h, map_zero])
instance SO_dom : IsDomain (SL μ (OE E)) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors _ (powers_le_nonZeroDivisors_of_noZeroDivisors (det_genericConjugator_ne_zero (E := E) μ))
theorem matrix_map_pow₂ {T S : Type} [CommRing T] [CommRing S] (f : T →+* S) (B : Matrix (Fin a) (Fin a) T) (m : ℕ) :
    (B.map f) ^ m = (B ^ m).map f := by
  rw [← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
theorem sub_map {T S : Type} [CommRing T] [CommRing S] (f : T →+* S) (B : Matrix (Fin a) (Fin a) T) :
    (B - 1).map f = B.map f - 1 := by
  rw [← RingHom.mapMatrix_apply, map_sub, map_one, RingHom.mapMatrix_apply]
theorem cj_sub_one_of_conj_model {T S : Type} [CommRing T] [CommRing S] (B : Matrix (Fin a) (Fin a) T) (ev : T →+* S)
    (G : Matrix (Fin a) (Fin a) S) (hG : IsUnit G.det) (h : B.map ev * G = G * μ.M (fun _ => 1)) :
    IsConjugateToJordanModel μ ((B - 1).map ev) :=
  ⟨G, (isUnit_iff_isUnit_det _).2 hG, by
    rw [sub_map, sub_mul, h, Matrix.one_mul, Sh.M_one, mul_add, Matrix.mul_one, add_sub_cancel_left]⟩
theorem mul_eq_mul_model_of_sub_one {T S : Type} [CommRing T] [CommRing S] (B : Matrix (Fin a) (Fin a) T) (ev : T →+* S)
    (G : Matrix (Fin a) (Fin a) S) (h : (B - 1).map ev * G = G * μ.J S 1) :
    B.map ev * G = G * μ.M (fun _ => 1) := by
  rw [sub_map, sub_mul, Matrix.one_mul] at h
  rw [Sh.M_one, mul_add, Matrix.mul_one, ← h]
  abel

theorem conj_jordan_of_generic_and_residual_rank {A D : Type} [CommRing A] [CommRing D] [IsDomain D] [IsLocalRing D]
    (B : Matrix (Fin a) (Fin a) A) (e' : A →+* D)
    {L F₀ : Type} [Field L] [Field F₀] (evL : A →+* L) (hL : RingHom.ker evL ≤ RingHom.ker e')
    (hrL : ∀ m, ((B ^ m).map evL).rank ≤ μ.r m) (ev₀ : A →+* F₀)
    (hk : RingHom.ker ev₀ = RingHom.ker ((residue D).comp e'))
    (hr : ∀ m, ((B ^ m).map ev₀).rank = μ.r m) : IsConjugateToJordanModel μ (B.map e') := by
  refine conj_jordan_of_rank_le_of_residual (algebraMap D (FractionRing D)) (IsFractionRing.injective _ _) (residue D)
    IsLocalRing.residue_surjective (fun t ht => ?_) μ _ (fun m => ?_) ?_
  · by_contra hu
    exact ht ((residue_eq_zero_iff t).2 ((mem_maximalIdeal t).2 hu))
  · rw [show (B.map e').map (algebraMap D (FractionRing D)) =
      B.map ((algebraMap D (FractionRing D)).comp e') by rw [Matrix.map_map]; rfl, matrix_map_pow₂]
    refine (rank_mono evL _ (fun x hx => ?_) _).trans (hrL m)
    rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.1 (hL hx), map_zero]
  · refine conj_jordan_of_rank_pow_eq μ _ fun m => ?_
    rw [show (B.map e').map (residue D) = B.map ((residue D).comp e') by rw [Matrix.map_map]; rfl, matrix_map_pow₂,
      ← hr m]
    exact le_antisymm (rank_mono _ _ hk.le _) (rank_mono _ _ hk.ge _)

variable (Φ₀ : Matrix (Fin a) (Fin a) (OE E))
  (h : Φ₀ * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * Φ₀)
theorem rank_fam (m : ℕ) : (((aσ q z a - 1) ^ m).map ((algebraMap (SL μ (OE E)) (FractionRing (SL μ (OE E)))).comp
    (psi q z μ (fun _ => 1) Φ₀ h : TameRelationRing q z a →+* SL μ (OE E)))).rank = μ.r m := by
  let L := FractionRing (SL μ (OE E))
  let F : SL μ (OE E) →ₐ[OE E] L := IsScalarTower.toAlgHom (OE E) (SL μ (OE E)) L
  have h1 : IsConjugateToJordanModel μ ((aσ q z a - 1).map ((F.comp (psi q z μ (fun _ => 1) Φ₀ h) : TameRelationRing q z a →ₐ[OE E] L) : TameRelationRing q z a →+* L)) :=
    cj_sub_one_of_conj_model μ _ _ _ (g_unit μ F) (psi_g μ Φ₀ h F)
  have h2 := h1.rank m
  rw [matrix_map_pow₂] at h2
  exact h2

theorem sec_D (ha : a < l) (hq : q ≡ 1 [MOD l]) (hΦ : IsUnit Φ₀.det) {ϖ : OE E}
    (hϖ : maximalIdeal (OE E) = Ideal.span {ϖ}) {D : Type} [CommRing D] [IsDomain D] [IsLocalRing D]
    [Algebra (OE E) D] (e : TameRelationRing q z a →ₐ[OE E] D)
    (hPe : RingHom.ker (psi q z μ (fun _ => 1) Φ₀ h) ≤ RingHom.ker e)
    {F₀ : Type} [Field F₀] (ev₀ : TameRelationRing q z a →+* F₀)
    (hk : RingHom.ker ev₀ = RingHom.ker ((residue D).comp (e : TameRelationRing q z a →+* D)))
    (hr : ∀ m, (((aσ q z a - 1) ^ m).map ev₀).rank = μ.r m)
    {f : TameRelationRing q z a} (hf : f ∈ RingHom.ker (th' μ ha hq (z := z))) :
    ∃ v, e f = algebraMap (OE E) D ϖ * v := by
  have hC : IsConjugateToJordanModel μ ((aσ q z a - 1).map (e : TameRelationRing q z a →+* D)) :=
    conj_jordan_of_generic_and_residual_rank μ _ _ ((algebraMap (SL μ (OE E)) (FractionRing (SL μ (OE E)))).comp
      (psi q z μ (fun _ => 1) Φ₀ h : TameRelationRing q z a →+* SL μ (OE E))) (fun x hx => by
        have h1 : psi q z μ (fun _ => 1) Φ₀ h x = 0 :=
          (IsFractionRing.injective _ (FractionRing (SL μ (OE E)))) (by rw [map_zero]; exact hx)
        exact hPe h1) (fun m => (rank_fam μ Φ₀ h m).le) ev₀ hk hr
  obtain ⟨g, hg, hgJ⟩ := hC
  have hσ := mul_eq_mul_model_of_sub_one μ _ (e : TameRelationRing q z a →+* D) g hgJ
  obtain ⟨κ, hκ⟩ := psi_fac (q := q) (z := z) μ (fun _ => (1 : OE E)) Φ₀ h (algebraMap (OE E) D) (fun _ => rfl)
    (fun _ => map_one _) (by
      have := hΦ.map (algebraMap (OE E) D)
      rw [RingHom.map_det] at this
      exact this) e g ((isUnit_iff_isUnit_det _).1 hg) hσ
  obtain ⟨w, hw⟩ := psi_red μ Φ₀ h ha hq hϖ hf
  refine ⟨κ w, ?_⟩
  rw [← hκ, AlgHom.comp_apply, hw, map_mul, AlgHom.commutes]
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
section
variable {A : Type} [CommRing A] (P η : Ideal A) [P.IsPrime] [(η.map (Ideal.Quotient.mk P)).IsPrime]
abbrev QuotientLocalization : Type := Localization.AtPrime (η.map (Ideal.Quotient.mk P))
instance QuotientLocalization_isDomain : IsDomain (QuotientLocalization P η) :=
  IsLocalization.isDomain_localization (η.map (Ideal.Quotient.mk P)).primeCompl_le_nonZeroDivisors
noncomputable def eD (O : Type) [CommRing O] [Algebra O A] : A →ₐ[O] QuotientLocalization P η :=
  (IsScalarTower.toAlgHom O (A ⧸ P) (QuotientLocalization P η)).comp (Ideal.Quotient.mkₐ O P)
variable {P η}
theorem toQuotientLocalization_apply (O : Type) [CommRing O] [Algebra O A] (x : A) :
    eD P η O x = algebraMap (A ⧸ P) (QuotientLocalization P η) (Ideal.Quotient.mk P x) := rfl
theorem residue_eD_eq_zero_iff (hPη : P ≤ η) (O : Type) [CommRing O] [Algebra O A] (x : A) :
    residue (QuotientLocalization P η) (eD P η O x) = 0 ↔ x ∈ η := by
  rw [residue_eq_zero_iff, toQuotientLocalization_apply, ← Ideal.mem_quotient_iff_mem (I := P) hPη]
  have e1 : Ideal.under (A ⧸ P) (maximalIdeal (QuotientLocalization P η)) = η.map (Ideal.Quotient.mk P) :=
    Localization.AtPrime.under_maximalIdeal
  exact Eq.to_iff (congrArg (fun I => Ideal.Quotient.mk P x ∈ I) e1)
theorem loc_desc (hPη : P ≤ η) (O : Type) [CommRing O] [Algebra O A] (c f : A) (v : QuotientLocalization P η)
    (h : eD P η O f = eD P η O c * v) : ∃ s ∉ η, s * f ∈ Ideal.span {c} ⊔ P := by
  have hinj : Function.Injective (algebraMap (A ⧸ P) (QuotientLocalization P η)) :=
    IsLocalization.injective _ (η.map (Ideal.Quotient.mk P)).primeCompl_le_nonZeroDivisors
  obtain ⟨⟨x, t⟩, hx⟩ := IsLocalization.surj (η.map (Ideal.Quotient.mk P)).primeCompl v
  simp only at hx
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨t', ht'⟩ := Ideal.Quotient.mk_surjective (t : A ⧸ P)
  have hs : t' ∉ η := fun hm => t.2 (by rw [← ht']; exact Ideal.mem_map_of_mem _ hm)
  refine ⟨t', hs, ?_⟩
  have h2 : Ideal.Quotient.mk P (t' * f - c * x') = 0 := by
    apply hinj
    rw [toQuotientLocalization_apply, toQuotientLocalization_apply] at h
    rw [map_zero, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, h, ht', ← hx]
    ring
  have h3 := Ideal.Quotient.eq_zero_iff_mem.1 h2
  have e6 : t' * f = x' * c + (t' * f - c * x') := by ring
  rw [e6]
  exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))
    (Ideal.mem_sup_right h3)
end
theorem colon_fg {A : Type} [CommRing A] [IsNoetherianRing A] (η J : Ideal A) [η.IsPrime]
    (h : ∀ f ∈ η, ∃ s ∉ η, s * f ∈ J) : ∃ s ∉ η, ∀ f ∈ η, s * f ∈ J := by
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian η : η.FG)
  have h1 : ∀ T : Finset A, (∀ x ∈ T, x ∈ η) → ∃ s ∉ η, ∀ f ∈ T, s * f ∈ J := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨1, (Ideal.ne_top_iff_one η).1 Ideal.IsPrime.ne_top', by simp⟩
    | insert x T _ ih =>
      intro hT
      obtain ⟨s, hs, h2⟩ := ih fun y hy => hT y (Finset.mem_insert_of_mem hy)
      obtain ⟨t, ht, h3⟩ := h x (hT x (Finset.mem_insert_self _ _))
      refine ⟨s * t, fun hm => (Ideal.IsPrime.mem_or_mem inferInstance hm).elim hs ht, fun y hy => ?_⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ h3
      · rw [mul_comm s, mul_assoc]; exact Ideal.mul_mem_left _ _ (h2 y hy)
  obtain ⟨s, hs, h2⟩ := h1 S fun x hx => hS ▸ Ideal.subset_span hx
  refine ⟨s, hs, fun f hf => ?_⟩
  rw [← hS] at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact h2 x hx
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx =>
    rw [smul_eq_mul, mul_left_comm]; exact Ideal.mul_mem_left _ _ hx
end TameTaylorWilesSystems.TameRingJordanTypes
end
section

open Matrix IsLocalRing LocalLiftingRing LocalLiftingRing.A CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

set_option synthInstance.maxHeartbeats 200000

namespace TameTaylorWilesSystems.TameRingJordanTypes
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q a : ℕ} {z : OE E}
variable (μ : Sh a) (Φ₀ : Matrix (Fin a) (Fin a) (OE E))
  (h : Φ₀ * μ.M (fun _ => 1) = μ.M (fun _ => 1) ^ q * Φ₀)

theorem sec_G {O A : Type} [CommRing O] [CommRing A] [Algebra O A] (P η : Ideal A) [P.IsPrime] [η.IsPrime]
    (hPη : P ≤ η) (c : O) (f : A)
    (hyp : ∀ (D : Type) [CommRing D] [IsDomain D] [IsLocalRing D] [Algebra O D] (e : A →ₐ[O] D),
      P ≤ RingHom.ker e → (∀ x, residue D (e x) = 0 ↔ x ∈ η) → ∃ v, e f = algebraMap O D c * v) :
    ∃ s ∉ η, s * f ∈ Ideal.span {algebraMap O A c} ⊔ P := by
  have hp : (η.map (Ideal.Quotient.mk P)).IsPrime := Ideal.map_isPrime_of_surjective
    Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hPη)
  obtain ⟨v, hv⟩ := hyp (QuotientLocalization P η) (eD P η O) (fun x hx => by
    rw [RingHom.mem_ker, toQuotientLocalization_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]) (residue_eD_eq_zero_iff hPη O)
  exact loc_desc hPη O (algebraMap O _ c) f v (by rw [hv, AlgHom.commutes])

theorem sec_A (ha : a < l) (hq : q ≡ 1 [MOD l]) (hΦ : IsUnit Φ₀.det) {ϖ : OE E}
    (hϖ : maximalIdeal (OE E) = Ideal.span {ϖ}) (P η : Ideal (TameRelationRing q z a)) [P.IsPrime] [η.IsPrime]
    (hP : P = RingHom.ker (psi q z μ (fun _ => 1) Φ₀ h)) (hη : η = RingHom.ker (th' μ ha hq (z := z)))
    (hPη : P ≤ η) {F₀ : Type} [Field F₀] (ev₀ : TameRelationRing q z a →+* F₀) (hk : RingHom.ker ev₀ = η)
    (hr : ∀ m, (((aσ q z a - 1) ^ m).map ev₀).rank = μ.r m) {f : TameRelationRing q z a} (hf : f ∈ η) :
    ∃ s ∉ η, s * f ∈ Ideal.span {algebraMap (OE E) (TameRelationRing q z a) ϖ} ⊔ P := by
  refine sec_G P η hPη ϖ f fun D _ _ _ _ e hPe hres => ?_
  have hk' : RingHom.ker ev₀ = RingHom.ker ((residue D).comp (e : TameRelationRing q z a →+* D)) := by
    rw [hk]; ext x
    rw [RingHom.mem_ker]
    exact (hres x).symm
  exact sec_D μ Φ₀ h ha hq hΦ hϖ e (hP ▸ hPe) ev₀ hk' hr (hη ▸ hf)

variable {R : CompleteNoetherianLocalAlgebra E} {Φ σ : Matrix (Fin a) (Fin a) R.R} (hU : IsUniversalTameLiftingPair q z R Φ σ)
theorem sig_map : (aσ q z a - 1).map (phi hU) = σ - 1 := by
  have := sub_map (phi hU : TameRelationRing q z a →+* R.R) (aσ q z a)
  rw [show (aσ q z a).map (phi hU : TameRelationRing q z a →+* R.R) = σ from (phi_spec hU).2] at this
  exact this
theorem sig_map' {K : Type} [CommRing K] (f : R.R →+* K) :
    (aσ q z a - 1).map (f.comp (phi hU : TameRelationRing q z a →+* R.R)) = (σ - 1).map f := by
  rw [← sig_map hU, Matrix.map_map]; rfl
theorem cj_of_le_of_minors_mem (𝔮 Q : Ideal R.R) [𝔮.IsPrime] [Q.IsPrime] (hle : Q ≤ 𝔮) (hty : IsConjugateToJordanModel μ ((σ - 1).map (rq 𝔮)))
    (hm : ∀ j (f g : Fin (μ.r j + 1) → Fin a), (((σ - 1) ^ j).submatrix f g).det ∈ Q) :
    IsConjugateToJordanModel μ ((σ - 1).map (rq Q)) := by
  refine conj_jordan_of_rank_pow_eq μ _ fun m => ?_
  have e1 := matrix_map_pow₂ (rq Q : R.R →+* FractionRing (R.R ⧸ Q)) (σ - 1) m
  have e2 := matrix_map_pow₂ (rq 𝔮 : R.R →+* FractionRing (R.R ⧸ 𝔮)) (σ - 1) m
  have r2 := hty.rank m
  refine le_antisymm ?_ ?_
  · refine (rkLe_iff _).1 fun f g => ?_
    have e3 : ((σ - 1).map (rq Q)) ^ m = ((σ - 1) ^ m).map (rq Q : R.R →+* FractionRing (R.R ⧸ Q)) := e1
    rw [e3, det_map]
    have : (((σ - 1) ^ m).submatrix f g).det ∈ RingHom.ker (rq Q) := by rw [ker_residueMap_eq_prime]; exact hm m f g
    exact this
  · have e4 : ((σ - 1).map (rq 𝔮)) ^ m = ((σ - 1) ^ m).map (rq 𝔮 : R.R →+* FractionRing (R.R ⧸ 𝔮)) := e2
    have e3 : ((σ - 1).map (rq Q)) ^ m = ((σ - 1) ^ m).map (rq Q : R.R →+* FractionRing (R.R ⧸ Q)) := e1
    rw [e4] at r2
    rw [e3, ← r2]
    refine rank_mono _ _ (fun x hx => ?_) _
    have h1 : x ∈ RingHom.ker (rq Q) := hx
    rw [ker_residueMap_eq_prime] at h1
    have h2 : x ∈ RingHom.ker (rq 𝔮) := by rw [ker_residueMap_eq_prime]; exact hle h1
    exact h2
theorem P_le (hΦ : IsUnit Φ₀.det) (Q : Ideal R.R) [Q.IsPrime] (hty : IsConjugateToJordanModel μ ((σ - 1).map (rq Q))) :
    RingHom.ker (psi q z μ (fun _ => 1) Φ₀ h) ≤ Q.comap (phi hU) := by
  obtain ⟨g, hg, hgJ⟩ := hty
  let T := FractionRing (R.R ⧸ Q)
  have hσ := mul_eq_mul_model_of_sub_one μ (aσ q z a) (((rq Q : R.R →+* T)).comp (phi hU : TameRelationRing q z a →+* R.R)) g
    (by rw [sig_map']; exact hgJ)
  obtain ⟨κ, hκ⟩ := psi_fac (q := q) (z := z) μ (fun _ => (1 : OE E)) Φ₀ h (algebraMap (OE E) T) (fun _ => rfl)
    (fun _ => map_one _) (by
      have := hΦ.map (algebraMap (OE E) T)
      rw [RingHom.map_det] at this
      exact this) ((rq Q).comp (phi hU)) g ((isUnit_iff_isUnit_det _).1 hg) hσ
  intro x hx
  have h1 : rq Q (phi hU x) = 0 := by
    have := congrArg (fun F => F x) hκ
    simp only [AlgHom.comp_apply] at this
    rw [← this, RingHom.mem_ker.1 hx, map_zero]
  rw [Ideal.mem_comap, ← ker_residueMap_eq_prime Q]
  exact h1
end TameTaylorWilesSystems.TameRingJordanTypes
end
