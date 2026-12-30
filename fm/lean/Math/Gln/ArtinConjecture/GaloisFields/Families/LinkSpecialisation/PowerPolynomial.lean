import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Slopes.PowersInOpenSubgroup
import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.GermHypotheses

set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial
noncomputable section
namespace ArtinGaloisProofs.IntegralLiftHeckePoint

def PowerElementarySymmetric (n f j : ℕ) : MvPolynomial (Fin n) ℤ := MvPolynomial.bind₁ (fun i => MvPolynomial.X i ^ f) (MvPolynomial.esymm (Fin n) ℤ j)

theorem isSymmetric_SP (n f j : ℕ) : (PowerElementarySymmetric n f j).IsSymmetric := by
  intro e
  unfold PowerElementarySymmetric
  rw [MvPolynomial.rename_bind₁]
  have : (fun i => MvPolynomial.rename e (MvPolynomial.X i ^ f : MvPolynomial (Fin n) ℤ)) =
      (fun i => MvPolynomial.X i ^ f) ∘ e := by
    funext i; simp
  rw [this, ← MvPolynomial.bind₁_rename, MvPolynomial.esymm_isSymmetric]

theorem exists_T (n f j : ℕ) : ∃ T : MvPolynomial (Fin n) ℤ,
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)) T = PowerElementarySymmetric n f j := by
  obtain ⟨T, hT⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℤ) (n := n) (by simp)
    ⟨PowerElementarySymmetric n f j, isSymmetric_SP n f j⟩
  refine ⟨T, ?_⟩
  rw [← MvPolynomial.esymmAlgHom_apply, hT]

def ElementarySymmetricExpression (n f j : ℕ) : MvPolynomial (Fin n) ℤ := (exists_T n f j).choose

theorem aeval_esymm_elementarySymmetricExpression (n f j : ℕ) :
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i + 1)) (ElementarySymmetricExpression n f j) = PowerElementarySymmetric n f j :=
  (exists_T n f j).choose_spec

def Phi (n f k : ℕ) : MvPolynomial (Fin n) ℤ :=
  if k ≤ n then MvPolynomial.C ((-1) ^ (n - k)) * MvPolynomial.bind₁
    (fun i : Fin n => MvPolynomial.C ((-1) ^ (i.1 + 1)) * MvPolynomial.X (⟨n - (i.1 + 1), by omega⟩ : Fin n))
    (ElementarySymmetricExpression n f (n - k)) else 0

theorem charpoly_eq_prod_roots' {K : Type} [Field K] [IsAlgClosed K] {d : ℕ} (A : Matrix (Fin d) (Fin d) K) :
    A.charpoly = (A.charpoly.roots.map fun a => X - C a).prod :=
  (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic

theorem card_roots_charpoly {K : Type} [Field K] [IsAlgClosed K] {d : ℕ} (A : Matrix (Fin d) (Fin d) K) :
    Multiset.card A.charpoly.roots = d := by
  rw [← (IsAlgClosed.splits A.charpoly).natDegree_eq_card_roots, A.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem exists_enum {K : Type} {d : ℕ} (s : Multiset K) (hs : Multiset.card s = d) :
    ∃ l : Fin d → K, Finset.univ.val.map l = s := by
  have hl : s.toList.length = d := by rw [Multiset.length_toList, hs]
  refine ⟨fun i => s.toList.get (Fin.cast hl.symm i), ?_⟩
  rw [Fin.univ_val_map]
  have : List.ofFn (fun i => s.toList.get (Fin.cast hl.symm i)) = s.toList := by
    apply List.ext_get <;> simp [hl]
  rw [this, Multiset.coe_toList]

theorem coeff_pow_alg {Ω : Type} [Field Ω] [IsAlgClosed Ω] {n : ℕ} (W : Matrix (Fin n) (Fin n) Ω) (f k : ℕ) :
    ((W ^ f).charpoly).coeff k =
      MvPolynomial.eval₂ (Int.castRingHom Ω) (fun i : Fin n => W.charpoly.coeff i) (Phi n f k) := by
  set s := W.charpoly.roots with hs_def
  have hc : Multiset.card s = n := card_roots_charpoly W
  have hW : W.charpoly = (s.map fun a => X - C a).prod := charpoly_eq_prod_roots' W
  have hWf : (W ^ f).charpoly = ((s.map (· ^ f)).map fun a => X - C a).prod := by
    rw [charpoly_eq_prod_roots' (W ^ f), ArtinGaloisProofs.SlopeUniqueness.roots_pow]
  obtain ⟨l, hl⟩ := exists_enum s hc
  have hint : ∀ {R : Type} [CommRing R], algebraMap ℤ R = Int.castRingHom R := fun {R} _ => RingHom.ext_int _ _
  have hes : ∀ m, (MvPolynomial.aeval l) (MvPolynomial.esymm (Fin n) ℤ m) = s.esymm m := fun m => by
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hl]
  have hvieta : ∀ i : Fin n, s.esymm (i.1 + 1) = (-1) ^ (i.1 + 1) * W.charpoly.coeff (n - (i.1 + 1)) := fun i => by
    have h1 : n - (i.1 + 1) ≤ Multiset.card s := by omega
    rw [hW, Multiset.prod_X_sub_C_coeff s h1, hc]
    have h2 : n - (n - (i.1 + 1)) = i.1 + 1 := by omega
    rw [h2, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  by_cases hk : k ≤ n
  · have hk' : k ≤ Multiset.card (s.map (· ^ f)) := by rw [Multiset.card_map, hc]; exact hk
    rw [hWf, Multiset.prod_X_sub_C_coeff _ hk', Multiset.card_map, hc, Phi, if_pos hk]
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
    congr 1
    · simp
    ·
      have e1 : (s.map (· ^ f)).esymm (n - k) = MvPolynomial.aeval l (PowerElementarySymmetric n f (n - k)) := by
        rw [PowerElementarySymmetric, MvPolynomial.aeval_bind₁]
        simp only [map_pow, MvPolynomial.aeval_X]
        rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ← hl, Multiset.map_map]
        rfl
      rw [e1, ← aeval_esymm_elementarySymmetricExpression n f (n - k)]
      rw [show (MvPolynomial.aeval fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.1 + 1)) (ElementarySymmetricExpression n f (n - k)) =
        MvPolynomial.bind₁ (fun i : Fin n => MvPolynomial.esymm (Fin n) ℤ (i.1 + 1)) (ElementarySymmetricExpression n f (n - k)) from rfl,
        MvPolynomial.aeval_bind₁]
      simp only [hes]
      rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.aeval_def, hint,
        ← MvPolynomial.coe_eval₂Hom]
      congr 2
      funext i
      rw [hvieta]
      simp
  · push Not at hk
    rw [Phi, if_neg (by omega), MvPolynomial.eval₂_zero]
    apply coeff_eq_zero_of_natDegree_lt
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; exact hk

theorem coeff_pow (A : Type) [CommRing A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (f k : ℕ) :
    ((M ^ f).charpoly).coeff k =
      MvPolynomial.eval₂ (Int.castRingHom A) (fun i : Fin n => M.charpoly.coeff i) (Phi n f k) := by
  let R := MvPolynomial (Fin n × Fin n) ℤ
  let U : Matrix (Fin n) (Fin n) R := Matrix.mvPolynomialX (Fin n) (Fin n) ℤ
  let ι : R →+* AlgebraicClosure (FractionRing R) :=
    (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).comp (algebraMap R (FractionRing R))
  have hι : Function.Injective ι :=
    (algebraMap (FractionRing R) (AlgebraicClosure (FractionRing R))).injective.comp
      (IsFractionRing.injective R (FractionRing R))
  have hU : ((U ^ f).charpoly).coeff k =
      MvPolynomial.eval₂ (Int.castRingHom R) (fun i : Fin n => U.charpoly.coeff i) (Phi n f k) := by
    apply hι
    have h1 := coeff_pow_alg (U.map ι) f k
    rw [← Matrix.map_pow, Matrix.charpoly_map, coeff_map, Matrix.charpoly_map] at h1
    rw [h1, MvPolynomial.eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext i; simp only [coeff_map, Function.comp_apply]
  let ev : R →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) (fun q : Fin n × Fin n => M q.1 q.2)
  have hM : U.map ev = M := Matrix.mvPolynomialX_map_eval₂ _ M
  rw [← hM, ← Matrix.map_pow, Matrix.charpoly_map, coeff_map, hU, Matrix.charpoly_map]
  change ev (MvPolynomial.eval₂ _ _ _) = _
  rw [MvPolynomial.eval₂_comp_left]
  congr 1
  · exact RingHom.ext_int _ _
  · funext i; simp only [coeff_map, Function.comp_apply]

theorem charpoly_pow_eq_ring {A : Type} [CommRing A] {n : ℕ} (M N : Matrix (Fin n) (Fin n) A)
    (h : M.charpoly = N.charpoly) (f : ℕ) : (M ^ f).charpoly = (N ^ f).charpoly := by
  ext k
  rw [coeff_pow, coeff_pow, h]

theorem exists_matrix_charpoly {R : Type} [CommRing R] (g : R[X]) (hg : g.Monic) :
    ∃ (d : ℕ) (M : Matrix (Fin d) (Fin d) R), M.charpoly = g := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨0, 0, Subsingleton.elim _ _⟩
  let pb := AdjoinRoot.powerBasis' hg
  refine ⟨pb.dim, Algebra.leftMulMatrix pb.basis pb.gen, ?_⟩
  rw [charpoly_leftMulMatrix]
  have hq : (minpoly R pb.gen).Monic := minpoly.monic pb.isIntegral_gen
  have hqd : (minpoly R pb.gen).natDegree = g.natDegree := by
    rw [← charpoly_leftMulMatrix pb, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rfl
  have h0 : AdjoinRoot.mk g (minpoly R pb.gen - g) = 0 := by
    rw [map_sub, AdjoinRoot.mk_self, sub_zero, ← AdjoinRoot.aeval_eq, ← AdjoinRoot.powerBasis'_gen hg]
    exact minpoly.aeval R pb.gen
  obtain ⟨c, hc⟩ := AdjoinRoot.mk_eq_zero.mp h0
  by_contra hne
  have hne' : minpoly R pb.gen - g ≠ 0 := sub_ne_zero.mpr hne
  have hlt : (minpoly R pb.gen - g).degree < g.degree := by
    have hdeg : (minpoly R pb.gen).degree = g.degree := by
      rw [degree_eq_natDegree hq.ne_zero, degree_eq_natDegree hg.ne_zero, hqd]
    rw [← hdeg]
    exact degree_sub_lt_left hdeg hq.ne_zero (by rw [hq.leadingCoeff, hg.leadingCoeff])
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [mul_zero] at hc; exact hne' hc
  have : g.degree ≤ (minpoly R pb.gen - g).degree := by
    rw [hc, mul_comm, hg.degree_mul]
    have : (0 : WithBot ℕ) ≤ c.degree := by
      rw [degree_eq_natDegree hc0]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    calc g.degree = 0 + g.degree := (zero_add _).symm
      _ ≤ c.degree + g.degree := add_le_add_left this _
  exact absurd hlt (not_lt.mpr this)

theorem powerRootRelation_trans_commRing {A : Type} [CommRing A] {a b : ℕ} {H H' G : A[X]}
    (h1 : ArtinGalois.BImp.IsRootPowerPolynomial a H H') (h2 : ArtinGalois.BImp.IsRootPowerPolynomial b H' G) : ArtinGalois.BImp.IsRootPowerPolynomial (a * b) H G := by
  obtain ⟨n, M, hM1, hM2⟩ := h1
  obtain ⟨m, N, hN1, hN2⟩ := h2
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact ⟨n, M, hM1, Subsingleton.elim _ _⟩
  have hnm : n = m := by
    have := congrArg natDegree (hM2.trans hN1.symm)
    simpa [Matrix.charpoly_natDegree_eq_dim] using this
  subst hnm
  exact ⟨n, M, hM1, by rw [pow_mul, charpoly_pow_eq_ring (M ^ a) N (hM2.trans hN1.symm) b, hN2]⟩

def PwP {A : Type} [CommRing A] (n f : ℕ) (H : A[X]) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C (MvPolynomial.eval₂ (Int.castRingHom A) (fun i : Fin n => H.coeff i) (Phi n f k)) * X ^ k

theorem charpoly_pow_eq_powerPolynomial {A : Type} [CommRing A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (f : ℕ) :
    (M ^ f).charpoly = PwP n f M.charpoly := by
  ext k
  rw [PwP, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq, coeff_pow]
  split_ifs with hk
  · rfl
  · have : ¬ k ≤ n := by simp at hk; omega
    rw [Phi, if_neg this, MvPolynomial.eval₂_zero]

theorem powerPolynomial_map {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (n f : ℕ) (H : A[X]) :
    (PwP n f H).map φ = PwP n f (H.map φ) := by
  rw [PwP, PwP, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, MvPolynomial.eval₂_comp_left]
  congr 3
  · exact RingHom.ext_int _ _
  · funext i; simp [coeff_map]

end ArtinGaloisProofs.IntegralLiftHeckePoint
