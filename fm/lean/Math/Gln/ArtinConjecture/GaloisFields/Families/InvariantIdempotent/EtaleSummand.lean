import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.OrbitProduct
import Gln.ArtinConjecture.GaloisFields.Families.InvariantIdempotent.IdempotentPolynomial
set_option autoImplicit false
open Matrix
noncomputable section
namespace ArtinGaloisProofs.IdempotentChainMapExistence
open ArtinGalois.Fam
open DworkFamily.St (AbsGaloisRat)

section fin
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

theorem intoGE_map {A A' K : Type} [CommRing A] [CommRing A'] [Field K] {σ : bS D c →+* A} {C : Cx D c H}
    {r : ℕ → ℕ} (f : A →+* A') (ρ0 : A →+* K) (ρ : A' →+* K) (hρ : ρ.comp f = ρ0) (y : bT D c →+* K)
    (T : ∀ i, Matrix (Fin (r i)) (Fin (r i)) A) (h : IntoGE C σ r y ρ0 T) :
    IntoGE C (f.comp σ) r y ρ (fun i => (T i).map f) := by
  have hm : ∀ {p q : ℕ} (M : Matrix (Fin p) (Fin q) A), (M.map f).map ρ = M.map ρ0 := by
    intro p q M; ext a b; simp [← hρ]
  have hdR : ∀ i, C.baseChangedDifferential (f.comp σ) r i = (C.baseChangedDifferential σ r i).map f := fun i => specializedMatrix_comp_eq_map σ f _ _ _
  have htR : ∀ t i, C.tR (f.comp σ) r t i = (C.tR σ r t i).map f := fun t i => specializedMatrix_comp_eq_map σ f _ _ _
  have hZ : ∀ i, C.BaseChangeCycles₂ (f.comp σ) r ρ i = C.BaseChangeCycles₂ σ r ρ0 i := by
    intro i; unfold Cx.BaseChangeCycles₂; rw [hdR, hm]
  have hB : ∀ i, C.BaseChangedBoundaries₃ (f.comp σ) r ρ i = C.BaseChangedBoundaries₃ σ r ρ0 i := by
    intro i; cases i with
    | zero => rfl
    | succ i => simp only [Cx.BaseChangedBoundaries₃]; rw [hdR, hm]
  have hG : ∀ i, C.GeneralizedEigenCycles (f.comp σ) r y ρ i = C.GeneralizedEigenCycles σ r y ρ0 i := by
    intro i; unfold Cx.GeneralizedEigenCycles; simp only [hZ, hB, htR, hm]
  intro i x hx
  show ((T i).map f).map ρ *ᵥ x ∈ C.GeneralizedEigenCycles (f.comp σ) r y ρ i
  rw [hm, hG]; rw [hZ] at hx; exact h i x hx

theorem main (hLG : GaloisActsOnHeckeAlgebra) (hP : PatternMatrixRingHom) (hL : CoprimeFactorizationEtaleLift) {C : Cx D c H}
    (hyp : C.FamilyComplexHypotheses) {A : Type} [CommRing A] {σ : bS D c →+* A} {r : ℕ → ℕ} {K : Type} [Field K] (ρ0 : A →+* K)
    (y : bT D c →+* K) (hfrac : ∀ z : K, ∃ a b : A, ρ0 b ≠ 0 ∧ z * ρ0 b = ρ0 a)
    (hy : y.comp (levelwiseAlgebraMap D c) = ρ0.comp σ) (hpat : C.HasRankPattern σ r) :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (ρ : A' →+* K),
      ρ.comp (algebraMap A A') = ρ0 ∧
    ∃ (e : List (bT D c × A')) (Ep : ∀ i, Matrix (Fin (r i)) (Fin (r i)) A'),
      C.IsIdempotentChainMapData ((algebraMap A A').comp σ) r ρ y e Ep := by
  classical
  have hA : (1 : A) ≠ 0 := fun h => by have := congrArg ρ0 h; simp at this
  obtain ⟨m, hm0⟩ := C.bnd
  have hm : ∀ i, m < i → r i = 0 := by
    intro i hi
    by_contra hne
    have hempty : {n | ∀ j, C.rk n j = r j} = (∅ : Set ℕ) := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h; exact hne ((h i).symm.trans (hm0 n i hi))
    have h0 : levelIndicator (D := D) (c := c) (∅ : Set ℕ) = 0 := by
      unfold levelIndicator
      funext n
      simp only [Set.mem_empty_iff_false, if_false, dite_false, ite_false]
      rfl
    have := hpat
    unfold Cx.HasRankPattern at this
    rw [hempty, h0, map_zero] at this
    exact hA this.symm
  obtain ⟨t0, b, hb, hyt0, hge0⟩ := t0_exists hP hpat ⟨m, hm⟩ ρ0 hfrac y
  obtain ⟨t, cc, hcc, hyt, hget, hinvt⟩ : ∃ (t : List (bT D c × A)) (cc : A), ρ0 cc ≠ 0 ∧ yE ρ0 y t = ρ0 cc ∧
      IntoGE C σ r y ρ0 (C.opE σ r t) ∧
      ((∀ γ, GalK D γ → InvAt γ y) → ∀ (R' : Type) [CommRing R'] (f : A →+* R'), C.HasRankPattern (f.comp σ) r →
        ∀ γ, GalK D γ → ChainHomotopic (C.baseChangedDifferential (f.comp σ) r)
          (fun i => C.gR (f.comp σ) r γ i * C.opE (f.comp σ) r (mapListCoefficients f t) i)
          (fun i => C.opE (f.comp σ) r (mapListCoefficients f t) i * C.gR (f.comp σ) r γ i)) := by
    by_cases hinv : ∀ γ, GalK D γ → InvAt γ y
    · refine ⟨tOne hLG t0, b ^ (galoisActionClasses hLG D c).toList.length, ?_, ?_, ?_, ?_⟩
      · rw [map_pow]; exact pow_ne_zero _ hb
      · rw [yE_tOne_eq_pow hLG ρ0 y hinv, hyt0, map_pow]
      · obtain ⟨Y, hY, hh⟩ := tOne_split hLG hP hpat hyp t0
        exact intoGE_of_chainHomotopic_mul y hP hpat ρ0 hge0 hY hh
      · intro _ R' _ f hpat' γ hγ
        have e : mapListCoefficients f (tOne hLG t0) = tOne hLG (mapListCoefficients f t0) := by
          unfold tOne
          rw [mapListCoefficients_prodL, List.map_map]
          congr 1
          apply List.map_congr_left
          intro κ _
          simp [lK, mapListCoefficients_conjugateList]
        rw [e]; exact tOne_inv hLG hP hpat' hyp (mapListCoefficients f t0) hγ
    · exact ⟨t0, b, hb, hyt0, hge0, fun h => absurd h hinv⟩
  let P : Polynomial A := Polynomial.X * (Polynomial.X - Polynomial.C cc) *
    ∏ i ∈ Finset.range (m + 1), (C.opE σ r t i).charpoly
  have hPm : P.Monic := ((Polynomial.monic_X).mul (Polynomial.monic_X_sub_C cc)).mul
    (Polynomial.monic_prod_of_monic _ _ fun i _ => Matrix.charpoly_monic _)
  have hdiv : Polynomial.X * (Polynomial.X - Polynomial.C cc) ∣ P := dvd_mul_right _ _
  obtain ⟨A', _, _, _, ρ, hρ, E, W, hEW, hE0, hE1⟩ := poly_idem hL ρ0 P hPm cc hcc hdiv
  have hpat' : C.HasRankPattern ((algebraMap A A').comp σ) r := by
    unfold Cx.HasRankPattern at hpat ⊢; rw [RingHom.comp_apply, hpat, map_one]
  have hT' : C.opE ((algebraMap A A').comp σ) r (mapListCoefficients (algebraMap A A') t) =
      fun i => (C.opE σ r t i).map (algebraMap A A') := opE_map (algebraMap A A') t
  have hT'c : IsChain (C.baseChangedDifferential ((algebraMap A A').comp σ) r) (C.opE ((algebraMap A A').comp σ) r (mapListCoefficients (algebraMap A A') t)) :=
    isChain_opE hP hpat' _
  refine ⟨A', inferInstance, inferInstance, inferInstance, ρ, hρ, listPolynomialEval E (mapListCoefficients (algebraMap A A') t) (E.natDegree + 1),
    fun i => Polynomial.aeval (C.opE ((algebraMap A A').comp σ) r (mapListCoefficients (algebraMap A A') t) i) E, ?_⟩
  unfold Cx.IsIdempotentChainMapData
  refine ⟨hpat', ?_, ?_, chain_aeval _ hT'c E, ?_, chainHomotopic_comm_imp _ (opE_listPolynomialEval_homotopic_aeval hP hpat' E _), ?_, ?_, ?_, ?_⟩
  · rw [hy, ← RingHom.comp_assoc, hρ]
  · show yE ρ y (listPolynomialEval E (mapListCoefficients (algebraMap A A') t) (E.natDegree + 1)) = 1
    rw [yE_polyL_eq_eval, yE_mapC_eq_comp, hρ, hyt]; exact hE1
  · intro i
    have hz : Polynomial.aeval (C.opE ((algebraMap A A').comp σ) r (mapListCoefficients (algebraMap A A') t) i)
        (P.map (algebraMap A A')) = 0 := by
      by_cases hi : i ≤ m
      · have hd : (C.opE ((algebraMap A A').comp σ) r (mapListCoefficients (algebraMap A A') t) i).charpoly ∣ P.map (algebraMap A A') := by
          rw [hT']
          show ((C.opE σ r t i).map (algebraMap A A')).charpoly ∣ _
          rw [Matrix.charpoly_map]
          apply Polynomial.map_dvd
          exact Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 (by omega))) _
        obtain ⟨w, hw⟩ := hd
        rw [hw, map_mul, Matrix.aeval_self_charpoly, zero_mul]
      · have hr : r i = 0 := hm i (by omega)
        ext a b'; exact absurd a.2 (by omega)
    have h2 : Polynomial.aeval (C.opE ((algebraMap A A').comp σ) r (mapListCoefficients (algebraMap A A') t) i) E *
        Polynomial.aeval (C.opE ((algebraMap A A').comp σ) r (mapListCoefficients (algebraMap A A') t) i) E -
        Polynomial.aeval (C.opE ((algebraMap A A').comp σ) r (mapListCoefficients (algebraMap A A') t) i) E = 0 := by
      rw [← map_mul, ← map_sub, hEW, map_mul, hz, zero_mul]
    exact sub_eq_zero.1 h2
  · intro s
    exact comm_aeval _ hT'c (tR_chain hP hpat' s)
      (opE_comm_homotopic_of_comm_tR hP hpat' (C.tR _ r s) (fun t'' => tR_comm hP hpat' t'' s) _) E
  · intro h
    exact comm_aeval _ hT'c (isChain_hR₂ hP hpat' h)
      (opE_comm_homotopic_of_comm_tR hP hpat' (C.hR _ r h) (fun t'' => chainHomotopic_tR_mul_hR_comm hP hpat' h t'') _) E
  · intro hinv γ hγ
    exact comm_aeval _ hT'c (isChain_gR hP hpat' γ) (chainHomotopic_comm_imp _ (hinvt hinv A' (algebraMap A A') hpat' γ hγ)) E
  · have hge : IntoGE C ((algebraMap A A').comp σ) r y ρ (C.opE ((algebraMap A A').comp σ) r (mapListCoefficients (algebraMap A A') t)) := by
      rw [hT']; exact intoGE_map (algebraMap A A') ρ0 ρ hρ y _ hget
    have hE0' : ρ (E.coeff 0) = 0 := by
      rw [← Polynomial.coeff_map, Polynomial.coeff_zero_eq_eval_zero]; exact hE0
    exact intoGE_poly y hP hpat' ρ hT'c hge E hE0'

end fin
end ArtinGaloisProofs.IdempotentChainMapExistence
