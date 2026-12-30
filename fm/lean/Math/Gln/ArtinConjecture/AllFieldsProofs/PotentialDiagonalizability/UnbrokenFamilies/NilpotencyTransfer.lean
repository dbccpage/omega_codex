import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenFamilies.GenericSpecialFibre
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenFamilies.Minors
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.NilpotencyTransferInFamily
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {S : Subring (Fl p)}

def ev (s : S) : Polynomial S →+* Fl p := S.subtype.comp (Polynomial.evalRingHom s)

theorem nil_iff {R : Type} [CommRing R] [IsDomain R] {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι R) :
    IsNilpotent M ↔ M.charpoly = Polynomial.X ^ Fintype.card ι := by
  constructor
  · intro h
    have := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
    exact sub_eq_zero.1 (this.eq_zero)
  · intro h
    refine ⟨Fintype.card ι, ?_⟩
    have := Matrix.aeval_self_charpoly M
    rwa [h, map_pow, Polynomial.aeval_X] at this

theorem nil_map {A B : Type} [CommRing A] [CommRing B] {ι : Type} [Fintype ι] [DecidableEq ι] (j : A →+* B)
    (hj : Function.Injective j) (M : Matrix ι ι A) : IsNilpotent (M.map j) ↔ IsNilpotent M := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, Matrix.map_injective hj ?_⟩
    simp only
    rw [Matrix.map_pow, hk, Matrix.map_zero _ (map_zero j)]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← Matrix.map_pow, hk, Matrix.map_zero _ (map_zero j)]⟩

theorem frob_ev (φ : S →+* S) (hφ : ∀ y : S, ((φ y : S) : Fl p) = frobenius (Fl p) p (y : Fl p)) (k : ℕ) (s : S)
    (hs : (φ ^ k) s = s) (P : Polynomial S) :
    (frobenius (Fl p) p)^[k] (ev s P) = ev s (P.map (φ ^ k)) := by
  simp only [ev, RingHom.comp_apply, Polynomial.coe_evalRingHom, Subring.coe_subtype, Polynomial.eval_map]
  rw [← hs, Polynomial.eval₂_hom, hs, SpecialFibreDVRData.iter_coe φ hφ]

theorem cyc_ev (φ : S →+* S) (hφ : ∀ y : S, ((φ y : S) : Fl p) = frobenius (Fl p) p (y : Fl p)) {E : PadicCoeffField p}
    {ι : Type} [Fintype ι] [DecidableEq ι] (Bf : SpecialFibreComponents E → Matrix ι ι (Polynomial S)) (ψ : SpecialFibreComponents E) (s : S)
    (hs : ∀ k, (φ ^ k) s = s) :
    cycProd (fun φ' => (Bf φ').map (ev s)) ψ =
      (((List.range (Function.minimalPeriod frobeniusInvComponent ψ)).map fun k =>
        (Bf (frobeniusInvComponent^[k] ψ)).map (Polynomial.map (φ ^ k))).prod).map (ev s) := by
  rw [cycProd]
  have := map_list_prod (RingHom.mapMatrix (ev s) : Matrix ι ι (Polynomial S) →+* Matrix ι ι (Fl p))
    ((List.range (Function.minimalPeriod frobeniusInvComponent ψ)).map fun k => (Bf (frobeniusInvComponent^[k] ψ)).map (Polynomial.map (φ ^ k)))
  rw [RingHom.mapMatrix_apply] at this
  rw [this, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
  ext a c
  simp only [Function.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact frob_ev φ hφ k s (hs k) _

theorem pi0_ev (D : SpecialFibreDVRData S) (s : R0 S) (hs : D.constantTermHom (s : S) = s) (P : Polynomial S) :
    pi0 p (ev (s : S) P) = ((((P.map D.constantTermHom).eval s : R0 S) : S) : Fl p) := by
  simp only [ev, RingHom.comp_apply, Polynomial.coe_evalRingHom, Subring.coe_subtype]
  rw [← D.coe_constantTermHom, ← Polynomial.eval₂_hom, hs, Polynomial.eval_map]

theorem nil_ends (D : SpecialFibreDVRData S) (φ : S →+* S) (hφ : ∀ y : S, ((φ y : S) : Fl p) = frobenius (Fl p) p (y : Fl p))
    {E : PadicCoeffField p} {ι : Type} [Fintype ι] [DecidableEq ι] (Bf : SpecialFibreComponents E → Matrix ι ι (Polynomial S)) (ψ : SpecialFibreComponents E)
    (hc : ((((List.range (Function.minimalPeriod frobeniusInvComponent ψ)).map fun k =>
        (Bf (frobeniusInvComponent^[k] ψ)).map (Polynomial.map (φ ^ k))).prod).map (Polynomial.mapRingHom D.constantTermHom)).charpoly.map
          (Polynomial.evalRingHom 0) =
        ((((List.range (Function.minimalPeriod frobeniusInvComponent ψ)).map fun k =>
        (Bf (frobeniusInvComponent^[k] ψ)).map (Polynomial.map (φ ^ k))).prod).map (Polynomial.mapRingHom D.constantTermHom)).charpoly.map
          (Polynomial.evalRingHom 1)) :
    IsNilpotent ((cycProd (fun φ' => (Bf φ').map (ev 0)) ψ).map (pi0 p)) ↔
      IsNilpotent ((cycProd (fun φ' => (Bf φ').map (ev 1)) ψ).map (pi0 p)) := by
  set C := ((List.range (Function.minimalPeriod frobeniusInvComponent ψ)).map fun k =>
        (Bf (frobeniusInvComponent^[k] ψ)).map (Polynomial.map (φ ^ k))).prod with hC
  have inj : Function.Injective (S.subtype.comp (R0 S).subtype) :=
    Subtype.val_injective.comp Subtype.val_injective
  have side : ∀ s : R0 S, D.constantTermHom (s : S) = s → (∀ k, (φ ^ k) (s : S) = s) →
      (IsNilpotent ((cycProd (fun φ' => (Bf φ').map (ev (s : S))) ψ).map (pi0 p)) ↔
        (C.map (Polynomial.mapRingHom D.constantTermHom)).charpoly.map (Polynomial.evalRingHom s) =
          Polynomial.X ^ Fintype.card ι) := by
    intro s hs hφs
    rw [cyc_ev φ hφ Bf ψ (s : S) hφs, ← hC]
    have e : (C.map (ev (s : S))).map (pi0 p) =
          ((C.map (Polynomial.mapRingHom D.constantTermHom)).map (Polynomial.evalRingHom s)).map (S.subtype.comp (R0 S).subtype) := by
      ext a c
      simp only [Matrix.map_apply, RingHom.comp_apply, Subring.coe_subtype, Polynomial.coe_mapRingHom,
          Polynomial.coe_evalRingHom]
      exact pi0_ev D s hs _
    rw [e, nil_map _ inj, nil_iff, Matrix.charpoly_map]
  rw [show (0 : S) = ((0 : R0 S) : S) from rfl, show (1 : S) = ((1 : R0 S) : S) from rfl,
    side 0 (map_zero _) (fun k => map_zero _), side 1 (map_one _) (fun k => map_one _), hc]

section stepk
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}

def cS (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (n i : ℕ) (ψ : SpecialFibreComponents E) : X.S :=
  ∏ τ, (⟨PadicHodge.red ψ (X.ξ τ), X.redS ψ _ (X.ξS τ)⟩ : X.S) ^ sLeast i (lamOfK n st τ)

theorem coe_cS (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (n i : ℕ) (ψ : SpecialFibreComponents E) :
    ((cS X st n i ψ : X.S) : Fl p) = ∏ τ, (PadicHodge.red ψ (X.ξ τ)) ^ sLeast i (lamOfK n st τ) := by
  simp [cS]

theorem red_ne (X : DistinguishedElementData 𝒦 E) (ψ : SpecialFibreComponents E) (τ : SgK 𝒦 E) : PadicHodge.red ψ (X.ξ τ) ≠ 0 := by
  by_cases h : ψ = X.j τ
  · subst h; exact (X.act τ).ne_zero_iff.2 X.u0
  · exact (X.inact τ ψ h).ne_zero

theorem coe_cS_ne (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (n i : ℕ) (ψ : SpecialFibreComponents E) :
    ((cS X st n i ψ : X.S) : Fl p) ≠ 0 := by
  rw [coe_cS]
  exact Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (red_ne X ψ τ)

theorem fam_int (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) {n : ℕ} (i : ℕ) (hi : i ≤ n)
    (H : (X.sf n st).Tp (Polynomial X.S)) (ψ : SpecialFibreComponents E) :
    ∃ B, minorsM i ((X.sf n st).familyFrobeniusMatrix H ψ) = Polynomial.C (cS X st n i ψ) • B := by
  obtain ⟨B, hB⟩ := exists_minorsM_tupleMatrix_eq_smul (n := n) i (fun k => (H ψ k).val)
    (fun k => Polynomial.C ((X.sf n st).d ψ k)) (fun k => (X.sf n st).a k)
  refine ⟨B, ?_⟩
  unfold PadicHodge.SpecialFibreDatum.familyFrobeniusMatrix
  rw [hB]
  congr 1
  simp only [← map_pow, ← map_prod]
  congr 1
  rw [cS, ← Finset.prod_fiberwise Finset.univ (fun k => (st k).1)]
  refine Finset.prod_congr rfl fun τ _ => ?_
  have e : ∀ k ∈ Finset.univ.filter (fun k => (st k).1 = τ),
      (X.sf n st).d ψ k ^ mm n i ((X.sf n st).a k) =
        (⟨PadicHodge.red ψ (X.ξ τ), X.redS ψ _ (X.ξS τ)⟩ : X.S) ^ mm n i (st k).2 := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    congr 1
    · apply Subtype.ext; simp [DistinguishedElementData.sf, hk]
  rw [Finset.prod_congr rfl e, Finset.prod_pow_eq_pow_sum]
  congr 1
  exact (sLeast_eq (fun k => (st k).1 = τ) (fun k => (st k).2) i hi).symm

theorem mat_end (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) {n : ℕ} (H : (X.sf n st).Tp (Polynomial X.S))
    (w : (X.sf n st).Tp X.S) (s : X.S) (hw : ∀ ψ k, (H ψ k).val.map (Polynomial.eval s) = (w ψ k).val)
    (ψ : SpecialFibreComponents E) : ((X.sf n st).mat w ψ).map X.S.subtype = ((X.sf n st).familyFrobeniusMatrix H ψ).map (ev s) := by
  unfold PadicHodge.SpecialFibreDatum.mat PadicHodge.SpecialFibreDatum.familyFrobeniusMatrix
  rw [tupleProduct_map, tupleProduct_map]
  congr 1
  · funext k
    rw [← hw ψ k, Matrix.map_map]
    rfl
  · funext k
    ext a c
    simp only [PadicHodge.Dm, Matrix.map_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [ev]

theorem minors_end (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) {n : ℕ} (i : ℕ)
    (H : (X.sf n st).Tp (Polynomial X.S)) (w : (X.sf n st).Tp X.S) (s : X.S)
    (hw : ∀ ψ k, (H ψ k).val.map (Polynomial.eval s) = (w ψ k).val) (ψ : SpecialFibreComponents E)
    (B : Matrix (SubsetOfCard n i) (SubsetOfCard n i) (Polynomial X.S))
    (hB : minorsM i ((X.sf n st).familyFrobeniusMatrix H ψ) = Polynomial.C (cS X st n i ψ) • B) :
    minorsM i (((X.sf n st).mat w ψ).map X.S.subtype) =
      (∏ τ, (PadicHodge.red ψ (X.ξ τ)) ^ sLeast i (lamOfK n st τ)) • B.map (ev s) := by
  rw [mat_end X st H w s hw ψ, minorsM_map, hB, SpecialFibreDVRData.map_smul_mat, ← coe_cS]
  simp [ev]

theorem smul_cancel {R : Type} [CommRing R] [IsDomain R] {ι : Type} {c : R} (hc : c ≠ 0) {A B : Matrix ι ι R}
    (h : c • A = c • B) : A = B := by
  ext a b
  have := congrFun (congrFun h a) b
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hc this
end stepk

section chain
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}

theorem φF_alg {V : Type} [CommRing V] [IsDomain V] {n N : ℕ} (T : SpecialFibreDatum V n N) (y : V) :
    T.φF (algebraMap V (FractionRing V) y) = algebraMap V _ (T.φ y) := by
  simp [SpecialFibreDatum.φF, IsFractionRing.map, IsLocalization.map_eq]

theorem φF_pow_alg {V : Type} [CommRing V] [IsDomain V] {n N : ℕ} (T : SpecialFibreDatum V n N) (k : ℕ) (y : V) :
    (T.φF ^ k) (algebraMap V (FractionRing V) y) = algebraMap V _ ((T.φ ^ k) y) := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_apply, RingHom.comp_apply, φF_alg, ih]

theorem list_smul_prod {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] (L : List ℕ) (c : ℕ → R)
    (M : ℕ → Matrix ι ι R) : (L.map fun k => c k • M k).prod = (L.map c).prod • (L.map M).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

set_option maxHeartbeats 2000000 in
theorem chain (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) {n : ℕ} (i : ℕ) (H : (X.sf n st).Tp (Polynomial X.S))
    (hH : (X.sf n st).SolX H) (Bf : SpecialFibreComponents E → Matrix (SubsetOfCard n i) (SubsetOfCard n i) (Polynomial X.S))
    (hBf : ∀ ψ, minorsM i ((X.sf n st).familyFrobeniusMatrix H ψ) = Polynomial.C (cS X st n i ψ) • Bf ψ) (ψ : SpecialFibreComponents E)
    (hf : 0 < Function.minimalPeriod frobeniusInvComponent ψ) :
    ∃ (G' : Matrix (SubsetOfCard n i) (SubsetOfCard n i) (Polynomial X.S)) (b κ : X.S), b ≠ 0 ∧ κ ≠ 0 ∧ G'.det ≠ 0 ∧
      Polynomial.C b • G'.map (Polynomial.map (X.φS ^ Function.minimalPeriod frobeniusInvComponent ψ)) =
        Polynomial.C ((X.φS ^ Function.minimalPeriod frobeniusInvComponent ψ) b * κ) • (G' *
          ((List.range (Function.minimalPeriod frobeniusInvComponent ψ)).map fun k =>
            (Bf (frobeniusInvComponent^[k] ψ)).map (Polynomial.map (X.φS ^ k))).prod) := by
  obtain ⟨g, hg⟩ := hH
  set f := Function.minimalPeriod frobeniusInvComponent ψ with hfdef
  set ι0 : Polynomial X.S →+* Polynomial (FractionRing X.S) := Polynomial.mapRingHom (algebraMap X.S _) with hι0
  have ι0inj : Function.Injective ι0 := Polynomial.map_injective _ (IsFractionRing.injective X.S _)
  have hcomm : ∀ k (P : Polynomial X.S), Polynomial.mapRingHom ((X.sf n st).φF ^ k) (ι0 P) = ι0 (P.map (X.φS ^ k)) := by
    intro k P
    simp only [hι0, Polynomial.coe_mapRingHom, Polynomial.map_map]
    congr 1
    ext y
    exact φF_pow_alg (X.sf n st) k y
  set Gm : SpecialFibreComponents E → Matrix (SubsetOfCard n i) (SubsetOfCard n i) (Polynomial (FractionRing X.S)) := fun φ => minorsM i (g φ).val with hGm
  have hg' : ∀ φ : SpecialFibreComponents E, (g (frobeniusInvComponent φ)).val.map (Polynomial.mapRingHom (X.sf n st).φF) =
      (g φ).val * ((X.sf n st).familyFrobeniusMatrix H φ).map ι0 := hg
  have step : ∀ φ, (Gm (frobeniusInvComponent φ)).map (Polynomial.mapRingHom (X.sf n st).φF) =
      Gm φ * (Polynomial.C (cS X st n i φ) • Bf φ).map ι0 := by
    intro φ
    simp only [hGm]
    rw [← minorsM_map, hg' φ, minorsM_mul, minorsM_map, hBf φ]
  set Bc : ℕ → Matrix (SubsetOfCard n i) (SubsetOfCard n i) (Polynomial X.S) := fun k =>
    (Polynomial.C (cS X st n i (frobeniusInvComponent^[k] ψ)) • Bf (frobeniusInvComponent^[k] ψ)).map (Polynomial.map (X.φS ^ k)) with hBc
  have ch : ∀ k, (Gm (frobeniusInvComponent^[k] ψ)).map (Polynomial.mapRingHom ((X.sf n st).φF ^ k)) =
      Gm ψ * (((List.range k).map Bc).prod).map ι0 := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Function.iterate_zero, id, List.range_zero, List.map_nil, List.prod_nil]
      rw [show (Polynomial.mapRingHom (1 : FractionRing X.S →+* FractionRing X.S)) = RingHom.id _ from
        Polynomial.mapRingHom_id, Matrix.map_one _ (map_zero ι0) (map_one ι0), mul_one]
      rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      have e1 : (Gm (frobeniusInvComponent (frobeniusInvComponent^[k] ψ))).map (Polynomial.mapRingHom ((X.sf n st).φF ^ k * (X.sf n st).φF)) =
          ((Gm (frobeniusInvComponent (frobeniusInvComponent^[k] ψ))).map (Polynomial.mapRingHom (X.sf n st).φF)).map (Polynomial.mapRingHom ((X.sf n st).φF ^ k)) := by
        rw [Matrix.map_map]
        congr 1
        funext P
        simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_map]
        rfl
      rw [e1, step, Matrix.map_mul, ih, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, Matrix.map_mul, mul_assoc]
      congr 2
      refine Matrix.ext fun a c => ?_
      simp only [Matrix.map_apply, hBc]
      exact hcomm k _
  have hper : frobeniusInvComponent^[f] ψ = ψ := Function.iterate_minimalPeriod
  have hfull := ch f
  rw [hper] at hfull
  set κ : X.S := ((List.range f).map fun k => (X.φS ^ k) (cS X st n i (frobeniusInvComponent^[k] ψ))).prod with hκdef
  set BB := ((List.range f).map fun k => (Bf (frobeniusInvComponent^[k] ψ)).map (Polynomial.map (X.φS ^ k))).prod with hBB
  have hprod : ((List.range f).map Bc).prod = Polynomial.C κ • BB := by
    have e : Bc = fun k => Polynomial.C ((X.φS ^ k) (cS X st n i (frobeniusInvComponent^[k] ψ))) •
        (Bf (frobeniusInvComponent^[k] ψ)).map (Polynomial.map (X.φS ^ k)) := by
      funext k
      refine Matrix.ext fun a c => ?_
      simp [hBc, Polynomial.smul_eq_C_mul, Polynomial.map_mul]
    rw [e, list_smul_prod, hκdef, map_list_prod Polynomial.C, List.map_map]
    rfl
  rw [hprod] at hfull
  obtain ⟨b0, hb0⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors X.S)
    (Finset.univ.biUnion fun ac : SubsetOfCard n i × SubsetOfCard n i => (Gm ψ ac.1 ac.2).coeffs)
  have lift : ∀ a c, ∃ P : Polynomial X.S,
      ι0 P = Polynomial.C (algebraMap X.S (FractionRing X.S) b0) * Gm ψ a c := by
    intro a c
    have : Polynomial.C (algebraMap X.S (FractionRing X.S) b0) * Gm ψ a c ∈
        Polynomial.lifts (algebraMap X.S (FractionRing X.S)) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro m
      rw [Polynomial.coeff_C_mul]
      by_cases h0 : (Gm ψ a c).coeff m = 0
      · rw [h0, mul_zero]; exact ⟨0, map_zero _⟩
      · obtain ⟨z, hz⟩ := hb0 _ (Finset.mem_biUnion.2 ⟨(a, c), Finset.mem_univ _, Polynomial.coeff_mem_coeffs h0⟩)
        exact ⟨z, by rw [hz, Algebra.smul_def]⟩
    obtain ⟨P, hP⟩ := Polynomial.mem_lifts _ |>.1 this
    exact ⟨P, hP⟩
  choose G' hG' using lift
  have hGm' : (Matrix.of G').map ι0 = Polynomial.C (algebraMap X.S (FractionRing X.S) b0) • Gm ψ := by
    refine Matrix.ext fun a c => ?_
    simp [hG']
  have hb : (b0 : X.S) ≠ 0 := nonZeroDivisors.ne_zero b0.2
  have hb' : Polynomial.C (algebraMap X.S (FractionRing X.S) b0) ≠ 0 := by
    rw [Ne, Polynomial.C_eq_zero]
    exact fun h => hb (IsFractionRing.injective X.S (FractionRing X.S) (h.trans (map_zero _).symm))
  have hunit : IsUnit (Gm ψ).det := by
    have : Gm ψ * minorsM i ((g ψ)⁻¹).val = 1 := by
      simp only [hGm]
      rw [← minorsM_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, minorsM_one]
    exact isUnit_iff_exists_inv.2 ⟨_, by rw [← Matrix.det_mul, this, Matrix.det_one]⟩
  have hdet : (Matrix.of G').det ≠ 0 := by
    intro h
    have := congrArg ι0 h
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hGm', Matrix.det_smul, map_zero] at this
    exact mul_ne_zero (pow_ne_zero _ hb') hunit.ne_zero this
  have hκ : κ ≠ 0 := by
    rw [hκdef]
    refine List.prod_ne_zero fun h => ?_
    obtain ⟨k, -, hk⟩ := List.mem_map.1 h
    have := congrArg Subtype.val hk
    rw [SpecialFibreDVRData.iter_coe X.φS (fun _ => rfl), iterate_frobenius] at this
    exact coe_cS_ne X st n i _ (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 this)
  refine ⟨Matrix.of G', b0, κ, hb, hκ, hdet, Matrix.map_injective ι0inj ?_⟩
  simp only
  have hb'' : Polynomial.mapRingHom ((X.sf n st).φF ^ f) (Polynomial.C (algebraMap X.S (FractionRing X.S) b0)) =
      Polynomial.C (algebraMap X.S (FractionRing X.S) ((X.φS ^ f) b0)) := by
    rw [Polynomial.coe_mapRingHom, Polynomial.map_C, φF_pow_alg (X.sf n st) f]
    rfl
  have hmapG : ((Matrix.of G').map (Polynomial.map (X.φS ^ f))).map ι0 =
      ((Matrix.of G').map ι0).map (Polynomial.mapRingHom ((X.sf n st).φF ^ f)) := by
    refine Matrix.ext fun a c => ?_
    simp only [Matrix.map_apply]
    exact (hcomm f _).symm
  rw [SpecialFibreDVRData.map_smul_mat, SpecialFibreDVRData.map_smul_mat, Matrix.map_mul, hmapG, hGm', SpecialFibreDVRData.map_smul_mat, hfull, hb'',
    SpecialFibreDVRData.map_smul_mat ι0 (Polynomial.C κ) BB]
  have hx : ι0 (Polynomial.C (b0 : X.S)) = Polynomial.C (algebraMap X.S (FractionRing X.S) b0) := by
    simp [hι0]
  have hw : ι0 (Polynomial.C ((X.φS ^ f) b0 * κ)) =
      Polynomial.C (algebraMap X.S (FractionRing X.S) ((X.φS ^ f) b0)) * ι0 (Polynomial.C κ) := by
    rw [Polynomial.C_mul, map_mul]; simp [hι0]
  rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, smul_smul, hx, hw]
  congr 1
  ring
end chain

section main
variable {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E] {N : ℕ}

def sdOf (X : DistinguishedElementData 𝒦 E) : SpecialFibreDVRData X.S := ⟨⟨X.u, X.uS⟩, X.unifS, X.u1, X.piS, X.isDiscreteValuationRing₈⟩

theorem isUnbrokenTuple_of_family_eval (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) {n : ℕ} (H : (X.sf n st).Tp (Polynomial X.S))
    (hH : (X.sf n st).SolX H) (w w' : (X.sf n st).Tp X.S) (s s' : X.S)
    (hss : (s = 0 ∧ s' = 1) ∨ (s = 1 ∧ s' = 0))
    (hw : ∀ ψ k, (H ψ k).val.map (Polynomial.eval s) = (w ψ k).val)
    (hw' : ∀ ψ k, (H ψ k).val.map (Polynomial.eval s') = (w' ψ k).val) :
    X.IsUnbrokenTuple st w → X.IsUnbrokenTuple st w' := by
  intro hu i hi0 hin
  obtain ⟨Bm, hBm, hnil⟩ := hu i hi0 hin
  choose Bf hBf using fun ψ => fam_int X st i hin.le H ψ
  have hc : ∀ ψ, (∏ τ, (PadicHodge.red ψ (X.ξ τ)) ^ sLeast i (lamOfK n st τ)) ≠ 0 := fun ψ => by
    rw [← coe_cS]; exact coe_cS_ne X st n i ψ
  have hBm' : Bm = fun ψ => (Bf ψ).map (ev s) := funext fun ψ =>
    smul_cancel (hc ψ) ((hBm ψ).symm.trans (minors_end X st i H w s hw ψ (Bf ψ) (hBf ψ)))
  refine ⟨fun ψ => (Bf ψ).map (ev s'), fun ψ => minors_end X st i H w' s' hw' ψ (Bf ψ) (hBf ψ), fun ψ => ?_⟩
  have hn := hnil ψ
  rw [hBm'] at hn
  by_cases hf0 : Function.minimalPeriod frobeniusInvComponent ψ = 0
  · have e : ∀ Bm' : SpecialFibreComponents E → Matrix (SubsetOfCard n i) (SubsetOfCard n i) (Fl p), cycProd Bm' ψ = 1 := by
      intro Bm'; simp [cycProd, hf0]
    rw [e] at hn ⊢
    exact hn
  · have hfpos : 0 < Function.minimalPeriod frobeniusInvComponent ψ := Nat.pos_of_ne_zero hf0
    obtain ⟨G', b, κ, hb, hκ, hG, hstar⟩ := chain X st i H hH Bf hBf ψ hfpos
    have hcp := (sdOf X).charpoly_const X.φS (fun _ => rfl) _ hfpos (X.cst ψ) G' _ b κ hb hκ hG hstar
    have heq := nil_ends (sdOf X) X.φS (fun _ => rfl) Bf ψ hcp
    rcases hss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heq.1 hn
    · exact heq.2 hn

theorem isUnbrokenTuple_iff_of_family (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) {n : ℕ} (z z' : (X.sf n st).Tp X.S)
    (hf : (X.sf n st).IsFamilyEndpoints z z') : X.IsUnbrokenTuple st z ↔ X.IsUnbrokenTuple st z' := by
  obtain ⟨H, hH, hend⟩ := hf
  exact ⟨isUnbrokenTuple_of_family_eval X st H hH z z' 0 1 (Or.inl ⟨rfl, rfl⟩) (fun ψ k => (hend ψ k).1) (fun ψ k => (hend ψ k).2),
    isUnbrokenTuple_of_family_eval X st H hH z' z 1 0 (Or.inr ⟨rfl, rfl⟩) (fun ψ k => (hend ψ k).2) (fun ψ k => (hend ψ k).1)⟩
end main
end ArtinAllFieldsProofs.NilpotencyTransferInFamily
