import Gln.ArtinConjecture.GaloisFields.Families.LevelComplex.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Matrix CategoryTheory ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelComplexHeckeMatrices
variable {J : ArtinGalois.Fam.Base}

theorem chainHomotopic_map₆ {rk : ℕ → ℕ} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {t t' : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (h : ChainHomotopic d t t') : ChainHomotopic (fun i => (d i).map f) (fun i => (t i).map f) (fun i => (t' i).map f) := by
  obtain ⟨h, h0, hs⟩ := h
  refine ⟨fun i => (h i).map f, ?_, fun i => ?_⟩
  · rw [← Matrix.map_sub _ (map_sub f), h0, Matrix.map_mul]
  · rw [← Matrix.map_sub _ (map_sub f), hs i, Matrix.map_add _ (map_add f), Matrix.map_mul, Matrix.map_mul]

theorem isChain_map {rk : ℕ → ℕ} {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {t : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) R}
    (h : IsChain d t) : IsChain (fun i => (d i).map f) (fun i => (t i).map f) := by
  intro i; simp only [← Matrix.map_mul, h i]

theorem in_mono {D : Datum J} {Z Z' : Set (RamanujanSelberg.Pl D.F)} (h : Z ⊆ Z') {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ Z w) : D.LiesAbovePlaceSet₂ Z' w := by
  obtain ⟨v, hv, hv'⟩ := hw; exact ⟨v, h hv, hv'⟩

theorem heckeGenerator_eq_zero_of_not_in {D : Datum J} {c : Coef J} {n : ℕ} {w : RamanujanSelberg.Pl D.K} (h : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) :
    ArtinGalois.Fam.HeckeGenerator (D := D) (c := c) n w 0 = 1 := by
  simp [ArtinGalois.Fam.HeckeGenerator, h]

theorem mk_XT_eq_T {D : Datum J} {c : Coef J} {n : ℕ} (w : PlaceOutsideLevel D n) (k : Fin D.N) :
    ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w.1 (k.val + 1)) = ArtinGalois.Fam.T D c n w (k.val + 1) := by
  have h1 : 0 < k.val + 1 ∧ k.val + 1 ≤ D.N := ⟨by omega, by omega⟩
  simp only [ArtinGalois.Fam.HeckeGenerator, ArtinGalois.Fam.T, dif_pos w.2, dif_pos h1]

theorem toCCHom_one {R : Type} [CommRing R] (rk : ℕ → ℕ) (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R)
    (dd : ∀ i, d (i + 1) * d i = 0) (h : IsChain d (fun _ => 1)) : toCCHom rk d dd (fun _ => 1) h = 𝟙 _ := by
  ext q x
  simp [toCCHom, toCC]

theorem levelHeckeAlgebra_mk_one {D : Datum J} {c : Coef J} {n : ℕ} :
    (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (1 : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n)) : AbstractLevelHeckeAlgebra D c n) = 1 := map_one _

theorem join (hL : NebentypusLevelIsLevel) (hC : CoefficientBasisTrivialization) (hH : HeckeZ) (hT : TransZ) (hh : HomotopicMatricesChainHomotopy) (hP : PlacesZ) (hR : DoubleCosetFiniteRepresentatives) :
    ArtinGalois.ZZ.TensoredLevelOfFreeQuotient := by
  intro hSF hNeb hFQ J B D c W0 C Λ n j star Mx S T le odd m o hFits hOK hSpec hMx hpl
  obtain ⟨cc, hcc, hTw, i, r, hir, hTop⟩ := hSF J D c W0 C hOK.2 hOK.1 hSpec n j
  obtain ⟨κ, ρ, Φ, hκ, htriv, hΦ, hcoef⟩ := hC J B D c W0 Λ n j cc hFits hTw
  obtain ⟨E, hE⟩ := hT D.K D.N (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ρ Φ hΦ
  have hlev := hL J D c n j cc Mx S hOK hMx hpl hcc hNeb κ hκ
  obtain ⟨hfr, hfi⟩ := hFQ J D c n j
  let b0 := (Module.Free.chooseBasis c.O (LevelQuotientRing D c n j)).reindex (Fintype.equivFin _)
  let b1 : Module.Basis _ (ArtinGalois.ZZ.CoefficientSubring c) (LevelQuotientRing D c n j) := b0.mapCoeffs (ocE c) (fun a x => by
    rw [Algebra.smul_def, Algebra.smul_def]
    change (algebraMap c.O (LevelQuotientRing D c n j)) ((ocE c).symm (ocE c a)) * x = _
    rw [RingEquiv.symm_apply_apply])
  have hsum : Summand (K := D.K) (N := D.N) (R := LevelQuotientRing D c n j) (LevelSubgroup D n cc) ρ (auxiliaryObject₂ D.K S) (mcOf C n j) (heckeMatricesOf C n j) := by
    let i' : (mcOf C n j).cc ⟶ ArtinGalois.Z.LevelCochainComplex₄ (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) := i
    let r' : ArtinGalois.Z.LevelCochainComplex₄ (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) ⟶ (mcOf C n j).cc := r
    have hir' : Nonempty (Homotopy (i' ≫ r') (𝟙 _)) := hir
    refine ⟨i' ≫ E.hom, E.inv ≫ r', ⟨(Homotopy.ofEq (by rw [Category.assoc, Iso.hom_inv_id_assoc])).trans hir'.some⟩, ?_⟩
    intro w hw jj hjj
    obtain ⟨hwp, hwx⟩ := hP J D n S hpl w hw
    have hex : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w := fun h => hwx (in_mono (fun x hx => by
      rcases hx with hx | hx
      exacts [Or.inl (Or.inl hx), Or.inr hx]) h)
    have hPR : ∀ w'', D.LiesAbovePlaceSet₂ (D.P ∪ D.AuxiliaryPlaceSet₂ n) w'' → w'' ≠ w := by
      rintro w'' h rfl
      exact hwx (in_mono (fun x hx => by
        rcases hx with hx | hx
        exacts [Or.inl (Or.inr hx), Or.inr hx]) h)
    have hwS1 : w ∉ auxiliaryObject₂ D.K (S \ Mx) := fun ⟨v, hv, hv'⟩ => hw ⟨v, hv.1, hv'⟩
    obtain ⟨Jl, Jl', -, hmax, -, hU, -⟩ := hlev
    obtain ⟨J', -, hJ'⟩ := hNeb J D c n j cc hcc
    have htw : ∀ (k : GL (Fin D.N) (w.adicCompletion D.K)) (h : finitePlaceInclusion₂ (N := D.N) w k ∈ LevelSubgroup D n cc),
        coefficientModuleRep D c W0 n (aFree D c n j) cc ⟨_, h⟩ = 1 := fun k h => htriv ⟨_, h⟩
      (hJ' _ h fun w'' hw'' => by rw [localComponent_placeEmbedding_of_ne D (hPR w'' hw'') k]; exact one_mem _)
      (funext fun w'' => localComponent_placeEmbedding_of_ne D (fun he : w''.1 = w => hwp (he ▸ w''.2)) k)
    have hHk := hH J D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (aFree D c n j) cc) w ⟨Jl, hmax w hwS1, hU⟩ htw (hR J D n cc hcc)
    rcases Nat.eq_zero_or_pos jj with rfl | hj1
    · have hch : IsChain (mcOf C n j).d (heckeMatricesOf C n j w 0) := isChain_map _ (C.opT_isChain n _)
      have hch1 : IsChain (mcOf C n j).d (fun _ => 1) := fun q => by rw [Matrix.mul_one, Matrix.one_mul]
      refine ⟨𝟙 _, toCCHom (C.rk n) (mcOf C n j).d (mcOf C n j).dd (heckeMatricesOf C n j w 0) hch, ?_, fun q x => rfl, ?_⟩
      · have := hE w 0 _ hHk.1
        rwa [Category.id_comp, Iso.inv_hom_id] at this
      · have htp : ChainHomotopic (mcOf C n j).d (heckeMatricesOf C n j w 0) (fun _ => 1) := by
          have := chainHomotopic_map₆ (Ideal.Quotient.mk (aFree D c n j)) (C.opT1 n)
          show ChainHomotopic _ (fun i => (C.opT n (ArtinGalois.Fam.AbstractLevelHeckeAlgebra.mk D c (ArtinGalois.Fam.HeckeGenerator n w 0)) i).map (Ideal.Quotient.mk _)) _
          rw [heckeGenerator_eq_zero_of_not_in hex, levelHeckeAlgebra_mk_one]
          convert this using 1
          · rfl
          funext q
          ext a b
          by_cases h : a = b <;> simp [Matrix.one_apply, h]
        obtain ⟨hm⟩ := hh (C.rk n) (mcOf C n j).d (mcOf C n j).dd _ _ hch hch1 htp
        rw [toCCHom_one] at hm
        exact ⟨(hm.compRight (i' ≫ E.hom)).trans (Homotopy.ofEq (by simp only [Category.id_comp, Category.comp_id] <;> rfl))⟩
    · obtain ⟨kk, rfl⟩ : ∃ kk, jj = kk + 1 := ⟨jj - 1, by omega⟩
      let k : Fin D.N := ⟨kk, by omega⟩
      obtain ⟨ψ, hψ, hψh⟩ := hTop ⟨w, hex⟩ k
      refine ⟨E.inv ≫ cochainMapOfHom D ψ ≫ E.hom, C.opA n (aFree D c n j) _ (C.opT_isChain n (ArtinGalois.Fam.T D c n ⟨w, hex⟩ (k.val + 1))), ?_, ?_, ?_⟩
      · exact hE w _ _ (hHk.2 (kk + 1) ψ (by omega) hjj hψ)
      · intro q x
        show _ = (heckeMatricesOf C n j w (k.val + 1) q) *ᵥ x
        simp only [heckeMatricesOf, mk_XT_eq_T ⟨w, hex⟩ k]
        rfl
      · have hψ' : Nonempty (Homotopy (C.opA n (aFree D c n j) _ (C.opT_isChain n (ArtinGalois.Fam.T D c n ⟨w, hex⟩ (k.val + 1))) ≫ i')
            (i' ≫ cochainMapOfHom D ψ)) := hψh
        exact ⟨(Homotopy.ofEq (Category.assoc _ _ _).symm).trans (((hψ'.some).compRight E.hom).trans
          (Homotopy.ofEq (by simp only [Category.assoc, Iso.hom_inv_id_assoc] <;> rfl)))⟩
  letI : Algebra (ArtinGalois.ZZ.complexGeometryAtModulus Λ (C.rk n) star Mx S T le odd m o).O (LevelQuotientRing D c n j) := algebra_over_integerImage D c n j
  refine ⟨⟨LevelQuotientRing D c n j, _, b1, LevelSubgroup D n cc, κ, hlev, ρ, hcoef, mcOf C n j, heckeMatricesOf C n j, ?_⟩,
    Ideal.Quotient.mk _, Ideal.Quotient.mk_surjective, Ideal.mk_ker, ?_, fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  · exact hsum
  · intro a b hb
    have hb' : b = ocE c a := Subtype.ext (by rw [hb]; rfl)
    subst hb'
    change _ = algebraMap c.O (LevelQuotientRing D c n j) ((ocE c).symm (ocE c a))
    rw [RingEquiv.symm_apply_apply]
    rfl

end ArtinGaloisProofs.LevelComplexHeckeMatrices
