import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.ValueOfPower

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem selectionMatrix_mul_eq_submatrix {Ω : Type} [Field Ω] {m n ι : Type} [Fintype m] [DecidableEq m]
    (μ : Matrix m ι Ω) (T : n → m) :
    (Matrix.of fun r ρ => if ρ = T r then (1 : Ω) else 0) * μ = μ.submatrix T id := by
  ext r c
  simp [Matrix.mul_apply]

theorem adjugate_complement_mul_eq_zero {Ω : Type} [Field Ω] {g q : ℕ}
    (μ : Matrix (Fin g × Fin q) (Fin g × Fin (q - 1)) Ω)
    (σ : Fin g × Fin (q - 1) → Fin g × Fin q) (T : Fin g → Fin g × Fin q) :
    ((μ.submatrix σ id).det • (Matrix.of fun r ρ => if ρ = T r then (1 : Ω) else 0) -
      (μ.submatrix T id) * (μ.submatrix σ id).adjugate *
        (Matrix.of fun k ρ => if ρ = σ k then (1 : Ω) else 0)) * μ = 0 := by
  rw [Matrix.sub_mul, Matrix.smul_mul, selectionMatrix_mul_eq_submatrix, Matrix.mul_assoc, selectionMatrix_mul_eq_submatrix,
    Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, sub_self]

theorem map_det_ne_zero_of_unit_mul_pow_eq_mulVec {k R : Type} [Field k] [CommRing R] {g M : ℕ} (hM : 1 ≤ M)
    (ψ : R →+* MvPolynomial (Fin g) k ⧸
      Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ (M + 1)))
    (s : R) (hsu : IsUnit (ψ s)) (x : Fin g → R)
    (hx : ∀ i, ψ (x i) = Ideal.Quotient.mk _ (MvPolynomial.X i)) (a b : Matrix (Fin g) (Fin g) R)
    (hz : ∀ i, s * x i ^ M = ((b * a) *ᵥ x) i) : ψ a.det ≠ 0 := by
  classical
  let I := Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ (M + 1))
  let J := Ideal.span (Set.range fun j : Fin g => (MvPolynomial.X j : MvPolynomial (Fin g) k) ^ M)
  let π := Ideal.Quotient.mk I
  set w : MvPolynomial (Fin g) k ⧸ I := ((hsu.unit⁻¹ : (MvPolynomial (Fin g) k ⧸ I)ˣ) : MvPolynomial (Fin g) k ⧸ I) with hw
  have hws : w * ψ s = 1 := hsu.val_inv_mul
  choose c0 hc0 using fun r j => Ideal.Quotient.mk_surjective (I := I) (w * ψ ((b * a) r j))
  let c : Matrix (Fin g) (Fin g) (MvPolynomial (Fin g) k) := Matrix.of c0
  have hcm : c.map π = w • (b * a).map ψ := by
    ext r j
    exact hc0 r j
  have hX : (⇑π ∘ fun j => (MvPolynomial.X j : MvPolynomial (Fin g) k)) = ⇑ψ ∘ x := by
    ext1 j
    exact (hx j).symm
  have hW := monomial_ideal_statement_holds k g M c (fun r => by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π _ = 0
    rw [map_sub, map_pow, RingHom.map_mulVec, hcm, hX, Matrix.smul_mulVec, Pi.smul_apply,
      ← RingHom.map_mulVec, ← hz r, map_mul, map_pow, hx r, smul_eq_mul, ← mul_assoc, hws, one_mul]
    exact sub_self _)
  intro h0
  have hdc : π c.det = 0 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hcm, Matrix.det_smul, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, Matrix.det_mul, map_mul, h0, mul_zero, mul_zero]
  have hIJ : I ≤ J := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    show MvPolynomial.X j ^ (M + 1) ∈ J
    rw [pow_succ]
    exact J.mul_mem_right _ (Ideal.subset_span ⟨j, rfl⟩)
  have hcJ : c.det ∈ J := hIJ (Ideal.Quotient.eq_zero_iff_mem.mp hdc)
  apply prod_X_pow_notMem_span_X_pow (k := k) (g := g) hM
  have := J.sub_mem hcJ hW
  rwa [sub_sub_cancel] at this

theorem frobeniusCoeffMatrixInvertible_of_taylor (hReg : FrobeniusCoeffRegularGeneric) (hPD : FrobeniusCoeffRegularAtBase) (hPA : PolarPartsNonzeroMinor)
    (hPE : ExistsValueSpecialization) (hPB : ParameterMemRadical) (hPC : TruncatedTaylorExpansion) : FrobeniusCoeffMatrixInvertible := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Q hQ τ hτ P hP l hl
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  set R := GenericValueRing C (k0 K k Ω) p Q P with hRdef
  set μ := FullCoeffValueMatrix p τ P l with hμdef
  obtain ⟨σ, T, hST⟩ := hPA p K k Ω hp hU C hC Q hQ τ hτ l hl
  set z : Fin p := ⟨0, hp.pos⟩ with hz
  obtain ⟨sp, hsp⟩ := hPE p K k Ω hp hU C hC Q hQ τ hτ P hP
  have hGm := hPD p K k Ω hp hU C hC Q hQ τ hτ l hl
  have hμR : ∀ r m, μ r m ∈ R := fun r m =>
    Subring.subset_closure ⟨r.1, _, (hGm r.1 r.2 m).1, (hGm r.1 r.2 m).2, rfl⟩
  have hxR : ∀ i, LocalParameterValues τ P i ∈ R := fun i =>
    Subring.subset_closure ⟨i, τ i, ((Q i).1.valuation_le_one_iff _).1 (hτ i).2.1.le,
      (C.FunctionSubfieldOver (k0 K k Ω)).pow_mem (hτ i).1 p, rfl⟩
  have hμsp : ∀ r m, sp.SpecializesTo₂ (μ r m) (FullCoeffValueMatrix p τ Q l r m) := fun r m =>
    hsp.2 r.1 _ (hGm r.1 r.2 m).1 (hGm r.1 r.2 m).2
  have hdsp := specializesTo_det sp (μ.submatrix σ id) ((FullCoeffValueMatrix p τ Q l).submatrix σ id)
    (fun k m => hμsp (σ k) m)
  have hd0 : RowMinor μ σ ≠ 0 := by
    intro h0
    obtain ⟨hw, hρ⟩ := hdsp
    apply hST.2.2.2
    unfold RowMinor
    rw [← hρ]
    have : (⟨(μ.submatrix σ id).det, hw⟩ : sp.w) = 0 := Subtype.ext h0
    rw [this, map_zero]
  obtain ⟨hdR, hadjR⟩ := det_mem_and_adjugate_mem_subring R (μ.submatrix σ id) (fun k m => hμR _ _)
  have hNR : ∀ r ρ, AdjugateAnnihilatingRows μ σ T r ρ ∈ R := by
    intro r ρ
    unfold AdjugateAnnihilatingRows
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.submatrix_apply, smul_eq_mul, id]
    refine R.sub_mem (R.mul_mem hdR ?_) (R.sum_mem fun k _ => R.mul_mem
      (R.sum_mem fun m _ => R.mul_mem (hμR _ _) (hadjR _ _)) ?_)
    · split_ifs; exacts [R.one_mem, R.zero_mem]
    · split_ifs; exacts [R.one_mem, R.zero_mem]
  have haR : ∀ i j, AnnihilatingRowsColumnBlock μ σ T z i j ∈ R := fun i j => hNR i (j, z)
  obtain ⟨s, hsR, hsc, M, b, hM, hbR, hrel⟩ :=
    hPB p K k Ω hp hU C hC Q hQ τ hτ P hP l hl σ T hST z rfl
  obtain ⟨ψ, hψx, hψu⟩ := hPC p K k Ω hp hU C hC Q hQ τ hτ P hP M
  have hsu : IsUnit (ψ ⟨s, hsR⟩) := hψu s hsR ⟨sp, hsp, hsc sp hsp⟩
  set aR : Matrix (Fin C.g) (Fin C.g) R := Matrix.of fun i j => ⟨_, haR i j⟩ with haRdef
  set bR : Matrix (Fin C.g) (Fin C.g) R := Matrix.of fun i j => ⟨b i j, hbR i j⟩ with hbRdef
  set xR : Fin C.g → R := fun i => ⟨_, hxR i⟩ with hxRdef
  have hrelR : ∀ i, (⟨s, hsR⟩ : R) * xR i ^ M = (bR *ᵥ (aR *ᵥ xR)) i := by
    intro i
    apply Subtype.ext
    have h := hrel i
    simp only [Matrix.mulVec, dotProduct] at h
    simp only [Matrix.mulVec, dotProduct, xR, aR, bR, Matrix.of_apply]
    push_cast
    exact h
  have hdet := map_det_ne_zero_of_unit_mul_pow_eq_mulVec (k := Ω) hM ψ _ hsu xR (fun i => hψx i (hxR i)) aR bR
    (fun i => by rw [hrelR i, Matrix.mulVec_mulVec])
  have hadet : (AnnihilatingRowsColumnBlock μ σ T z).det ≠ 0 := by
    intro h0
    apply hdet
    have haR0 : aR.det = 0 := by
      apply Subtype.ext
      have h2 := RingHom.map_det R.subtype aR
      have h3 : R.subtype.mapMatrix aR = AnnihilatingRowsColumnBlock μ σ T z := by ext i j; rfl
      rw [h3] at h2
      simpa [h0] using h2
    rw [haR0, map_zero]
  let up : Fin C.g × Fin (p - 1) → Fin C.g × Fin p := fun r => (r.1, ⟨(r.2 : ℕ) + 1, by have := r.2.2; omega⟩)
  have hmat : FrobeniusCoeffMatrix p τ P l = (frobenius Ω p).mapMatrix (μ.submatrix up id) := by
    ext r m
    simp only [FrobeniusCoeffMatrix, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.submatrix_apply, id, frobenius_def, hμdef, FullCoeffValueMatrix, up]
    exact placeValue_pow_char hC.1 (P r.1) _ (hReg p K k Ω hp hU C hC Q hQ τ hτ P hP (l m) (hl.1 m).2 r.1 _)
  rw [hmat, ← RingHom.map_det, frobenius_def]
  intro h0
  have h1 : (μ.submatrix up id).det = 0 := pow_eq_zero_iff hp.ne_zero |>.mp h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h1
  set v := μ *ᵥ w with hv
  have hvup : ∀ r, v (up r) = 0 := fun r => by
    have := congrFun hw r
    simpa [hv, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
  have hv0 : v ≠ 0 := by
    intro hvz
    apply hw0
    have : (μ.submatrix σ id) *ᵥ w = 0 := by
      funext k
      have := congrFun hvz (σ k)
      simpa [hv, Matrix.mulVec, dotProduct, Matrix.submatrix_apply] using this
    exact Matrix.eq_zero_of_mulVec_eq_zero hd0 this
  have hNv : AdjugateAnnihilatingRows μ σ T *ᵥ v = 0 := by
    rw [hv, Matrix.mulVec_mulVec]
    unfold AdjugateAnnihilatingRows RowMinor
    rw [adjugate_complement_mul_eq_zero, Matrix.zero_mulVec]
  have hrow : ∀ ρ : Fin C.g × Fin p, (ρ.2 : ℕ) ≠ 0 → v ρ = 0 := by
    intro ρ hρ
    have := hvup (ρ.1, ⟨(ρ.2 : ℕ) - 1, by have := ρ.2.2; omega⟩)
    have e : up (ρ.1, ⟨(ρ.2 : ℕ) - 1, by have := ρ.2.2; omega⟩) = ρ := by
      ext
      · rfl
      · simp only [up]; omega
    rwa [e] at this
  have hav : AnnihilatingRowsColumnBlock μ σ T z *ᵥ (fun i => v (i, z)) = 0 := by
    funext r
    have := congrFun hNv r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this ⊢
    rw [Fintype.sum_prod_type] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single z]
    · rfl
    · intro j _ hj
      rw [hrow (i, j) (fun h => hj (Fin.ext (by rw [h]))), mul_zero]
    · simp
  have hv'0 : (fun i => v (i, z)) ≠ 0 := by
    intro h
    apply hv0
    funext ρ
    by_cases hρ : (ρ.2 : ℕ) = 0
    · have e : ρ = (ρ.1, z) := Prod.ext rfl (Fin.ext hρ)
      rw [e]; exact congrFun h ρ.1
    · exact hrow ρ hρ
  exact hadet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv'0, hav⟩)

end PadicSections.G
