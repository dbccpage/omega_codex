import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.JacobianStatement
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.UnitFactorDeterminant
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.CoefficientSemilinear
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PrimitivePoles

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem jacobianParameterMemRadical_of_parts (hSp0 : RingHomExtendsToSpecialization) (hPE : ExistsValueSpecialization) (hB1 : LocalRadicalMembership) (hB2 : PrimeIsKernelOfMapToField)
    (hB3 : JacobianSpecializationKillsParameters) (hB4 : ValueRingFiniteTrdeg) : JacobianParameterMemRadical := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC hJ Q hQ τ hτ P hP l hl σ T hST z hz
  have : IsAlgClosed Ω := hU.2.2.1
  set R := GenericValueRing C (k0 K k Ω) p Q P with hRdef
  set μ := FullCoeffValueMatrix p τ P l with hμdef
  obtain ⟨sp₀, hsp₀⟩ := hPE p K k Ω hp hU C hC Q hQ τ hτ P hP
  have hGm := frobeniusCoeffRegularAtBase_holds p K k Ω hp hU C hC Q hQ τ hτ l hl
  have hμR : ∀ r m, μ r m ∈ R := fun r m =>
    Subring.subset_closure ⟨r.1, _, (hGm r.1 r.2 m).1, (hGm r.1 r.2 m).2, rfl⟩
  have hxR : ∀ i, LocalParameterValues τ P i ∈ R := fun i =>
    Subring.subset_closure ⟨i, τ i, ((Q i).1.valuation_le_one_iff _).1 (hτ i).2.1.le,
      (C.FunctionSubfieldOver (k0 K k Ω)).pow_mem (hτ i).1 p, rfl⟩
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
  have hyR : ∀ r, (AnnihilatingRowsColumnBlock μ σ T z).mulVec (LocalParameterValues τ P) r ∈ R := fun r => by
    simp only [Matrix.mulVec, dotProduct]
    exact R.sum_mem fun j _ => R.mul_mem (haR r j) (hxR j)
  have hgen : ∀ a ∈ {z | ∃ i, ∃ f : C.F, f ∈ (Q i).1 ∧ f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ z = C.vl (P i) f},
      a ∈ sp₀.w := by
    rintro _ ⟨i, f, hf, hfp, rfl⟩; exact (hsp₀.2 i f hf hfp).1
  have hRw : R ≤ sp₀.w.toSubring := fun a ha => closure_subset_specialization_ring _ sp₀ hgen a ha
  let e : R →+* Ω := sp₀.ρ.comp (Subring.inclusion hRw)
  have he : ∀ a : R, sp₀.SpecializesTo₂ a (e a) := fun a => ⟨hRw a.2, rfl⟩
  have hg0 : 0 < C.g := hC.2.2.1
  have hk0R : ∀ c ∈ (k0 K k Ω).toSubfield, c ∈ R := by
    intro c hc
    refine Subring.subset_closure ⟨⟨0, hg0⟩, algebraMap Ω C.F c, (Q _).2.1 c,
      (C.FunctionSubfieldOver (k0 K k Ω)).pow_mem (Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)) p, ?_⟩
    rw [PlaceValueLinearity.value_algebraMap₃]
  have hrad := hB1 Ω R e C.g (fun i => ⟨_, hxR i⟩)
    (fun r => ⟨_, hyR r⟩) (by
      intro 𝔭 h𝔭 hle hy i
      obtain ⟨τ', L', hL', hτL', hker, hfix⟩ := hB2 Ω (k0 K k Ω).toSubfield R hk0R
        (exists_algebraicIndependent_fin₂ hU) (hB4 p K k Ω hp hU C hC Q hQ P hP) 𝔭 h𝔭
      have : IsAlgClosed L' := hL'
      obtain ⟨sp', hsp', -⟩ := hSp0 Ω R L' τ' hL' hτL'
      have hτ0 : ∀ (a : R), sp'.SpecializesTo₂ a 0 → τ' a = 0 := fun a h => specialization_value_unique₂ sp' (hsp' a) h
      have hOv : sp'.IsSpecializationOver (k0 K k Ω) := fun c hc => by
        have := hsp' ⟨c, hk0R c hc⟩
        rwa [hfix ⟨c, hk0R c hc⟩ hc] at this
      have hx0 := hB3 p K k Ω hp hU C hC hJ Q hQ τ hτ P hP l hl σ T hST z hz sp₀ hsp₀ sp' hOv
        (fun a ha => (hsp' ⟨a, ha⟩).1)
        (fun a ha h => by
          have h1 : (⟨a, ha⟩ : R) ∈ 𝔭 := by rw [← hker]; exact hτ0 _ h
          have h2 := hle h1
          rw [RingHom.mem_ker] at h2
          have := he ⟨a, ha⟩
          rwa [h2] at this)
        (fun r => by
          have h1 : τ' ⟨_, hyR r⟩ = 0 := by rw [← RingHom.mem_ker, hker]; exact hy r
          have := hsp' ⟨_, hyR r⟩
          rwa [h1] at this) i
      rw [← hker, RingHom.mem_ker]
      exact hτ0 _ hx0)
  obtain ⟨s, M, b, hes, hM, hrel⟩ := hrad
  refine ⟨s, s.2, fun sp hsp => ?_, M, Matrix.of fun i r => (b i r : Ω), hM,
    fun i r => (b i r).2, fun i => ?_⟩
  · obtain ⟨c, hc1, hc2⟩ := specializations_agree_on_genericValueRing C _ p Q P sp₀ sp hsp₀ hsp s s.2
    refine ⟨c, ?_, hc2⟩
    rw [← specialization_value_unique₂ sp₀ (he s) hc1]; exact hes
  · have := congrArg Subtype.val (hrel i)
    push_cast at this
    rw [this]
    simp [Matrix.mulVec, dotProduct]

theorem jacobianCoeffMatrixInvertible_of_parts (hReg : FrobeniusCoeffRegularGeneric) (hPD : FrobeniusCoeffRegularAtBase) (hPA : PolarPartsNonzeroMinor)
    (hPE : ExistsValueSpecialization) (hPB : JacobianParameterMemRadical) (hPC : TruncatedTaylorExpansion) : JacobianCoeffMatrixInvertible := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC hJ Q hQ τ hτ P hP l hl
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
    hPB p K k Ω hp hU C hC hJ Q hQ τ hτ P hP l hl σ T hST z rfl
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

theorem jacobianCoeffFullRank_of_matrixInvertible (hBs : ExistsRiemannRochSpanningFamily) (hReg : FrobeniusCoeffRegularGeneric) (hPhi : JacobianCoeffMatrixInvertible) :
    JacobianCoeffFullRank := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC hJ Δ Q hQ τ hτ P hP h hh hcond
  obtain ⟨l, hl⟩ := hBs p K k Ω hp hU C hC Q hQ
  obtain ⟨c₀, c, hhc⟩ := hl.2 h hh
  have hdτ : ∀ i, Δ.dr (τ i) ≠ 0 := by
    intro i h0
    have := Δ.hK (Q i) (τ i) (hτ i).2
    rw [h0, map_zero] at this
    exact zpow_ne_zero _ (B.Voc_unif_ne_zero (Q i) (hτ i).2) this.symm
  have hF := hC.1
  have : IsAlgClosed Ω := hU.2.2.1
  have hmv : (FrobeniusCoeffMatrix p τ P l).mulVec c = 0 := by
    funext r
    simp only [Matrix.mulVec, dotProduct, FrobeniusCoeffMatrix, Matrix.of_apply, Pi.zero_apply]
    set j : Fin p := ⟨(r.2 : ℕ) + 1, by have := r.2.2; omega⟩ with hjdef
    have hj : (j : ℕ) ≠ 0 := by simp [hjdef]
    have hlin := frobeniusBasisCoeff_pow_const_add_sum hp hU hC Δ (τ r.1) (hdτ r.1) l c₀ c j hj
    rw [← hhc] at hlin
    obtain ⟨hmem, hvl⟩ := hcond r.1 j hj
    have hsp := PlaceValueLinearity.valuation_sub_value_lt_one₄ C hF (P r.1) _ hmem
    rw [hvl, map_zero, sub_zero] at hsp
    have hv0 : C.vl (P r.1) (FrobeniusBasisCoeff p (τ r.1) h j ^ p) = 0 := by
      apply PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃
      rw [map_zero, sub_zero, map_pow]
      exact pow_lt_one₀ zero_le hsp hp.ne_zero
    rw [hlin] at hv0
    have hmem' : ∀ m ∈ Finset.univ, algebraMap Ω C.F (c m) * FrobeniusBasisCoeff p (τ r.1) (l m) j ^ p ∈ (P r.1).1 :=
      fun m _ => mul_mem ((P r.1).2.1 _)
        (pow_mem (hReg p K k Ω hp hU C hC Q hQ τ hτ P hP (l m) (hl.1 m).2 r.1 j) _)
    rw [PlaceValueLinearity.value_sum₂ C hF (P r.1) _ _ hmem'] at hv0
    rw [← hv0]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [PlaceValueLinearity.value_mul₃ C hF (P r.1) _ _ ((P r.1).2.1 _)
      (pow_mem (hReg p K k Ω hp hU C hC Q hQ τ hτ P hP (l m) (hl.1 m).2 r.1 j) _),
      PlaceValueLinearity.value_algebraMap₃, mul_comm]
  have hc0 : c = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero (hPhi p K k Ω hp hU C hC hJ Q hQ τ hτ P hP l hl) hmv
  rw [hhc, hc0]
  simp


theorem jacobianExactFormVanishing_of_fullRank (hPE : ExistsLocalParameterFamily) (hA : FrobeniusCoeffVanishGeneric) (hBc : JacobianCoeffFullRank) : JacobianExactFormVanishing := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC hJ Δ Q hQ P hP h hh hd
  obtain ⟨τ, hτ⟩ := hPE p K k Ω hp hU C hC Q hQ
  exact hBc p K k Ω hp hU C hC hJ Δ Q hQ τ hτ P hP h hh (hA p K k Ω hp hU C hC Δ Q hQ τ hτ P hP h hh hd)

theorem jacobianNoExactFormGenericPoints_of_vanishing (h1 : ExactFormPrimitiveBound) (h2 : JacobianExactFormVanishing) : JacobianNoExactFormGenericPoints := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC hJ Δ Q hQ P hP f hf
  have hle : Δ.K₀ + p • (C.PlaceSumDivisor₂ Q - C.PlaceSumDivisor₂ P) ≤ Δ.K₀ + p • C.PlaceSumDivisor₂ Q := by
    intro V
    have := sumOfPoints_nonneg C P V
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, nsmul_eq_mul,
      Finsupp.coe_zero, Pi.zero_apply] at this ⊢
    nlinarith
  have hf' : Δ.dr f ∈ Δ.FormsWithBoundedPoles (p • C.PlaceSumDivisor₂ Q) := by
    unfold CoordinateDerivation₂.FormsWithBoundedPoles at hf ⊢
    rw [mem_riemannRochSpace_iff₂] at hf ⊢
    exact inRiemannRoch_mono hle hf
  obtain ⟨h, hh, he⟩ := h1 p K k Ω hp hUm C hC Δ Q hQ f hf'
  rw [← he] at hf ⊢
  exact h2 p K k Ω hp hUm C hC hJ Δ Q hQ P hP h hh hf

theorem noExactFormGenericClass_of_genericPoints (hB : ExistsNonspecialPointFamily) (hSh : NoExactFormClassInvariant) (hRep : GenericClassRepresentative)
    (hRay : JacobianNoExactFormGenericPoints) : NoExactFormGenericClass := by
  intro p K k Ω _ _ _ _ _ _ _ hp hUm C hC Δ T Φ d η i hJd hOK a hGen
  obtain ⟨Q, hQ⟩ := hB p K k Ω hp hUm C hC
  obtain ⟨P, hP, hpr⟩ := hRep p K k Ω hp hUm C hC T Φ d η i hJd hOK a hGen Q hQ
  exact hSh p K k Ω hp hUm C hC Δ _ _ hpr
    (hRay p K k Ω hp hUm C hC ⟨T, Φ, d, η, i, hJd, hOK⟩ Δ Q hQ P hP)

end PadicSections.G
