import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.EigenvalueShift
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.CoefficientAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.EigenspaceJetInjective
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.MatrixCompression
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CupProductCoboundary.GaussFieldGaloisExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.EigenspaceShifts.AbstractFormProof

namespace AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse.KummerKrasner PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem matrix_mul_apply_mem_subfield {CC : Type} [Field CC] {K : Subfield CC} {α β γ : Type} [Fintype β] {A : Matrix α β CC}
    {B : Matrix β γ CC} (hA : ∀ i j, A i j ∈ K) (hB : ∀ i j, B i j ∈ K) (i : α) (j : γ) : (A * B) i j ∈ K :=
  sum_mem fun k _ => mul_mem (hA i k) (hB k j)

theorem oneJetBlockMatrix_mem_subfield {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ} {K : Subfield CC}
    {X : Matrix (Fin R) (Fin R) (PowerSeries CC)} {b : CC} (hX : ∀ r r' n, coeff n (X r r') ∈ K) (hb : b ∈ K) :
    ∀ i j, oneJetBlockMatrix X b i j ∈ K := by
  rintro (i | i) (j | j)
  · exact hX i j 0
  · exact K.zero_mem
  · exact add_mem (hX i j 1) (mul_mem hb (hX i j 0))
  · exact hX i j 0

theorem cupProductCoboundaryImplication_holds : CupProductCoboundaryReduction p := by
  intro _hEx _hFun _additiveSeriesBounds hExt g h h' R k m G β β0 T δ C C' ψ L x0 F hL x P hβlin hβinj hβFF hH hfin _hm0 hPhom hx
  classical
  have hEx := _hEx
  obtain ⟨hβ0lin, hβ0FF, hβq, hTFF, hδFF, hT0, hCi, hcomm⟩ := hH
  have hFFL : G.FF ≤ L := FF_le_extension hL
  have hops := (_hFun G.CC G.io h' β0 G.io_norm hβ0lin).1
  obtain ⟨l0, l1, l2, -⟩ := pointMap_padicInt_linear (io := G.io) hβ0lin
  have hc : holomorphicClosureProperties β0 := ⟨l0, l1, l2, fun r hr f f' hf hf' =>
    ⟨(hops r hr f f' hf hf').1, (hops r hr f f' hf hf').2.1, (hops r hr f f' hf hf').2.2.1⟩⟩
  obtain ⟨b0, badd, -, -⟩ := pointMap_padicInt_linear (io := G.io) hβlin
  let βh : (Fin h → ℤ_[p]) →+ G.CC := { toFun := β, map_zero' := b0, map_add' := badd }
  let A : Matrix (Fin 2) (Fin R ⊕ Fin R) G.CC := Matrix.of ![Sum.elim (fun r => coeff 0 (δ r)) 0,
    Sum.elim (fun r => coeff 1 (δ r)) (fun r => coeff 0 (δ r))]
  have hAK : ∀ i j, A i j ∈ G.FF := by
    intro i j
    fin_cases i <;> rcases j with r | r
    · exact hδFF r 0
    · exact G.FF.zero_mem
    · exact hδFF r 1
    · exact hδFF r 0
  have hZA : ∀ u, A.mulVec u = 0 ↔ isKernelOneJet δ u := by
    intro u
    have e0 : A.mulVec u 0 = ∑ r, coeff 0 (δ r) * u (Sum.inl r) := by
      simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have e1 : A.mulVec u 1 = ∑ r, (coeff 1 (δ r) * u (Sum.inl r) + coeff 0 (δ r) * u (Sum.inr r)) := by
      simp [A, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib]
    constructor
    · intro h0
      exact ⟨e0 ▸ congrFun h0 0, e1 ▸ congrFun h0 1⟩
    · rintro ⟨h0, h1⟩
      funext i
      fin_cases i
      · exact e0.trans h0
      · exact e1.trans h1
  obtain ⟨d0, Bm, Pm, hBmK, hPmK, hPB, hAB, hBP0⟩ := exists_kernel_basis_over_subfield G.FF A hAK
  have hBZ : ∀ v, isKernelOneJet δ (Bm.mulVec v) := fun v =>
    (hZA _).mp (by rw [Matrix.mulVec_mulVec, hAB, Matrix.zero_mulVec])
  have hBP : ∀ u, isKernelOneJet δ u → Bm.mulVec (Pm.mulVec u) = u := fun u hu => hBP0 u ((hZA u).mpr hu)
  let N := kernelEigensectionModule β0 T δ
  let naN : N →ₗ[G.CC] N := (dividedConnection T).restrict (dividedConnection_mem_eigensectionModule β0 T δ)
  let evN : N →ₗ[G.CC] (Fin d0 → G.CC) := (Pm.mulVecLin ∘ₗ oneJetMap T) ∘ₗ N.subtype
  have hCN : ∀ i, ∀ w ∈ N, (C i).mulVec w ∈ N := fun i =>
    N_mulVec β0 T δ hc (fun r r' => ((hCi i).2.2.2.1 r r').1) (hCi i).2.2.1 (hCi i).2.2.2.2.1
  have hC'N : ∀ i, ∀ w ∈ N, (C' i).mulVec w ∈ N := fun i =>
    N_mulVec β0 T δ hc (fun r r' => ((hCi i).2.2.2.1 r r').2.1) (vecMul_inv δ (hCi i).1 (hCi i).2.2.1)
      (Th_mulVec_inverse_shift T δ (hCi i).1 (hCi i).2.1 (hCi i).2.2.1 (hCi i).2.2.2.2.1)
  let Ceq : Fin h → N ≃ₗ[G.CC] N := fun i => LinearEquiv.ofLinear (((C i).mulVecLin.restrictScalars G.CC).restrict (hCN i))
    (((C' i).mulVecLin.restrictScalars G.CC).restrict (hC'N i))
    (LinearMap.ext fun w => Subtype.ext (by
      show (C i).mulVec ((C' i).mulVec (w : Fin R → PowerSeries G.CC)) = w
      rw [Matrix.mulVec_mulVec, (hCi i).1, Matrix.one_mulVec]))
    (LinearMap.ext fun w => Subtype.ext (by
      show (C' i).mulVec ((C i).mulVec (w : Fin R → PowerSeries G.CC)) = w
      rw [Matrix.mulVec_mulVec, (hCi i).2.1, Matrix.one_mulVec]))
  have hUN : ∀ b, ∀ w ∈ N, es (β0 b) • w ∈ N := fun b =>
    kernelEigensectionModule_map_mem β0 T δ { toFun := fun w => es (β0 b) • w, map_zero' := smul_zero _, map_add' := smul_add _ } id
      (fun c w => smul_comm _ _ _) fun y w hw hd =>
        mem_kernelEigensectionModule_of_isEig β0 T δ (isEig_es_smul hc hw b)
          (by show δ ⬝ᵥ (es (β0 b) • w) = 0; rw [dotProduct_smul, hd, smul_zero])
  choose a' ha' using hβq
  have hes : ∀ b (w : Fin R → PowerSeries G.CC), es (β0 (-b)) • es (β0 b) • w = w := fun b w => by
    rw [smul_smul, ← expSeries_add₅, l2, neg_add_cancel, expSeries_zero₅, one_smul]
  have hes' : ∀ b (w : Fin R → PowerSeries G.CC), es (β0 b) • es (β0 (-b)) • w = w := fun b w => by
    rw [smul_smul, ← expSeries_add₅, l2, add_neg_cancel, expSeries_zero₅, one_smul]
  let Ueq : (Fin h → ℤ_[p]) → N ≃ₗ[G.CC] N := fun a =>
    { toFun := fun w => ⟨es (β0 (a' a)) • (w : Fin R → PowerSeries G.CC), hUN (a' a) w w.2⟩
      invFun := fun w => ⟨es (β0 (-a' a)) • (w : Fin R → PowerSeries G.CC), hUN (-a' a) w w.2⟩
      map_add' := fun v w => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c w => Subtype.ext (smul_comm _ _ _)
      left_inv := fun w => Subtype.ext (hes _ _)
      right_inv := fun w => Subtype.ext (hes' _ _) }
  have hσFF : ∀ σ : isometricAutFixing L, ∀ c ∈ G.FF, σ.1 c = c := fun σ c hc => σ.2.2 c (hFFL hc)
  have hactN : ∀ σ : isometricAutFixing L, ∀ w ∈ N, coeffAutAction σ.1 w ∈ N := fun σ =>
    N_act σ.1 σ.2.1 β0 T δ (fun a => hσFF σ _ (hβ0FF a)) (fun i j n => hσFF σ _ (hTFF i j n))
      (fun i n => hσFF σ _ (hδFF i n))
  let actN : isometricAutFixing L → N →+ N := fun σ =>
    { toFun := fun w => ⟨coeffAutAction σ.1 w, hactN σ w w.2⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun v w => Subtype.ext (map_add _ _ _) }
  let M : Fin h → Matrix (Fin R ⊕ Fin R) (Fin R ⊕ Fin R) G.CC := fun i => oneJetBlockMatrix (C i) (β (Pi.single i 1))
  have hVex : ∀ i, ∃ V : Matrix (Fin d0) (Fin d0) L, V.map L.subtype = Pm * M i * Bm := by
    intro i
    have hmem : ∀ a b, (Pm * M i * Bm) a b ∈ L := fun a b => hFFL (matrix_mul_apply_mem_subfield (matrix_mul_apply_mem_subfield hPmK
      (oneJetBlockMatrix_mem_subfield (fun r r' n => ((hCi i).2.2.2.1 r r').2.2 n) (hβFF _))) hBmK a b)
    exact ⟨Matrix.of fun a b => ⟨_, hmem a b⟩, by ext a b; rfl⟩
  choose V hV using hVex
  have hMZ : ∀ i u, isKernelOneJet δ u → isKernelOneJet δ ((M i).mulVec u) := fun i u hu => Z_blk _ (hCi i).2.2.1 hu
  have hinj : Function.Injective fun V : Matrix (Fin d0) (Fin d0) L => V.map L.subtype :=
    Matrix.map_injective Subtype.val_injective
  have hVq : ∀ i, V i ^ (p ^ k) = 1 := by
    intro i
    apply hinj
    simp only
    rw [Matrix.map_pow, hV i, matrix_compression_pow _ Bm Pm hBZ hBP hPB (hMZ i),
      matrix_compression_eq_one _ Bm Pm hBZ hBP hPB (oneJetBlockMatrix_pow_mulVec_eq_self (hCi i).2.2.2.2.2), Matrix.map_one _ (map_zero _) (map_one _)]
  have hVc : ∀ i l, l < i → (V i * V l).map (fun a : L => (a : G.CC)) =
      G.io (eps p k) ^ (PadicInt.toZModPow k (ψ i l)).val • (V l * V i).map (fun a : L => (a : G.CC)) := by
    intro i l hil
    have e1 : (V i * V l).map (fun a : L => (a : G.CC)) = (V i * V l).map L.subtype := rfl
    have e2 : (V l * V i).map (fun a : L => (a : G.CC)) = (V l * V i).map L.subtype := rfl
    rw [e1, e2, Matrix.map_mul, Matrix.map_mul, hV, hV, matrix_compression_mul _ Bm Pm hBZ hBP (hMZ l),
      matrix_compression_mul _ Bm Pm hBZ hBP (hMZ i)]
    exact matrix_compression_eq_smul _ Bm Pm hBZ hBP _ fun u hu => oneJetBlockMatrix_mul_mulVec_eq_smul_comm (hcomm i l hil) u hu
  have hevC : ∀ i (v : N), evN (Ceq i v) = ((V i).map fun a : L => (a : G.CC)).mulVec (evN v) := by
    intro i v
    have e1 : (V i).map (fun a : L => (a : G.CC)) = (V i).map L.subtype := rfl
    rw [e1, hV i]
    show Pm.mulVec (oneJetMap T ((C i).mulVec v)) = (Pm * M i * Bm).mulVec (Pm.mulVec (oneJetMap T v))
    rw [oneJetMap_mulVec T (C i) _ v (fun r => congrFun ((hCi i).2.2.2.2.1 v (dotProduct_eq_zero_of_mem_kernelEigensectionModule β0 T δ v v.2)) r)
      (N_c0 β0 T δ v v.2), ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hBP _ (N_Z β0 T δ v v.2)]
  have hnaC : ∀ i (v : N), naN (Ceq i v) = Ceq i (naN v - βh (Pi.single i 1) • v) := fun i v =>
    Subtype.ext (dividedConnection_mulVec β0 T δ (hCi i).2.2.2.2.1 v v.2)
  have hnaU : ∀ a (v : N), naN (Ueq a v) = Ueq a (naN v + βh ((p ^ k : ℕ) • a) • v) := by
    intro a v
    apply Subtype.ext
    show dividedConnection T (es (β0 (a' a)) • (v : Fin R → PowerSeries G.CC)) =
      es (β0 (a' a)) • (dividedConnection T v + β ((p ^ k : ℕ) • a) • (v : Fin R → PowerSeries G.CC))
    rw [dividedConnection_expSeries_smul β0 T δ _ v v.2, ha' a, ← Nat.cast_smul_eq_nsmul ℤ_[p]]
  have hevU : ∀ a (v : N), evN (Ueq a v) = evN v := fun a v =>
    congrArg Pm.mulVec (jetMap_expSeries_smul β0 T δ _ v v.2)
  have hact_smul : ∀ σ (c : G.CC) (v : N), actN σ (c • v) = σ.1 c • actN σ v := fun σ c v =>
    Subtype.ext (by
      show coeffAutAction σ.1 (c • (v : Fin R → PowerSeries G.CC)) = σ.1 c • coeffAutAction σ.1 (v : Fin R → PowerSeries G.CC)
      exact coeffAutAction_smul σ.1 c (v : Fin R → PowerSeries G.CC))
  have hT' : ∀ σ : isometricAutFixing L, ∀ i j n, σ.1 (coeff n (T i j)) = coeff n (T i j) := fun σ i j n =>
    hσFF σ _ (hTFF i j n)
  have hact_na : ∀ σ (v : N), actN σ (naN v) = naN (actN σ v) := fun σ v =>
    Subtype.ext (dividedConnection_coeffAction_comm σ.1 T (hT' σ) v).symm
  have hact_ev : ∀ σ (v : N) (j : Fin d0), evN (actN σ v) j = σ.1 (evN v j) := by
    intro σ v j
    show (Pm.mulVec (oneJetMap T (coeffAutAction σ.1 v))) j = σ.1 ((Pm.mulVec (oneJetMap T v)) j)
    simp only [Matrix.mulVec, dotProduct, oneJetMap_coeffAutAction σ.1 T (hT' σ), map_sum, map_mul, hσFF σ _ (hPmK _ _)]
  have hfin' : Module.finrank G.CC (AbsoluteGrothendieck.GaussFields.R1.evalEigenspace naN evN x) = m := by
    rw [finrank_jet_eigenspace_eq β0 T δ hT0 Bm Pm hBP x]
    exact hfin
  have hTi : ∀ i, ∃ Ti : Finset G.CC, finsetAlgebraicOver L Ti ∧ ∀ σ τ : isometricAutFixing L, (∀ s ∈ Ti, σ.1 s = τ.1 s) →
      PadicInt.toZModPow k (P i σ) = PadicInt.toZModPow k (P i τ) := fun i => (hPhom i).2 k
  choose Ti hTi using hTi
  obtain ⟨N', hfin'', hgal', hLN, hTN⟩ := exists_finite_galois_containing hL (Finset.univ.biUnion Ti) fun s hs => by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hs
    exact (hTi i).1 s hi
  haveI := hfin''
  haveI : Normal G.FF N' := hgal'.to_normal
  let iL : L →+* N' :=
    { toFun := fun a => ⟨a, hLN a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  letI : Algebra L N' := iL.toAlgebra
  letI : Algebra G.FF L := (Subfield.inclusion hFFL).toAlgebra
  haveI : IsScalarTower G.FF L N' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L N' := Module.Finite.of_restrictScalars_finite G.FF L N'
  let j : isometricAutFixing L → isometricAutFixing G.FF := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hFFL ha)⟩
  let πf : isometricAutFixing L → (N' ≃ₐ[L] N') := fun σ => AlgEquiv.ofRingEquiv (f := (restrictIsometricAutNormal G.FF N' (j σ)).toRingEquiv)
    fun a => Subtype.ext (by
      show ((restrictIsometricAutNormal G.FF N' (j σ) ⟨a, hLN a.2⟩ : N') : G.CC) = a
      rw [coe_restrictIsometricAutNormal_apply]
      exact σ.2.2 a a.2)
  have hπfapp : ∀ σ (z : N'), ((πf σ z : N') : G.CC) = σ.1 z := fun σ z => coe_restrictIsometricAutNormal_apply G.FF N' (j σ) z
  let π : isometricAutFixing L →* (N' ≃ₐ[L] N') :=
    { toFun := πf
      map_one' := AlgEquiv.ext fun z => Subtype.ext (by rw [hπfapp]; rfl)
      map_mul' := fun σ τ => AlgEquiv.ext fun z => Subtype.ext (by
        rw [hπfapp, AlgEquiv.mul_apply, hπfapp, hπfapp]; rfl) }
  have hπapp : ∀ σ (z : N'), ((π σ z : N') : G.CC) = σ.1 z := hπfapp
  have hπsurj : Function.Surjective π := by
    intro τ
    obtain ⟨σ, hσ⟩ := exists_isometricAutFixing_extending₂ hL hExt N' hLN (τ.restrictScalars G.FF) fun a ha => by
      have := τ.commutes ⟨a, ha⟩
      exact congrArg Subtype.val this
    exact ⟨σ, AlgEquiv.ext fun z => Subtype.ext (by rw [hπapp, hσ]; rfl)⟩
  have hπcomm : ∀ σ (z : N'), σ.1 (algebraMap N' G.CC z) = algebraMap N' G.CC (π σ z) := fun σ z =>
    (hπapp σ z).symm
  have hπP : ∀ σ, π σ = 1 → ∀ i, PadicInt.toZModPow k (P i σ) = 0 := by
    intro σ hσ i
    have hfixN : ∀ s ∈ N', σ.1 s = s := fun s hs => by
      have := congrArg (fun e : N' ≃ₐ[L] N' => ((e ⟨s, hs⟩ : N') : G.CC)) hσ
      simpa [hπapp] using this
    have h1 := (hTi i).2 σ 1 fun s hs => by
      rw [hfixN s (hTN s (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hs⟩))]
      rfl
    have hP1 : P i 1 = 0 := by
      have := (hPhom i).1 1 1
      rw [mul_one] at this
      simpa using this
    rw [h1, hP1, map_zero]
  have hπfix : ∀ z : G.CC, (∀ σ, π σ = 1 → σ.1 z = z) → z ∈ Set.range (algebraMap N' G.CC) := fun z hz =>
    ⟨⟨z, mem_of_fixed_by_isometricAutFixing₂ hL N' hLN z fun σ hσ => hz σ (AlgEquiv.ext fun y => Subtype.ext (by
      rw [hπapp]; exact hσ y y.2))⟩, rfl⟩
  have hε : isCompatibleRootsOfUnity p (fun n => G.io (eps p n)) :=
    ⟨by simp only; rw [hEx.1.1, map_one], fun h1 => hEx.1.2.1 (G.io.injective (by simp only at h1; rw [h1, map_one])),
      fun n => by simp only; rw [← map_pow, hEx.1.2.2 n]⟩
  letI : Algebra (G.ext hL).FF N' := iL.toAlgebra
  haveI : FiniteDimensional (G.ext hL).FF N' := ‹FiniteDimensional L N'›
  exact AbsoluteGrothendieck.GaussFields.R1.abstractEigenspaceShift_thm p G.CC (G.ext hL) (fun n => G.io (eps p n)) h k m d0 ψ βh x P N naN actN evN
    Ceq V Ueq N' π hε hβinj (fun a => hFFL (hβFF a)) hx hact_smul hact_na hact_ev hnaC hevC hVq hVc hnaU hevU
    hfin' (fun _ => rfl) hπsurj hπcomm hπP hπfix

end
end AbsoluteGrothendieck.TransportRankOne.CupProductCoboundary
