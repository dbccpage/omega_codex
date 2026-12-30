import Gln.ArtinConjecture.GaloisFields.Families.MinimalComplex.Existence
set_option autoImplicit false
open Matrix
noncomputable section

namespace ArtinGaloisProofs.EigenspaceDimensionSpreading
open ArtinGalois.Fam

theorem res_frac {A : Type} [CommRing A] (𝔯 : Ideal A) [𝔯.IsPrime] (z : 𝔯.ResidueField) :
    ∃ a b : A, algebraMap A 𝔯.ResidueField b ≠ 0 ∧
      z * algebraMap A 𝔯.ResidueField b = algebraMap A 𝔯.ResidueField a := by
  obtain ⟨x, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ 𝔯) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
  have hb : algebraMap (A ⧸ 𝔯) 𝔯.ResidueField (Ideal.Quotient.mk 𝔯 b) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
  refine ⟨a, b, hb, ?_⟩
  show algebraMap (A ⧸ 𝔯) 𝔯.ResidueField (Ideal.Quotient.mk 𝔯 a) / algebraMap (A ⧸ 𝔯) 𝔯.ResidueField
    (Ideal.Quotient.mk 𝔯 b) * algebraMap (A ⧸ 𝔯) 𝔯.ResidueField (Ideal.Quotient.mk 𝔯 b) =
    algebraMap (A ⧸ 𝔯) 𝔯.ResidueField (Ideal.Quotient.mk 𝔯 a)
  rw [div_mul_cancel₀ _ hb]

end ArtinGaloisProofs.EigenspaceDimensionSpreading

open ArtinGalois.Fam ArtinGaloisProofs.EigenspaceDimensionSpreading in
set_option maxHeartbeats 800000 in
theorem ArtinGalois.Fam.simplePointLiftingOfPieces_holds : ArtinGalois.Fam.SimplePointLiftingOfPieces := by
  classical
  unfold ArtinGalois.Fam.SimplePointLiftingOfPieces
  intro ha hm hR hP hE hF hM2 hBC hN1 hN2 hB hC1 hC2
  unfold SimplePointLifting
  intro B D c H C h0 A _ s 𝔯 _ y hys hsim
  obtain ⟨N, r, e, Ep, rD, dD, f, g, hSE, hSD⟩ :=
    stage3 ha hm hR hP hE hF hM2 hBC C h0 s (algebraMap A 𝔯.ResidueField) (res_frac 𝔯) y hys
  obtain ⟨ua, hua, hspan⟩ :=
    hN1 B D c H C h0 N.T ((algebraMap A N.T).comp s) r _ N.ρ y e Ep rD dD f g hSE hSD hsim
  have hc1 := fun hu : C.IsUnobstructed₂ D.β y =>
    hC1 B D c H C h0 N.T ((algebraMap A N.T).comp s) r _ N.ρ y e Ep rD dD f g hSE hSD hu
  let ub : N.T := if h : C.IsUnobstructed₂ D.β y then Classical.choose (hc1 h) else 1
  have hubEq : ∀ h, ub = Classical.choose (hc1 h) := fun h => dif_pos h
  have hub : N.ρ ub ≠ 0 := by
    by_cases h : C.IsUnobstructed₂ D.β y
    · rw [hubEq h]; exact (Classical.choose_spec (hc1 h)).1
    · have : ub = 1 := dif_neg h
      rw [this, map_one]; exact one_ne_zero
  have hubP : ∀ _ : C.IsUnobstructed₂ D.β y, ∀ (R' : Type) [CommRing R'] (φ : N.T →+* R'), IsUnit (φ ub) →
      (dD D.β).map φ = 0 := by
    intro h; rw [hubEq h]; exact (Classical.choose_spec (hc1 h)).2
  let N4' := PointedEtaleNeighborhood.away (ρ0 := N.ρ) (ua * ub) (by rw [map_mul]; exact mul_ne_zero hua hub)
  let N4 := N.comp N4'
  let φ4 : N.T →+* N4.T := algebraMap N.T N4'.T
  have hφ4 : IsUnit (φ4 ua * φ4 ub) := by rw [← map_mul]; exact PointedEtaleNeighborhood.away_unit _ _
  have hρ4 : N4.ρ.comp φ4 = N.ρ := N4'.hρ
  let σ4 : bS D c →+* N4.T := (algebraMap A N4.T).comp s
  let e4 := e.map (fun p : bT D c × N.T => (p.1, φ4 p.2))
  have hBC4 := hBC B D c H C N.T N4.T φ4 ((algebraMap A N.T).comp s) r _ N.ρ N4.ρ hρ4 y e Ep rD dD f g
  have hSE4 : C.IsIdempotentChainMapData σ4 r N4.ρ y e4 (fun i => (Ep i).map φ4) := hBC4.1 hSE
  have hSD4 : C.IsMinimalModelOfSummand σ4 r N4.ρ (fun i => (Ep i).map φ4) rD (fun i => (dD i).map φ4) (fun i => (f i).map φ4)
      (fun i => (g i).map φ4) := hBC4.2 hSD
  have hdd4 : ∀ _ : C.IsUnobstructed₂ D.β y, (dD D.β).map φ4 = 0 := fun h =>
    hubP h N4.T φ4 (isUnit_of_mul_isUnit_right hφ4)
  have hc2 := fun hu : C.IsUnobstructed₂ D.β y =>
    hC2 B D c H C h0 N4.T σ4 r _ N4.ρ y e4 (fun i => (Ep i).map φ4) rD (fun i => (dD i).map φ4)
      (fun i => (f i).map φ4) (fun i => (g i).map φ4) hSE4 hSD4 hu (hdd4 hu)
  let uc : N4.T := if h : C.IsUnobstructed₂ D.β y then Classical.choose (hc2 h) else 1
  have hucEq : ∀ h, uc = Classical.choose (hc2 h) := fun h => dif_pos h
  have huc : N4.ρ uc ≠ 0 := by
    by_cases h : C.IsUnobstructed₂ D.β y
    · rw [hucEq h]; exact (Classical.choose_spec (hc2 h)).1
    · have : uc = 1 := dif_neg h
      rw [this, map_one]; exact one_ne_zero
  let N5' := PointedEtaleNeighborhood.away (ρ0 := N4.ρ) uc huc
  let N5 := N4.comp N5'
  let φ5 : N4.T →+* N5.T := algebraMap N4.T N5'.T
  have hφ5 : IsUnit (φ5 uc) := PointedEtaleNeighborhood.away_unit _ _
  let ψ : N.T →+* N5.T := φ5.comp φ4
  have hρψ : N5.ρ.comp ψ = N.ρ := RingHom.ext fun x => by
    have a := RingHom.congr_fun N5'.hρ (φ4 x)
    have b := RingHom.congr_fun N4'.hρ x
    exact a.trans b
  have hψa : IsUnit (ψ ua) := (isUnit_of_mul_isUnit_left hφ4).map φ5
  have hψb : IsUnit (ψ ub) := (isUnit_of_mul_isUnit_right hφ4).map φ5
  let σT : bS D c →+* N5.T := (algebraMap A N5.T).comp s
  let eT := e.map (fun p : bT D c × N.T => (p.1, ψ p.2))
  let EpT := fun i => (Ep i).map ψ
  let dDT := fun i => (dD i).map ψ
  let fT := fun i => (f i).map ψ
  let gT := fun i => (g i).map ψ
  have hBCT := hBC B D c H C N.T N5.T ψ ((algebraMap A N.T).comp s) r _ N.ρ N5.ρ hρψ y e Ep rD dD f g
  have hSET : C.IsIdempotentChainMapData σT r N5.ρ y eT EpT := hBCT.1 hSE
  have hSDT : C.IsMinimalModelOfSummand σT r N5.ρ EpT rD dDT fT gT := hBCT.2 hSD
  have hspanT : ∀ M : Matrix (Fin (rD D.β)) (Fin (rD D.β)) N5.T,
      M ∈ Submodule.span N5.T (Set.range fun h : H => gT D.β * C.hR σT r h D.β * fT D.β) := by
    intro M
    have hs := hspan N5.T ψ hψa M
    have eq : (fun h : H => gT D.β * C.hR σT r h D.β * fT D.β) =
        fun h => (g D.β * C.hR ((algebraMap A N.T).comp s) r h D.β * f D.β).map ψ := by
      funext h; rw [Matrix.map_mul, Matrix.map_mul]; rfl
    rw [eq]; exact hs
  obtain ⟨hlow, θ, hθS, hθy, hθe, hθt⟩ :=
    hN2 B D c H C h0 N5.T σT r _ N5.ρ y eT EpT rD dDT fT gT hSET hSDT hsim hspanT
  have hb := hB B D c H C h0 N5.T σT r _ N5.ρ y eT EpT rD dDT fT gT θ hSET hSDT hsim hspanT hlow hθS hθt
  have hdd := baseChangedDifferential_mul_self hP C σT r hSET.1
  obtain ⟨hpat, -, -, hch, hid, hEpE, -⟩ := id hSET
  obtain ⟨hdD, hbD, hvD, hdf, hgd, hgf, hfg⟩ := id hSDT
  have hI : firstDifferentialIdeal dDT D.β ≤ RingHom.ker N5.ρ := by
    rw [firstDifferentialIdeal, Ideal.span_le]
    rintro x ⟨a, b, rfl⟩
    exact RingHom.mem_ker.mpr (hvD D.β a b)
  have hlift : (Ideal.Quotient.lift (firstDifferentialIdeal dDT D.β) N5.ρ fun _ ha => RingHom.mem_ker.mp (hI ha)).comp θ = y := by
    refine RingHom.ext fun t => ?_
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (θ t)
    rw [RingHom.comp_apply, ← hx, Ideal.Quotient.lift_mk]
    exact hθy t x hx.symm
  refine ⟨N5.T, inferInstance, inferInstance, inferInstance, N5.ρ, N5.hρ, r, firstDifferentialIdeal dDT D.β, hI, θ, eT, hpat, hθS,
    hlift, hθe, ⟨rD, dDT, fT, gT, hdD, hlow, hbD, hdf, hgd, chainHomotopic_mul_self_of_idempotent hdd hch hid hEpE, hgf, chainHomotopic_trans₂ hfg hEpE,
    rfl, fun t => ⟨hθt t, hb⟩⟩, ?_⟩
  intro hu
  refine ⟨?_, ?_⟩
  · have h0' : dDT D.β = 0 := hubP hu N5.T ψ hψb
    rw [firstDifferentialIdeal, Ideal.span_eq_bot]
    rintro x ⟨a, b, rfl⟩
    rw [h0']
    rfl
  · intro L _ ψ'
    have hcs := Classical.choose_spec (hc2 hu)
    have hφ5' : IsUnit (φ5 (Classical.choose (hc2 hu))) := by rw [← hucEq hu]; exact hφ5
    have hcomp : (ψ'.comp θ).comp (levelwiseAlgebraMap D c) = (ψ'.comp (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))).comp σT := by
      rw [RingHom.comp_assoc, hθS]; rfl
    have hsumT : (eT.map fun p => (ψ'.comp (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))) p.2 * (ψ'.comp θ) p.1).sum = 1 := by
      have h1 := congrArg ψ' hθe
      rw [map_list_sum, List.map_map, map_one] at h1
      rw [← h1]
      congr 1
      apply List.map_congr_left
      intro p _
      simp only [Function.comp_apply, RingHom.comp_apply, map_mul]
    have hsum4 : (e4.map fun p => (ψ'.comp (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))) (φ5 p.2) * (ψ'.comp θ) p.1).sum ≠ 0 := by
      have eq : (e4.map fun p => (ψ'.comp (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))) (φ5 p.2) * (ψ'.comp θ) p.1) =
          (eT.map fun p => (ψ'.comp (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))) p.2 * (ψ'.comp θ) p.1) := by
        simp only [e4, eT, List.map_map]; rfl
      rw [eq, hsumT]; exact one_ne_zero
    have hact4 : ∀ t : bT D c, ((fun i => (g i).map φ4) D.β * C.tR σ4 r t D.β * (fun i => (f i).map φ4) D.β).map
        ((ψ'.comp (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))).comp φ5) = (ψ'.comp θ) t • (1 : Matrix (Fin (rD D.β)) (Fin (rD D.β)) L) := by
      intro t
      have key : ((fun i => (g i).map φ4) D.β * C.tR σ4 r t D.β * (fun i => (f i).map φ4) D.β).map
          ((ψ'.comp (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))).comp φ5) =
          ((gT D.β * C.tR σT r t D.β * fT D.β).map (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))).map ψ' := by
        simp only [Matrix.map_mul, Matrix.map_map]; rfl
      rw [key, hθt t]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, RingHom.comp_apply]
      split_ifs <;> simp
    have hsim' := ((hb L (ψ'.comp θ) (ψ'.comp (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))) hcomp
      (by rw [hsumT]; exact one_ne_zero)).2 ⟨ψ', rfl, rfl⟩).1
    exact hcs.2 N5.T φ5 hφ5' L (ψ'.comp θ) (ψ'.comp (Ideal.Quotient.mk (firstDifferentialIdeal dDT D.β))) hcomp hsum4 hact4 hsim'
