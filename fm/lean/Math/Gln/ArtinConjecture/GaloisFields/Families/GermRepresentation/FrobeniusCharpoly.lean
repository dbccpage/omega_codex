import Gln.ArtinConjecture.GaloisFields.Statements.Germs.GermData
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.LimitFrobenius

set_option autoImplicit false
set_option maxHeartbeats 800000

open Polynomial NumberField Filter

noncomputable section

open ArtinSoluble in
theorem ArtinGalois.JG.germ_frobenius_charpoly_holds : ArtinGalois.JG.JetFrobeniusPolynomialsAgree := by
  unfold ArtinGalois.JG.JetFrobeniusPolynomialsAgree ArtinGalois.JG.Jets
  intro U V A _ _ _ _ π hπ ρ hρ P f hP hp hq φ hφ
  set S := U.M.S
  set Y := U.M.Y
  set ψ : Y.𝕋 →+* A := π.toRingHom.comp (V.j.comp (V.g.comp U.M.e.toRingHom)) with hψ
  unfold ArtinGalois.JG.IsRhoOf at hρ
  obtain ⟨ρY, hIs, r, hr, -, -, P0, hconj⟩ := hρ
  let v : QPlace := ⟨P, hP⟩
  let w := Place.ofQ U.B.p v
  have hK : ∀ g, g ∈ S.K ↔ toAbsoluteGalois U.B.p g ∈ DworkFamily.St.Gal U.Δ.d9.K := fun g => by rw [U.M.fits.K g, U.hK]
  have : NumberField U.Δ.d9.K := U.hK ▸ U.Gr.D.nK
  have hFr : w.IsFrob S.K (ofAbsGaloisRat U.B.p φ⁻¹) := ArtinGaloisProofs.GermFrobeniusPower.isFrob_ofAbsGaloisRat hK v hφ
  let g0 : S.GK := ⟨ofAbsGaloisRat U.B.p φ⁻¹, hFr.1⟩
  have hpP : w ∉ pPlaces U.B.p := by
    have hc : v.char ≠ U.B.p := fun e => hp (by rw [← e]; exact v.char_mem)
    intro h
    apply hc
    have h1 : (Place.ofSeq U.B.p fun _ => v).char = Filter.Germ.const U.B.p := h
    rw [Place.char_ofSeq] at h1
    exact Filter.Germ.const_inj.1 h1
  have hR : w ∉ S.R := by
    intro h
    obtain ⟨i, hi⟩ := (U.M.fits.R _).1 h
    have hs : {n | ArtinGalois.Fam.Lies P (U.Gr.D.q i n)}.Subsingleton := by
      intro a ha b hb
      have e : U.Gr.D.q i a = U.Gr.D.q i b :=
        IsDedekindDomain.HeightOneSpectrum.ext (ha.2.symm.trans hb.2)
      exact congrArg Prod.snd (U.Gr.D.hq (show (fun x : Fin U.Gr.D.r × ℕ => U.Gr.D.q x.1 x.2) (i, a) =
        (fun x : Fin U.Gr.D.r × ℕ => U.Gr.D.q x.1 x.2) (i, b) from e))
    have h2 := Filter.hyperfilter_le_cofinite hs.finite.compl_mem_cofinite
    obtain ⟨n, h3, h4⟩ := (hi.and h2).exists
    exact h4 h3
  have hpR : w ∉ S.pR := fun h => h.elim hpP hR
  have hfix : w.IsFixed := ⟨v.char, Place.char_ofSeq _⟩
  obtain ⟨α, β, hα, hβ, hαβ⟩ := U.fixed ρY hIs w hpP hfix g0 hFr
  have hK1 : ofAbsGaloisRat U.B.p φ⁻¹ ^ f ∈ S.K1 := by
    obtain ⟨-, -, -, -, hMt, -⟩ := U.Gr.initialFamilyOf
    have : FiniteDimensional ℚ U.Δ.d6.Mt := by
      have := U.Gr.A.finiteDimensional_Mt
      rw [hMt] at this
      have hle : U.Δ.d6.Mt ≤ U.Gr.D.F ⊔ U.Δ.d6.Mt := le_sup_right
      exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
        (IntermediateField.inclusion hle).injective
    have hFK : U.Gr.D.F ≤ U.Δ.d9.K := U.hK ▸ U.Gr.D.hFK
    have gs : ∀ k k' : DworkFamily.St.Fld, DworkFamily.St.Gal (k ⊔ k') = DworkFamily.St.Gal k ⊓ DworkFamily.St.Gal k' := fun k k' =>
      IntermediateField.fixingSubgroup_sup
    have hφf : φ ^ f ∈ DworkFamily.St.Gal (U.Δ.d9.K ⊔ U.Δ.d6.Mt) := by
      refine ArtinGaloisProofs.GermFrobeniusPower.pow_mem_gal hP hφ hq le_sup_left fun g hg hgK => ?_
      have := U.Gr.A.unr P hP ⟨hg, FrobeniusInertiaGalois₂.Gal_anti hFK hgK⟩
      rw [hMt, U.hK] at this
      exact FrobeniusInertiaGalois₂.Gal_anti (sup_le_sup_left le_sup_right _) this
    set g1 := (φ ^ f)⁻¹
    have hg1 : g1 ∈ DworkFamily.St.Gal (U.Δ.d9.K ⊔ U.Δ.d6.Mt) := inv_mem hφf
    have hg1' : g1 ∈ DworkFamily.St.Gal U.Δ.d9.K ⊓ DworkFamily.St.Gal U.Δ.d6.Mt := by
      rw [← gs]; exact hg1
    have hA : g1 ∈ DworkFamily.St.Gal U.Gr.A.Mt := by
      rw [hMt, gs]; exact ⟨FrobeniusInertiaGalois₂.Gal_anti hFK hg1'.1, hg1'.2⟩
    obtain ⟨-, hcc, hω⟩ := (U.Gr.A.hMt g1).1 hA
    have e : ofAbsGaloisRat U.B.p φ⁻¹ ^ f = ofAbsGaloisRat U.B.p g1 := by rw [← map_pow, inv_pow]
    have hKm : ofAbsGaloisRat U.B.p g1 ∈ S.K := (hK _).2 (by rw [toAbsGaloisRat_ofAbsGaloisRat]; exact hg1'.1)
    rw [e]
    refine S.mem_K1.2 ⟨S.mem_Kω.2 ⟨hKm, Units.val_eq_one.1 ?_⟩, ?_⟩
    · rw [U.M.fits.ω, toAbsGaloisRat_ofAbsGaloisRat, hω]
    · rw [U.M.fits.rot _ (S.K_le_F hKm), toAbsGaloisRat_ofAbsGaloisRat, hcc]
  have hunr : w.Unram S.K S.K1 := fun x hx => S.K1_unram w ⟨hx.1, S.K_le_F hx.2⟩
  obtain ⟨m, hm⟩ := (hFr.pow_mem_iff S.K1_le_K hunr f).1 hK1
  have hαf : ∀ i, α i ^ f = β i ^ f := fun i => by rw [hm, pow_mul, pow_mul, hαβ i]
  set ι : Y.𝕋 →+* AlgebraicClosure (FractionRing Y.𝕋) := algebraMap _ _ with hιd
  have hι : Function.Injective ι := by
    rw [hιd, IsScalarTower.algebraMap_eq Y.𝕋 (FractionRing Y.𝕋) (AlgebraicClosure (FractionRing Y.𝕋)),
      RingHom.coe_comp]
    exact (algebraMap (FractionRing Y.𝕋) (AlgebraicClosure (FractionRing Y.𝕋))).injective.comp
      (IsFractionRing.injective Y.𝕋 (FractionRing Y.𝕋))
  have sq : ∀ x : Y.𝕋, x = (-1) ^ U.B.p * ((-1) ^ U.B.p * x) := fun x => by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have uN : IsUnit ((-1 : Y.𝕋) ^ U.B.p) := isUnit_one.neg.pow _
  have uH : IsUnit ((Y.H w).coeff (Fintype.card (ZMod U.B.p))) := by
    have e := U.hecke.central_frob w hpR g0 hFr
    rw [ZMod.card, sq ((Y.H w).coeff U.B.p), ← e]
    exact uN.mul (Y.central g0).isUnit
  have uρ : IsUnit ((ρY.poly g0).coeff (Fintype.card (ZMod U.B.p))) := by
    have e := (U.hasRho.a ρY hIs).det g0
    simp only [ArtinSoluble.Det.det] at e
    rw [ZMod.card] at e ⊢
    rw [sq ((ρY.poly g0).coeff U.B.p), e]
    exact ((isUnit_one.neg).pow _).mul (Y.central g0).isUnit
  let M := r ⟨(g0 : 𝔾 U.B.p), S.K_le_kF g0.2⟩
  have hM : M.charpolyRev = (ρY.poly g0).map ψ := by
    have := congrArg (fun d => ArtinSoluble.Det.poly d g0) hr
    simp only [ArtinSoluble.Det.map_poly, ArtinSoluble.Det.of_poly] at this
    exact this.symm
  obtain ⟨k, N0, hN1, hN2⟩ := ArtinGaloisProofs.GermFrobeniusPower.core ι hι ψ f
    (Y.H w) (ρY.poly g0) (Matrix.diagonal α) (Matrix.diagonal β)
    (by rw [hα, ArtinGaloisProofs.GermFrobeniusPower.charpolyRev_diagonal]) (by rw [hβ, ArtinGaloisProofs.GermFrobeniusPower.charpolyRev_diagonal])
    (by rw [ArtinGaloisProofs.GermFrobeniusPower.charpoly_diag_pow, ArtinGaloisProofs.GermFrobeniusPower.charpoly_diag_pow]; simp only [hαf]) uH uρ M hM
  refine ⟨((ρ fun _ => φ⁻¹).val ^ f).charpoly, ⟨k, N0, ?_, ?_⟩, ⟨_, (ρ fun _ => φ⁻¹).val, rfl, rfl⟩⟩
  · rw [hN1]
    have : P.IsMaximal := hP
    have hex : ∃ w0 : RamanujanSelberg.Pl U.Gr.D.K, w0.asIdeal = P.under (𝓞 U.Gr.D.K) :=
      ⟨⟨P.under _, inferInstance, FrobeniusInertiaGalois₂.under_ne_bot _ P⟩, rfl⟩
    simp only [ArtinGalois.JG.GermOf]
    rw [dif_pos hex]
    have hMH := U.M.H (fun _ => v) (fun _ => hex.choose) hpR (fun _ => ⟨hP, hex.choose_spec.symm⟩)
    have hlead : ((V.j.comp V.g).comp U.M.e.toRingHom) (Y.H w).leadingCoeff ≠ 0 := by
      rw [ArtinGaloisProofs.GermFrobeniusPower.deg_of ι hι (Y.H w) (Matrix.diagonal α) (by rw [hα, ArtinGaloisProofs.GermFrobeniusPower.charpolyRev_diagonal]) uH]
      exact (uH.map _).ne_zero
    have h2 := ArtinGaloisProofs.GermFrobeniusPower.rev_map _ _ hlead
    erw [← hMH, Polynomial.map_map, h2, Polynomial.map_map]
    rfl
  · rw [hN2]
    refine ArtinGaloisProofs.GermFrobeniusPower.u2 f M _ ?_
    have hmem : ofSeq U.B.p (fun _ => φ⁻¹) ∈ S.kF := S.K_le_kF g0.2
    rw [hconj _ hmem, Matrix.charpoly_mul_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      one_mul]
    have hb : Function.Bijective (fun a : Fin U.B.p => ((a : ℕ) : ZMod U.B.p)) := by
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun a b h => Fin.ext ?_, by simp [ZMod.card]⟩
      have := congrArg ZMod.val h
      simp only [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
      exact this
    let e := Equiv.ofBijective _ hb
    have hre : (Matrix.of fun a b : Fin U.B.p => r ⟨ofSeq U.B.p (fun _ => φ⁻¹), hmem⟩ ((a : ℕ) : ZMod U.B.p)
        ((b : ℕ) : ZMod U.B.p)) = Matrix.reindex e.symm e.symm M := by
      ext a b
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_symm, e,
        Equiv.ofBijective_apply]
      rfl
    rw [hre, Matrix.charpoly_reindex]
