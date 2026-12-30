import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalLifting.TameInertia
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.LocalAuxiliaryPrimes
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton IsLocalRing

theorem th_one {n : ℕ} {A : Type} [CommRing A] (X : GL (Fin n) A) : th 1 X = X := if_pos rfl

theorem signMatrix_one₂ {n : ℕ} {A : Type} [CommRing A] : sg n A 1 = 1 := by
  simp [sg]

theorem locQ : ArtinGalois.DeformationLinkStatements.LocQ := by
  intro p _ δ s F A _ J h7 hOk hA hJf hJJ ρ Q n d hρ hQ hkF hφs hIs hd1 hdp hB
  have := hA.noeth
  have := hA.loc
  have hjac : Ring.jacobson A = maximalIdeal A := ringJacobson_eq_maximalIdeal A
  have : IsAdicComplete (maximalIdeal A) A := hjac ▸ hA.isAdicComplete₂
  have : Finite (A ⧸ maximalIdeal A) := hjac ▸ hA.fin
  have hJ : J ≠ ⊤ := fun h => by
    rw [h, Ideal.top_mul] at hJJ
    exact (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 (hJJ ▸ bot_le))
  have := quot_local hJ
  have hjacJ : Ring.jacobson (A ⧸ J) = maximalIdeal (A ⧸ J) := ringJacobson_eq_maximalIdeal _
  have hF : FiniteDimensional ℚ F := hOk.tr.1
  have := CharactersWithLocalConditions.nf F
  obtain ⟨hPm, hpP⟩ := hQ.max ()
  have hφa : IsFrob F (Q.P ()) (Q.φ ())⁻¹ := hQ.frob ()
  have hτ : TameGen p F (Q.P ()) (Q.τ ()) := hQ.tame ()
  have hq : GaloisComparison.qq F (Q.P ()) ≡ 1 [MOD p ^ n] := hQ.norm ()
  set P := Q.P () with hPdef
  set φ := Q.φ () with hφdef
  set τ := Q.τ () with hτdef
  have hδ : ∀ g ∈ loc F P, chi δ g = 1 := fun g hg => chi_one_of
    ((IntermediateField.mem_fixingSubgroup_iff _ _).1 (hkF hg) δ
      (show δ ∈ F ⊔ IntermediateField.adjoin ℚ {δ} from
        le_sup_right (a := F) (IntermediateField.mem_adjoin_simple_self ℚ δ)))
  obtain ⟨e0, ⟨he0, hc0, hcong0⟩, hτv⟩ := hB
  obtain ⟨e, he, hee⟩ := idem_lift hJJ e0 he0
  obtain ⟨Φ, hΦ, hΦc⟩ := comm_lift hJ he (ρ φ) (by rw [hee]; exact hc0)
  have hpn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  have hT : (1 + (d - 1) • e) ^ (p ^ n) = 1 := by rw [one_add_smul_idempotent_pow he, hdp, sub_self, zero_smul, add_zero]
  let Tu : GL (Fin p) A := ⟨1 + (d - 1) • e, (1 + (d - 1) • e) ^ (p ^ n - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hpn, hT], by rw [← pow_succ, Nat.sub_add_cancel hpn, hT]⟩
  have hTΦ : Commute Tu Φ := Units.ext ((Commute.one_left _).add_left (hΦc.smul_left _))
  have hTmap : Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) Tu = ρ τ := by
    apply Units.ext
    show (Ideal.Quotient.mk J).mapMatrix (1 + (d - 1) • e) = (ρ τ).val
    rw [hτv, ← hee]
    ext i k
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  have hφl' : φ⁻¹ ∈ loc F P := LocalLiftingRing.B.frob_loc hF hPm hφa
  have hφl : φ ∈ loc F P := by simpa using inv_mem hφl'
  have hτl : τ ∈ loc F P := LocalLiftingRing.B.mem_loc_of_mem_inertia hτ.1
  obtain ⟨eD, heD⟩ := exists_deg hF hPm hφa (oo p A (maximalIdeal A)) (zero_lt_oo p A _)
    (fun i j h => levelExponent_dvd_of_le p A _ h)
  obtain ⟨t, thom, tτ, tφ, Nt, hNt, ht0⟩ := exists_tame hF hPm hpP hφa hτ hq
  let x : GeneralLinearSemidirectSign p A := ⟨Φ⁻¹, 1⟩
  let y : GeneralLinearSemidirectSign p A := ⟨Tu, 1⟩
  have hxy : Commute x y := by
    show (⟨Φ⁻¹, 1⟩ : GeneralLinearSemidirectSign p A) * ⟨Tu, 1⟩ = ⟨Tu, 1⟩ * ⟨Φ⁻¹, 1⟩
    rw [semidirectGL_mk_mul_mk, semidirectGL_mk_mul_mk, th_one, th_one, (hTΦ.inv_right).eq]
  have hy : y ^ (p ^ n) = 1 := by
    show (⟨Tu, 1⟩ : GeneralLinearSemidirectSign p A) ^ (p ^ n) = 1
    rw [semidirectGL_mk_one_pow]
    exact SemidirectProduct.ext (Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hT)) rfl
  have hpo : ∀ i j, i ≤ j → ReductionModIdealPow (maximalIdeal A) i (x ^ oo p A (maximalIdeal A) j) = 1 :=
    fun i j h => Md_pow_oo_eq_one p A _ h x
  have : NeZero (p ^ n) := ⟨hpn.ne'⟩
  obtain ⟨σt, hσt, hhom⟩ := lev_hom (I := maximalIdeal A) (loc F P)
    (fun j g => x ^ eD j g * y ^ (t g).val)
    (fun j g hg => by
      rw [map_mul, map_mul, ← reductionModIdealPow_pow_mod (hpo j j le_rfl) (eD (j + 1) g), heD.comp j (j + 1) (by omega) g hg])
    (fun j a ha b hb => by
      rw [heD.hom j a ha b hb, thom a ha b hb, ZMod.val_add, pow_mod_of hy, map_mul,
        reductionModIdealPow_pow_mod (hpo j j le_rfl), ← map_mul, pow_add, pow_add, (hxy.pow_pow _ _).mul_mul_mul_comm])
  have hr : ∀ g ∈ loc F P, (σt g).right = 1 := fun g hg => by
    have h0 := ((reductionModIdealPow_eq_iff 0 _ _).1 (hσt g hg 0)).2
    rw [h0, SemidirectProduct.mul_right, right_pow, right_pow]
    simp [x, y]
  let σ : AutomorphyLiftingStatement.Rep p A := fun g => (σt g).left
  have σt_eq : ∀ g ∈ loc F P, σt g = ⟨σ g, chi δ g⟩ := fun g hg =>
    SemidirectProduct.ext rfl (by rw [hr g hg, hδ g hg])
  have hX0 : ∀ j, ReductionModIdealPow (maximalIdeal A) j (x ^ 0 * y ^ (0 : ZMod (p ^ n)).val) = 1 := fun j => by
    rw [ZMod.val_zero, pow_zero, pow_zero, mul_one, map_one]
  have hs1 : σt 1 = 1 := hom_one hhom
  have hσφ' : σt φ⁻¹ = x := eq_of_forall_reductionModIdealPow_eq (I := maximalIdeal A) fun j => by
    rw [hσt _ hφl' j, heD.frob j, tφ, ZMod.val_zero, pow_zero, mul_one, reductionModIdealPow_pow_mod (hpo j j le_rfl), pow_one]
  have hΦx : (⟨Φ, 1⟩ : GeneralLinearSemidirectSign p A) * x = 1 := by
    show (⟨Φ, 1⟩ : GeneralLinearSemidirectSign p A) * ⟨Φ⁻¹, 1⟩ = 1
    rw [semidirectGL_mk_mul_mk, th_one, mul_inv_cancel, mul_one]; rfl
  have hσφ : σ φ = Φ := by
    have h2 : σt φ * x = 1 := by rw [← hσφ', ← hhom φ hφl φ⁻¹ hφl', mul_inv_cancel, hs1]
    have h3 : σt φ = ⟨Φ, 1⟩ := mul_right_cancel (h2.trans hΦx.symm)
    exact congrArg SemidirectProduct.left h3
  have hστ : σ τ = Tu := by
    have h3 : σt τ = y := eq_of_forall_reductionModIdealPow_eq (I := maximalIdeal A) fun j => by
      rw [hσt _ hτl j, heD.ine j τ hτ.1, tτ, pow_zero, one_mul, ZMod.val_one_eq_one_mod, pow_mod_of hy, pow_one]
    exact congrArg SemidirectProduct.left h3
  refine ⟨σ, ⟨ghom_of_gp_mk_mul fun a ha b hb => ?_, fun N => ?_⟩, fun g hg => ?_, ⟨e, ⟨he, ?_, ?_⟩, ?_⟩⟩
  · rw [← σt_eq _ (mul_mem ha hb), ← σt_eq a ha, ← σt_eq b hb]; exact hhom a ha b hb
  · obtain ⟨N', hN', h0⟩ := heD.sm N
    refine ⟨_, LocalLiftingRing.Gal_nhds (N' ⊔ Nt) (AutomorphyLiftingStatement.fd_sup hN' hNt), fun g hgN hg i j => ?_⟩
    have := hσt g hg N
    rw [h0 g hg (CharactersWithLocalConditions.Gal_anti le_sup_left hgN), ht0 g hg (CharactersWithLocalConditions.Gal_anti le_sup_right hgN), hX0,
      ← map_one (ReductionModIdealPow (maximalIdeal A) N)] at this
    have h1 := ((reductionModIdealPow_eq_iff N _ _).1 this).1 i j
    rw [hjac, Matrix.sub_apply]; exact h1
  ·
    let ρt : G → GeneralLinearSemidirectSign p (A ⧸ J) := fun g => ⟨ρ g, 1⟩
    have hρh : IsHom (loc F P) ρ := fun a ha b hb => by
      rw [hρ.hom a (loc_gal ha) b (loc_gal hb), hδ a ha, th_one]
    have hρt : IsHom (loc F P) ρt := fun a ha b hb => by
      show (⟨ρ (a * b), 1⟩ : GeneralLinearSemidirectSign p (A ⧸ J)) = ⟨ρ a, 1⟩ * ⟨ρ b, 1⟩
      rw [semidirectGL_mk_mul_mk, th_one, hρh a ha b hb, mul_one]
    have hρinv : ρ φ⁻¹ = (ρ φ)⁻¹ := by
      refine eq_inv_of_mul_eq_one_right ?_
      rw [← hρh φ hφl φ⁻¹ hφl', mul_inv_cancel, hom_one hρh]
    have hxm : semidirectGLMap (Ideal.Quotient.mk J) x = ρt φ⁻¹ := by
      refine SemidirectProduct.ext ?_ rfl
      show Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) Φ⁻¹ = ρ φ⁻¹
      rw [map_inv, hΦ, hρinv]
    have hym : semidirectGLMap (Ideal.Quotient.mk J) y = ρt τ := SemidirectProduct.ext hTmap rfl
    have key : ∀ (j : ℕ) (z : GeneralLinearSemidirectSign p A), ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (semidirectGLMap (Ideal.Quotient.mk J) z) =
        semidirectGLMap (piJ hJ j) (ReductionModIdealPow (maximalIdeal A) j z) := fun j z => by
      show semidirectGLMap _ (semidirectGLMap _ z) = semidirectGLMap _ (semidirectGLMap _ z)
      rw [semidirectGLMap_comp, semidirectGLMap_comp, quotientPowMap_comp_mk]
    have hpJ : (p : A ⧸ J) ∈ maximalIdeal (A ⧸ J) := by
      have := mk_max hJ (hjac ▸ hA.ch)
      rwa [map_natCast] at this
    have hcont : LocalLiftingRing.Cont (loc F P) (maximalIdeal (A ⧸ J)) ρ := fun N => by
      obtain ⟨U, hU, h⟩ := hρ.cont N
      exact ⟨U, hU, fun g hgU hg i k => by rw [← hjacJ]; exact h g hgU (loc_gal hg) i k⟩
    have hun : ∀ g ∈ Ine P ⊓ Gal F, EntriesInIdeal₃ (maximalIdeal (A ⧸ J)) ((ρ g).val - 1) := fun g hg i k => by
      have := hρ.red g hg.2 i k
      rw [chi_one_of (hIs g hg), signMatrix_one₂, hjacJ] at this
      rwa [Matrix.sub_apply]
    have hτp : ρ τ ^ (p ^ n) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, hτv, one_add_smul_idempotent_pow he0, ← map_pow, hdp, map_one, sub_self, zero_smul, add_zero,
        Units.val_one]
    have htk := tame_key hpJ hτ ρ hρh hcont hun hτp t thom tτ ⟨Nt, hNt, ht0⟩
    have hcm : Commute (ρt φ⁻¹) (ρt τ) := by rw [← hxm, ← hym]; exact hxy.map _
    apply Units.ext
    refine sep_quot (J := J) fun j => ?_
    obtain ⟨U, hU1, hU2⟩ := hcont j
    obtain ⟨N1, hN1, hN1U⟩ := LocalLiftingRing.nhds_Gal hU1
    obtain ⟨N2, hN2, h2⟩ := heD.sm j
    have hN := AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup hN1 hN2) hNt
    obtain ⟨a, σ', u, hσ', hu, huN, rfl⟩ := LocalLiftingRing.B.exists_eq_inertia_mul_pow_mul hF hPm hφa _ hN g hg
    have hu1 : u ∈ Gal N1 := CharactersWithLocalConditions.Gal_anti (le_sup_left.trans le_sup_left) huN
    have hu2 : u ∈ Gal N2 := CharactersWithLocalConditions.Gal_anti (le_sup_right.trans le_sup_left) huN
    have hu3 : u ∈ Gal Nt := CharactersWithLocalConditions.Gal_anti le_sup_right huN
    have hσl := LocalLiftingRing.B.mem_loc_of_mem_inertia hσ'
    have e2 : ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt u) = 1 := by
      rw [← map_one (ReductionModIdealPow (maximalIdeal (A ⧸ J)) j)]
      refine (reductionModIdealPow_eq_iff j _ _).2 ⟨fun i k => ?_, rfl⟩
      have := hU2 u (hN1U hu1) hu i k
      rwa [Matrix.sub_apply] at this
    have e1 : ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt σ') =
        ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt τ ^ (t σ').val) := by
      refine (reductionModIdealPow_eq_iff j _ _).2 ⟨?_, ?_⟩
      · show CongrModIdealPow _ j (ρ σ').val ((⟨ρ τ, 1⟩ : GeneralLinearSemidirectSign p (A ⧸ J)) ^ (t σ').val).left.val
        rw [semidirectGL_mk_one_pow]; exact htk j σ' hσ'
      · show (1 : ℤˣ) = ((⟨ρ τ, 1⟩ : GeneralLinearSemidirectSign p (A ⧸ J)) ^ (t σ').val).right
        rw [semidirectGL_mk_one_pow]
    have tpw : ∀ b : ℕ, t (φ⁻¹ ^ b) = 0 := fun b => by
      induction b with
      | zero =>
        have := thom 1 (one_mem _) 1 (one_mem _)
        simpa using this
      | succ b ih => rw [pow_succ, thom _ (pow_mem hφl' b) _ hφl', ih, tφ, add_zero]
    have tg : t (σ' * φ⁻¹ ^ a * u) = t σ' := by
      rw [thom _ (mul_mem hσl (pow_mem hφl' a)) _ hu, thom _ hσl _ (pow_mem hφl' a), tpw, ht0 u hu hu3,
        add_zero, add_zero]
    have e3 : ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt (σ' * φ⁻¹ ^ a * u)) =
        ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt φ⁻¹ ^ a * ρt τ ^ (t σ').val) := by
      rw [hρt _ (mul_mem hσl (pow_mem hφl' a)) _ hu, hρt _ hσl _ (pow_mem hφl' a), hom_pow hρt hφl', map_mul,
        e2, mul_one, map_mul, e1, ← map_mul, ((hcm.pow_pow a _).eq).symm]
    have e4 : ReductionModIdealPow (maximalIdeal A) j (σt (σ' * φ⁻¹ ^ a * u)) =
        ReductionModIdealPow (maximalIdeal A) j (x ^ a * y ^ (t σ').val) := by
      rw [hσt _ hg j, deg_dec hF hPm hφa heD j hσ' hu (h2 u hu hu2), tg, map_mul, map_mul,
        reductionModIdealPow_pow_mod (hpo j j le_rfl)]
    have e5 : ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (semidirectGLMap (Ideal.Quotient.mk J) (σt (σ' * φ⁻¹ ^ a * u))) =
        ReductionModIdealPow (maximalIdeal (A ⧸ J)) j (ρt (σ' * φ⁻¹ ^ a * u)) := by
      rw [key, e4, ← key, map_mul, map_pow, map_pow, hxm, hym, e3]
    exact ((reductionModIdealPow_eq_iff j _ _).1 e5).1
  · rw [hσφ]; exact hΦc
  · exact cong_lift hee hcong0
  · rw [hστ]

end ArtinGaloisProofs.LocalAuxiliaryPrimes

theorem ArtinGalois.DeformationLinkStatements.locUnr_holds : ArtinGalois.DeformationLinkStatements.LocUnr := ArtinGaloisProofs.LocalAuxiliaryPrimes.locUnr
theorem ArtinGalois.DeformationLinkStatements.locQ_holds : ArtinGalois.DeformationLinkStatements.LocQ := ArtinGaloisProofs.LocalAuxiliaryPrimes.locQ
