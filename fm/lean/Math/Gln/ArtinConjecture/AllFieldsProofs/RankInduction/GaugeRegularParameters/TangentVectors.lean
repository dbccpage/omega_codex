import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.BlockSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.RegularParameterCommutators
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing
open scoped ArtinAllFields.EF.Smo
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

theorem co_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (P : Blk D R) (b : BlockCoordinate D) :
    (P.map f).co b = f (P.co b) := by
  cases b <;> simp [Blk.co, Blk.map, Matrix.one_apply, apply_ite f]

theorem exists_der (𝔩 : Ideal (𝔹 O D)) [q : 𝔩.IsPrime] (hl : blks O D ≤ 𝔩)
    (a : 𝔹 O D ⧸ 𝔩) (E : DistinguishedWildPrimes D → Mat (2 * D.b) (𝔹 O D ⧸ 𝔩)) (hE : ∀ v, E v * E v = 0) :
    ∃ d : 𝔹 O D →+ 𝔹 O D ⧸ 𝔩, (∀ x y, d (x * y) = Ideal.Quotient.mk 𝔩 x * d y + Ideal.Quotient.mk 𝔩 y * d x) ∧
      (∀ x ∈ blks O D, d x = 0) ∧ d (uB O D).w = a ∧ ∀ v g i k, d ((uB O D).c v g i k) =
        (E v * ((uB O D).c v g).map (Ideal.Quotient.mk 𝔩) - ((uB O D).c v g).map (Ideal.Quotient.mk 𝔩) * E v) i k := by
  classical
  have : IsCNL (𝔹 O D ⧸ 𝔩) := Smo.isCompleteNoetherianLocal_quotient_of_le hl le_rfl q
  have hm : IsLocalHom (Ideal.Quotient.mkₐ O 𝔩) := ⟨fun x u => (IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔩) Ideal.Quotient.mk_surjective).1 x u⟩
  have h0 : IsBlk O ((uB O D).map (Ideal.Quotient.mkₐ O 𝔩)) :=
    (blks_le_ker_iff_isBlk (Ideal.Quotient.mkₐ O 𝔩)).1 (hl.trans Ideal.mk_ker.ge)
  have hK : IsLocalHom (algebraMap O (𝔹 O D ⧸ 𝔩)) := ⟨fun c u => by
    have := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔩) Ideal.Quotient.mk_surjective
    exact (AnalyticLocalRing.loc (O := O) (B := 𝔹 O D)).1 c (this.1 _ u)⟩
  have hA : IsLocalHom (algebraMap O (Smo.PS 1 (𝔹 O D ⧸ 𝔩))) := ⟨fun c u => hK.1 c (by
    simpa [IsScalarTower.algebraMap_apply O (𝔹 O D ⧸ 𝔩) (Smo.PS 1 (𝔹 O D ⧸ 𝔩)), MvPowerSeries.algebraMap_apply] using u.map MvPowerSeries.constantCoeff)⟩
  have hC : IsLocalHom (MvPowerSeries.C : (𝔹 O D ⧸ 𝔩) →+* Smo.PS 1 (𝔹 O D ⧸ 𝔩)) := ⟨fun c u => by
    simpa using u.map MvPowerSeries.constantCoeff⟩
  let C : (𝔹 O D ⧸ 𝔩) →+* Smo.PS 1 (𝔹 O D ⧸ 𝔩) := MvPowerSeries.C
  let ε : Smo.PS 1 (𝔹 O D ⧸ 𝔩) := MvPowerSeries.X 0
  let M := fun v g => (((uB O D).c v g).map (Ideal.Quotient.mk 𝔩)).map C
  let P : Blk D (Smo.PS 1 (𝔹 O D ⧸ 𝔩)) := ⟨C (Ideal.Quotient.mk 𝔩 (uB O D).w) + ε * C a,
    fun v g i => C (Ideal.Quotient.mk 𝔩 ((uB O D).δ v g i)),
    fun v g => (1 + ε • (E v).map C) * M v g * (1 - ε • (E v).map C)⟩
  have hz (v) : (E v).map C * (E v).map C = 0 := by
    rw [← Matrix.map_mul, hE, Matrix.map_zero _ (map_zero C)]
  have inv (v) : (1 - ε • (E v).map C) * (1 + ε • (E v).map C) = 1 := by
    simp [mul_add, sub_mul, hz]
  have expand (v g) : P.c v g = M v g + ε • (((E v) * ((uB O D).c v g).map (Ideal.Quotient.mk 𝔩) -
      ((uB O D).c v g).map (Ideal.Quotient.mk 𝔩) * E v).map C) - (ε * ε) • ((E v).map C * M v g * (E v).map C) := by
    simp only [P, M, Matrix.map_sub C (map_sub C), Matrix.map_mul, add_mul, one_mul, mul_sub, mul_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub]
    abel
  have hc : P.map (MvPowerSeries.constantCoeff : Smo.PS 1 (𝔹 O D ⧸ 𝔩) →+* _) = (uB O D).map (Ideal.Quotient.mk 𝔩) := by
    ext1
    · simp [Blk.map, P, C, ε]
    · funext v g i; simp [Blk.map, P, C]
    · funext v g; ext i k
      simp [Blk.map, expand, M, C, ε]
  have hm' (b : BlockCoordinate D) : MvPowerSeries.constantCoeff (P.co b) = Ideal.Quotient.mk 𝔩 (Ser.X O b) := by
    rw [← co_map, hc, co_map, uB, Rep.blk_co_of]
  have mem (b : BlockCoordinate D) : P.co b ∈ maximalIdeal (Smo.PS 1 (𝔹 O D ⧸ 𝔩)) := fun u => by
    have := u.map MvPowerSeries.constantCoeff
    rw [hm'] at this
    exact Ser.X_mem b (hm.1 _ this)
  have fX (b : BlockCoordinate D) : P.hom O (Ser.X O b) = P.co b := Ser.ev_X mem b
  have hf : IsLocalHom (P.hom O) := (Ser.isLocalHom_iff _).2 fun b => by rw [fX]; exact mem b
  have hmap : (uB O D).map (P.hom O) = P := Blk.map_hom mem
  have hP : IsBlk O P := by
    refine ⟨fun v i => ⟨fun g h => ?_, ?_, fun g hg => ?_⟩, fun v g i h e hg => ?_, fun v g h => ?_, fun v i k => ?_⟩
    · simpa [P, Blk.map] using congrArg C ((h0.chr v i).mul g h)
    · exact IsCont.localHom (h0.chr v i).cont C
    · simpa [P, Blk.map] using congrArg C ((h0.chr v i).tors g hg)
    · rw [← FlaggedLoci.map_epow (IsScalarTower.toAlgHom O (𝔹 O D ⧸ 𝔩) (Smo.PS 1 (𝔹 O D ⧸ 𝔩))) g.1 h]
      exact congrArg C (h0.wt v g i h e hg)
    · have e : M v (g * h) = M v g * M v h := by
        have := h0.mul v g h
        simp only [Blk.map, Ideal.Quotient.mkₐ_eq_mk] at this
        simp only [M]
        rw [← Matrix.map_mul]
        exact congrArg (fun X : Mat (2 * D.b) (𝔹 O D ⧸ 𝔩) => X.map C) this
      simp only [P, e, mul_assoc]
      rw [← mul_assoc (1 - ε • (E v).map C), inv, one_mul]
    · simp only [P, Matrix.mul_apply]
      exact IsCont.sum _ fun l _ => IsCont.mul (IsCont.sum _ fun j _ => IsCont.mul (IsCont.const _) (IsCont.localHom (h0.cont v j l) C)) (IsCont.const _)
  have hker : blks O D ≤ RingHom.ker (P.hom O) := (blks_le_ker_iff_isBlk _).2 (by rw [hmap]; exact hP)
  have cc (x : 𝔹 O D) : MvPowerSeries.constantCoeff (P.hom O x) = Ideal.Quotient.mk 𝔩 x := by
    let κ : Smo.PS 1 (𝔹 O D ⧸ 𝔩) →ₐ[O] 𝔹 O D ⧸ 𝔩 :=
      { (MvPowerSeries.constantCoeff : Smo.PS 1 (𝔹 O D ⧸ 𝔩) →+* 𝔹 O D ⧸ 𝔩) with
        commutes' := fun c => by simp [IsScalarTower.algebraMap_apply O (𝔹 O D ⧸ 𝔩) (Smo.PS 1 (𝔹 O D ⧸ 𝔩)), MvPowerSeries.algebraMap_apply] }
    have e : Ideal.Quotient.mkₐ O 𝔩 = κ.comp (P.hom O) := Ser.hom_ext _ _ fun b => by
      show _ = MvPowerSeries.constantCoeff (P.hom O (Ser.X O b))
      rw [fX, hm']; rfl
    exact (AlgHom.congr_fun e x).symm
  refine ⟨AddMonoidHom.mk' (fun x => MvPowerSeries.constantCoeff (MvPowerSeries.pderiv (R := 𝔹 O D ⧸ 𝔩) (0 : Fin 1) (P.hom O x)))
    (fun x y => by simp), fun x y => ?_, fun x hx => ?_, ?_, fun v g i k => ?_⟩
  · simp [cc]
  · simp [RingHom.mem_ker.1 (hker hx)]
  · have : P.hom O (uB O D).w = P.w := congrArg Blk.w hmap
    simp [this, P, C, ε, MvPowerSeries.pderiv_C]
  · have : P.hom O ((uB O D).c v g i k) = P.c v g i k := congrFun (congrFun (congrFun (congrFun (congrArg Blk.c hmap) v) g) i) k
    simp [this, expand, M, C, ε, MvPowerSeries.pderiv_C]

end ArtinAllFieldsProofs.RegularParameterCommutators
