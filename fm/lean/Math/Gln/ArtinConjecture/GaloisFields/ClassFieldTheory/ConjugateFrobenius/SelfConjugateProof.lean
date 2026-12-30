import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.ConjugateFrobenius.ComplexConjugation
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open scoped NumberField Pointwise
open IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.RamifiedPrimeReciprocity
open DworkFamily.St (Fld Zb AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)

theorem idealReciprocity_holds : IdealSelfConjugate := by
  intro h0 B D A L hL hKt P f hP hp hf i j hij hx c hc
  classical
  have := hL
  have := hP
  haveI : Fintype D.P := (ArtinGaloisProofs.LocalArtinImage.P_finite A).fintype
  have hRi : ((A.t i)⁻¹ • P).IsMaximal := smul_max _ hP
  have hRj : ((A.t j)⁻¹ • P).IsMaximal := smul_max _ hP
  obtain ⟨ni, hni, hdi⟩ := deg_conj (k := D.kF ⊔ A.M) hf (map_sup_le_of_le A hKt i)
  obtain ⟨nj, hnj, hdj⟩ := deg_conj (k := D.kF ⊔ A.M) hf (map_sup_le_of_le A hKt j)
  set vi := pl A _ hRi with hvi
  set vj := pl A _ hRj with hvj
  by_cases hij' : vi = vj
  · left
    have e : ((A.t j)⁻¹ • P).under (𝓞 ↥(D.kF ⊔ A.M)) = ((A.t i)⁻¹ • P).under (𝓞 ↥(D.kF ⊔ A.M)) :=
      congrArg HeightOneSpectrum.asIdeal hij'.symm
    exact ArtinGalois.Fam.LocalArtinImage.galTrans_holds _ (ArtinGaloisProofs.CMFieldArtinMap.fd_k A) _ _ hRj hRi e
  right
  set H := WeilDeligneTheory.hecke (D.kF ⊔ A.M) (thA A) with hH
  have Wi : (A.t i)⁻¹ * f * A.t i ∈ WeilDeligneTheory.WW (D.kF ⊔ A.M) ((A.t i)⁻¹ • P) := WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, hdi⟩
  have Wj : (A.t j)⁻¹ * f * A.t j ∈ WeilDeligneTheory.WW (D.kF ⊔ A.M) ((A.t j)⁻¹ • P) := WeilDeligneTheory.mem_weilGroup_iff_exists_isDeg.2 ⟨_, hdj⟩
  let bi : (vi.adicCompletion ↥(D.kF ⊔ A.M))ˣ :=
    WeilDeligneTheory.weilReciprocityMap ⟨D.kF ⊔ A.M, inferInstance, vi, _, hRi, rfl⟩ ⟨_, Wi⟩
  let bj : (vj.adicCompletion ↥(D.kF ⊔ A.M))ˣ :=
    WeilDeligneTheory.weilReciprocityMap ⟨D.kF ⊔ A.M, inferInstance, vj, _, hRj, rfl⟩ ⟨_, Wj⟩
  have Hi : H (WeilDeligneTheory.F.atI vi bi) = thA A ⟨_, hdi.1⟩ := hecke_localReciprocity₃ (continuous_thetaCharacter₂ A) vi _ hRi rfl ⟨_, Wi⟩ ⟨_, hdi.1⟩ rfl
  have Hj : H (WeilDeligneTheory.F.atI vj bj) = thA A ⟨_, hdj.1⟩ := hecke_localReciprocity₃ (continuous_thetaCharacter₂ A) vj _ hRj rfl ⟨_, Wj⟩ ⟨_, hdj.1⟩ rfl
  have vbi : Valued.v (bi : vi.adicCompletion ↥(D.kF ⊔ A.M)) = WithZero.exp (ni : ℤ) :=
    (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨D.kF ⊔ A.M, inferInstance, vi, _, hRi, rfl⟩ ⟨_, Wi⟩).trans
      (congrArg WithZero.exp (WeilDeligneTheory.IsDeg.deg_eq hdi))
  have vbj : Valued.v (bj : vj.adicCompletion ↥(D.kF ⊔ A.M)) = WithZero.exp (nj : ℤ) :=
    (WeilDeligneTheory.F.rec_val ClassFieldsTheory.classFieldTheory_of_reciprocity ⟨D.kF ⊔ A.M, inferInstance, vj, _, hRj, rfl⟩ ⟨_, Wj⟩).trans
      (congrArg WithZero.exp (WeilDeligneTheory.IsDeg.deg_eq hdj))
  have hθ : thA A ⟨_, hdi.1⟩ = thA A ⟨_, hdj.1⟩ := congrArg Multiplicative.ofAdd hx
  set α := WeilDeligneTheory.F.atI vi bi * (WeilDeligneTheory.F.atI vj bj)⁻¹ with hα
  have Hα : H α = 1 := by rw [hα, map_mul, map_inv, Hi, Hj, hθ, mul_inv_cancel]
  have hmem : α ^ ArtinSoluble.CFT.classNo (D.kF ⊔ A.M) ∈ (WeilDeligneTheory.principalIdele₄ ↥(D.kF ⊔ A.M)).range ⊔ WeilDeligneTheory.IdelesUnitOutside₂ ∅ :=
    Subgroup.pow_index_mem _ α
  obtain ⟨_, ⟨x0, rfl⟩, z, hz, hyz⟩ := Subgroup.mem_sup.1 hmem
  set h := ArtinSoluble.CFT.classNo (D.kF ⊔ A.M) with hh
  have hpos : 0 < h := Nat.pos_of_ne_zero (by rw [hh]; exact ArtinSoluble.CFT.classNo_ne (k := D.kF ⊔ A.M))
  have Hz : H z = 1 := by
    have := congrArg H hyz
    rw [map_mul, hecke_principal (continuous_thetaCharacter₂ A), one_mul, map_pow, Hα, one_pow] at this
    exact this
  set T0 : Finset (HeightOneSpectrum (𝓞 ↥(D.kF ⊔ A.M))) :=
    Finset.univ.image (wv A) ∪ Finset.univ.image (wb A) with hT0
  have pT0 : ∀ w ∈ T0, (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∈ w.asIdeal := by
    intro w hw
    rcases Finset.mem_union.1 hw with h1 | h1 <;> obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h1
    · exact p_mem_smallPlace A v
    · exact p_mem_conjugateSmallPlace A v
  have npi : (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∉ vi.asIdeal := by
    rw [hvi, place_asIdeal_eq_under₃, ArtinGaloisProofs.LocalArtinImage.natCast_mem_under]; exact p_not_mem _ hp
  have npj : (B.p : 𝓞 ↥(D.kF ⊔ A.M)) ∉ vj.asIdeal := by
    rw [hvj, place_asIdeal_eq_under₃, ArtinGaloisProofs.LocalArtinImage.natCast_mem_under]; exact p_not_mem _ hp
  have hU : ∀ w, w ∉ T0 → ∀ b : (w.adicCompletion ↥(D.kF ⊔ A.M))ˣ,
      Valued.v (b : w.adicCompletion ↥(D.kF ⊔ A.M)) = 1 → H (WeilDeligneTheory.F.atI w b) = 1 := by
    intro w hw b hb
    obtain ⟨R, hR, hRw⟩ := WeilDeligneTheory.exists_over (D.kF ⊔ A.M) w
    refine hecke_unit_eq_one_of_unramified (continuous_thetaCharacter₂ A) w R hR hRw (fun g hg => ?_) b hb
    have ns : ¬ LieOverSamePlace A.Gv R A.Pv := fun hs => by
      obtain ⟨v, hv⟩ := small_mem A R hR hs
      exact hw (Finset.mem_union_left _ (Finset.mem_image.2 ⟨v, Finset.mem_univ _,
        HeightOneSpectrum.ext (hv.symm.trans hRw)⟩))
    have nc : ¬ LieOverSamePlace A.Gv R (A.c0 • A.Pv) := fun hs => by
      obtain ⟨v, hv⟩ := exists_under_eq_conjugatePlace A R hR hs
      exact hw (Finset.mem_union_right _ (Finset.mem_image.2 ⟨v, Finset.mem_univ _,
        HeightOneSpectrum.ext (hv.symm.trans hRw)⟩))
    have := A.isW.ram R hR ns nc g ⟨hg, g.2⟩
    show Multiplicative.ofAdd (A.a g) = 1
    rw [this]; rfl
  obtain ⟨_, hcm, -⟩ := ArtinGalois.Fam.GaloisReciprocityTransfer.compositumCMStructure_holds B D A
  have hRe : ∀ v b, H (WeilDeligneTheory.F.atR v b) = 1 := fun v _ =>
    absurd v.2 (NumberField.InfinitePlace.not_isReal_iff_isComplex.2 (hcm.to_isTotallyComplex.isComplex v.1))
  have hzU : ∀ w : HeightOneSpectrum (𝓞 ↥(D.kF ⊔ A.M)),
      Valued.v (WeilDeligneTheory.evI w z : w.adicCompletion ↥(D.kF ⊔ A.M)) = 1 := fun w => WeilDeligneTheory.mem_idelesUnitOutside₂.1 hz w (by simp)
  have dz := decomp H (continuous_hecke₂ (continuous_thetaCharacter₂ A)) hRe (hecke_complexPlaces (continuous_thetaCharacter₂ A)) T0 hU z (fun w _ => hzU w)
  have vα : ∀ w, Valued.v ((WeilDeligneTheory.evI w α : (w.adicCompletion ↥(D.kF ⊔ A.M))ˣ) : w.adicCompletion ↥(D.kF ⊔ A.M)) =
      WithZero.exp ((if w = vi then (ni : ℤ) else 0) - (if w = vj then (nj : ℤ) else 0)) := by
    intro w
    rw [hα, map_mul, map_inv]
    rcases eq_or_ne w vi with rfl | hwi
    · rw [(WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele vi bi).self, (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele vj bj).ne hij', inv_one, mul_one, vbi, if_pos rfl, if_neg hij',
        sub_zero]
    · rcases eq_or_ne w vj with rfl | hwj
      · rw [(WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele vi bi).ne hwi, (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele vj bj).self, one_mul, Units.val_inv_eq_inv_val, map_inv₀, vbj,
          if_neg hwi, if_pos rfl, zero_sub, WithZero.exp_neg]
      · rw [(WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele vi bi).ne hwi, (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele vj bj).ne hwj, inv_one, mul_one, if_neg hwi, if_neg hwj,
          sub_zero, Units.val_one, map_one, WithZero.exp_zero]
  have key : ∀ w : HeightOneSpectrum (𝓞 ↥(D.kF ⊔ A.M)),
      w.valuation ↥(D.kF ⊔ A.M) (x0 : ↥(D.kF ⊔ A.M)) =
        (Valued.v ((WeilDeligneTheory.evI w α : (w.adicCompletion ↥(D.kF ⊔ A.M))ˣ) : w.adicCompletion ↥(D.kF ⊔ A.M))) ^ h := by
    intro w
    have e1 := congrArg (fun a => Valued.v ((WeilDeligneTheory.evI w a : (w.adicCompletion ↥(D.kF ⊔ A.M))ˣ) :
      w.adicCompletion ↥(D.kF ⊔ A.M))) hyz
    simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, Valuation.map_mul, Valuation.map_pow,
      hzU w, mul_one, WeilDeligneTheory.ideleComponent_principalIdele₂, Units.coe_map, MonoidHom.coe_coe] at e1
    exact (WeilDeligneTheory.F.val_alg w _).symm.trans e1
  set ord : HeightOneSpectrum (𝓞 ↥(D.kF ⊔ A.M)) → ℤ :=
    fun w => WithZero.log (w.valuation ↥(D.kF ⊔ A.M) (x0 : ↥(D.kF ⊔ A.M))) with hord_def
  have hord : ∀ w, ord w = (if w = vi then (h : ℤ) * ni else 0) - (if w = vj then (h : ℤ) * nj else 0) := by
    intro w
    simp only [hord_def]
    rw [key w, vα w, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul]
    split_ifs <;> ring
  have ez : ∀ w ∈ T0, WeilDeligneTheory.evI w z =
      (Units.map (algebraMap ↥(D.kF ⊔ A.M) (w.adicCompletion ↥(D.kF ⊔ A.M))).toMonoidHom x0)⁻¹ := by
    intro w hw
    have hwi : w ≠ vi := fun e => npi (by rw [← e]; exact pT0 w hw)
    have hwj : w ≠ vj := fun e => npj (by rw [← e]; exact pT0 w hw)
    have hα1 : WeilDeligneTheory.evI w α = 1 := by
      rw [hα, map_mul, map_inv, (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele vi bi).ne hwi, (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele vj bj).ne hwj, inv_one, mul_one]
    have e := congrArg (WeilDeligneTheory.evI w) hyz
    rw [map_mul, map_pow, hα1, one_pow, WeilDeligneTheory.ideleComponent_principalIdele₂] at e
    exact eq_inv_of_mul_eq_one_right e
  have P1 : ∏ w ∈ T0, H (WeilDeligneTheory.F.atI w
      (Units.map (algebraMap ↥(D.kF ⊔ A.M) (w.adicCompletion ↥(D.kF ⊔ A.M))).toMonoidHom x0)) = 1 := by
    have e : ∏ w ∈ T0, H (WeilDeligneTheory.F.atI w (WeilDeligneTheory.evI w z)) = ∏ w ∈ T0, (H (WeilDeligneTheory.F.atI w
        (Units.map (algebraMap ↥(D.kF ⊔ A.M) (w.adicCompletion ↥(D.kF ⊔ A.M))).toMonoidHom x0)))⁻¹ :=
      Finset.prod_congr rfl fun w hw => by rw [ez w hw, map_inv, map_inv]
    rw [← dz, Hz, Finset.prod_inv_distrib] at e
    exact inv_eq_one.1 e.symm
  have disj : Disjoint (Finset.univ.image (wv A)) (Finset.univ.image (wb A)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨v', -, e⟩ := Finset.mem_image.1 h2
    exact place_wv_ne_place_wb A v v' e.symm
  rw [hT0, Finset.prod_union disj, Finset.prod_image (fun x _ y _ e => smallPlace_injective A e),
    Finset.prod_image (fun x _ y _ e => conjugateSmallPlace_injective A e)] at P1
  have hs1 : ∀ g ∈ CharactersWithLocalConditions.Gal (D.kF ⊔ A.M), A.c0 * g * A.c0⁻¹ ∈ CharactersWithLocalConditions.Gal (D.kF ⊔ A.M) :=
    fun g hg => ArtinGaloisProofs.EmbeddingWeightRotation.conj_G A A.hc0 hg
  have hs : ∀ g : ↥(CharactersWithLocalConditions.Gal (D.kF ⊔ A.M)), ∃ hg : A.c0⁻¹ * (g : AbsGaloisRat) * A.c0 ∈ CharactersWithLocalConditions.Gal (D.kF ⊔ A.M),
      thA A ⟨_, hg⟩ = (thA A g)⁻¹ := by
    intro g
    have e : A.c0⁻¹ * (g : AbsGaloisRat) * A.c0 = A.c0 * g * A.c0⁻¹ := by rw [complexConj_inv A]
    refine ⟨e ▸ hs1 g g.2, ?_⟩
    show Multiplicative.ofAdd (A.a (A.c0⁻¹ * g * A.c0)) = (Multiplicative.ofAdd (A.a g))⁻¹
    rw [e, A.isW.inv g g.2]; rfl
  have hn : ∀ v : D.P, H (WeilDeligneTheory.F.atI (wb A v)
      (Units.map (algebraMap ↥(D.kF ⊔ A.M) ((wb A v).adicCompletion ↥(D.kF ⊔ A.M))).toMonoidHom x0)) =
      (H (WeilDeligneTheory.F.atI (wv A v) (Units.map (algebraMap ↥(D.kF ⊔ A.M) ((wv A v).adicCompletion ↥(D.kF ⊔ A.M))).toMonoidHom
        (Units.map (tau A).toMonoidHom x0))))⁻¹ :=
    fun v => nat_main (continuous_thetaCharacter₂ A) A.c0 hs1 hs (ref A v).same.1 (ref A v).max (wv A v) (wb A v) (under_ref_eq_wv_asIdeal A v)
      (smul_max _ (ref A v).max) (under_smul_ref_eq_wb_asIdeal A v) (Units.map (tau A).toMonoidHom x0) x0 rfl
  set y : (↥(D.kF ⊔ A.M))ˣ := x0 * (Units.map (tau A).toMonoidHom x0)⁻¹ with hy
  have P3 : ∏ v : D.P, H (WeilDeligneTheory.F.atI (wv A v)
      (Units.map (algebraMap ↥(D.kF ⊔ A.M) ((wv A v).adicCompletion ↥(D.kF ⊔ A.M))).toMonoidHom y)) = 1 := by
    rw [Finset.prod_congr rfl (fun v _ => hn v), ← Finset.prod_mul_distrib] at P1
    rw [← P1]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [hy]
    simp only [map_mul, map_inv]
  obtain ⟨v0, -⟩ := small_mem A A.Pv A.hPv.1 rfl
  have val1 : ∀ w ∈ T0, w.valuation ↥(D.kF ⊔ A.M) (x0 : ↥(D.kF ⊔ A.M)) = 1 := by
    intro w hw
    have hwi : w ≠ vi := fun e => npi (by rw [← e]; exact pT0 w hw)
    have hwj : w ≠ vj := fun e => npj (by rw [← e]; exact pT0 w hw)
    rw [key w, vα w, if_neg hwi, if_neg hwj, sub_zero, WithZero.exp_zero, one_pow]
  have wvT : ∀ v, wv A v ∈ T0 := fun v =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have wbT : ∀ v, wb A v ∈ T0 := fun v =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hUy : ∀ v : D.P, Valued.v (algebraMap ↥(D.kF ⊔ A.M) ((wv A v).adicCompletion ↥(D.kF ⊔ A.M))
      (y : ↥(D.kF ⊔ A.M))) = 1 := by
    intro v
    obtain ⟨e, -, he⟩ := val_conj A (ref A v).P (ref A v).max
    have h2 : (wv A v).valuation ↥(D.kF ⊔ A.M) (tau A x0) = 1 := by
      have := he x0
      rw [show (pl A (A.c0⁻¹ • (ref A v).P) (smul_max _ (ref A v).max)).valuation ↥(D.kF ⊔ A.M)
        (x0 : ↥(D.kF ⊔ A.M)) = 1 from val1 _ (wbT v), one_pow] at this
      exact this
    rw [WeilDeligneTheory.F.val_alg, hy, Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀]
    change _ * ((wv A v).valuation ↥(D.kF ⊔ A.M) (tau A x0))⁻¹ = 1
    rw [val1 _ (wvT v), h2, inv_one, mul_one]
  obtain ⟨n, hn0, hyn⟩ := root_of A h0 v0 y hUy P3
  have hxt : ∀ w : HeightOneSpectrum (𝓞 ↥(D.kF ⊔ A.M)),
      w.valuation ↥(D.kF ⊔ A.M) (x0 : ↥(D.kF ⊔ A.M)) = w.valuation ↥(D.kF ⊔ A.M) (tau A x0) := by
    intro w
    have e : x0 ^ n = (Units.map (tau A).toMonoidHom x0) ^ n := by
      rw [hy, mul_pow, inv_pow, mul_inv_eq_one] at hyn; exact hyn
    have e2 := congrArg (fun u : (↥(D.kF ⊔ A.M))ˣ => w.valuation ↥(D.kF ⊔ A.M) (u : ↥(D.kF ⊔ A.M))) e
    simp only [Units.val_pow_eq_pow_val, map_pow, Units.coe_map, MonoidHom.coe_coe] at e2
    have a1 : w.valuation ↥(D.kF ⊔ A.M) (x0 : ↥(D.kF ⊔ A.M)) ≠ 0 := (Valuation.ne_zero_iff _).2 x0.ne_zero
    have a2 : w.valuation ↥(D.kF ⊔ A.M) (tau A x0) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero (tau A)).2 x0.ne_zero)
    have l := congrArg WithZero.log e2
    rw [WithZero.log_pow, WithZero.log_pow, nsmul_eq_mul, nsmul_eq_mul] at l
    have l2 := mul_left_cancel₀ (by exact_mod_cast hn0.ne' : (n : ℤ) ≠ 0) l
    rw [← WithZero.exp_log a1, ← WithZero.exp_log a2]
    exact congrArg WithZero.exp l2
  have ordc : ∀ (R : Ideal Zb) (hR : R.IsMaximal), ∃ e : ℕ, e ≠ 0 ∧
      ord (pl A R hR) = e * ord (pl A (A.c0⁻¹ • R) (smul_max _ hR)) := by
    intro R hR
    obtain ⟨e, he0, he⟩ := val_conj A R hR
    refine ⟨e, he0, ?_⟩
    simp only [hord_def]
    rw [hxt, he, WithZero.log_pow, nsmul_eq_mul]
  obtain ⟨e1, he1, h1⟩ := ordc _ hRi
  obtain ⟨e2, he2, h2⟩ := ordc _ hRj
  obtain ⟨hci, hcj⟩ := comb (ι := HeightOneSpectrum (𝓞 ↥(D.kF ⊔ A.M))) (a := (h : ℤ) * ni) (b := (h : ℤ) * nj)
    (Int.mul_pos (by exact_mod_cast hpos) (by exact_mod_cast hni))
    (Int.mul_pos (by exact_mod_cast hpos) (by exact_mod_cast hnj)) hij' hord he1 he2 h1 h2
  exact ⟨trans_c A hc _ hRi (congrArg HeightOneSpectrum.asIdeal hci),
    trans_c A hc _ hRj (congrArg HeightOneSpectrum.asIdeal hcj)⟩
end ArtinGaloisProofs.RamifiedPrimeReciprocity
