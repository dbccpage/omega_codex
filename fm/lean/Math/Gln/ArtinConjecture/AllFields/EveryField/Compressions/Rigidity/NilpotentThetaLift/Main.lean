import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.NilpotentThetaLift.Orientation
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLiftMain
noncomputable section
section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
open Matrix Ch ArtinAllFields.Cx Lc Blk
open Bd.Loc hiding cut
open scoped ArtinAllFields.Cx.End
open ArtinAllFields.Cx.End (toSupportedOnPlaces_mulVec)
open Kron (IsTest IsDist kuhn)
open EndMap (lq em)
open ArtinSoluble.Z.K (cob_map)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_idem ev_ext)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool)


variable {X S b}

variable (R X S) in
def testFnNilpotent (x : GA K n) (y : Mat K n n) (m : LeviBlockGroup n (Af K)) : R := (ee R X m.1 / ee R X x * orientationUnit R X (levi m) x).val * ThetaLiftFace.testElement R S x y m.1

theorem cellWt_mul_testFnNilpotent (e : b = false) (x : GA K n) (y m) : X.cellWt R S b m * testFnNilpotent R X S x y m = X.orientationGenerator R m.1 x * ThetaLiftFace.testElement R S x y m.1 := by
  rw [e, testFnNilpotent, cellWeight_false_eq_div, ori_eq_ee_pow_div, ← mul_assoc, ← Units.val_mul, orientationUnit, ee_levi_eq_mul]
  congr 2
  apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_div, ofMul_pow, ofMul_inv, ofMul_one]; module

variable (lev : IsLev p S)
include lev

variable {tr : List (Col n X b × GA K n) → Set (Col n X b) → R} (h : IsColTrN X S b tr) {I : Type} (o : I → Fin n → Af K) (l : I → GA K n) (g : I → GeneralLinearOver K (n + 1))

include h

theorem integral_testFnNilpotent {Φ : GA K (n + 1) → GA K n → W} (sc : ∀ m x, IsSch .univ fun u => Φ (X.cell b u m) x) (t : List I) (y x m) (w : CellCoordinates₂ n X S b) :
    IsSch .univ (fun q : Col n X b => orientationUnit R X (levi m) x • ThetaLiftFace.tm R S Φ (X.cell b w.1 m) (app b y q.1) x) ∧
    (integ (tr (t.map (colFr X b o l y))) fun q => orientationUnit R X (levi m) x • ThetaLiftFace.tm R S Φ (X.cell b w.1 m) (app b y q.1) x) =
      integ (tr ((t.map (radFr X S b o l g (m.1 * (part S x)⁻¹))).map Prod.fst)) fun q => integralColumnTranslate X S b
        (fun u => (if idem S • x.val = idem S • (y * m.1.val) then testFnNilpotent R X S x y m else 0) • Φ (X.cell b u (m.1 * (part S x)⁻¹, m.2)) x) (q, w) := by
  split_ifs with r
  swap
  · simp only [ThetaLiftFace.tm, app_cell, sub_app, if_neg r, integralColumnTranslate, zero_smul, smul_zero, ite_self, integ_zero (h.dist _).empty, and_true]; exact .zero
  obtain ⟨z, a, z0, ay, pa, e⟩ := exists_change (R := R) lev Φ r w
  have ja : ee R X a * (ee R X m.1 / ee R X x) = 1 := by
    rw [← ee_part_eq lev, pa]; simp only [map_inv, map_mul, ee_part_eq lev, div_eq_mul_inv, inv_mul_cancel]
  generalize m.1 * (part S x)⁻¹ = μ at pa e
  replace e (q) : orientationUnit R X (levi m) x • ThetaLiftFace.tm R S Φ (X.cell b w.1 m) (app b y (z + a • q).1) x =
      colWt R X a • integralColumnTranslate X S b (fun u => testFnNilpotent R X S x y m • Φ (X.cell b u (μ, m.2)) x) (q, w) := by
    rw [e]; simp only [integralColumnTranslate, smul_ite, smul_zero, Units.smul_def, smul_smul, testFnNilpotent, MonoidHom.comp_apply, Units.coeHom_apply, ← mul_assoc, ← Units.val_mul, ja, one_mul]
  have s := isSchwartz_slice_of_t2 ((isSch_coneF X b lev ((sc (μ, m.2) x).const_smul (testFnNilpotent R X S x y m))).precomp (Homeomorph.prodComm _ _).isClosedEmbedding) w
  have H := AffineBundleData.homeo_aff z a
  refine ⟨?_, integ_move H.surjective (dist_image H (h.dist _)) (colWt R X a) (fun U u => .trans (congrArg (colWt R X a * ·) ?_) (h.eqv z a _ U u)) s e⟩
  · have := ((s.const_smul (colWt R X a)).precomp (isHomeomorph_smul a⁻¹).isClosedEmbedding).precomp (Homeomorph.addLeft (-z)).isClosedEmbedding
    simpa only [comp_def, Homeomorph.coe_prodComm, Prod.swap_prod_mk, ← e, Homeomorph.coe_addLeft, Set.preimage_univ, smul_inv_smul, add_neg_cancel_left] using this
  rw [← h.onS, eq_comm, ← h.onS]
  simp only [List.map_map]
  refine congrArg (tr · _) (List.map_congr_left fun i _ => Prod.ext ?_ (by simp [colFr, radFr, pa, part_part]))
  show idem S • (z + a • toSupportedOnPlaces _ (idem S • o i)) = idem S • toSupportedOnPlaces _ (y *ᵥ o i)
  rw [smul_add, z0, zero_add, ← toSupportedOnPlaces_mulVec, ← map_smul, ← map_smul, mulVec_smul, smul_smul, idem_sq, idem_smul_mulVec_congr ay]

variable {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)} {π : Submodule R (GA K n → W)} {φ : GA K (n + 1) → GA K n → W}

theorem integral_kernelNilpotent (ch : IsNilpotent (p : R) ∧ b = false) (sm : IsLastVectorLevel X S χ O) (mem : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) π)) (s : List I) (y m) :
    (IsSch .univ fun w : CellCoordinates₂ n X S b => integ (tr (s.map (colFr X b o l y))) fun q => kernelNilpotent₂ X S χ O φ (X.cell b w.1 m, app b y q.1)) ∧
    X.cellWt R S b m • aw (deg K * n) (fun t u => integ (X.cellTr n R S b (u.map g)) fun w => integ (tr (t.map (colFr X b o l y))) fun q =>
      kernelNilpotent₂ X S χ O φ (X.cell b w.1 m, app b y q.1)) s =
    leviThetaKernel X S χ O (fun m => integ (radTr X S b tr (s.map (radFr X S b o l g m.1))) fun u => φ (X.cell b u m)) m y := by
  have G := ThetaLiftFace.good sm mem
  have d (s) : IsDist .univ (radTr X S b tr s) := (isCocycle_radicalTrace_nilpotent lev h ch).dist s trivial
  have sφ := (Tr.mem_tests_sch_iff.1 (Tr.cl_mem b mem)).1
  have av (m : LeviBlockGroup n (Af K)) (x) : IsSch .univ (fun u => ThetaLiftFace.av X S χ O φ (X.cell b u m) x) ∧ ∀ μ : _ → R, IsDist .univ μ →
      (integ μ fun u => ThetaLiftFace.av X S χ O φ (X.cell b u m) x) = avg X S χ O fun t => integ μ (fun u => φ (X.cell b u (m.1, m.2 * t))) x := by
    obtain ⟨C, c, z⟩ : ∃ C, IsCompact C ∧ ∀ t ∉ C, ∀ u, φ (X.cell b u (m.1, m.2 * t)) = 0 :=
      ⟨_, sφ.compact.image (continuous_fst.snd.const_mul m.2⁻¹), fun t k u => by_contra fun ne => k ⟨((m.1, m.2 * t), u), subset_tsupport _ ne, inv_mul_cancel_left _ _⟩⟩
    obtain ⟨T, hT⟩ := sm.avg_sum c
    have e (u) : ThetaLiftFace.av X S χ O φ (X.cell b u m) x = _ := .trans (by simp [ThetaLiftFace.av, Side.cell, mul_assoc, ← map_mul levi, Prod.mul_def])
      (hT W (fun t => φ (X.cell b u (m.1, m.2 * t)) x) fun t k => congrFun (z t k u) x)
    have sx (m) : IsSch .univ fun u => φ (X.cell b u m) x := (isSchwartz_slice_of_t2 sφ m).comp (· x) rfl
    simp only [e]
    refine ⟨IsSch.sum fun _ _ => (sx _).const_smul _, fun μ d => ?_⟩
    rw [hT W _ fun t k => by simp [z t k, integ_zero d.empty], integ_sum d fun _ _ => (sx _).const_smul _]
    exact Finset.sum_congr rfl fun t _ => (integ_smul d (sx _) _).trans (congrArg _ (integ_map d (isSchwartz_slice_of_t2 sφ _) (LinearMap.proj (φ := fun _ => W) x)))
  obtain ⟨T, hT⟩ : ∃ T : Finset (GA K n ⧸ congruenceAwayFromPlaces p n S), ∀ x ∉ T, idem S • x.out.val = idem S • (y * m.1.val) → ∀ a, ThetaLiftFace.av X S χ O φ a x.out = 0 := by
    obtain ⟨T, hT⟩ := G.fin
    have : {x : GA K n ⧸ congruenceAwayFromPlaces p n S | idem S • x.out.val = idem S • (y * m.1.val) ∧ (x.out : GA K n ⧸ lat p n S) ∈ T}.Finite :=
      .of_injOn (f := fun x => (x.out : GA K n ⧸ lat p n S)) (fun _ k => k.2) (fun x k x' k' e => by
        simpa using ThetaLiftFace.quotient_congruenceAwayFromPlaces_eq.2 ⟨part_eq_iff.2 (k.1.trans k'.1.symm), e⟩) T.finite_toSet
    exact ⟨this.toFinset, fun x k r a => by_contra fun ne => k (this.mem_toFinset.2 ⟨r, hT a _ ne⟩)⟩
  have e (w) (q : Col n X b) : kernelNilpotent₂ X S χ O φ (X.cell b w m, app b y q.1) = ∑ x ∈ T, orientationUnit R X (levi m) x.out • ThetaLiftFace.tm R S (ThetaLiftFace.av X S χ O φ) (X.cell b w m) (app b y q.1) x.out := by
    simp only [ThetaLiftFace.kernelNilpotent_eq_finsum lev, orientationUnit, ee_cell_eq_ee_levi]
    refine finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun x k => smul_eq_zero_of_right _ <| ite_eq_right_iff.2 fun r => ?_)
    rw [app_cell, sub_app] at r
    rw [hT x k r, smul_zero]
  have k := integral_testFnNilpotent lev h o l g fun m x => (av m x).1
  simp only [aw, e, integ_sum (h.dist _) fun (x : GA K n ⧸ congruenceAwayFromPlaces p n S) (_ : x ∈ T) => (k [] y x.out m _).1, (k _ _ _ _ _).2]
  have sw (r) {ψ : _ → W} (s : IsSch .univ ψ) : IsSch .univ fun w => integ (tr r) fun q => integralColumnTranslate X S b ψ (q, w) :=
    isSchwartz_fibreIntegral (fun _ => (h.dist _).empty) (fun _ _ => .const _) ((isSch_coneF X b lev s).precomp (Homeomorph.prodComm _ _).isClosedEmbedding)
  have dc (r) : IsDist .univ (X.cellTr n R S b r) := (cell_co n R X b lev).dist r trivial
  refine ⟨IsSch.sum fun _ _ => sw _ ((av _ _).1.const_smul _), ?_⟩
  refine (congrArg (X.cellWt R S b m • ·) (integ_sum (dc _) fun _ _ => sw _ ((av _ _).1.const_smul _))).trans (Finset.smul_sum.trans ?_)
  have av' (a x s) := (av (a, m.2) x).2 _ (d s)
  simp only [leviThetaKernel, Side.zetaKernel] at av' ⊢
  simp only [← av']
  refine .trans (Finset.sum_congr rfl fun x _ => ?_) (finsum_eq_sum_of_support_subset (s := T) _ (support_subset_iff'.2 fun x k => ite_eq_right_iff.2 fun r => ?_)).symm
  · have := integ_radTrN lev h ((av (m.1 * (part S x.out)⁻¹, m.2) x.out).1.const_smul (if idem S • x.out.val = idem S • (y * m.1.val) then testFnNilpotent R X S x.out y m else 0))
      (s.map (radFr X S b o l g (m.1 * (part S x.out)⁻¹)))
    simp only [aw, List.length_map, ← List.map_take, ← List.map_drop] at this
    rw [integ_comm (h.dist _) (dc _) (isSch_coneF X b lev ((av _ _).1.const_smul _)), List.map_map (g := Prod.snd)] at this
    refine (congrArg (X.cellWt R S b m • ·) this.symm).trans ?_
    rw [integ_smul (d _) (av _ _).1, smul_smul, mul_ite, mul_zero, cellWt_mul_testFnNilpotent ch.2, ite_smul, zero_smul]
    simp only [Pi.one_apply, one_mul]; rfl
  · exact smul_eq_zero_of_right _ ((congrArg _ (funext fun _ => hT x k r _)).trans (integ_zero (d _).empty))

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
end
section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
open Matrix Ch ArtinAllFields.Cx Lc Blk
open Bd.Loc hiding cut
open scoped ArtinAllFields.Cx.End
open ArtinAllFields.Cx.End (toSupportedOnPlaces_mulVec)
open Kron (IsTest IsDist kuhn)
open EndMap (lq em)
open ArtinSoluble.Z.K (cob_map)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_idem ev_ext)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool)
open Kron (act sumVec)
open RankOneMeasure (toMat)

variable (n R) in
def fSiteN : Kron.Site (FVx n K) (Mat K (n + 1) n) R :=
  ⟨fun s => ∀ v ∈ s, ThetaLiftFlags.lab n K b ∈ v.1.fl, .univ, fun s => (X.site _ _ R).supp (s.map upperPairVertex),
    Set.range fun γ : par (endSub n K b) × GeneralLinearOver K n × GA K 1 => (fun v => (γ.1.1 • v.1, γ.2.1 • v.2.1, γ.2.2 * v.2.2), X.mvMat (γ.1.1, γ.2.1), X.orientationGenerator R (X.emb γ.1.1) (X.emb γ.2.1))⟩

theorem isUnit_period_standardLattice_nilpotent {g} [NeZero g] {tr : List (Col n X b × GA K n) → _ → R} {ε : Col n X b →+ Fin g → ℚ_[p]} {k ω} (h : IsTr g ω tr) (ad : IsAdic p ε)
    (nil : IsNilpotent (p : R)) (per : Period g tr k) (un : IsUnit k) : ∃ (a : _) (t : Fin g → Col n X b), (∀ i, (t i).1 ∈ IntegralAdelicVectors₃ n K) ∧
      IsUnit (kuhn (tr · (Subtype.val ⁻¹' IntegralAdelicVectors₃ n K)) fun I => (∑ i ∈ I, t i, a)) := by
  obtain ⟨t, L, lat, mem, e⟩ := h.period ad nil per denseRange_id 1
  obtain ⟨a, le⟩ : ∃ a : GA K n, ∀ q : Col n X b, (a • q).1 ∈ IntegralAdelicVectors₃ n K → q ∈ L := by
    obtain ⟨M, M0, le⟩ := ArtinSoluble.Z.K.Ad.absorb isTest_univ_Ints.compact ((lat.isOpen.preimage continuous_toPl_supportedOnPlaces).mem_nhds (by simp))
    obtain ⟨a, ha⟩ := (IsUnit.mk0 (M : K) (by simpa)).map (algebraMap K (Mat K n n))
    refine ⟨a⁻¹, fun q m => ?_⟩
    have k (x) : M • x = a.val *ᵥ x := by simp [ha, Nat.cast_smul_eq_nsmul]
    simpa only [k, Set.mem_preimage, toSupportedOnPlaces_mulVec, toPl_val_eq_self, smul_inv_smul, SetLike.mem_coe] using le _ m
  let L' := ((IntegralAdelicVectors₃ n K).comap (supportedOnPlaces (Fin n) (lastColumnPlaces X b)).subtype.toAddMonoidHom).comap (DistribSMul.toAddMonoidHom (Col n X b) a)
  have lat' : Tori.Lat L' := test_pre (isHomeomorph_smul a).isClosedEmbedding (test_pre closed_val isTest_univ_Ints)
  obtain ⟨u, m, mu, eq, -⟩ := h.tori.descend (v := (0 : Col n X b)) ε lat lat' le t mem
  refine ⟨a, (a • u ·), mu, isUnit_of_mul_isUnit_right (x := ω a) (isUnit_of_mul_isUnit_right (x := (m : R)) ?_)⟩
  have this (s) := (h.eqv 0 a s _ lat').symm
  have im : (a • ·) '' (L' : Set (Col n X b)) = Subtype.val ⁻¹' IntegralAdelicVectors₃ n K := (MulAction.surjective a).image_preimage {q : Col n X b | q.1 ∈ IntegralAdelicVectors₃ n K}
  simp only [zero_add, im] at this
  rw [Int.cast_one, one_mul] at e
  subst e
  simp only [← Kron.EulerLocalisation.kuhn_eq, kuhn, this, List.map_ofFn, comp_def, vadd_eq_add, add_zero, nsmul_eq_mul, id, ← mul_smul_comm _ (ω a), ← Finset.mul_sum, mul_one, ← Finset.smul_sum] at eq un ⊢
  rw [mul_left_comm]; exact eq ▸ un

variable (ch : IsNilpotent (p : R) ∧ b = false)

variable (n R) in
def modelN : Model (Col n X b) (GA K n) X.P (chi R X) (cols n) {_i | b} where
  j := .mk' (fun q => (sg b : Af K) • q.1) fun _ _ => smul_add ..
  emb := (Homeomorph.smul (Units.mkOfMulEqOne _ _ (sign_mul_self₅ (K := K) b))).isEmbedding.comp .subtypeVal
  range := by
    rw [show fibre X.P {_i : Fin n | b} = supportedOnPlaces _ (lastColumnPlaces X b) by ext; rw [mem_fibre, mem_supportedOnPlaces, funext_iff]; cases b <;> simp [lastColumnPlaces]]
    exact subset_antisymm (Set.range_subset_iff.2 fun q => Submodule.smul_mem _ _ q.2) fun x m => ⟨(sg b : Af K) • ⟨x, m⟩, by simp [smul_smul, sign_mul_self₅]⟩
  lin := X.emb.comp out
  χ' := colWt R X
  smul γ q := by simp only [AddMonoidHom.mk'_apply, val_smul, MonoidHom.comp_apply, emb_mulVec, Kron.act_smul]
  lin_eq _ _ := congrArg X.emb
  char _ := by simp only [MonoidHom.comp_apply, ee, Side.cls_emb]

theorem nilpotentModel_j (q) : (modelN n R X b ch).j q = (sg b : Af K) • q.1 := (rfl)

theorem nilpotentModel_frame (y) (v : FVx n K) : (modelN n R X b ch).bun.fr (matrixHomeomorph.symm y) (.ofPar (ret _ (homSpaceRep ((ret (par (endSub n K b)) v.1.g).1, v.2.1.g)))) =
    colFr X b (vertexOrigin b) (vertexLinearPart X b) y v := by
  rw [colFr, vertexOrigin, vertexLinearPart]
  generalize ret _ v.1.g = γ, v.2.1.g = δ
  obtain ⟨m, -, o⟩ := exists_tri γ δ
  obtain ⟨τ, e, o⟩ : ∃ τ : Par K (cols n) {_i | b}, τ.1 = homSpaceRep (γ.1, δ) ∧ out τ = _ := ⟨⟨_, m⟩, rfl, o⟩
  rw [← e, ret_val, Model.fr_ofPar, ← emb_ad, ← o, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  have k := (modelN n R X b ch).comm (.ofPar τ) (act X.P (Bd.Loc.mid τ⁻¹) (matrixHomeomorph.symm y)) 0
  generalize (modelN n R X b ch).σ _ _ = q at k
  simp only [AffPar.ofPar_apply_g, AffPar.ofPar_apply_t, Kron.AffineCocycles.sumRat_zero, Kron.pt_zero, zero_add, smul_zero, add_zero, ← Kron.act_mul, map_inv,
    mul_inv_cancel, Kron.act_one] at k
  obtain ⟨y₀, h⟩ := matrixHomeomorph.symm.surjective (act X.P (Bd.Loc.mid τ)⁻¹ (matrixHomeomorph.symm y))
  rw [← h, nilpotentModel_j, nilpotentModel_j, sum_cols, sum_cols, e, ← matrixHomeomorph_symm_mvMat, matrixHomeomorph.symm.injective.eq_iff] at k
  have c := EndMap.emb_cell X b γ 0 (em X (lq n K b γ))⁻¹
  have := congrArg (app b y q.1 * ·.val) c
  simp only [app_cell] at this
  rw [← k, Side.mvMat, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_left, Matrix.mul_assoc, app_cell, mul_app, ← Tr.af] at this
  refine sub_eq_zero.1 (Subtype.ext (funext fun i => ?_))
  simpa [← mul_assoc, sign_mul_self₅] using congrArg (sg b * · i (.last n)) this.symm

include ch

theorem exists_colTrN [NeZero n] (κ : X.KroneckerData R) (lev : IsLev p S) : ∃ tr, IsColTrN X S b tr ∧
    (fSiteN n R X b).IsExact fun s U => kernel κ _ _ (s.map upperPairVertex) U - colKer X b (kernel κ n n) tr s U := by
  have nil : IsNilpotent (p : R) := ch.1
  obtain ⟨ε, ad, ker, ori⟩ := exists_adic_col n X b
  obtain ⟨tr, h, per, onS⟩ : ∃ tr : List (Col n X b × GA K n) → _ → R, IsTr (deg K * n) (colWt R X) tr ∧ Period (deg K * n) tr 1 ∧
      ∀ s, tr (List.map (Prod.map (idem S • ·) (part S)) s) = tr s := by
    obtain ⟨tr, ⟨co, ct, t, U, hU, fix, one⟩, -, wi⟩ := Adic.exists_wildTrace ad (H := GA K n) (w := DistribSMul.toAddMonoidHom _ (idem (wild p K)))
      (continuous_const_smul (idem (wild p K))) ker (fun x => by simp [smul_smul])
      ((Units.coeHom _).comp ((eps p (lastColumnPlaces X b) ℤ_[p]).comp GeneralLinearGroup.det⁻¹)) ori (part (wild p K)) (continuous_part _) (by simp [part_part])
      (fun g x => Subtype.ext (show (part (wild p K) g).val *ᵥ idem (wild p K) • x.1 = g.val *ᵥ idem (wild p K) • x.1 by
        simp only [mulVec_smul]; exact idem_smul_mulVec_congr (part_eq_iff.1 (by rw [part_part, Set.inter_self])) _))
      fun g x => Subtype.ext (mulVec_smul g.val (idem (wild p K)) x.1).symm
    refine ⟨fun s U => algebraMap _ R (tr s U), ⟨fun s l => by ext; simp [co.deg s l],
      fun s => (co.dist s trivial).map (algebraMap ℤ_[p] R).toAddMonoidHom, fun s U t => ?_, fun x h s U t => ?_,
      fun U t => (smooth_algebraMap nil).comp_continuous (ct U t)⟩, ⟨t, U, hU, fix, ?_⟩, fun s => ?_⟩
    · rw [← ArtinSoluble.Z.K.map_cob, co.closed s U trivial t, map_zero]
    · rw [← co.sym _ ⟨(x, h), rfl⟩ s U trivial t, map_mul]
      simp only [MonoidHom.comp_apply, Units.coeHom_apply, ← EpsilonCharacter.val_eps, ee_eq_eps_det_inv]
      obtain rfl := ch.2; rfl
    · rw [← Kron.map_kuhn, one, map_one]
    · dsimp only
      rw [← wi, ← wi s]
      simp [comp_def, Prod.map_def, smul_smul, idem_mul, part_part, Set.inter_eq_left.2 lev.wild]
  have hg : deg K * n = Fintype.card (Fin n) * deg K := by rw [Fintype.card_fin, mul_comm]
  obtain ⟨r, u, pe, ex⟩ := (modelN n R X b ch).locality κ h ad nil per hg
  have hT := h.mul r
  refine ⟨_, ⟨hT, fun s => by rw [onS], ?_⟩, ?_⟩
  · obtain ⟨k, dv, per⟩ := Model.exists_period _ pe hg
    have un : IsUnit k := by
      obtain ⟨c, e⟩ := dv
      simpa [← e] using ((Commute.all (p : R) c).isNilpotent_mul_right nil).isUnit_add_one
    exact isUnit_period_standardLattice_nilpotent X b hT ad nil per ((u.isUnit.map (Int.castRingHom R)).mul un)
  generalize (fun s U => r * tr s U) = T at ex
  have mor : Kron.AffineCocycles.Mor (fSiteN n R X b) (triSite X.P (chi R X) (cols n) {_i | b})
      (fun v => (homSpaceRep (v.1.g, v.2.1.g), homSpaceRep ((ret (par (endSub n K b)) v.1.g).1, v.2.1.g), homVertex (lowerPairVertex b v))) matrixHomeomorph := by
    refine ⟨matrixHomeomorph.isHomeomorph, subset_rfl, fun _ => List.forall_mem_map.2 fun _ _ => (exists_tri _ _).fst, fun {s} a _ z m F => RankOneMeasure.stable_of X ?_, ?_⟩
    · simp only [triSite, List.map_map, comp_def] at m ⊢
      rwa [← List.map_congr_left fun v m => infl_lo b (a v m)]
    rintro _ ⟨⟨γ, δ, t⟩, rfl⟩
    obtain ⟨m, e, -⟩ := exists_tri γ δ
    refine ⟨_, ⟨_, homSpaceRep ((lq n K b γ).1, δ), ⟨m, fun i j => congrArg (·.val i j) e⟩, rfl⟩, by simp only [chi_det_homGL_eq_orientation], RankOneMeasure.toMat_act X _, fun v => ?_⟩
    simp only [← map_mul, Prod.mk_mul_mk, ← Subgroup.coe_mul, ← ret_mul, ← RankOneMeasure.homVertex_map, lowerPairVertex, toLev_smul γ.2]
    exact congrArg (fun x => (_, _, homVertex x)) (Cx.Tr.pairUp_act ((lq n K b γ).1, δ) _ _)
  obtain ⟨h, co, e⟩ := exact_pull mor ex
  refine ⟨h, co, fun s U a t => .trans (.symm (congrArg₂ (· - ·) (congrArg (κ.c _ · _) ?_) ?_)) (e s U a t)⟩
  · simp only [List.map_map]
    exact List.map_congr_left fun v m => Prod.ext (Prod.ext rfl (infl_lo b (a v m))) rfl
  · refine (integ_image matrixHomeomorph.symm.surjective ..).symm.trans ?_
    simp only [colKer, fibrewiseCupProduct, alongFib, Model.trace, nilpotentModel_j, sum_cols, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, comp_def, nilpotentModel_frame,
      Homeomorph.image_symm]
    unfold kernel; rw [List.map_map]; rfl

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
end
section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
open Matrix Ch ArtinAllFields.Cx Lc Blk
open Bd.Loc hiding cut
open scoped ArtinAllFields.Cx.End
open ArtinAllFields.Cx.End (toSupportedOnPlaces_mulVec)
open Kron (IsTest IsDist kuhn)
open EndMap (lq em)
open ArtinSoluble.Z.K (cob_map)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_idem ev_ext)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool)

variable {X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)} {H : Hyp n R X S} {φ : GA K (n + 1) → GA K n → H.W} (h : H.Ok χ) (ch : IsNilpotent (p : R) ∧ b = false) (sm : IsLastVectorLevel X S χ O)

variable (χ O H) in
def capKernelNilpotent (c : List (FVx n K) → Set (Mat K (n + 1) n) → R) (s : List (FVx n K)) (φ : GA K (n + 1) → GA K n → H.W) : GA K (n + 1) → H.W :=
  integ (c s) fun y a => kernelNilpotent₂ X S χ O φ (a, y)

theorem capKernelNilpotent_zero {c : _ → _ → R} {s} (e : c s ∅ = 0) : capKernelNilpotent χ O H c s 0 = 0 := by
  have z : kernelNilpotent₂ X S χ O (0 : GA K (n + 1) → GA K n → H.W) = 0 := funext fun _ => by_contra fun ne => let ⟨_, _, k, _⟩ := ThetaLiftFace.exists_of_kernelNilpotent_ne_zero ne; k rfl
  rw [capKernelNilpotent, z]; exact integ_zero e

include h ch sm

theorem slice_kernelNilpotent_mem_sub (m : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) H.π)) {y} (st : X.Stable .univ (endSub n K b, if b then ⊤ else ⊥) y) {s}
    (sh : Shares s (endSub n K b)) : (fun a => kernelNilpotent₂ X S χ O φ (a, y)) ∈ (X.parSys S b H.π χ H.𝓘).sub s := by
  rw [End.parSys_sub sh]
  refine ⟨(mem_schwartzTensor.1 (ThetaLiftFace.kernelNilpotent_mem_tests h sm m)).2 y, fun a al => by_contra fun ne => ?_⟩
  obtain ⟨g, x, -, dom⟩ := ThetaLiftFace.exists_of_kernelNilpotent_ne_zero ne
  refine (ThetaLiftFace.survive h.lev h.pos h.proper (dom _ _ st) (fun e => ?_) al).1
  split_ifs at e
  · simpa using EndAndLeviPositions.end_le (b := !b) h.pos (le_top.trans e.ge)
  · simpa using EndAndLeviPositions.end_le (c := !b) h.pos (e.trans_le bot_le)

omit ch sm in
theorem slice_kernelNilpotent_mem_null {s : List (FVx n K)} (s0 : s ≠ []) (o : (faceFib n K b).ok (s.map Prod.fst)) (z : φ ∈ ((face n X S O b).tot (base χ H)).null s) {y}
    (su : y ∈ (fSiteN n R X b).supp s) : (fun a => kernelNilpotent₂ X S χ O φ (a, y)) ∈ (H.high χ {b}).null (s.map forget) := fun a al => by_contra fun ne => by
  obtain ⟨g, x, ne, dom⟩ := ThetaLiftFace.exists_of_kernelNilpotent_ne_zero ne
  obtain ⟨⟨F, i⟩, sh, e, n₀, n₁, n₂⟩ | z := CorrespondenceFibre₃.mem_null.1 z
  · obtain ⟨b', q, rfl⟩ : ∃ b : Bool, F ≠ (if b then ⊤ else ⊥) ∧ i = if b then n else 0 :=
      (show i = 0 ∨ i = n by dsimp only at e; split_ifs at e <;> omega).elim (fun e => ⟨false, fun f => n₀ (Prod.ext f e), e⟩) fun e => ⟨true, fun f => n₂ (Prod.ext f e), e⟩
    obtain ⟨rfl, r⟩ := ThetaLiftFace.survive h.lev h.pos h.proper (dom _ _ (su _ (shares_hi b' sh))) q
      (al F (List.forall_mem_map.2 fun v r => ⟨_, sh _ (List.mem_map_of_mem r), rfl⟩))
    have mv := List.mem_map_of_mem (f := Prod.fst) (s.head_mem s0)
    exact n₁ (Prod.ext (((s.head s0).1.chain.total (sh _ mv) (o.2 _ mv)).elim (fun l => Submodule.eq_of_le_of_finrank_eq l.1 r)
      fun l => (Submodule.eq_of_le_of_finrank_eq l.1 r.symm).symm) rfl)
  · refine ne (z g x fun G sh => ?_)
    obtain ⟨F, k, st⟩ := Cx.Tr.partner al (show y ∈ Cx.Tr.supp X (X.shape _ _ R) Prod.fst s by rw [Cx.Tr.supp, List.map_map]; exact su) o.1
      (List.Subset.refl _) G sh (Cx.Tr.isShape X)
    exact (dom F G st).down h.lev k

theorem isCap_capKernelNilpotent {c} (co : (fSiteN n R X b).IsCochain c) (d : ∀ s, IsDist .univ (c s)) (v : ((face n X S O b).tot (base χ H)).Valid) (g) :
    ((face n X S O b).tot (base χ H)).IsCap (X.parSys S b H.π χ H.𝓘) Prod.fst forget g (capKernelNilpotent χ O H c) := by
  have sc {s φ} (m : φ ∈ ((face n X S O b).tot (base χ H)).sub s) := ThetaLiftFace.isSchwartz_kernelNilpotent sm (ThetaLiftFace.sub_cases m).1 h.lev h.nil
  have mem {s t φ} (m : φ ∈ ((face n X S O b).tot (base χ H)).sub s) (le : t ⊆ s) (M : Submodule R _)
      (k : (faceFib n K b).ok (s.map Prod.fst) → ∀ y ∈ (fSiteN n R X b).supp s, (fun a => kernelNilpotent₂ X S χ O φ (a, y)) ∈ M) : capKernelNilpotent χ O H c t φ ∈ M := by
    obtain rfl | o := (ThetaLiftFace.sub_cases m).2
    · rw [capKernelNilpotent_zero (d t).empty]; exact M.zero_mem
    refine (Submodule.Quotient.mk_eq_zero M).1 ((integ_map (d t) (sc m) M.mkQ).symm.trans (integ_eq_zero ((sc m).comp _ M.mkQ.map_zero) fun U u sub => ?_))
    exact co.supp t U (fun v m => o.2 _ (List.mem_map_of_mem (le m))) u (Set.disjoint_left.2 fun y a su =>
      sub a ((Submodule.Quotient.mk_eq_zero M).2 (k o y fun F sh => su F fun v m => sh v (List.map_subset _ le m))))
  refine ⟨fun γ v => Cx.Tr.forget_act γ.1.1 v.1 v.2 v.2, fun t _ => .of_comb fun r a ma c mc => ?_, fun γ t _ φ m => ?_,
    fun s t le _ φ m => mem m le _ fun o y su => slice_kernelNilpotent_mem_sub b h ch sm (ThetaLiftFace.sub_cases m).1 (su _ (shares_hi b o.2))
      (List.forall_mem_map.2 fun v r => ⟨_, o.2 _ (List.mem_map_of_mem r), rfl⟩),
    fun s t le l φ m z => mem m le _ fun o y => slice_kernelNilpotent_mem_null b h (by rintro rfl; simp [List.subset_nil.1 le] at l) o z⟩
  · rw [capKernelNilpotent, capKernelNilpotent, capKernelNilpotent, ThetaLiftFace.kernelNilpotent_smul_add sm (ThetaLiftFace.sub_cases ma).1 (ThetaLiftFace.sub_cases mc).1, ← integ_smul (d t) (sc ma), ← integ_add (d t) ((sc ma).const_smul r) (sc mc)]; rfl
  let L := LinearMap.funLeft R H.W ((X.emb γ.1.1)⁻¹ * ·)
  have o := homeo_mvMat (X := X) (γ.1.1, γ.2.1)
  have e (y) : (fun a => kernelNilpotent₂ X S χ O (((face n X S O b).tot (base χ H)).ρ γ φ) (a, X.mvMat (γ.1.1, γ.2.1) y)) =
      X.orientationGenerator R (X.emb γ.1.1) (X.emb γ.2.1) • L fun a => kernelNilpotent₂ X S χ O φ (a, y) :=
    funext fun a => (ThetaLiftFace.kernelNilpotent_act h.lev sm (ThetaLiftFace.sub_cases m).1 (γ.1.1, γ.2) _).trans (by simp [L, Side.mv, Side.mvMat, Matrix.mul_assoc]; simp [← Matrix.mul_assoc])
  obtain rfl | ok := (ThetaLiftFace.sub_cases m).2
  · rw [(v.lin γ).map_zero, capKernelNilpotent_zero (d _).empty, capKernelNilpotent_zero (d _).empty]; rfl
  refine .trans ?_ (integ_map (d t) (sc m) L)
  exact integ_move o.surjective (dist_image o (d _)) _ (fun U => co.sym _ ⟨γ, rfl⟩ t U (List.forall_mem_map.1 ok.2)) ((sc m).comp L rfl) e

theorem exists_capKernelNilpotent {c : Ker (n + 1) n K R} (hc : X.IsKernel c) {c' : _ → _ → R} (d' : ∀ s, c' s ∅ = 0) (ex : (fSiteN n R X b).IsExact fun s U => c (s.map upperPairVertex) U - c' s U)
    (v : ((face n X S O b).tot (base χ H)).Valid) (w : (X.parSys S b H.π χ H.𝓘).Valid) :
    ∃ k, ((face n X S O b).tot (base χ H)).IsCocycle (X.parSys S b H.π χ H.𝓘) Prod.fst forget (deg K * (n + 1) * n) k ∧
      Htpy R (-(deg K * (n + 1) * n : ℕ)) (pushFaceNilpotent χ O b H c) (Sys.cap _ _ forget (deg K * (n + 1) * n) k) ∧
      ∀ s, ∀ φ ∈ ((face n X S O b).tot (base χ H)).sub s, k s φ = capKernelNilpotent χ O H c' s φ := by
  obtain ⟨x, co, d, e⟩ : ∃ x, (fSiteN n R X b).IsCochain x ∧ (∀ s, IsDist .univ (x s)) ∧
      ∀ s U, (fSiteN n R X b).allowed s → IsTest .univ U → c (s.map upperPairVertex) U - c' s U = cob (x · U) s := by
    obtain ⟨x, co, e⟩ := ex
    have d (s) : IsDist .univ (if (fSiteN n R X b).allowed s then x s else 0) := by split_ifs with a; exacts [co.dist s a, by simp [IsDist]]
    refine ⟨_, ⟨by simp [co.nil], fun s _ => d s, fun s U a => by rw [if_pos a]; exact co.supp s U a, fun γ m s U a => ?_⟩, d,
      fun s U a t => (e s U a t).trans (ArtinSoluble.Z.K.cob_congr fun r le _ => by rw [if_pos (by exact fun v m => a v (le m))])⟩
    rw [if_pos a, if_pos]; exact co.sym γ m s U a
    obtain ⟨γ, rfl⟩ := m
    exact List.forall_mem_map.2 fun v m => ⟨_, a v m, Prod.ext γ.1.2 rfl⟩
  obtain ⟨a, ht⟩ := sub_cob (ThetaLiftFace.isCocycle_capFaceNilpotent h sm hc b) (isCap_capKernelNilpotent b h ch sm co d v) v w (by simp [h.pos])
  refine ⟨_, a, ht, fun s φ m => ?_⟩
  have sc := ThetaLiftFace.isSchwartz_kernelNilpotent sm (ThetaLiftFace.sub_cases m).1 h.lev h.nil
  have : capFaceNilpotent X S χ O c s φ = capKernelNilpotent χ O H (fun s => c (s.map upperPairVertex)) s φ := funext fun a => by
    rw [capFaceNilpotent, push, List.map_map]; exact integ_map (hc.dist _ trivial) sc (LinearMap.proj (φ := fun _ => H.W) a)
  obtain rfl | ok := (ThetaLiftFace.sub_cases m).2
  · simp [this, capKernelNilpotent_zero, (d _).empty, d', (hc.dist _ trivial).empty]
  simp only [this, capKernelNilpotent]
  rw [sub_eq_iff_eq_add, ← integ_cob (fun t _ => d t) sc, ← integ_add_left (d' s) (by simp [(d _).empty]) sc]
  exact integ_congr sc fun U t _ => eq_add_of_sub_eq' (e s U (List.forall_mem_map.1 ok.2) t)

omit sm
variable {b} {tr : List (Col n X b × GA K n) → Set (Col n X b) → R} (T : IsColTrN X S b tr)
include T

theorem cocycle_framesN (F : GA K n → FVx n K × Bool → RVx n X b) (ct : ∀ v, Continuous fun a => (F a v).1) (snd : ∀ a v, (F a v).2 = (F 1 v).2)
    (onS : ∀ a a', part S a = part S a' → F a = F a') (eqv : ∀ (γ : par (endSub n K b) × GeneralLinearOver K n × GA K 1) a (v : FVx n K) i,
      F a ((γ.1.1 • v.1, γ.2.1 • v.2.1, γ.2.2 * v.2.2), i) = mvR X S b γ.1 (F ((X.emb (lq n K b γ.1).1)⁻¹ * a * X.emb γ.2.1) (v, i))) :
    (Swap.dbl ((face n X S O b).tot (base χ H))).IsCocycle ((lev n X S O).tot (base χ H)) (Prod.map (lq n K b) id) (Prod.map (toLev b) id ∘ Prod.fst) (2 * (deg K * n))
      fun s φ m => integ (radTr X S b tr (s.map (F m.1))) fun u => φ (X.cell b u m) := by
  have c := isCocycle_radicalTrace_nilpotent h.lev T ch
  have d (s) : IsDist .univ (radTr X S b tr s) := c.dist s trivial
  have mem {s φ} (m : φ ∈ ((face n X S O b).tot (base χ H)).sub s) := Tr.mem_tests_sch_iff.1 (Tr.cl_mem (X := X) b (CorrespondenceFibre₃.mem_sub.1 m).1)
  have sc {s φ} (a : φ ∈ ((face n X S O b).tot (base χ H)).sub s) (m) : IsSch .univ fun u => φ (X.cell b u m) := isSchwartz_slice_of_t2 (mem a).1 m
  have e (s : List (FVx n K)) : (s.map (Prod.map (toLev b) id)).map Prod.fst = (s.map Prod.fst).map (toLev b) := by simp
  have lc (s : List _) (U) (t : IsTest .univ U) : IsLocallyConstant fun a => radTr X S b tr (s.map (F a)) U := by
    simp only [radTr, fibrewiseCupProduct, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, show ∀ a, Prod.snd ∘ F a = fun v => (F 1 v).2 from fun a => funext (snd a)]
    generalize List.map (fun v => (F 1 v).2) _ = r
    have k : IsSch .univ fun q => X.cellTr n R S b r (Prod.mk q ⁻¹' cone X S b U) :=
      isSchwartz_measure_fibre (fun _ => ((cell_co n R X b h.lev).dist r trivial).empty) (fun _ _ => .const _) (test_cone h.lev t)
    simp only [k.integ_eq (T.dist _).empty, ← Finset.sum_fn]
    refine Finset.sum_induction _ IsLocallyConstant (fun _ _ x y => x.add y) (.const 0) fun x _ => ?_
    obtain rfl | ne := eq_or_ne x 0
    exacts [.of_constant _ (by simp), (T.smooth _ (fun v a => (F a v).1) ct (k.fibre ne)).comp (· • x)]
  generalize radTr X S b tr = Θ at c d lc
  refine ⟨⟨fun γ i => Prod.ext (toLev_smul γ.1.2 _) rfl, fun t _ => ⟨fun _ a _ c => funext fun m => integ_add (d _) (sc a m) (sc c m),
    fun r _ a => funext fun m => integ_smul (d _) (sc a m) r⟩, fun γ t _ φ a => funext fun m => ?_, fun s t _ _ φ a => ?_, fun s t le l φ a k => ?_⟩,
    fun s t _ _ φ a => Set.mem_of_eq_of_mem (funext fun m => ?_) (Submodule.zero_mem _)⟩
  · have k (u : Fin n → Af K) : ((face n X S O b).l γ.1)⁻¹ * X.cell b u m * (face n X S O b).r γ.2 =
        X.cell b (Tr.af γ.1⁻¹ u) (((lev n X S O).l (lq n K b γ.1))⁻¹ * m * (lev n X S O).r γ.2) := by
      have := EndMap.emb_cell X b γ.1⁻¹ u m
      rw [← Tr.af, Subgroup.coe_inv, map_inv, map_inv, map_inv, EndMap.em] at this
      simp only [big_l, big_r, lev_l, lev_r, MonoidHom.comp_apply, Subgroup.subtype_apply, this]
      simp only [Side.cell, map_mul, mul_assoc]
    have e : (t.map ((Swap.dbl ((face n X S O b).tot (base χ H))).act γ)).map (F m.1) =
        (t.map (F (((lev n X S O).l (lq n K b γ.1))⁻¹ * m * (lev n X S O).r γ.2).1)).map (mvR X S b γ.1) := by
      rw [List.map_map, List.map_map, onS (_ * m * _).1 ((X.emb (lq n K b γ.1).1)⁻¹ * m.1 * X.emb γ.2.1) (by
        show part S ((X.emb (lq n K b γ.1).1)⁻¹ * m.1 * part S (X.emb γ.2.1)) = _
        simp [part_part])]
      exact List.map_congr_left fun v _ => eqv γ m.1 v.1 v.2
    rw [e]
    simp only [Swap.dbl, CorrespondenceFibre₃.tot_ρ, Prod.map_fst, Prod.map_snd, id] at k ⊢
    simp only [k]
    generalize ((lev n X S O).l (lq n K b γ.1))⁻¹ * m * (lev n X S O).r γ.2 = m
    have w := (valid_base (H := H) (χ := χ)).lin γ.2
    refine (integ_move (e := Tr.af γ.1) (Tr.afH γ.1).surjective (dist_image (Tr.afH γ.1).isHomeomorph (d _)) 1 (c.sym _ ⟨γ.1, rfl⟩ _ · trivial)
      ((sc a m).comp _ w.map_zero) fun u => ?_).trans (integ_map (d _) (sc a m) w.mk')
    rw [← Tr.af_mul_apply₂, inv_mul_cancel, Tr.af_one_apply, one_smul]
  on_goal 3 =>
    rw [ArtinSoluble.Z.K.cob_apply, ← integ_cob (fun _ _ => d _) (sc a m)]
    exact integ_eq_zero (sc a m) fun U u _ => (cob_map _ (Θ · U) t).symm.trans (c.closed _ U trivial u)
  all_goals
    rw [← List.map_map]
    obtain o | rfl := (CorrespondenceFibre₃.mem_sub.1 a).2
    swap; exact Set.mem_of_eq_of_mem (funext fun m => integ_zero (d _).empty) (Submodule.zero_mem _)
  · refine CorrespondenceFibre₃.mem_sub.2 ⟨?_, .inl (e _ ▸ (ThetaLiftFlags.face_admissible_iff_levi o.2).1 o)⟩
    rw [List.map_map]
    have := isSchwartz_fibreIntegral (μ := fun m : LeviBlockGroup n (Af K) => Θ (t.map (F m.1))) (fun _ => (d _).empty) (fun U u => (lc t U u).comp_continuous continuous_fst) (mem a).1
    refine ⟨this,
      fun m => integ_mem (d _).empty (sc a m) fun u => (mem a).2.1 (m, u), fun x hx m => ?_⟩
    dsimp only
    rw [onS (m * x).1 m.1 (by simp [(ThetaLiftFace.mem_congruenceAwayFromPlaces.1 hx.1).1])]
    exact congrArg _ (funext fun u => (mem a).2.2 u x hx m)
  · refine CorrespondenceFibre₃.mem_null.2 ((CorrespondenceFibre₃.mem_null.1 k).imp (fun k => e _ ▸ (ThetaLiftFlags.bd_iff h.pos o.2 (by
      simp only [ne_eq, List.map_eq_nil_iff]; rintro rfl; simp [List.subset_nil.1 le] at l)).1 k) fun k m => ?_)
    rw [List.map_map]; exact integ_mem (d _).empty (sc a m) fun _ => k _

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
end
section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
open Matrix Ch ArtinAllFields.Cx Lc Blk
open Bd.Loc hiding cut
open scoped ArtinAllFields.Cx.End
open ArtinAllFields.Cx.End (toSupportedOnPlaces_mulVec)
open Kron (IsTest IsDist kuhn)
open EndMap (lq em)
open ArtinSoluble.Z.K (cob_map)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_idem ev_ext)
attribute [-simp] coe_units_inv
variable {p n : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (b : Bool)
variable {X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)} {H : Hyp n R X S}

theorem integral_leviKernel_nilpotent {π : Submodule R (GA K n → W)} {φ tr} (lev : IsLev p S) (T : IsColTrN X S b tr) (ch : IsNilpotent (p : R) ∧ b = false) (sm : IsLastVectorLevel X S χ O)
    (mem : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) π)) {μ : _ → R} (d : IsDist .univ μ) {I : Type} (o l g) (s : List I) (m) :
    integ μ (leviThetaKernel X S χ O (fun m => integ (radTr X S b tr (s.map (radFr X S b o l g m.1))) fun u => φ (X.cell b u m)) m) =
    X.cellWt R S b m • aw (deg K * n) (fun t u => integ (X.cellTr n R S b (u.map g)) fun w => integ (R := R) (fun U => integ μ fun y => tr (t.map (colFr X b o l y)) {q | app b y q.1 ∈ U})
      (fun y a => kernelNilpotent₂ X S χ O φ (a, y)) (X.cell b w.1 m)) s := by
  have k (s y) := integral_kernelNilpotent lev T o l g ch sm mem s y m
  refine (congrArg _ (funext fun y => (k s y).2.symm)).trans ?_
  simp only [aw]
  generalize s.take _ = t, s.drop _ = u
  replace k (y) := (k t y).1
  have sc : IsSch .univ fun (z : Mat K n n × Col n X b) a => kernelNilpotent₂ X S χ O φ (a, app b z.1 z.2.1) := (ThetaLiftFace.isSchwartz_kernelNilpotent sm mem lev ch.1).precomp (closed_app n X b)
  generalize kernelNilpotent₂ X S χ O φ = F at sc k
  have lc (U) := T.smooth (U := U) t (fun i y => colFr X b o l y i) fun i => (continuous_toPl_supportedOnPlaces.comp (continuous_id.matrix_mulVec continuous_const)).prodMk continuous_const
  have e (r y a) : (integ (tr r) fun q => F (a, app b y q.1)) = integ (tr r) (fun q a => F (a, app b y q.1)) a :=
    integ_map (T.dist _) (isSchwartz_slice_of_t2 sc y) (LinearMap.proj (φ := fun _ => W) a)
  simp only [e] at k ⊢
  have sy := isSchwartz_fibreIntegral (fun _ => (T.dist _).empty) lc sc
  have su := isSch_uncurry (sy.comp (fun f (w : CellCoordinates₂ n X S b) => f (X.cell b w.1 m)) rfl) k
  have dc := (cell_co n R X b lev).dist (u.map g) trivial
  refine (integ_smul d (isSchwartz_fibreIntegral (fun _ => dc.empty) (fun _ _ => .const _) su) _).trans (congrArg _ ?_)
  refine (integ_comm d dc su).trans
    (congrArg _ (funext fun w => ?_))
  exact (integ_map d sy (LinearMap.proj (φ := fun _ => W) (X.cell b w.1 m))).trans
    (congrFun ((Bd.LatticeCount₂.fubini (fun _ => T.dist _) lc d sc).symm.trans (Bd.LatticeCount₂.integ_eq fun _ _ => rfl)) _)

theorem endCap_pushFaceNilpotent_comparison (κ : X.KroneckerData R) (h : H.Ok χ) (ch : IsNilpotent (p : R) ∧ b = false) (sm : IsLastVectorLevel X S χ O) : ∃ tr, IsRadTr b tr ∧ Htpy R (-(deg K * (n + 2) * n : ℕ))
    (Sys.cap _ _ (leviVertex₂ b) (deg K * n) (X.endCap S b (X.cellTr n R S b)) ∘ pushFaceNilpotent χ O b H (kernel κ _ _))
    (leviPushforward χ O H (kernel κ n n) ∘ trace X S O b tr _) := by
  have : NeZero n := ⟨h.pos⟩
  obtain ⟨tr, T, ex⟩ := exists_colTrN (n := n) X S b ch κ h.lev
  obtain ⟨fr, eqv, rt⟩ := exists_isRadicalTrace_nilpotent h.lev T ch
  have v : ((face n X S O b).tot (base χ H)).Valid := (valid_big.piece (face_faceFib h.pos b)).tot valid_base
  have vl : ((lev n X S O).tot (base χ H)).Valid := valid_lev.tot valid_base
  have w := (h.shapiro b).1
  have u : (X.leviSys S H.π χ H.𝓘).Valid := End.valid_levi
  have hc := RankOneMeasure.kernel_cocycle (N₁ := n) (N₂ := n) X κ
  have E := EndMap.isCocycle h (cell_co n R X b h.lev)
  have L := ThetaLiftLevi.cocycleL sm h hc
  obtain ⟨k, co, h₁, hk⟩ := exists_capKernelNilpotent b h ch sm (RankOneMeasure.kernel_cocycle X κ)
    (fun s => by simp [colKer, fibrewiseCupProduct, (T.dist _).empty, integ_zero (hc.dist _ trivial).empty]) ex v w
  obtain ⟨C, h₃⟩ := Swap.cap_dbl (cocycle_framesN (O := O) h ch T (fun a v => bif v.2 then fr v.1.1.g else radFr X S b (vertexOrigin b) (vertexLinearPart X b) (·.1.g) a v.1)
    (by rintro ⟨v, _ | _⟩ <;> simp only [cond_false, cond_true, radFr]; exacts [continuous_const.prodMk ((continuous_part S).comp (continuous_mul_const _)), continuous_const])
    (by rintro a ⟨v, _ | _⟩ <;> simp only [cond_false, cond_true, radFr]) (fun a a' e => by simp only [radFr, map_mul, e])
    (by rintro γ a v (_ | _) <;> simp only [cond_false, cond_true]; exacts [radFr_eqv b _ _ _ a v, eqv _ _])) v vl
  replace C := C false
  simp only [List.map_map, comp_def, cond_false, cond_true] at C h₃
  obtain ⟨B, e⟩ := L.1.comp C.1 v vl u
  have h₂ := cap_swap co E B v w u (.mul_left (by rw [mul_assoc, mul_comm _ n]; exact n.even_mul_succ_self.mul_left _) _) (by simp [h.pos]) rfl
    (funext fun v => Prod.ext (Vx.ext rfl (Set.image_comm fun _ => rfl)) rfl) (by simp only [dimX, deg]; ring) fun t l φ m => funext fun a => by
      rw [hk _ φ (v.sub_anti (List.ne_nil_of_length_pos (by rw [List.length_take]; omega)) (List.take_subset ..) m), cup, leviCap,
        integral_leviKernel_nilpotent b h.lev T ch sm (ThetaLiftFace.sub_cases m).1 (hc.dist _ trivial)]
      rw [mul_add_one, add_mul] at l
      unfold Side.endCap capKernelNilpotent colKer fibrewiseCupProduct
      simp only [aw, List.map_map]
      generalize deg K * n = g at l
      rw [show (t.drop (t.length - (2 * g + 1))).drop ((t.drop (t.length - (2 * g + 1))).length - (g + 1)) = t.drop (t.length - (g + 1)) by
          rw [List.drop_drop, List.length_drop]; congr 1; omega,
        show (t.take (t.length - g)).take ((t.take (t.length - g)).length - g) = t.take (t.length - 2 * g) by
          rw [List.take_take, List.length_take]; congr 1; omega,
        show (t.drop (t.length - (2 * g + 1))).take ((t.drop (t.length - (2 * g + 1))).length - g) =
            (t.take (t.length - g)).drop ((t.take (t.length - g)).length - (g + 1)) by
          rw [List.drop_take, List.length_take, List.length_drop]; exact congrArg₂ (fun i j => (t.drop i).take j) (by omega) (by omega)]
      rfl
  rw [← e] at h₂
  refine ⟨_, rt, ?_⟩
  unfold ZetaThetaLift.trace trCap
  simp only [List.map_map]
  refine ((h₁.left (E.isHom w u)).cast ?_).trans ((h₂.cast ?_).trans ((h₃.left (L.isHom vl u)).cast ?_)) <;>
    simp only [dimX, deg] <;> push_cast <;> ring

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
end
section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx
variable {p n q : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {H : Hyp n R X S} {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)}
  (h : H.Ok χ) (sm : IsLastVectorLevel X S χ O) {c : Ker n n K R} (hc : X.IsKernel c)
include h sm hc

theorem isCocycle_leviCap_nilpotent : ((lev n X S O).tot (base χ H)).IsCocycle (X.leviSys S H.π χ H.𝓘) Prod.fst forgetL (dimX K n) (leviCap X S χ O c) := 
  have : NeZero n := ⟨h.pos⟩
  ThetaLiftLevi.cocycleL sm h hc

theorem exists_levi_nilpotent {e F₁} (l : (one X S O).IsLift (R := R) (· * ·) e F₁) : ∃ (F : _) (E : H.low.Ch ⊗[R] (line X S χ).Ch →ₗ[R] (base χ H).Ch),
    (lev n X S O).IsLift (baseAct n K) (dimX K n + e) F ∧ IsHom 0 E ∧ Htpy R e (X.leviAlexanderWhitney₂ S H.π χ H.𝓘 ∘ leviPushforward χ O H c ∘ (lev n X S O).real _ F ∘ E)
      (TensorProduct.map (X.zeta S c 1 H.low) (push₁ X S χ O ∘ₗ (one X S O).real _ F₁)) := by
  have : NeZero n := ⟨h.pos⟩
  have w : H.low.Valid := X.valid_sys
  have v : (ThetaLiftLevi.sq n X S).Valid := ThetaLiftLevi.valid_sq
  have ev : Even (dimX K n : ℤ) := ((X.even_deg.mul_right n).mul_right n).natCast
  obtain ⟨F, lF, eq⟩ := ThetaLiftLevi.exists_sq H.π (ThetaLiftLevi.isStdZ_of_isKernel h hc) (X.isSupp_allow (𝓘 := H.𝓘) h.lev)
  have b := ThetaLiftLevi.isCross_base (H := H) (χ := χ)
  obtain ⟨E, lE, k⟩ := ThetaLiftLevi.exists_prod v (valid_one (X := X) (S := S) (O := O)) b lF l ev (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    fun s f z a m => z a fun G sh => m G (List.forall_mem_map.2 fun j k => sh _ (Cross.mem_rect.1 k).1)
  have P : IsHom _ (X.leviAlexanderWhitney₂ S H.π χ H.𝓘 ∘ₗ leviPushforward χ O H c) :=
    (Side.IsStep.kunneth h).2.2.toIsHom.comp ((ThetaLiftLevi.cocycleL sm h hc).isHom (valid_lev.tot valid_base) End.valid_levi)
  have Q := (ThetaLiftLevi.htpy_push h sm hc (ThetaLiftLevi.isCross v valid_one b)).right (Cross.isHom_map w.isDifferentialGraded₂ b.right.isDifferentialGraded₂ (v.tot w).isDifferentialGraded₂ (valid_one.tot b.right).isDifferentialGraded₂
    (v.isHom_real (𝒮 := H.low.sub []) w (fun _ => rfl) lF) (valid_one.isHom_real (𝒮 := ⊤) b.right (fun _ => rfl) l) ev)
  refine ⟨E, b.map, lE, b.isHom, ?_⟩
  rw [eq, TensorProduct.map_comp]
  exact ((k.left P).cast (by omega)).trans (Q.cast (by omega))

end ArtinAllFields.Zeta.ZetaThetaLift
end
