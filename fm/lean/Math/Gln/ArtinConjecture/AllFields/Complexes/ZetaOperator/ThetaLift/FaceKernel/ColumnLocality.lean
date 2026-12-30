import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.FaceKernel.LastColumn
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.ParabolicKernel
noncomputable section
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

variable (n K) in
abbrev FVx : Type := FibreVertex₂ K (n + 1) × SubspaceFlagVertex K n × GA K 1

def upperPairVertex (v : FVx n K) : Kx (n + 1) n K := pairUp (v.1, v.2.1)
def lowerPairVertex (v : FVx n K) : Kx n n K := pairUp ((toLev b v.1).1, v.2.1)
def vertexOrigin (v : FVx n K) : Fin n → Af K := Tr.af (ret (par (endSub n K b)) v.1.g) 0
def vertexLinearPart (v : FVx n K) : GA K n := ad true (em X (v.2.1.g, (lq n K b (ret _ v.1.g)).2))

variable (n R) in
def fSite : Kron.Site (FVx n K) (Mat K (n + 1) n) R :=
  ⟨fun s => ∀ v ∈ s, ThetaLiftFlags.lab n K b ∈ v.1.fl, .univ, fun s => (X.site _ _ R).supp (s.map upperPairVertex),
    Set.range fun γ : par (endSub n K b) × GeneralLinearOver K n × GA K 1 => (fun v => (γ.1.1 • v.1, γ.2.1 • v.2.1, γ.2.2 * v.2.2), X.mvMat (γ.1.1, γ.2.1), 1)⟩

def colKer (c : Ker n n K R) (tr : List (Col n X b × GA K n) → Set (Col n X b) → R) : List (FVx n K) → Set (Mat K (n + 1) n) → R :=
  fibrewiseCupProduct (deg K * n) (fun s => c (s.map (lowerPairVertex b))) fun s U y => tr (s.map (colFr X b (vertexOrigin b) (vertexLinearPart X b) y)) {q | app b y q.1 ∈ U}

variable (n) in
@[simps apply] def cols : Fin n × Fin n ⊕ Fin n ≃ Fin n × Fin (n + 1) :=
  ⟨Sum.elim (fun i => (i.1, i.2.castSucc)) (·, .last n), fun x => x.2.lastCases (.inr x.1) fun j => .inl (x.1, j), by simp [LeftInverse],
    by simp [Function.RightInverse, LeftInverse, Fin.forall_fin_succ']⟩

theorem sum_cols (y : Mat K n n) (c : Fin n → Af K) : sumVec (cols n) (matrixHomeomorph.symm y, (sg b : Af K) • c) = matrixHomeomorph.symm (app b y c) := by
  refine sum_ext (cols n) (y := fun i => app b y c i.1 i.2) ?_ ?_ <;> simp only [sumVec_inl, sumVec_inr] <;> simp [matrixHomeomorph_symm_apply]

theorem emb_ad (m : LeviBlockGroup n K) : X.emb (ad true m) = ad true (em X m) := ga_ext fun v => by
  have e (m : LeviBlockGroup n (Af K)) : evG v (ad true m) = ad true (evG v m.1, evG v m.2) := map_ad (ev v) m
  rw [e, show em X m = (X.emb m.1, X.emb m.2) from rfl, evalGL_emb, evalGL_emb, evalGL_emb]
  refine .trans (congrArg _ (Units.ext ?_)) (map_ad (algebraMap K _) (_, _))
  split <;> simp [val_ad, ← map_inv, val_inverseTranspose]

theorem emb_mulVec (γ : GeneralLinearOver K n) (x) : (X.emb γ).val *ᵥ x = act X.P γ x := by
  have : (X.emb γ).val = idem X.P • (γ⁻¹.val.map (algebraMap K (Af K)))ᵀ + idem X.Pᶜ • γ.val.map (algebraMap K (Af K)) := mat_ext fun v => by
    rw [map_emb]; exact Matrix.ext fun i j => by by_cases h : v ∈ X.P <;> simp [h, ev_idem, ev_alg]
  rw [this, add_mulVec, smul_mulVec, smul_mulVec, mulVec_transpose, act]

variable {b} in
theorem exists_tri (γ : par (endSub n K b)) (δ) : ∃ m : homSpaceRep (γ.1, δ) ∈ Par K (cols n) {_i | b},
    Bd.Loc.mid ⟨_, m⟩ = homSpaceRep ((lq n K b γ).1, δ) ∧ out ⟨_, m⟩ = ad true (δ, (lq n K b γ).2) := by
  obtain ⟨x, y, z⟩ := entries γ⁻¹
  simp only [show Bd.Sol.toLevi b = lq n K b from rfl, map_inv, Subgroup.coe_inv] at x y z
  refine ⟨(cols n).surjective.forall₂.2 ?_, ?_, ?_⟩
  · simp only [Sum.forall, wt_inl, wt_inr]
    cases b <;> simp at z <;> simp [homGL_apply, z]
  · ext; simp [val_mid, middleBlock, homGL_apply, x]
  · ext; simp [val_out, outerBlocks_apply, homGL_apply, y, val_ad, mul_comm]

theorem infl_lo {v : FVx n K} (m : ThetaLiftFlags.lab n K b ∈ v.1.fl) : infl (cols n) {_i | b} (homVertex (lowerPairVertex b v)).2 = (homVertex (upperPairVertex v)).2 := by
  have fl : (lowerPairVertex b v).fl = Prod.map pr id '' (upperPairVertex v).fl := by
    ext ⟨E, G⟩; simp only [lowerPairVertex, upperPairVertex, pairUp, flag_toLevi m, Set.mem_image, Set.mem_setOf, Prod.exists, Prod.map_apply, Prod.mk.injEq, id]; grind
  replace m : (endSub n K b, if b then ⊤ else ⊥) ∈ (upperPairVertex v).fl := by
    unfold ThetaLiftFlags.lab at m; split_ifs at m ⊢ <;> exact ⟨by simpa using m, by simp⟩
  ext l
  let l₁ (i) := l (cols n (.inl i))
  show l₁ ∈ (homVertex (lowerPairVertex b v)).2 ∧ (∀ i, ¬ b → l (i, .last n) = 0) ↔ _
  have e (x : _ → K) (z : ∀ i, l (i, .last n) * x (.last n) = 0) : toMat l₁ *ᵥ Fin.init x = toMat l *ᵥ x := by
    ext; simp [toMat, mulVec, dotProduct, Fin.sum_univ_castSucc, z, l₁, Fin.init]
  simp only [RankOneMeasure.mem_homVertex, fl, Set.forall_mem_image]
  refine .trans (and_congr_left fun z => forall₂_congr fun F hF => (Set.forall_mem_image (f := Fin.init) (s := F.1.carrier)).trans (forall₂_congr fun x hx => ?_))
    (and_iff_left_of_imp fun h => ?_) <;> cases b
  · rw [e x fun i => by rw [z i (by simp), zero_mul]]; rfl
  · rcases (upperPairVertex v).chain.total hF m with c | c
    · rw [e x fun i => mul_eq_zero_of_right _ (by simpa [mem_endSub] using c.1 hx)]; rfl
    · exact iff_of_true (c.2 trivial) (c.2 trivial)
  · simpa [mem_endSub, toMat, funext_iff] using h _ m (Pi.single (.last n) 1)
  · simp

variable (n) in
theorem exists_adic_col : ∃ e : Col n X b →+ Fin (deg K * n) → ℚ_[p], IsAdic p e ∧
    (∀ x, e x = 0 ↔ idem (wild p K) • x = 0) ∧ ∀ g : GA K n, ActsOnOrientationBy e (DistribSMul.toAddMonoidHom _ g) (eps p (lastColumnPlaces X b) ℤ_[p] g.det⁻¹) := by
  have d : ∑ᶠ v ∈ lastColumnPlaces X b, locDeg p v = deg K := by cases b; exacts [X.sum_locDeg.1, X.sum_locDeg.2]
  unfold Col
  generalize lastColumnPlaces X b = T at d
  obtain ⟨e, h, k, o⟩ := exists_adic (p := p) (g := deg K * n) (fun _ : Fin n => T) (supportedOnPlaces _ T) (fun x => mem_supportedOnPlaces.trans funext_iff) (by simp [d, mul_comm])
  refine ⟨e, h, k, fun g => ?_⟩
  convert o (part T g) (DistribSMul.toAddMonoidHom _ g) (fun x => ⟨(g.val - 1) *ᵥ x, by simp [val_part', add_mulVec, smul_mulVec]⟩) (fun x => ?_) using 2
  · simp only [det_part, map_inv, eps, MonoidHom.comp_apply, part_univ]
  · rw [val_part', add_mulVec, smul_mulVec, ← mulVec_smul, mem_supportedOnPlaces.1 x.2, sub_mulVec, add_sub_cancel]; rfl

theorem isUnit_period_standard_lattice {g} [NeZero g] {tr : List (Col n X b × GA K n) → _ → R} {ε : Col n X b →+ Fin g → ℚ_[p]} {k} (h : IsTr g 1 tr) (ad : IsAdic p ε)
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
  refine ⟨a, (a • u ·), mu, isUnit_of_mul_isUnit_right (x := (m : R)) ?_⟩
  have this (s) := (h.eqv 0 a s _ lat').symm
  have im : (a • ·) '' (L' : Set (Col n X b)) = Subtype.val ⁻¹' IntegralAdelicVectors₃ n K := (MulAction.surjective a).image_preimage {q : Col n X b | q.1 ∈ IntegralAdelicVectors₃ n K}
  simp only [zero_add, im] at this
  rw [Int.cast_one, one_mul] at e
  subst e
  simp only [← Kron.EulerLocalisation.kuhn_eq, kuhn, this, List.map_ofFn, comp_def, vadd_eq_add, add_zero, nsmul_eq_mul, id, MonoidHom.one_apply, one_mul, mul_one, ← Finset.smul_sum] at eq un ⊢
  exact eq ▸ un

variable (ch : (p : R) = 0)

variable (n) in
def model : Model (Col n X b) (GA K n) X.P (chi R X) (cols n) {_i | b} where
  j := .mk' (fun q => (sg b : Af K) • q.1) fun _ _ => smul_add ..
  emb := (Homeomorph.smul (Units.mkOfMulEqOne _ _ (sign_mul_self₅ (K := K) b))).isEmbedding.comp .subtypeVal
  range := by
    rw [show fibre X.P {_i : Fin n | b} = supportedOnPlaces _ (lastColumnPlaces X b) by ext; rw [mem_fibre, mem_supportedOnPlaces, funext_iff]; cases b <;> simp [lastColumnPlaces]]
    exact subset_antisymm (Set.range_subset_iff.2 fun q => Submodule.smul_mem _ _ q.2) fun x m => ⟨(sg b : Af K) • ⟨x, m⟩, by simp [smul_smul, sign_mul_self₅]⟩
  lin := X.emb.comp out
  χ' := 1
  smul γ q := by simp only [AddMonoidHom.mk'_apply, val_smul, MonoidHom.comp_apply, emb_mulVec, Kron.act_smul]
  lin_eq _ _ := congrArg X.emb
  char _ := by simp [RankOneMeasure.eps_eq_one X ch]

theorem model_j (q) : (model n X b ch).j q = (sg b : Af K) • q.1 := (rfl)

theorem model_fr (y) (v : FVx n K) : (model n X b ch).bun.fr (matrixHomeomorph.symm y) (.ofPar (ret _ (homSpaceRep ((ret (par (endSub n K b)) v.1.g).1, v.2.1.g)))) =
    colFr X b (vertexOrigin b) (vertexLinearPart X b) y v := by
  rw [colFr, vertexOrigin, vertexLinearPart]
  generalize ret _ v.1.g = γ, v.2.1.g = δ
  obtain ⟨m, -, o⟩ := exists_tri γ δ
  obtain ⟨τ, e, o⟩ : ∃ τ : Par K (cols n) {_i | b}, τ.1 = homSpaceRep (γ.1, δ) ∧ out τ = _ := ⟨⟨_, m⟩, rfl, o⟩
  rw [← e, ret_val, Model.fr_ofPar, ← emb_ad, ← o, Prod.mk.injEq]
  refine ⟨?_, rfl⟩
  have k := (model n X b ch).comm (.ofPar τ) (act X.P (Bd.Loc.mid τ⁻¹) (matrixHomeomorph.symm y)) 0
  generalize (model n X b ch).σ _ _ = q at k
  simp only [AffPar.ofPar_apply_g, AffPar.ofPar_apply_t, Kron.AffineCocycles.sumRat_zero, Kron.pt_zero, zero_add, smul_zero, add_zero, ← Kron.act_mul, map_inv,
    mul_inv_cancel, Kron.act_one] at k
  obtain ⟨y₀, h⟩ := matrixHomeomorph.symm.surjective (act X.P (Bd.Loc.mid τ)⁻¹ (matrixHomeomorph.symm y))
  rw [← h, model_j, model_j, sum_cols, sum_cols, e, ← matrixHomeomorph_symm_mvMat, matrixHomeomorph.symm.injective.eq_iff] at k
  have c := EndMap.emb_cell X b γ 0 (em X (lq n K b γ))⁻¹
  have := congrArg (app b y q.1 * ·.val) c
  simp only [app_cell] at this
  rw [← k, Side.mvMat, Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel_left, Matrix.mul_assoc, app_cell, mul_app, ← Tr.af] at this
  refine sub_eq_zero.1 (Subtype.ext (funext fun i => ?_))
  simpa [← mul_assoc, sign_mul_self₅] using congrArg (sg b * · i (.last n)) this.symm

include ch

theorem exists_colTr [NeZero n] (κ : X.KroneckerData R) (lev : IsLev p S) : ∃ tr, IsColTr X S b tr ∧
    (fSite n R X b).IsExact fun s U => kernel κ _ _ (s.map upperPairVertex) U - colKer X b (kernel κ n n) tr s U := by
  have nil : IsNilpotent (p : R) := ch ▸ .zero
  obtain ⟨ε, ad, ker, ori⟩ := exists_adic_col n X b
  obtain ⟨tr, h, per, onS⟩ : ∃ tr : List (Col n X b × GA K n) → _ → R, IsTr (deg K * n) 1 tr ∧ Period (deg K * n) tr 1 ∧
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
      simp only [MonoidHom.comp_apply, Units.coeHom_apply, ← EpsilonCharacter.val_eps, RankOneMeasure.eps_eq_one X ch]; rfl
    · rw [← Kron.map_kuhn, one, map_one]
    · dsimp only
      rw [← wi, ← wi s]
      simp [comp_def, Prod.map_def, smul_smul, idem_mul, part_part, Set.inter_eq_left.2 lev.wild]
  have hg : deg K * n = Fintype.card (Fin n) * deg K := by rw [Fintype.card_fin, mul_comm]
  obtain ⟨r, u, pe, ex⟩ := (model n X b ch).locality κ h ad nil per hg
  have hT := h.mul r
  refine ⟨_, ⟨hT, fun s => by rw [onS], ?_⟩, ?_⟩
  · obtain ⟨k, dv, per⟩ := Model.exists_period _ pe hg
    obtain rfl : k = 1 := by simpa [ch, sub_eq_zero] using dv
    exact isUnit_period_standard_lattice X b hT ad nil per ((u.isUnit.map (Int.castRingHom R)).mul isUnit_one)
  generalize (fun s U => r * tr s U) = T at ex
  have mor : Kron.AffineCocycles.Mor (fSite n R X b) (triSite X.P (chi R X) (cols n) {_i | b})
      (fun v => (homSpaceRep (v.1.g, v.2.1.g), homSpaceRep ((ret (par (endSub n K b)) v.1.g).1, v.2.1.g), homVertex (lowerPairVertex b v))) matrixHomeomorph := by
    refine ⟨matrixHomeomorph.isHomeomorph, subset_rfl, fun _ => List.forall_mem_map.2 fun _ _ => (exists_tri _ _).fst, fun {s} a _ z m F => RankOneMeasure.stable_of X ?_, ?_⟩
    · simp only [triSite, List.map_map, comp_def] at m ⊢
      rwa [← List.map_congr_left fun v m => infl_lo b (a v m)]
    rintro _ ⟨⟨γ, δ, t⟩, rfl⟩
    obtain ⟨m, e, -⟩ := exists_tri γ δ
    refine ⟨_, ⟨_, homSpaceRep ((lq n K b γ).1, δ), ⟨m, fun i j => congrArg (·.val i j) e⟩, rfl⟩, by simp [RankOneMeasure.eps_eq_one X ch], RankOneMeasure.toMat_act X _, fun v => ?_⟩
    simp only [← map_mul, Prod.mk_mul_mk, ← Subgroup.coe_mul, ← ret_mul, ← RankOneMeasure.homVertex_map, lowerPairVertex, toLev_smul γ.2]
    exact congrArg (fun x => (_, _, homVertex x)) (Cx.Tr.pairUp_act ((lq n K b γ).1, δ) _ _)
  obtain ⟨h, co, e⟩ := exact_pull mor ex
  refine ⟨h, co, fun s U a t => .trans (.symm (congrArg₂ (· - ·) (congrArg (κ.c _ · _) ?_) ?_)) (e s U a t)⟩
  · simp only [List.map_map]
    exact List.map_congr_left fun v m => Prod.ext (Prod.ext rfl (infl_lo b (a v m))) rfl
  · refine (integ_image matrixHomeomorph.symm.surjective ..).symm.trans ?_
    simp only [colKer, fibrewiseCupProduct, alongFib, Model.trace, model_j, sum_cols, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, comp_def, model_fr,
      Homeomorph.image_symm]
    unfold kernel; rw [List.map_map]; rfl

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
