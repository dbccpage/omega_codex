import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.FaceKernel.RadicalTrace
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.KernelEquivariance
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.LatticeCount.BlockTriangular
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.AdelicParabolic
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

section
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B] [LocallyCompactSpace A] [LocallyCompactSpace B]
  [TotallyDisconnectedSpace A] [TotallyDisconnectedSpace B]

theorem integ_comm {μ : Set A → R} {ν : Set B → R} (d : IsDist .univ μ) (d' : IsDist .univ ν) {F : A × B → W} (h : IsSch .univ F) :
    (integ μ fun a => integ ν fun b => F (a, b)) = integ ν fun b => integ μ fun a => F (a, b) := by
  have o := (Homeomorph.prodComm B A).isClosedEmbedding
  have k {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B] {μ : Set A → R} {ν : Set B → R} (d : IsDist .univ μ) (d' : IsDist .univ ν) :
      IsDist .univ (fun U => integ μ fun a => ν (Prod.mk a ⁻¹' U)) ∧ ∀ U V, (integ μ fun a => ν (Prod.mk a ⁻¹' U ×ˢ V)) = μ U * ν V :=
    ⟨fibrewiseCupProduct_dist (c := fun _ : List Unit => μ) (k := fun _ U a => ν (Prod.mk a ⁻¹' U)) 0 (fun _ => d) (fun _ _ => isSchwartz_measure_fibre (fun _ => d'.empty) fun _ _ => .const _)
      (fun _ => dist_slice d') [], fun U V => by simp only [Set.mk_preimage_prod_right_eq_if, apply_ite ν, d'.empty, integ_ite d.empty, smul_eq_mul]⟩
  refine (Bd.LatticeCount₂.fubini (fun _ => d') (fun _ _ => .const _) d h).symm.trans (.trans (Bd.LatticeCount₂.integ_eq fun x ne => ?_)
    (Bd.LatticeCount₂.fubini (fun _ => d) (fun _ _ => .const _) d' (h.precomp o)))
  have t := h.fibre ne
  have a := (k d d').1
  have b := dist_pre o (k d' d).1
  rw [← Set.univ_prod_univ] at t a b
  exact a.ext_prod b t fun U V _ _ _ => by rw [(k d d').2, Homeomorph.coe_prodComm, Set.preimage_swap_prod, (k d' d).2, mul_comm]
end

theorem isSch_uncurry {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T2Space A] [T2Space B] {F : A → B → W} (h : IsSch .univ F)
    (k : ∀ a, IsSch .univ (F a)) : IsSch .univ fun z : A × B => F z.1 z.2 := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun z => ((h.smooth.eventually_eq z.1).prod_nhds ((k z.1).smooth.eventually_eq z.2)).mono
    fun _ e => by rw [e.1, e.2], .of_support_subset_isCompact (h.compact.prod (h.finite.isCompact_biUnion (f := tsupport)
    (Set.forall_mem_range.2 fun a => (k a).compact))) fun z ne => ?_, Set.subset_univ _⟩
  exact ⟨subset_tsupport F fun e => ne (congrFun e _), Set.mem_biUnion (Set.mem_range_self z.1) (subset_tsupport _ ne)⟩

scoped instance {T : Set (Pl K)} : LocallyCompactSpace (supportedOnPlaces (Fin n) T) := closed_val.locallyCompactSpace

def sg : Af K := if b then -1 else 1

theorem sign_mul_self₅ : sg b * sg b = (1 : Af K) := by cases b <;> simp [sg]

def app (y : Mat K n n) (c : Fin n → Af K) : Mat K (n + 1) n := of fun i => Fin.snoc (y i) (sg b * c i)

variable {X S b}
section
variable (y : Mat K n n) (c w : Fin n → Af K)

@[simp] theorem app_c (i) (j : Fin n) : app b y c i j.castSucc = y i j := by simp [app]
@[simp] theorem app_l (i) : app b y c i (.last n) = sg b * c i := by simp [app]

theorem sub_app : (app b y c).submatrix id Fin.castSucc = y := Matrix.ext (app_c y c)

theorem mul_app (x : Mat K n n) : x * app b y c = app b (x * y) (x *ᵥ c) :=
  Matrix.ext (by simp [Fin.forall_fin_succ', mul_apply, mulVec, dotProduct, Finset.mul_sum, mul_left_comm])

theorem nat_entries : (∀ i j : Fin n, (X.nat (rad b w)).val i.castSucc j.castSucc = if i = j then 1 else 0) ∧ (X.nat (rad b w)).val (.last n) (.last n) = 1 ∧
    ∀ i : Fin n, (X.nat (rad b w)).val i.castSucc (.last n) = -(sg b * (idem (lastColumnPlaces X b) * w i)) ∧
      (X.nat (rad b w)).val (.last n) i.castSucc = sg b * (w i - idem (lastColumnPlaces X b) * w i) := by
  rw [Bd.LatticeCount₂.radical_val_eq_blockMat₂]
  refine ⟨by simp [one_apply], by simp, fun i => ?_⟩
  rw [Bd.Md.blockMat_cl, Bd.Md.blockMat_lc]
  have := idem_sq X.P
  cases b <;> simp [sg, lastColumnPlaces, Bd.LatticeCount₂.sg, idem_compl] <;> grind only

theorem app_cell (q : Col n X b) (m) : app b y q.1 * (X.cell b w m).val = app b (y * m.1.val) (m.2.val 0 0 • (q - toSupportedOnPlaces _ (y *ᵥ w)).1) := by
  have k (i) : idem (lastColumnPlaces X b) * q.1 i = q.1 i := congrFun (mem_supportedOnPlaces.1 q.2) i
  have : app b y q.1 * (X.nat (rad b w)).val = app b y (q - toSupportedOnPlaces _ (y *ᵥ w)).1 := Matrix.ext fun i => Fin.forall_fin_succ'.2 <| by
    constructor <;> simp [mul_apply, Fin.sum_univ_castSucc, nat_entries]
    · intro j; linear_combination -sg b ^ 2 * w j * k i
    · simp only [val_toPl_eq_idem_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm (y i _), ← Finset.mul_sum, mulVec, dotProduct]; ring
  rw [Side.cell, Units.val_mul, ← Matrix.mul_assoc, this]
  exact Matrix.ext (by simp [Fin.forall_fin_succ', mul_apply, Fin.sum_univ_castSucc, mul_assoc, mul_comm (m.2.val 0 0)])

theorem nat_col (q : Col n X b) : X.nat (rad b q.1) = rad true (-((sg b : Af K) • q.1)) := by
  have k (i) : idem (lastColumnPlaces X b) * q.1 i = q.1 i := congrFun (mem_supportedOnPlaces.1 q.2) i
  exact Units.ext (Matrix.ext (by simp [Fin.forall_fin_succ', nat_entries, k, one_apply]))

variable (n X b) in
theorem closed_app : IsClosedEmbedding fun z : Mat K n n × Col n X b => app b z.1 z.2.1 := by
  refine LeftInverse.isClosedEmbedding (f := fun y : Mat K (n + 1) n => (y.submatrix id Fin.castSucc, toSupportedOnPlaces _ fun i => sg b * y i (.last n)))
    (fun z => by simp [sub_app, ← mul_assoc, sign_mul_self₅]) ((continuous_id.matrix_submatrix _ _).prodMk (continuous_toPl_supportedOnPlaces.comp
    (continuous_pi fun i => (continuous_id.matrix_elem _ _).const_mul _))) (continuous_matrix fun i => Fin.forall_fin_succ'.2 ?_)
  simp only [app_c, app_l]
  exact ⟨continuous_fst.matrix_elem i, ((continuous_apply i).comp continuous_snd.subtype_val).const_mul _⟩
end

theorem idem_smul_mulVec_congr {A B : Mat K n n} (h : idem S • A = idem S • B) (v) : idem S • (A *ᵥ v) = idem S • (B *ᵥ v) := by rw [← smul_mulVec, h, smul_mulVec]

variable (lev : IsLev p S)
include lev

theorem exists_change (Φ : GA K (n + 1) → GA K n → W) {y : Mat K n n} {x : GA K n} {m : LeviBlockGroup n (Af K)} (r : idem S • x.val = idem S • (y * m.1.val)) (w : CellCoordinates₂ n X S b) :
    ∃ (z : Col n X b) (a : GA K n), idem S • z = 0 ∧ idem S • a.val = idem S • y ∧ part S a = (part S (m.1 * (part S x)⁻¹))⁻¹ ∧
      ∀ q, ThetaLiftFace.tm R S Φ (X.cell b w.1 m) (app b y (z + a • q).1) x = integralColumnTranslate X S b (fun u => ThetaLiftFace.testElement R S x y m.1 • Φ (X.cell b u (m.1 * (part S x)⁻¹, m.2)) x) (q, w) := by
  obtain ⟨a, a₁, a₂⟩ : ∃ a : GA K n, part S a = part S (x * m.1⁻¹) ∧ part Sᶜ a = part Sᶜ (ad true (x, m.2)) := by
    refine ⟨mix S (x * m.1⁻¹, ad true (x, m.2)), part_eq_iff.2 ?_, part_eq_iff.2 ?_⟩ <;> simp [val_mix, smul_smul]
  have u : m.2.val 0 0 * m.2⁻¹.val 0 0 = 1 := by simpa [mul_apply, -Units.mul_inv] using congrFun₂ m.2.mul_inv 0 0
  refine ⟨toSupportedOnPlaces _ (y *ᵥ w.1), a, Subtype.ext ?_, ?_, by simp [a₁, part_part], fun q => ?_⟩
  · rw [← mem_supportedOnPlaces.1 w.2]
    simp only [Submodule.coe_smul, val_toPl_eq_idem_smul, mulVec_smul, idem_cell X b lev, Submodule.coe_zero]
    have := idem_sq S; have := idem_sq (lastColumnPlaces X b)
    match_scalars; grind only
  · rw [part_eq_iff.1 a₁, Units.val_mul, ← smul_mul_assoc, r]; simp
  have e₁ : idem Sᶜ • (x⁻¹.val *ᵥ (m.2.val 0 0 • (a • q).1)) = idem Sᶜ • q.1 := by
    rw [← mulVec_smul, smul_comm, val_smul, idem_smul_mulVec_congr (part_eq_iff.1 a₂), smul_comm]
    simp [val_ad, smul_mulVec, smul_smul, u, mulVec_smul]
  have e₂ : X.cell b w.1 m * (ThetaLiftFace.pb S ((sg b : Af K) • m.2.val 0 0 • (a • q).1) (x, 1))⁻¹ = X.cell b (w.1 + (idem S • q).1) (m.1 * (part S x)⁻¹, m.2) := by
    have k : (ad true (m.1 * (part S x)⁻¹, m.2)).val *ᵥ idem S • (sg b : Af K) • m.2.val 0 0 • (a • q).1 = (sg b : Af K) • (idem S • q).1 := by
      have := idem_smul_mulVec_congr (S := S) (part_eq_iff.1 (show part S (m.1 * (part S x)⁻¹ * a) = part S 1 by simp [a₁, part_part])) q.1
      rw [Units.val_one, one_mulVec, Units.val_mul, ← mulVec_mulVec] at this
      rw [Submodule.coe_smul (idem S), ← this]
      simp only [val_ad, if_true, val_smul, mulVec_smul, smul_mulVec]
      simp only [smul_smul, u, mul_one, mul_comm (idem S)]
    rw [mul_inv_eq_iff_eq_mul, ThetaLiftFace.pb, map_mul, part_rad, part_levi_eq_levi_partPair, Side.cell, Side.cell, rad_add, map_mul, nat_col, mul_assoc, ← mul_assoc (levi _), levi_rad, k, rad_neg]
    simp only [mul_assoc, inv_mul_cancel_left, ← map_mul levi]
    simp [partPair_apply]
  rw [ThetaLiftFace.tm, ThetaLiftFace.testElement, Matrix.mul_assoc, app_cell, add_sub_cancel_left, sub_app, if_pos r, mul_app, integralColumnTranslate, ← e₁]
  simp only [app_l]
  refine (congrArg (_ • Φ · x) e₂).trans ?_
  have st (y : Mat K n n) (c) : (stdTest (idem Sᶜ • app b y c) : R) = if idem Sᶜ • c ∈ IntegralAdelicVectors₃ n K then stdTest (idem Sᶜ • y) else 0 := by
    rw [stdTest, stdTest, ← ite_and]
    exact if_congr (by cases b <;> simp [Fin.forall_fin_succ', forall_and, mem_integralAdelicVectors_iff, sg, and_comm]) rfl rfl
  rw [st, ite_smul, zero_smul, ThetaLiftFace.testElement, Matrix.mul_assoc]; rfl

variable {tr : List (Col n X b × GA K n) → Set (Col n X b) → R} (h : IsColTr X S b tr) {I : Type} (o : I → Fin n → Af K) (l : I → GA K n) (g : I → GeneralLinearOver K (n + 1))

variable (X b) in
def colFr (y : Mat K n n) (i : I) : Col n X b × GA K n := (toSupportedOnPlaces _ (y *ᵥ o i), l i)

variable (X S b) in
def radFr (a : GA K n) (i : I) : RVx n X b := ((toSupportedOnPlaces _ (idem S • o i), part S (a * l i)), g i)

include h

theorem integ_cell_term {Φ : GA K (n + 1) → GA K n → W} (sc : ∀ m x, IsSch .univ fun u => Φ (X.cell b u m) x) (t : List I) (y x m) (w : CellCoordinates₂ n X S b) :
    IsSch .univ (fun q : Col n X b => ThetaLiftFace.tm R S Φ (X.cell b w.1 m) (app b y q.1) x) ∧
    (integ (tr (t.map (colFr X b o l y))) fun q => ThetaLiftFace.tm R S Φ (X.cell b w.1 m) (app b y q.1) x) =
      integ (tr ((t.map (radFr X S b o l g (m.1 * (part S x)⁻¹))).map Prod.fst)) fun q => integralColumnTranslate X S b
        (fun u => (if idem S • x.val = idem S • (y * m.1.val) then ThetaLiftFace.testElement R S x y m.1 else 0) • Φ (X.cell b u (m.1 * (part S x)⁻¹, m.2)) x) (q, w) := by
  split_ifs with r
  swap
  · simp only [ThetaLiftFace.tm, app_cell, sub_app, if_neg r, integralColumnTranslate, zero_smul, ite_self, integ_zero (h.dist _).empty, and_true]; exact .zero
  obtain ⟨z, a, z0, ay, pa, e⟩ := exists_change (R := R) lev Φ r w
  generalize m.1 * (part S x)⁻¹ = μ at pa e
  have s := isSchwartz_slice_of_t2 ((isSch_coneF X b lev ((sc (μ, m.2) x).const_smul (ThetaLiftFace.testElement R S x y m.1))).precomp (Homeomorph.prodComm _ _).isClosedEmbedding) w
  have H := AffineBundleData.homeo_aff z a
  refine ⟨?_, integ_move H.surjective (dist_image H (h.dist _)) 1 (fun U u => .trans (congrArg (1 * ·) ?_) (h.eqv z a _ U u)) s fun q => (e q).trans (one_smul R _).symm⟩
  · have := (s.precomp (isHomeomorph_smul a⁻¹).isClosedEmbedding).precomp (Homeomorph.addLeft (-z)).isClosedEmbedding
    simpa only [comp_def, Homeomorph.coe_prodComm, Prod.swap_prod_mk, ← e, Homeomorph.coe_addLeft, Set.preimage_univ, smul_inv_smul, add_neg_cancel_left] using this
  rw [← h.onS, eq_comm, ← h.onS]
  simp only [List.map_map]
  refine congrArg (tr · _) (List.map_congr_left fun i _ => Prod.ext ?_ (by simp [colFr, radFr, pa, part_part]))
  show idem S • (z + a • toSupportedOnPlaces _ (idem S • o i)) = idem S • toSupportedOnPlaces _ (y *ᵥ o i)
  rw [smul_add, z0, zero_add, ← toSupportedOnPlaces_mulVec, ← map_smul, ← map_smul, mulVec_smul, smul_smul, idem_sq, idem_smul_mulVec_congr ay]

variable {χ : (Af K)ˣ →* Rˣ} {O : Subgroup (GA K 1)} {π : Submodule R (GA K n → W)} {φ : GA K (n + 1) → GA K n → W}

theorem integ_ker (ch : (p : R) = 0) (sm : IsLastVectorLevel X S χ O) (mem : φ ∈ schwartzOnQuotient (big n X S O).V (coef S (cong p K n) π)) (s : List I) (y m) :
    (IsSch .univ fun w : CellCoordinates₂ n X S b => integ (tr (s.map (colFr X b o l y))) fun q => ker X S χ O φ (X.cell b w.1 m, app b y q.1)) ∧
    aw (deg K * n) (fun t u => integ (X.cellTr n R S b (u.map g)) fun w => integ (tr (t.map (colFr X b o l y))) fun q =>
      ker X S χ O φ (X.cell b w.1 m, app b y q.1)) s =
    leviThetaKernel X S χ O (fun m => integ (radTr X S b tr (s.map (radFr X S b o l g m.1))) fun u => φ (X.cell b u m)) m y := by
  have G := ThetaLiftFace.good sm mem
  have d (s) : IsDist .univ (radTr X S b tr s) := (rad_co lev h ch).dist s trivial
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
  have e (w) (q : Col n X b) : ker X S χ O φ (X.cell b w m, app b y q.1) = ∑ x ∈ T, ThetaLiftFace.tm R S (ThetaLiftFace.av X S χ O φ) (X.cell b w m) (app b y q.1) x.out := by
    rw [ThetaLiftFace.ker_eq]
    refine finsum_eq_sum_of_support_subset _ (support_subset_iff'.2 fun x k => ite_eq_right_iff.2 fun r => ?_)
    rw [app_cell, sub_app] at r
    rw [hT x k r, smul_zero]
  have k := integ_cell_term lev h o l g fun m x => (av m x).1
  simp only [aw, e, integ_sum (h.dist _) fun (x : GA K n ⧸ congruenceAwayFromPlaces p n S) (_ : x ∈ T) => (k [] y x.out m _).1, (k _ _ _ _ _).2]
  have sw (r) {ψ : _ → W} (s : IsSch .univ ψ) : IsSch .univ fun w => integ (tr r) fun q => integralColumnTranslate X S b ψ (q, w) :=
    isSchwartz_fibreIntegral (fun _ => (h.dist _).empty) (fun _ _ => .const _) ((isSch_coneF X b lev s).precomp (Homeomorph.prodComm _ _).isClosedEmbedding)
  have dc (r) : IsDist .univ (X.cellTr n R S b r) := (cell_co n R X b lev).dist r trivial
  refine ⟨IsSch.sum fun _ _ => sw _ ((av _ _).1.const_smul _), ?_⟩
  refine (integ_sum (dc _) fun _ _ => sw _ ((av _ _).1.const_smul _)).trans ?_
  have av' (a x s) := (av (a, m.2) x).2 _ (d s)
  simp only [leviThetaKernel, Side.zetaKernel] at av' ⊢
  simp only [← av']
  refine .trans (Finset.sum_congr rfl fun x _ => ?_) (finsum_eq_sum_of_support_subset (s := T) _ (support_subset_iff'.2 fun x k => ite_eq_right_iff.2 fun r => ?_)).symm
  · have := integ_radTr lev h ((av (m.1 * (part S x.out)⁻¹, m.2) x.out).1.const_smul (if idem S • x.out.val = idem S • (y * m.1.val) then ThetaLiftFace.testElement R S x.out y m.1 else 0))
      (s.map (radFr X S b o l g (m.1 * (part S x.out)⁻¹)))
    simp only [aw, List.length_map, ← List.map_take, ← List.map_drop] at this
    rw [integ_comm (h.dist _) (dc _) (isSch_coneF X b lev ((av _ _).1.const_smul _)), List.map_map (g := Prod.snd)] at this
    refine this.symm.trans ?_
    rw [integ_smul (d _) (av _ _).1, ite_smul, zero_smul]
    simp only [Side.orientationGenerator, RankOneMeasure.eps_eq_one X ch, Pi.one_apply, Units.val_one, one_mul]; rfl
  · exact smul_eq_zero_of_right _ ((congrArg _ (funext fun _ => hT x k r _)).trans (integ_zero (d _).empty))

end ArtinAllFields.Zeta.ZetaThetaLift.FaceKernel
