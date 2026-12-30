import Gln.ArtinConjecture.AllFields.EveryField.Operators.ValuesOnCycles.StepFunctions
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Interpolation.TameWildComponents
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Cycle
import Gln.ArtinConjecture.AllFieldsProofs.Operators.WildBoundarySums.ConstantTermRowLemmas
import Gln.ArtinConjecture.AllFieldsProofs.Operators.PreKernelLift.BoxDecomposition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Eigenvalues.Trace
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ValuesOnCycles
open Ch ArtinAllFields.Cx
open Kron (IsTest IsDist)
open Lc (IsSch)
open ArtinSoluble.L.Loc (Curve Model Z2 IsCc)
open ArtinSoluble.L.Op (Quad)
open EulerCycleRatio.KernelInterpolation (mk sl wildComponentIdele)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈} {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] [Algebra k K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → ArtinSoluble.L.PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N a b n : ℕ}
  {A : Type} [CommRing A] {L : ArtinSoluble.L.PField p} [FiniteDimensional ℚ_[p] L]
  (𝔰 : Stage Q K F)

theorem prod_norm (x) : ∏ v, Algebra.norm ℚ_[p] (𝔰.X.π v x) = EpsilonCharacter.nm p x := by
  refine EpsilonCharacter.eq_adelicPadicNorm (f := fun x => ∏ v, Algebra.norm ℚ_[p] (𝔰.X.π v x)) (continuous_finsetProd _ fun v _ => ArtinAllFieldsProofs.WildPlaceContraction.continuous_algNorm.comp (𝔰.X.cont v))
    (fun a => (algebraMap ℚ_[p] (PadicAlgCl p)).injective ?_) x
  have e {K : Type} [Field K] [NumberField K] (a : K) : ((Algebra.norm ℚ a : ℚ) : ℂ) = ∏ σ : K →+* ℂ, σ a :=
    (Algebra.norm_eq_prod_embeddings ℚ ℂ a).trans (Fintype.prod_equiv (RingHom.equivRatAlgHom ..) _ _ fun _ => rfl).symm
  rw [map_ratCast, ← map_ratCast Q.j, e, map_prod, map_prod, ← 𝔰.X.emb.prod_comp, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun v _ => by simp only [Algebra.norm_eq_prod_embeddings, 𝔰.X.j_emb]

theorem eps_inc (v) (u : (𝒦 v)ˣ) : (eps p (wild p K) ℤ_[p] (𝔰.X.inc v u)).val = cyc u.val := by
  have := 𝔰.X.totallyComplex
  have hp : p.Prime := Fact.out
  have e : wildComponentIdele 𝔰 (Pi.mulSingle v u) = 𝔰.X.inc v u := by rw [wildComponentIdele, Fintype.prod_eq_single v] <;> simp +contextual
  obtain ⟨m, E⟩ : ∃ m : ℤ, ((eps p (wild p K) ℤ_[p] (𝔰.X.inc v u)).val : ℚ_[p]) = Algebra.norm ℚ_[p] u.val * (p : ℚ_[p]) ^ m := by
    obtain ⟨f, hf⟩ := EpsilonCharacter.absNorm_wild (EulerCycleRatio.KernelInterpolation.place_mem_wild₂ 𝔰 v)
    rw [EpsilonCharacter.eps_eq, ← e, EulerCycleRatio.KernelInterpolation.part_wildComponentIdele 𝔰 _ subset_rfl, ← prod_norm 𝔰, Fintype.prod_eq_single v (by simp +contextual [EulerCycleRatio.KernelInterpolation.proj_wildComponentIdele]), EulerCycleRatio.KernelInterpolation.proj_wildComponentIdele,
      Pi.mulSingle_eq_same, e, EpsilonCharacter.cast_absv_eq_finprod_absNorm_zpow, finprod_eq_single _ (𝔰.X.pl v), hf, Nat.cast_pow, ← zpow_natCast, ← _root_.zpow_mul]
    · exact ⟨_, rfl⟩
    intro w n
    have : ev w (𝔰.X.inc v u).val = 1 := by rw [𝔰.X.inc_eq]; exact ArtinSoluble.L.Op.AdelicRules.ev_idele_ne n _
    simp [ArtinSoluble.Z.K.Ad.val_eq, this]
  refine PadicInt.ext ?_
  rw [ArtinAllFieldsProofs.WildPlaceContraction.coe_cyc u.ne_zero]
  generalize Algebra.norm ℚ_[p] u.val = a at E ⊢
  have n : ‖a * (p : ℚ_[p]) ^ m‖ = 1 := E ▸ PadicInt.norm_units _
  have a0 : a ≠ 0 := by rintro rfl; simp at n
  rw [norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation a0, ← zpow_add₀ (mod_cast hp.ne_zero),
    zpow_eq_one_iff_right₀ p.cast_nonneg (mod_cast hp.ne_one)] at n
  rw [E, show a.valuation = -m by omega]; simp

theorem π_idem (T : Set (Pl K)) (v) : 𝔰.X.π v (idem T) = if 𝔰.X.pl v ∈ T then 1 else 0 := by
  rw [EulerCycleRatio.KernelInterpolation.π_ev, ArtinSoluble.Z.K.Ad.ev_idem]; split_ifs <;> simp

theorem wild_det (y : Mat K N N) (g) : (wildComponentIdele 𝔰 fun v => GeneralLinearGroup.det (g v)).val = idem (wild p K) * ((mk 𝔰 y g).det - 1) + 1 :=
  EulerCycleRatio.KernelInterpolation.ad_ext 𝔰 (fun u n => by rw [EulerCycleRatio.KernelInterpolation.ev_idl_eq_one_of_not_mem_wild 𝔰 _ n, map_add, map_mul, ArtinSoluble.Z.K.Ad.ev_idem, if_neg n]; simp) fun v => by
    rw [EulerCycleRatio.KernelInterpolation.proj_wildComponentIdele, map_add, map_mul, map_sub, π_idem, if_pos (EulerCycleRatio.KernelInterpolation.place_mem_wild₂ 𝔰 v), EulerCycleRatio.KernelInterpolation.hom_det, EulerCycleRatio.KernelInterpolation.π_mk]; simp

theorem hasCosetSum_loc {f : GL (Fin (a + b)) L → A} (c : HasCompactSupport f) (inv : RadInv f) (l) :
    Tm.HasCosetSum (.closure (radInt L a b)) (fun m => f (Op.rad m * Op.levi l)) (cosetSum (radInt L a b) fun m => f (Op.rad m * Op.levi l)) := by
  have per : ∀ d ∈ AddSubgroup.closure (radInt L a b), Periodic (fun m => f (Op.rad m * Op.levi l)) d := fun d h m => by
    simp only [add_comm m, Tm.rad_add, mul_assoc]; exact inv _ ((Tm.radicalIntAddSubgroup L a b).closure_eq.le h) _
  have := Tm.HasCosetSum.mk per (T := (ArtinAllFieldsProofs.WildPlaceContraction.finite_coset c l).toFinset) fun x h => by
    obtain ⟨d, e⟩ := QuotientAddGroup.mk_out_eq_mul (.closure (radInt L a b)) x
    rw [Set.Finite.mem_toFinset, mem_support, e]; exact (per _ d.2 x).trans_ne h
  rwa [this.eq rfl]

theorem exists_π (x : ∀ v, 𝒦 v) : ∃ y, ∀ v, 𝔰.X.π v y = x v := ⟨∑ v, ArtinAllFieldsProofs.BoxDecompositionLift.singleTerm₂ (𝔰.X.pl v) ((𝔰.X.iso v).symm (x v)), fun v => by
  rw [map_sum, Fintype.sum_eq_single v fun w n => ?_, ArtinAllFieldsProofs.BoxDecompositionLift.proj_single₂, RingEquiv.apply_symm_apply]
  rw [EulerCycleRatio.KernelInterpolation.π_ev, ArtinAllFieldsProofs.BoxDecompositionLift.eval_single_place, Pi.single_eq_of_ne (𝔰.X.pl.injective.ne n.symm), map_zero]⟩

theorem wild_int (x : Af K) : idem (wild p K) * x ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K ↔ ∀ v, ‖𝔰.X.π v x‖ ≤ 1 := by
  have this (v) : ‖𝔰.X.π v x‖ ≤ 1 ↔ Valued.v (ev (𝔰.X.pl v) x) ≤ 1 := by
    rw [EulerCycleRatio.KernelInterpolation.π_ev]; exact (ArtinSoluble.L.Op.ZetaEigenvalues.norm_iso (𝔰.X.homeo v) _).1.trans Valued.toNormedField.norm_le_one_iff
  refine Iff.trans (b := ∀ u ∈ wild p K, Valued.v (ev u x) ≤ 1) (forall_congr' fun u => ?_)
    (by simp only [this, EulerCycleRatio.KernelInterpolation.wild_iff 𝔰, forall_exists_index, forall_apply_eq_imp_iff])
  rw [ArtinSoluble.Z.K.Ad.val_eq, map_mul (ev u), ArtinSoluble.Z.K.Ad.ev_idem]
  split_ifs with h <;> simp [h]

theorem hasCosetSum_wild {f : ∀ v, Matrix (Fin a) (Fin b) (𝒦 v) → A} {s : P → A} (h : ∀ v, Tm.HasCosetSum (.closure (radInt (𝒦 v) a b)) (f v) (s v)) :
    Tm.HasCosetSum (.closure (divOn a b (wild p K) 1)) (fun m => ∏ v, f v (m.map (𝔰.X.π v))) (∏ v, s v) := by
  have := (Tm.HasCosetSum.pi h).comap (.mk' (fun (m : Matrix (Fin a) (Fin b) (Af K)) v => m.map (𝔰.X.π v)) fun _ _ => funext fun _ => Matrix.map_add _ (map_add _) ..) fun y => by
    choose x e using fun r c => exists_π 𝔰 (y · r c)
    exact ⟨.of x, (sub_eq_zero.2 (funext fun v => Matrix.ext fun r c => e r c v)).symm.subst (motive := (· ∈ AddSubgroup.pi _ _)) (zero_mem _)⟩
  refine (congrArg (Tm.HasCosetSum · _ _) (AddSubgroup.ext fun m => ?_)).mp this
  have r (v w) : w ∈ AddSubgroup.closure (radInt (𝒦 v) a b) ↔ ∀ r c, ‖w r c‖ ≤ 1 := SetLike.ext_iff.1 (Tm.radicalIntAddSubgroup (𝒦 v) a b).closure_eq w
  conv_rhs => rw [KernelFaces.divOn_eq, AddSubgroup.closure_eq, ← SetLike.mem_coe, ← KernelFaces.divOn_eq]
  simp only [AddSubgroup.mem_comap, AddSubgroup.mem_pi, r, divOn, Set.mem_setOf_eq, Nat.cast_one, one_mul, exists_eq_right', wild_int 𝔰]
  exact ⟨fun h r c v => h v trivial r c, fun h v _ r c => h r c v⟩

theorem finite_tame {K : Type} [Field K] [NumberField K] (T : Set (Pl K)) (n0 : n ≠ 0) {Y : Set (Mat K (a + b) (a + b))} (c : IsCompact Y) (l) :
    (support fun w : _ ⧸ AddSubgroup.closure (divOn a b T n) => (Y.indicator 1 (tri l (idem T • w.out)) : ℤ)).Finite := by
  have u : IsUnit (n : Af K) := by simpa only [map_natCast] using (Ne.isUnit (a := (n : K)) (Nat.cast_ne_zero.2 n0)).map (algebraMap K (Af K))
  have z {w : Matrix (Fin a) (Fin b) (Af K)} (h : idem T • w = 0) : w ∈ divOn a b T n := fun r c => ⟨0, zero_mem _, (congrFun₂ h r c).trans (by simp)⟩
  have o : IsOpen (divOn a b T n) := by
    have := ((u.isOpenMap_smul (α := Af K) _ ArtinSoluble.Z.K.Ad.isOpen_integral_finiteAdeles₂).matrix (m := Fin a) (n := Fin b)).preimage (continuous_const_smul (idem T))
    exact (congrArg IsOpen (Set.ext fun w => forall₂_congr fun r c => exists_congr fun x => and_congr_right' eq_comm)).mp this
  have := QuotientAddGroup.discreteTopology (AddSubgroup.isOpen_of_mem_nhds _ (mem_of_superset (o.mem_nhds (z (smul_zero _))) AddSubgroup.subset_closure))
  refine ((c.image (f := Tm.ur _ a b) (continuous_id.matrix_submatrix _ _)).image
    (QuotientAddGroup.continuous_mk (N := .closure (divOn a b T n)))).finite_of_discrete.subset fun w h => ⟨_, ⟨_, Set.mem_of_indicator_ne_zero h, Tm.ur_tri_eq_self ..⟩, ?_⟩
  exact (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.subset_closure (z (by rw [smul_sub, smul_smul, Lc.idem_sq, sub_self])))).trans (QuotientAddGroup.out_eq' w)

theorem tri_box (x : Mat K a a) (y : Mat K b b) (g h) (m w : Matrix (Fin a) (Fin b) (Af K)) (Y U) :
    tri 1 (idem (wild p K) • m) * tri (mk 𝔰 x g, mk 𝔰 y h) (idem (wild p K)ᶜ • w) ∈ 𝔰.box Y U ↔
      tri (sl p x, sl p y) (idem (wild p K)ᶜ • w) ∈ Y ∧ ∀ v, Op.rad (m.map (𝔰.X.π v)) * Op.levi (g v, h v) ∈ U v := by
  have π₀ (v) : (idem (wild p K)ᶜ • w).map (𝔰.X.π v) = 0 := by
    ext1; simp [π_idem, EulerCycleRatio.KernelInterpolation.place_mem_wild₂ 𝔰 v]
  have π₁ (v) : (idem (wild p K) • m).map (𝔰.X.π v) = m.map (𝔰.X.π v) := by
    ext1; simp [π_idem, EulerCycleRatio.KernelInterpolation.place_mem_wild₂ 𝔰 v]
  have s : tri (sl p x, sl p y) (idem (wild p K)ᶜ • w) = sl p (tri (x, y) w) :=
    EulerCycleRatio.KernelInterpolation.mat_eq 𝔰 (fun u n => by simp only [Tm.tri_map, EulerCycleRatio.KernelInterpolation.ev_sl, Lc.map_idem_smul, Set.mem_compl_iff, n, if_false, not_false_eq_true, if_true])
      fun v => by simp only [Tm.tri_map, EulerCycleRatio.KernelInterpolation.π_sl, π₀, Prod.mk_one_one, tri_one]
  rw [s, ← EulerCycleRatio.KernelInterpolation.mk_box 𝔰]
  refine iff_of_eq (congrArg (· ∈ 𝔰.box Y U) (EulerCycleRatio.KernelInterpolation.mat_eq 𝔰 (fun u n => ?_) fun v => ?_))
  · simp only [Matrix.map_mul, Tm.tri_map, EulerCycleRatio.KernelInterpolation.ev_mk 𝔰 _ n, Lc.map_idem_smul]; simp [n, Prod.mk_one_one, tri_one]
  · simp only [Matrix.map_mul, Tm.tri_map, EulerCycleRatio.KernelInterpolation.π_mk, π₀, π₁, Prod.fst_one, Prod.snd_one, Matrix.map_one _ (map_zero (𝔰.X.π v)) (map_one _)]; rfl

variable [Algebra ℤ_[p] A]

def loc (f : GL (Fin (a + b)) L → A) (l : GL (Fin a) L × GL (Fin b) L) : A :=
  cyc l.2.val.det ^ a • cosetSum (radInt L a b) fun m => f (Op.rad m * Op.levi l)

theorem fullTerm_eq (n0 : n ≠ 0) {ι : Type} [Fintype ι] {Y : ι → Set (Mat K (a + b) (a + b))} {U : ι → ∀ v, Set (GL (Fin (a + b)) (𝒦 v))}
    (d : Pairwise fun i j => Disjoint (𝔰.box (Y i) (U i)) (𝔰.box (Y j) (U j))) (c : ∀ i, IsCompact (Y i)) (c' : ∀ i v, IsCc (ind A (U i v)))
    (inv : ∀ i v, RadInv (ind A (U i v))) (x y g h) : fullTerm p A n (⋃ i, 𝔰.box (Y i) (U i)) (mk 𝔰 x g, mk 𝔰 y h) =
      ∑ i, tameTerm p n (Y i) (sl p x, sl p y) * ∏ v, loc (ind A (U i v)) (g v, h v) := by
  have sum (z) : (⋃ i, 𝔰.box (Y i) (U i)).indicator 1 z = ∑ i, ((𝔰.box (Y i) (U i)).indicator 1 z : ℤ) := by
    simpa using Finset.indicator_biUnion_apply (f := (1 : Mat K (a + b) (a + b) → ℤ)) .univ (fun i => 𝔰.box (Y i) (U i)) (d.set_pairwise _) z
  have t (m : Matrix (Fin a) (Fin b) (Af K)) : tameTerm p n ((tri 1 (idem (wild p K) • m) * ·) ⁻¹' ⋃ i, 𝔰.box (Y i) (U i)) (mk 𝔰 x g, mk 𝔰 y h) =
      ∑ i, tameTerm p n (Y i) (sl p x, sl p y) * ∏ v, ind ℤ (U i v) (Op.rad (m.map (𝔰.X.π v)) * Op.levi (g v, h v)) := by
    simp only [tameTerm, cosetSum, finsum_mul]
    rw [sum_finsum_comm _ _ fun i _ => (finite_tame _ n0 (c i) _).subset (support_mul_subset_left _ _)]
    refine finsum_congr fun w => (sum _).trans (Fintype.sum_congr _ _ fun i => ?_)
    simp only [Set.indicator_apply, tri_box, ind_eq, Fintype.prod_boole, ite_zero_mul_ite_zero, Pi.one_apply, mul_one]
  have ca (i v z) : (ind ℤ (U i v) z : A) = ind A (U i v) z := by simp [ind_eq]
  rw [fullTerm, dif_pos ⟨_, wild_det 𝔰 y h⟩]
  simp only [← wild_det, IsUnit.unit_of_val_units, t, Int.cast_sum, Int.cast_mul, Int.cast_prod, ca]
  refine (congrArg _ ((Tm.HasCosetSum.sum .univ fun i => (hasCosetSum_wild 𝔰 fun v => hasCosetSum_loc (f := ind A (U i v))
    (c' i v).2 (inv i v) (g v, h v)).map
      (.mulLeft (tameTerm p n (Y i) (sl p x, sl p y) : A))).eq rfl)).trans ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun i => ?_
  simp only [wildComponentIdele, map_prod, Units.val_pow_eq_pow_val, Units.coe_prod, EpsilonCharacter.val_eps (R := A), eps_inc, loc, Algebra.smul_def, map_pow, Finset.prod_mul_distrib,
    Finset.prod_pow, AddMonoidHom.coe_mulLeft, GeneralLinearGroup.val_det_apply]
  exact mul_left_comm ..

end ArtinAllFields.EF.Op.ValuesOnCycles
