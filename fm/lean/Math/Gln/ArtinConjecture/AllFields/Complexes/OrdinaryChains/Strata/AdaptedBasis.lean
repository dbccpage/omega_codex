import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.IdempotentParabolic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Positions
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Matrix Module Function
namespace ArtinAllFields.Cx.FlagStrata
open Ch Lc
open EndAndLeviPositions (bc Jump mem_baseChange_iff₂ stp)
open BorelIwasawa (standardFlagStabilizer)
variable {p N : ℕ} [Fact p.Prime] {K k : Type} [Field K] [Field k] [Algebra K k]

theorem echelon (U : CoordSubspace k N) : ∃ h : GL (Fin N) k, h.1.BlockTriangular id ∧ ∀ x, h.1 *ᵥ x ∈ U ↔ ∀ i, ¬ Jump U i → x i = 0 := by
  have (i : Fin N) : ∃ c : Fin N → k, (Jump U i → c ∈ U) ∧ c i ≠ 0 ∧ ∀ j > i, c j = 0 := by
    by_cases h : Jump U i
    exacts [h.imp fun _ h => ⟨fun _ => h.1, h.2⟩, ⟨Pi.single i 1, (absurd · h), by simp, fun j l => by simp [l.ne']⟩]
  choose c m ne z using this
  have tri : (Matrix.of c)ᵀ.BlockTriangular id := fun i j => z j i
  have val (x) : (Matrix.of c)ᵀ *ᵥ x = ∑ i, x i • c i := by ext; simp [mulVec, dotProduct, mul_comm]
  have back (x : Fin N → k) (h : ∀ i, ¬ Jump U i → x i = 0) : ∑ i, x i • c i ∈ U :=
    sum_mem fun i _ => by by_cases j : Jump U i; exacts [U.smul_mem _ (m i j), by simp [h i j]]
  refine ⟨.mkOfDetNeZero _ ((det_of_upperTriangular tri).trans_ne (Finset.prod_ne_zero_iff.2 fun i _ => ne i)), tri, fun x => ?_⟩
  show (Matrix.of c)ᵀ *ᵥ x ∈ U ↔ _
  rw [val]
  refine ⟨fun h => ?_, back x⟩
  obtain ⟨y, e⟩ : ∃ y : Fin N → k, ∀ i, y i = if Jump U i then 0 else x i := ⟨_, fun _ => rfl⟩
  have my : ∑ i, y i • c i ∈ U := by simpa [sub_smul] using sub_mem h (back (x - y) (by simp +contextual [e]))
  suffices ∀ i, y i = 0 by simpa [e] using this
  intro i
  induction i using WellFoundedGT.induction with | _ i ih
  have v (j) (l : i ≤ j) : (∑ i, y i • c i) j = y i * c i j := by
    rw [Finset.sum_apply]
    exact Fintype.sum_eq_single i fun r n => by obtain h | h := n.lt_or_gt; simp [z r j (h.trans_le l)]; simp [ih r h]
  by_contra n
  exact n ((e i).trans (if_pos ⟨_, my, (v i le_rfl).trans_ne (mul_ne_zero n (ne i)), fun j l => by rw [v j l.le, z i j l, mul_zero]⟩))

theorem ad_iff {e D : Matrix (Fin N) (Fin N) k} (he : e * e = e) (hD : D * D = D) (b : GL (Fin N) k) :
    IsAdapted₃ e D b ↔ ∀ x, e *ᵥ b.1 *ᵥ x = b.1 *ᵥ x ↔ D *ᵥ x = x := by
  have c (b : GL (Fin N) k) (x) : b⁻¹.1 *ᵥ b.1 *ᵥ x = x := by rw [mulVec_mulVec, b.inv_mul, one_mulVec]
  have c' := c b⁻¹
  rw [inv_inv] at c'
  simp only [IsAdapted₃, ext_iff_mulVec, ← mulVec_mulVec] at he hD ⊢
  exact ⟨fun h x => ⟨fun k => by simpa only [k, c] using h.2 (b.1 *ᵥ x), fun k => by simpa only [k] using h.1 x⟩,
    fun h => ⟨fun x => (h _).2 (hD x), fun x => (h _).1 (by rw [c', he])⟩⟩

theorem exists_proj (F : CoordSubspace K N) : ∃ e : Matrix (Fin N) (Fin N) K, e * e = e ∧ ∀ x, x ∈ F ↔ e *ᵥ x = x := by
  obtain ⟨r, h⟩ := F.subtype.exists_leftInverse_of_injective F.ker_subtype
  replace h (x : F) : r x = x := congr($h x)
  use LinearMap.toMatrix' (F.subtype ∘ₗ r)
  simp only [ext_iff_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
  exact ⟨by simp [h], fun x => ⟨fun m => congrArg Subtype.val (h ⟨x, m⟩), fun e => by rw [← e]; exact (r x).2⟩⟩

theorem exists_move_stp_eq (F : CoordSubspace K N) : ∃ γ, CoordSubspace.move γ (stp N K (finrank K F)) = F := by
  have le : finrank K F ≤ N := by simpa using F.finrank_le
  have e := (EndAndLeviPositions.lo_jumps (⊤ : CoordSubspace K N) (finrank K F)).symm
  rw [top_inf_eq, Finset.eq_of_subset_of_card_le (EndAndLeviPositions.jumps_subset ⊤) (by simp [EndAndLeviPositions.card_jumps]), EndAndLeviPositions.lo, Finset.range_inter_range, Finset.card_range,
    min_eq_right le] at e
  generalize stp N K _ = E at e
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq (LinearEquiv.ofFinrankEq _ _ e)
  obtain ⟨γ, h⟩ : IsUnit (LinearMap.toMatrix' g.toLinearMap) := LinearMap.isUnit_toMatrix'_iff.2 ((Module.End.isUnit_iff _).2 g.bijective)
  refine ⟨γ, (congrArg E.map (show γ.val.mulVecLin = g.toLinearMap from h ▸ Matrix.toLin'_toMatrix' _)).trans ?_⟩
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((g.finrank_map_eq E).trans e)
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_of_eq_of_mem (hg ⟨x, hx⟩).symm (Subtype.prop _)

variable [NumberField K] (X : Side p K) {S : Set (Pl K)} (T : Fin N → Set (Pl K)) {F : CoordSubspace K N} {v : Pl K}

def prj : Mat K N N := diagonal fun i => idem (T i)
theorem prj_sq : prj T * prj T = prj T := by simp [prj, idem_sq]

variable (F v) in
def Fits (b : GL (Fin N) (v.adicCompletion K)) : Prop := ∀ x, b.1 *ᵥ x ∈ bc _ F ↔ ∀ i, v ∉ T i → x i = 0

theorem ad_iff_fits {e : Matrix (Fin N) (Fin N) K} (he : e * e = e) (hF : ∀ x, x ∈ F ↔ e *ᵥ x = x) (b : GA K N) :
    IsAdapted₃ (e.map (algebraMap K _)) (prj T) b ↔ ∀ v, Fits T F v (evG v b) := by
  have loc (a b : Mat K N N) : a = b ↔ ∀ v, a.map (ev v) = b.map (ev v) := ⟨by simp +contextual, mat_ext⟩
  simp only [IsAdapted₃, loc, ← forall_and, Matrix.map_mul]
  refine forall_congr' fun v => (ad_iff (e := e.map (algebraMap K _)) (D := (prj T).map (ev v)) (by rw [← Matrix.map_mul, he])
    (by rw [← Matrix.map_mul, prj_sq]) (evG v b)).trans (forall_congr' fun x => iff_congr ?_ ?_)
  · generalize (evG v b).1 *ᵥ x = y
    have (φ : v.adicCompletion K →ₗ[K] K) : e *ᵥ (φ ∘ y) = φ ∘ (e.map (algebraMap K _) *ᵥ y) := by
      ext; simp only [mulVec, dotProduct, Function.comp_apply, map_apply, map_sum, EndAndLeviPositions.dual_alg]
    simp only [mem_baseChange_iff₂, hF, this]
    exact ⟨fun h _ => by rw [h], fun h => funext fun i => Module.eval_apply_injective K (LinearMap.ext fun φ => congrFun (h φ) i)⟩
  · simp [prj, funext_iff, mulVec_diagonal, ArtinSoluble.Z.K.Ad.ev_idem, eq_comm (a := (0 : v.adicCompletion K))]

theorem pos_mul_of_mem_stb {h} (m : h ∈ standardFlagStabilizer p N S) (hv : v ∈ S) (a) : X.pos F (a * h) v = X.pos F a v := X.pos_tri F a fun i j l =>
  (congrFun₂ ((map_part S v h).trans (if_pos hv)) i j).symm.trans ((congrArg (ev v) ((BorelIwasawa.mem_stb_iff_part_mem.1 m).1 (i := i) (j := j) l)).trans (map_zero _))

theorem exists_fits (lv : IsLev p S) (a) (hT : ∀ v i, v ∈ T i ↔ if v ∈ S then i.1 ∈ X.pos F a v else i.1 < finrank K F) :
    ∃ h ∈ standardFlagStabilizer p N S, ∀ v, Fits T F v (evG v (X.nat (a * h))) := by
  suffices ∃ h ∈ standardFlagStabilizer p N S, ∀ v, (v ∈ S → v ∈ S) → Fits T F v (evG v (X.nat (a * h))) from this.imp fun _ h => ⟨h.1, fun v => h.2 v id⟩
  refine Set.Finite.induction_on_subset (motive := fun S' _ => ∃ h ∈ standardFlagStabilizer p N S, ∀ v, (v ∈ S → v ∈ S') → Fits T F v (evG v (X.nat (a * h)))) S lv.finite ?_ ?_
  · obtain ⟨γ, e⟩ := exists_move_stp_eq F
    generalize finrank K F = n at e hT
    obtain ⟨b, hb, m⟩ := BorelIwasawa.iwasawa (a⁻¹ * rat γ)
    refine ⟨_, BorelIwasawa.part_compl_mem_stb_of_mem_cong (part_mem_cong_of_tame (T := Sᶜ) (fun v h k => h (lv.wild k)) m), fun v (hv : v ∉ S) x => ?_⟩
    rw [show evG v (X.nat _) = evG v (rat γ) * evG v b by simp [HeckeOperators.notMem_P X lv hv, hv, mul_assoc], ← e, Units.val_mul, ← mulVec_mulVec]
    refine (EndAndLeviPositions.mulVec_mem_baseChange_move _ _ γ).trans ?_
    have t {b} (hb : b ∈ BorelIwasawa.borel₂ N K) {x} (m : x ∈ stp N _ n) : (evG v b).1 *ᵥ x ∈ stp N _ n := EndAndLeviPositions.mem_stp_iff_apply_eq_zero.2 fun i l =>
      show ∑ j, ev v (b.1 i j) * x j = 0 from Finset.sum_eq_zero fun j _ =>
      (lt_or_ge j i).elim (fun h => mul_eq_zero_of_left ((congrArg (ev v) (hb (i := i) (j := j) h)).trans (map_zero _)) _)
        fun h => mul_eq_zero_of_right _ (EndAndLeviPositions.mem_stp_iff_apply_eq_zero.1 m j (l.trans h))
    rw [show bc (v.adicCompletion K) (stp N K n) = stp N _ n by
      ext; simp only [mem_baseChange_iff₂, EndAndLeviPositions.mem_stp_iff_apply_eq_zero]
      exact ⟨fun h j l => (Module.forall_dual_apply_eq_zero_iff K _).1 (h · j l), by simp +contextual⟩]
    refine .trans ⟨fun h => ?_, t hb⟩ (by simp [EndAndLeviPositions.mem_stp_iff_apply_eq_zero, hT, hv])
    simpa only [map_inv, mulVec_mulVec, Units.inv_mul, one_mulVec] using t (inv_mem hb) h
  rintro v S' hv - - ⟨h, m, ih⟩
  obtain ⟨g, tri, e⟩ := echelon (EndAndLeviPositions.localSubspaceInFrame X F (a * h) v)
  have borel₂ : HeckeOperators.put v g ∈ BorelIwasawa.borel₂ N K := fun i j l => ArtinSoluble.Z.K.Ad.ev_ext fun w => by
    show (evG w (HeckeOperators.put v g)).1 i j = _
    obtain rfl | n := eq_or_ne w v; simp [tri l]; simp [n, (show j < i from l).ne']
  refine ⟨h * HeckeOperators.put v g, mul_mem m (by simpa [HeckeOperators.part_singleAt₂, hv] using BorelIwasawa.part_mem_stb_of_mem_borel (p := p) (S := S) borel₂), fun w k => ?_⟩
  obtain n | rfl := ne_or_eq w v
  · simpa [n] using ih w fun h => (k h).resolve_left n
  have t (i) : w ∈ T i ↔ (Jump (EndAndLeviPositions.localSubspaceInFrame X F (a * h) w) i ↔ w ∉ X.P) := by rw [hT, if_pos hv, ← pos_mul_of_mem_stb X m hv, EndAndLeviPositions.mem_pos]; simp
  generalize Jump (EndAndLeviPositions.localSubspaceInFrame X F (a * h) w) = J at t e
  simp only [EndAndLeviPositions.mem_localSubspaceInFrame, ← val_evalGL, mulVec_mulVec, EndAndLeviPositions.loc_eq] at e
  rw [← Units.val_mul] at e
  rw [evalGL_nat, ← mul_assoc, map_mul _ (a * h), HeckeOperators.evG_put_self]
  generalize evG w (a * h) * g = b at e
  by_cases P : w ∈ X.P; swap; simpa [Fits, t, P] using e
  simp only [P, if_true, EndAndLeviPositions.bc_ann_comm, EndAndLeviPositions.mem_ann, Fits, t, not_true, iff_false, not_not] at e ⊢
  have dot (y x) : (b.1 *ᵥ y) ⬝ᵥ ((inverseTranspose₇ b).1 *ᵥ x) = y ⬝ᵥ x := by rw [val_inverseTranspose, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, b.inv_mul, one_mulVec]
  refine fun x => ⟨fun m i j => ?_, fun z => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ m => ?_⟩
  · simpa only [dot, single_one_dotProduct] using (e (Pi.single i 1)).2 (fun r n => Pi.single_eq_of_ne (fun e : r = i => n (e ▸ j)) _) _ m
  obtain ⟨y, rfl⟩ := ((dotProductEquiv _ _).surjective.comp (mulVec_surjective_iff_isUnit.2 b.isUnit)) φ
  exact (dot y x).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero.2 ((em' (J i)).imp ((e y).1 ((Submodule.mem_dualAnnihilator _).1 m) i) (z i)))

end ArtinAllFields.Cx.FlagStrata
