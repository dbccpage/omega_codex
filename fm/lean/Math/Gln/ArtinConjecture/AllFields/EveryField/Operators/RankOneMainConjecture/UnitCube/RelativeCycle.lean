import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.UnitCube.Unfolding
import Gln.ArtinConjecture.AllFields.EveryField.Operators.KernelFaces.KernelCochain
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.LocalRules
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.R1Cube
open Matrix Ch ArtinAllFields.Cx Lc ArtinAllFields.Zeta.RankOneMeasure ArtinAllFields.EF.Op
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K.Ad (val val_eq ev_idem)
variable {p j : ℕ} {k K A : Type} [Field k] [Field K] [NumberField K] [Algebra k K] [CommRing A] {S T : Set (Pl K)} {χ : Kˣ →* A} {la : (Af K)ˣ → A} {a : (Af K)ˣ}

theorem corner_cycle (b : List (FibreVertex₂ K 1) → A) (bd : ∀ s, (fib K 1 1).bd s → b s = 0) (inv : ∀ e s, b (List.map (tor K e • ·) s) = b s) : kuhn (cob b) (corner K) = 0 := by
  rw [Kron.kuhn_cob]
  refine Finset.sum_eq_zero fun i _ => smul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
  cases i using Fin.cases with
  | zero =>
    refine (Kron.kuhn_eq_zero fun s _ k => bd s ⟨⊥, .inr ⟨bot_ne_top, fun v m => ?_⟩⟩).trans
      (Kron.kuhn_eq_zero fun s _ k => bd s ⟨⊤, .inl ⟨top_ne_bot, fun v m => ?_⟩⟩).symm <;> obtain ⟨T, rfl⟩ := k v m <;> simp [ArtinAllFields.Zeta.RankOneMeasure.corner]
  | succ i =>
    have (T) (n : i.succ ∉ T) : corner K (insert i.succ T) = tor K (.ofAdd (Pi.single i (-1))) • corner K T := by
      refine Vx.ext (Eq.trans (congrArg (tor K) ?_) (map_mul _ _ _)) (by simp [ArtinAllFields.Zeta.RankOneMeasure.corner, (Fin.succ_ne_zero i).symm, ↓ArtinAllFields.Zeta.RankOneMeasure.smul_flag_eq₂])
      ext j; by_cases e : j = i <;> simp [e, n]
    rw [← Kron.kuhn_congr (v := fun T => corner K (T.image i.succ.succAbove)) fun s _ _ => inv (.ofAdd (Pi.single i (-1))) s, Kron.kuhn_map]
    exact congrArg _ (funext fun T => this _ (by simp))

variable (k) in
def vx (v : FibreVertex₂ K 1) : MatrixSiteVertex k K 1 := filteredMapsVertex k (pairUp (v, default))

theorem vertex_eq_ite (v : FibreVertex₂ K 1) : vx k v = ((v.g, 1), if (⊤, 0) ∈ v.fl then ⊥ else ⊤) := by
  refine Prod.ext rfl ?_
  split_ifs with m
  · refine (Submodule.eq_bot_iff _).2 fun l h => Matrix.ext fun i j => ?_
    have := congrFun ((Submodule.mem_bot K).1 (KernelFaces.mem_toMV_iff_forall_mem_parab.1 h (⊤, ⊥) (by simpa [pairUp] using m) 1 trivial)) i
    simpa [Subsingleton.elim j 0, mulVec, dotProduct] using this
  · refine Submodule.eq_top_iff'.2 fun l => KernelFaces.mem_toMV_iff_forall_mem_parab.2 ?_
    rintro ⟨F, G⟩ ⟨h, -⟩
    obtain rfl | rfl := bot_or_top F
    · simp [EF.Op.parab]
    obtain rfl | rfl := bot_or_top G
    · exact (m (by simpa using h)).elim
    · simp [EF.Op.parab]

theorem vertex_smul (γ : GeneralLinearOver K 1) (v) : vx k (γ • v) = (vx k v).act (γ, 1) := by rw [vx, vx, ← KernelFaces.toMV_movePairVertex_eq_act, ← Tr.pairUp_act]; simp

variable (S la a) in
def testElement (y : Mat K 1 1) : A := if y 0 0 ∈ shell S a then la (EulerCycleRatio.cl S a⁻¹ y) else 0

theorem isSch_tst_of_isLocallyConstant (fin : S.Finite) (h : IsLocallyConstant la) (a) : IsSch (invOn 1 S) (testElement S la a) := by
  have := KernelFaces.isSch_mul (IsSch.ite (test_entry (test_shell fin a)) (1 : A)) (EulerCycleRatio.smooth_cl fin h a⁻¹)
  simp only [mul_boole] at this; exact this

theorem tst_move_tor_eq_mul (fin : S.Finite) (h : IsTwFn S χ la) (e y) : testElement S la a (move .univ (tor K e, 1) y) = χ (tor K e).det * testElement S la a y := by
  have u : princ (tor K e).det ∈ lvl 0 ∅ := by simpa [io] using cl_mem ((io_mem_lvl_iff (P := ∅) (γ := tor K e)).2 ⟨_, rfl⟩) ∅
  generalize tor K e = γ at u
  have m : move .univ (γ, 1) y = (princ γ.det)⁻¹.val • y := by
    rw [EulerCycleRatio.move_univ, ← scalar_det₂ (rat γ⁻¹), EulerCycleRatio.det_rat, map_inv, princ.map_inv, map_one, Units.val_one, one_mul]
    exact Matrix.ext fun i j => by simp [-map_inv, Matrix.mul_apply, Subsingleton.elim j 0, mul_comm]
  rw [m, testElement, testElement, mul_ite, mul_zero]
  refine if_ctx_congr (forall_congr' fun v => by simp [(u v).1]) (fun i => ?_) fun _ => rfl
  rw [EulerCycleRatio.cl_smul fin ((test_entry (test_shell fin a)).3 i), pow_one, inv_inv, ← h.unram _ (princ γ.det) fun v _ => (u v).1, mul_assoc, part_mul_compl, h.princ]

variable {b : List (MatrixSiteVertex k K 1) → Set (Mat K 1 1) → A}

theorem integ_bd (pr : j.Prime) (hb : (site p j k 1 χ T).IsCochain b) {t} (bd : (fib K 1 1).bd t) {f : _ → A} (s : IsSch (dom p j K 1) f) : integ (b (t.map (vx k))) f = 0 := by
  refine integ_eq_zero s fun U u _ => hb.supp _ U trivial u ((EulerCycleRatio.IsDegenerateHomSimplex.disjoint ?_ pr).mono_left u.3)
  obtain h | h := of_bd bd
  · exact ⟨⊥, .inl ⟨bot_ne_top, List.forall_mem_map.2 fun v m => by simp [vertex_eq_ite, h v m, EF.Op.parab]⟩⟩
  · exact ⟨⊤, .inr ⟨top_ne_bot, List.forall_mem_map.2 fun v m => by simp [vertex_eq_ite, h v m]⟩⟩

theorem cube_exact (pr : j.Prime) (fin : S.Finite) (le : invOn 1 S ⊆ dom p j K 1) (h : IsTwFn S χ la) {c c' : List (MatrixSiteVertex k K 1) → _ → A} (z : ∀ r, c r ∅ = 0) (z' : ∀ r, c' r ∅ = 0)
    (ex : (site p j k 1 χ T).IsExact (c - c')) (a) :
    kuhn (fun t => integ (c (t.map (vx k))) (testElement S la a)) (corner K) = kuhn (fun t => integ (c' (t.map (vx k))) (testElement S la a)) (corner K) := by
  obtain ⟨b, hb, e⟩ := ex
  have s := (isSch_tst_of_isLocallyConstant fin h.smooth a).mono le
  have d (r) : IsDist (dom p j K 1) (b r) := hb.dist r trivial
  rw [← sub_eq_zero, ← Kron.kuhn_sub]
  refine (Kron.kuhn_congr fun t _ _ => ?_).trans (corner_cycle (fun t => integ (b (t.map (vx k))) (testElement S la a)) (fun t bd => integ_bd pr hb bd s) fun x t => ?_)
  · rw [← integ_sub_left (z _) (z' _) s, ← ArtinSoluble.Z.K.cob_map (vx k) fun r => integ (b r) (testElement S la a), ← integ_cob (fun _ _ => d _) s]
    exact integ_congr s fun U u _ => e _ U trivial u
  have k (r : A) : χ (tor K x).det⁻¹ * (χ (tor K x).det * r) = r := by rw [← mul_assoc, ← χ.map_mul, inv_mul_cancel, map_one, one_mul]
  rw [← integ_image (e := move .univ (tor K x, 1)) (KernelFaces.moveHomeo _ _).surjective]
  simp only [tst_move_tor_eq_mul fin h]
  refine (integ_congr (s.const_smul (χ _)) fun U u _ => ?_).trans ((integ_mul_left (d _).empty (s.const_smul _) _).trans ((congrArg _ (integ_smul (d _) s _)).trans (k _)))
  rw [← hb.sym _ ⟨(tor K x, 1), rfl⟩ _ U trivial u]
  simp only [symOf, map_one, div_one, k, List.map_map, Function.comp_def, vertex_smul]

variable [Fact p.Prime] [Algebra ℤ_[p] A] (X : Side p K)

theorem shell_nat (lev : IsLev p S) (one : part S a = 1) (y : Mat K 1 1) :
    ((KernelFaces.dens A X y)⁻¹ ^ 1 : Aˣ) * (shell S a).indicator (fun y => weight X la (glue S a y)) (natMat X y 0 0) = testElement S la a y := by
  have le := side_sub X lev
  have t {y : Mat K 1 1} (h : y 0 0 ∈ shell S a) : y ∈ invOn 1 S := (test_entry (test_shell lev.1 a)).3 h
  by_cases m : y ∈ invOn 1 S
  swap
  · have I := KernelFaces.isInv_nat (N := 1) X (Tr.isOpen_invOn lev.1) (fun _ h v m => h v (le m)) fun y z h => forall₂_congr fun v _ => (h v).not
    rw [testElement, if_neg fun h => m (t h), Set.indicator_of_notMem fun h => m (I.mem.1 (t h)), mul_zero]
  obtain ⟨z, r⟩ := scl_surjective.exists.1 (KernelFaces.exists_rel lev.1 m)
  have r' := EulerCycleRatio.rel_mono r le
  have e₁ (v) (m : v ∈ S) : ev v (y 0 0) = ev v z.val := by simpa [ev_idem, m] using congrArg (fun y : Mat K 1 1 => ev v (y 0 0)) r
  have e₂ (v) : ev v (natMat X y 0 0) = if v ∈ X.P then (ev v z.val)⁻¹ else ev v (y 0 0) := by
    rw [KernelFaces.nat_eq r', ← map_inv]; by_cases m : v ∈ X.P <;> simp [-map_inv, KernelFaces.sp, ev_idem, m]
  have e₃ (v) (m : v ∈ S) : ev v a.val = 1 := by simpa [Lc.ev_part, m] using congrArg (fun a : (Af K)ˣ => ev v a.val) one
  generalize natMat X y 0 0 = w at e₂
  have e₄ (v) (m : v ∈ S) : ev v w = ev v (cl X.P z⁻¹).val := by rw [e₂, ev_cl, e₁ v m]; simp
  have g (v) : evU v (glue S a w) = if v ∈ S then evU v (cl X.P z⁻¹) else evU v a := Units.ext <| by
    rw [val_evalUnits, ev_glue (isUnit_glue (cl X.P z⁻¹) fun v m => congrArg Valued.v (e₄ v m))]; split_ifs with m; exacts [e₄ v m, rfl]
  rw [Set.indicator_apply, mul_ite, mul_zero, testElement]
  refine if_congr (forall_congr' fun v => ?_) ?_ rfl
  · by_cases m : v ∈ X.P
    · simp +contextual [val_eq, e₂, m, le m, e₁ v (le m), e₃ v (le m)]
    · simp [val_eq, e₂, m]
  rw [weight, KernelFaces.dens_eq X r', det_scalar₂, pow_one, Units.inv_mul_eq_iff_eq_mul, mul_comm, ArtinAllFields.Zeta.RankOneMeasure.eps_congr (a := z) fun v m => by simp [g, m, le m], EulerCycleRatio.cl, EulerCycleRatio.detOn_eq r, det_scalar₂]
  refine congrArg (_ * la ·) (idele_ext fun v => ?_)
  by_cases m : v ∈ X.P
  · simp [g, m, le m]
  · by_cases n : v ∈ S <;> simp [g, m, n]

end ArtinAllFields.EF.R1Cube
