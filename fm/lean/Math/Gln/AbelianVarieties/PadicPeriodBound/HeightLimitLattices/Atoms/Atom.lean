import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Atoms.PointedResidues
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ValuedLattices.LeastNormPoint

open Filter Topology Matrix Fintype NumberField
open scoped NNReal BigOperators
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
namespace At
open Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd} {A : Arith}

theorem col_le {j} (ω : S.Hat j) (c) : col ω c ≤ S.N j := by
  rcases c with c | c
  · exact (ω.1.2 c).2.le.trans (Nat.le_of_dvd (NeZero.pos _) (S.M_ge j c.1).2)
  · exact (ω.2.1 c).2.le
theorem row_pt {j} (F : Type) [CommRing F] (s : S.σ j) (ω : S.Hat j) (r) : row (ptM F s) ω r = (row (ptM ℤ s) ω r : ℤ) := by
  simp [Setup.row, ptM]
theorem row_bd {j} (s : S.σ j) (ω : S.Hat j) (r) : 0 ≤ row (ptM ℤ s) ω r ∧ row (ptM ℤ s) ω r ≤ S.T j * S.N j := by
  refine ⟨Finset.sum_nonneg fun c _ => by unfold ptM; positivity, ?_⟩
  have h1 : ∑ c, s.1 (r, c) ≤ S.T j := by
    refine le_trans ?_ s.2
    rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun r => ∑ c, s.1 (r, c)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  have h2 : ∑ c, s.1 (r, c) * col ω c ≤ S.T j * S.N j := (Finset.sum_le_sum fun c _ => Nat.mul_le_mul_left _ (col_le ω c)).trans
    (by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ h1)
  unfold Setup.row ptM
  exact_mod_cast h2
def PointPlusRowResidue (r : R) {j} (s : S.σ j) (ω : S.Hat j) : ZMod (β S j) := ω.2.2 0 + (row (ptM ℤ s) ω r : ℤ)
def bx (c : ℕ) {j} (x : Fin (S.J j) → Fin (S.N j)) : ℕ := x (Fin.ofNat _ c)
open Classical in
def rowShiftVector (r : R) (c : ℕ) (j : ℕ) (a : ℕ) : S.V j → ℤ := Pi.single (r, .inr (Fin.ofNat _ c)) a
def atomPerm (S : Setup R Kd) (c j a : ℕ) : Equiv.Perm (S.Hat j) := stp 1 0 fun p => -(a * bx c p.2)
theorem row_shift₂ (r c a) {j} (ω : S.Hat j) : row (rowShiftVector r c j a) ω r = a * bx c ω.2.1 := by
  classical
  rw [Setup.row, Finset.sum_eq_single (.inr (Fin.ofNat _ c)) (fun b _ h => by rw [rowShiftVector, Pi.single_eq_of_ne fun e => h (congrArg Prod.snd e), zero_mul]) (by simp)]
  simp [rowShiftVector, Setup.col, bx]
theorem shift_eq_or_eq_zero (r c j a) (v : S.V j) : rowShiftVector r c j a v = a ∨ rowShiftVector r c j a v = 0 := by
  classical
  by_cases h : v = (r, .inr (Fin.ofNat _ c))
  · exact .inl (by rw [h, rowShiftVector, Pi.single_eq_same])
  · exact .inr (by rw [rowShiftVector, Pi.single_eq_of_ne h])
theorem val_add (N : ℕ) [NeZero N] (x : Fin N) (c : ZMod N) : (((x + Fin.ofNat N c.val : Fin N) : ℕ) : ZMod N) = (x : ℕ) + c := by
  simp [Fin.val_add]
theorem nearlyUniform_atom_variable (r : R) {n : ℕ} (i : S.reg.PrimePointIndex) (l : n ≤ S.J i.1) : IsNearUniform (pr i / β S i.1) fun ω : S.Hat i.1 =>
    (((PointPlusRowResidue r i.2.2 ω).val : ZMod (pr i)), fun a : Fin n => (((PointPlusRowResidue r i.2.2 ω).val / pr i : ℕ) : ZMod (S.N i.1)) - bx a ω.2.1) := by
  have u : Unif fun ω : S.Hat i.1 => (ω.2.2 0, fun a : Fin n => (bx a ω.2.1 : ZMod (S.N i.1))) :=
    unif_add fun c => ⟨(Equiv.refl _).prodCongr ((Equiv.addRight (Function.extend (fun a : Fin n => Fin.ofNat (S.J i.1) a)
      (fun a => Fin.ofNat _ (c.2 a).val) 0)).prodCongr (Equiv.addRight fun _ => c.1)), fun ω => Prod.ext rfl (funext fun a => by
        simp only [Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, bx, Pi.add_apply, Prod.snd_add]
        rw [(ofNat_inj l).extend_apply, val_add])⟩
  have u' := (u.precomp (stp 1 0 fun p => row (ptM ℤ i.2.2) (p.1, p.2, 0) r).bijective).comp_bij
    (g := fun p => (p.1, fun a => ((p.1.val / pr i : ℕ) : ZMod (S.N i.1)) - p.2 a))
    (Function.Involutive.bijective fun p => by simp)
  refine nu_of (nu_comp (nu_unif u') (nu_left (nu_mod (β S i.1) (pr i)))) (zero_add _).le fun ω => ?_
  have : (stp 1 0 (fun p => row (ptM ℤ i.2.2) (p.1, p.2, 0) r) ω).2.2 0 = PointPlusRowResidue r i.2.2 ω := by
    simp [stp, PointPlusRowResidue]; rfl
  simp only [this]
  rfl
theorem det_copy {Ω : Type} {N P₀ P : ℕ} [NeZero N] [NeZero (N * P₀)] [NeZero P] (h : P₀ < P ∧ P ≤ 2 * P₀) (V : Ω → ZMod (N * P₀))
    (b : Ω → ℕ) (hb : ∀ ω, b ω ≤ N) (Y Y' : Setoid Ω) (e : Y = Setoid.ker fun ω => V ω - P * b ω)
    (e' : Y' = Setoid.ker fun ω => (((V ω).val : ZMod P), (((V ω).val / P : ℕ) : ZMod N) - b ω)) : Det 9 Y Y' ∧ Det 9 Y' Y := by
  subst e e'
  have hP : (P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne P
  refine ⟨det_par (fun U k => ((((U.val : ℤ) - (N * P₀ : ℕ) * k : ℤ) : ZMod P), ((((U.val : ℤ) - (N * P₀ : ℕ) * k) / P : ℤ) : ZMod N)))
    fun ω => ?_, det_par (fun p k => (((p.1.val : ℤ) + P * (p.2.val - N * k) : ℤ) : ZMod (N * P₀))) fun ω => ?_⟩
  all_goals
    have h1 := ZMod.val_lt (V ω)
    have h2 := hb ω
    have h3 : P * b ω ≤ 2 * P₀ * N := Nat.mul_le_mul h.2 h2
    have h4 : (V ω).val / P ≤ N := Nat.div_le_of_le_mul (by nlinarith [h.1])
  · obtain ⟨k, a, c⟩ := carry (N * P₀) (x := (V ω).val - P * b ω) (by
      zify at h1 h3
      rw [abs_le]; push_cast; constructor <;> nlinarith [Int.natCast_nonneg (V ω).val, Int.natCast_nonneg (P * b ω)])
    refine ⟨k, a, ?_⟩
    rw [show V ω - P * b ω = (((V ω).val - P * b ω : ℤ) : ZMod (N * P₀)) by simp, c, add_sub_cancel_right,
      Int.sub_mul_ediv_left _ _ hP, ← Int.natCast_div]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, sub_zero]
  · obtain ⟨k, a, c⟩ := carry N (x := ((V ω).val / P : ℕ) - b ω) (by
      generalize (V ω).val / P = m at h4
      rw [abs_le]; omega)
    refine ⟨k, a, ?_⟩
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at c
    have := Nat.mod_add_div (V ω).val P
    simp only [c, add_sub_cancel_right, ZMod.val_natCast]
    rw [mul_sub, ← add_sub_assoc, ← Int.natCast_mul P (_ / _), ← Int.natCast_add, this]
    simp

variable {Z : Zero A S.reg} {B : Bar Z}
theorem star_zero (f : ∀ j, S.Ω j → ℤ) (a : ∀ j, Fin (S.J j)) : Star (S := S) fun j ω => (ω.2.2 (a j)).val + f j ω.1 :=
  fun j => ⟨a j, fun ω => by simp⟩
theorem shift_unit (hT : MonomialMatrixTauStatement) {j} (b : S.V j → ℤ) : IsUnit (shift (S.T j) b) :=
  have h := (hT.2 (S.V j) (S.T j)).add b (-b)
  IsUnit.of_mul_eq_one _ (h.1.symm.trans ((add_neg_cancel b).symm ▸ h.2))
theorem size_shift₂ (hT : MonomialMatrixTauStatement) (r c) {a : ℕ → ℕ} (ha : ∀ j, a j ≤ 2 * S.P₀ j) :
    Reg.IsInvertibleOfBoundedSize (R := S.reg) (P := fun _ => Unit) fun j _ => shift (S.T j) (rowShiftVector r c j (a j)) := ⟨2, .of_forall fun j _ => by
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).1 (shift_unit hT _)).ne_zero, fun d e => ?_⟩
  have h := (hT.2 (S.V j) (S.T j)).bd (rowShiftVector r c j (a j)) (2 * S.P₀ j) (fun v => by
    have := ha j
    rcases shift_eq_or_eq_zero r c j (a j) v with k | k <;> simp [k]; omega) d e
  have p : (3 : ℝ) ≤ S.P₀ j := by exact_mod_cast S.P₀_ge j
  have h' : |((shift (S.T j) (rowShiftVector r c j (a j)) d e : ℤ) : ℝ)| ≤ (2 * S.P₀ j + 1 : ℝ) ^ S.T j := by exact_mod_cast h
  refine h'.trans ((pow_le_pow_left₀ (by positivity) (show _ ≤ (S.P₀ j : ℝ) ^ 2 by nlinarith) _).trans ?_)
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_pow]
  have := S.T_le j
  have := Real.log_nonneg (show (1 : ℝ) ≤ S.P₀ j by linarith)
  change _ ≤ 2 * S.H₀ j
  push_cast
  nlinarith⟩
def xA (B : Bar Z) (r : R) : B.Y := ptB B (lin (fun _ ω => (ω.2.2 0).val) (fun _ _ => Pi.single r 1) fun i => ptM _ i.2.2)
theorem ex (h : BarLaws B) (r : R) : kv B (fun i ω => (PointPlusRowResidue r i.2.2 ω).val) = xA B r := residuePoint_eq_of_carry h (fun i ω => (ω.2.2 0).val + row (ptM ℤ i.2.2) ω r)
  (fun i ω => by
    obtain ⟨a, b⟩ := row_bd i.2.2 ω r
    have c := ZMod.val_lt (ω.2.2 0)
    have d := Nat.mul_le_mul_right (S.N i.1) (h.T_le i.1)
    zify at c d
    rw [abs_of_nonneg (by positivity)]
    push_cast
    nlinarith) fun i ω => by
    rw [show ((((ω.2.2 0).val : ℤ) + row (ptM ℤ i.2.2) ω r : ℤ) : ZMod (β S i.1)) = PointPlusRowResidue r i.2.2 ω by simp [PointPlusRowResidue],
      single_dotProduct, row_pt, Int.cast_add]
    ring
theorem nuA (r : R) : ∀ n : ℕ, ∀ ε > 0, ∀ᶠ i : S.reg.PrimePointIndex in S.reg.most, IsNearUniform ε fun ω : S.Hat i.1 => (((PointPlusRowResidue r i.2.2 ω).val : ZMod (pr i)),
    fun a : Fin n => (((PointPlusRowResidue r i.2.2 ω).val / pr i : ℕ) : ZMod (S.N i.1)) - bx a ω.2.1) := fun n ε hε =>
  ((ev_small 1 hε).and (ev_small n hε)).mono fun i e => nu_mono (nearlyUniform_atom_variable r i e.2.2) (by simpa using e.1.1)
theorem inner_partitionPoint_atom_eq_one (h : BarLaws B) (r : R) : ∀ Y, SmB Y → (∀ i, Y i ≤ Setoid.ker fun ω => ((PointPlusRowResidue r i.2.2 ω).val : ZMod (pr i))) → ip (ptB B Y) (xA B r) = 1 :=
  fun Y s l => ex h r ▸ h.sys.ip_le Y _ 1 s (fun ε hε => (nuA r 0 ε hε).mono fun i e =>
    nu_of (nu_comp e (nu_unif unif_fst)) (add_zero _).le fun _ => rfl) tendsto_log_card_zmod_div (.of_forall l)
theorem fixA (h : BarLaws B) (r : R) (c' : ℕ) {a : ℕ → ℕ} (ha : ∀ j, a j ≤ 2 * S.P₀ j)
    (u : Reg.UnB (R := S.reg) fun j P => intCastMatrix₂ _ (shift (S.T j) (rowShiftVector r c' j (a j)))) :
    B.act (fun j _ => (S.ν j).π (atomPerm S c' j (a j)).symm) (fun j P => intCastMatrix₂ _ (shift (S.T j) (rowShiftVector r c' j (a j)))) (xA B r) = xA B r := by
  rw [(act_split _ u _).1, xA, h.shift _ _ _ (by simpa using star_zero (S := S) 0 0)]
  refine (act_residuePoint h (fun j _ => atomPerm S c' j (a j)) _).trans (residuePoint_eq_of_carry h
    (fun i ω => (ω.2.2 0).val - a i.1 * bx c' ω.2.1) (fun i ω => ?_) fun i ω => ?_)
  · have c := ZMod.val_lt (ω.2.2 0)
    have d : a i.1 * bx c' ω.2.1 ≤ _ := Nat.mul_le_mul (ha i.1) (ω.2.1 _).2.le
    zify at c d
    rw [abs_le]; push_cast
    constructor <;> nlinarith [Int.natCast_nonneg (ω.2.2 0).val, Int.natCast_nonneg (a i.1 * bx c' ω.2.1)]
  · rw [show ((((ω.2.2 0).val : ℤ) - a i.1 * bx c' ω.2.1 : ℤ) : ZMod (β S i.1)) = (atomPerm S c' i.1 (a i.1) ω).2.2 0 by
      simp [atomPerm, stp, sub_eq_add_neg], single_dotProduct, single_dotProduct, row_add, row_cast, row_shift₂]
    change _ + 1 * (Setup.row _ ω r + ((_ * (bx c' ω.2.1 : ℕ) : ℤ) : ZMod (pr i))) - _ = _
    simp only [Int.cast_sub, Int.cast_natCast]
    ring
theorem castMatrix_shift_one (hT : MonomialMatrixTauStatement) (r c) : (fun j (P : S.Pm j) => intCastMatrix₂ (Kbar P) (shift (S.T j) (rowShiftVector (S := S) r c j P.1.1))) = (1 : S.reg.OperatorFamilyAtPrimes) := by
  funext j P
  have s := hT.2 (S.V j) (S.T j)
  refine (s.map (Int.castRingHom (Kbar P)) _).symm.trans (Eq.trans (congrArg _ (funext fun v => ?_)) (s.add 0 0).2)
  rcases shift_eq_or_eq_zero r c j P.1.1 v with k | k <;> simp [k]
theorem upA (h : BarLaws B) (r : R) : ∃ c₁ : ℝ, ∀ n : ℕ, nrm (boxSum (fun c => B.act (fun j P => (S.ν j).π (atomPerm S c j P.1.1).symm) 1
    (ptB B fun i => Setoid.ker (PointPlusRowResidue r i.2.2))) n) ^ 2 ≤ n ^ 2 * 1 ^ 2 + c₁ * n := by
  obtain ⟨c₀, hc⟩ := det_β (S := S)
  obtain ⟨c₁, h₁⟩ := to_N (S := S)
  refine ⟨c₁, fun n => ?_⟩
  have := (flat2 h.sys n _ (fun a i ω => (((PointPlusRowResidue r i.2.2 ω).val / pr i : ℕ) : ZMod (S.N i.1)) - bx a ω.2.1) (nuA r n) tendsto_log_card_zmod_div h₁).2.1
  rw [one_pow, ← this]
  refine le_of_eq (congrArg (nrm · ^ 2) (boxSum_congr fun c _ => ?_))
  rw [h.ren (fun j P => (atomPerm S c j P.1.1).symm) _ (fewClasses_of_determined c₀ fun i => hc _ _)]
  refine pt_nine h (fewClasses_of_determined c₀ fun i => hc _ _) fun i => det_copy (pr_in i) (PointPlusRowResidue r i.2.2) (fun ω => bx c ω.2.1)
    (fun ω => (ω.2.1 _).2.le) _ _ (congrArg Setoid.ker (funext fun ω => ?_)) rfl
  change (atomPerm S c i.1 (pr i) ω).2.2 0 + ((row (ptM ℤ i.2.2) ω r : ℤ) : ZMod (β S i.1)) = _
  simp only [atomPerm, stp, PointPlusRowResidue, Equiv.coe_fn_mk]
  push_cast
  rw [add_zero]
  ring
theorem abs_atom {X Y ι : Type} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y] {K : Set X}
    {f : X → Y} (cl : IsClosed K) (cn : IsClosedUnderAddSmul K) (iso : IsoOn K f) {φ : ι → X → X} (iφ : ∀ p, Iso (φ p)) {F x} (mF : F ∈ K)
    (xx : ip x x = 1) (xF : ip (f F) x = 1) (st : ∀ p, ∀ y ∈ K, φ p y ∈ K ∧ ip x (f y) = ip x (f (φ p y)))
    (up : ∀ k ∈ K, (∀ p, φ p k = k) → ip (f k) (f F) ≤ nrm (f k) * 1) : ∃ k ∈ K, f k = x := by
  obtain ⟨k, fx, lo, mem⟩ := leastNormPointOfOrbitHull_holds X _ φ F fun p => ⟨(iφ p).1, (iφ p).2.1⟩
  have cf : ContinuousOn f K :=
    (LipschitzOnWith.of_dist_le_mul (K := 1) fun a ha b hb => by rw [iso.dist_eq ha hb]; simp).continuousOn
  have cg : ContinuousOn (fun y => ip x (f y)) K := by
    unfold ip nrm
    fun_prop
  obtain ⟨mk, hk⟩ := mem (K ∩ (fun y => ip x (f y)) ⁻¹' Set.Ici 1) (cg.preimage_isClosed_of_isClosed cl isClosed_Ici)
    (fun y hy y' hy' t ht => by
      rw [geo_eq_box _ _ ht]
      have a := cn.smul (1 - t).toNNReal hy.1
      have b := cn.smul t.toNNReal hy'.1
      have c : 1 ≤ ip x (f y) := hy.2
      have d : 1 ≤ ip x (f y') := hy'.2
      refine ⟨cn.box a b, ?_⟩
      rw [Set.mem_preimage, iso.box a b, iso.smul _ hy.1, iso.smul _ hy'.1]
      refine le_trans ?_ (coneInner_box_superadditive _ _ _)
      rw [coneInner_smul_right, coneInner_smul_right, Real.coe_toNNReal _ (sub_nonneg.2 ht.2), Real.coe_toNNReal _ ht.1]
      nlinarith [ht.1, ht.2])
    ⟨mF, ((coneInner_comm _ _).trans xF).ge⟩ fun p y hy => ⟨(st p y hy.1).1, le_of_le_of_eq hy.2 (st p y hy.1).2⟩
  have hk' : 1 ≤ ip x (f k) := hk
  have up := up k mk fx
  rw [← iso.cone_inner_map_map_of_mem cn mk mF, ← iso.nrm_eq cn mk] at lo
  have n1 : nrm (f k) ≤ 1 := by nlinarith [nrm_nonneg (f k)]
  refine ⟨k, mk, (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm⟩
  rw [dist_sq_eq, ← coneInner_self x, xx]
  nlinarith [nrm_nonneg (f k)]
end At

open At Setup in
theorem atomStatement_of_tau (hT : MonomialMatrixTauStatement) : AtomStatement₂ := by
  intro A R Kd _ _ _ S Z B h r
  obtain ⟨c₀, hc⟩ := det_β (S := S)
  obtain ⟨F, mF, eF⟩ := h.red (fun j s => Setoid.ker (PointPlusRowResidue r s)) ⟨c₀, fun j s => hc j _⟩
  obtain ⟨c₁, h₁⟩ := upA h r
  refine abs_atom (f := bar B) (x := xA B r) Z.closed Z.cn B.φ.isoOn (φ := fun p : ℕ × {a : ℕ → ℕ // ∀ j, a j ≤ 2 * S.P₀ j} =>
    Z.mv (fun j => (S.ν j).π (atomPerm S p.1 j (p.2.1 j)).symm) fun j => intCastMatrix₂ ℚ (shift (S.T j) (rowShiftVector r p.1 j (p.2.1 j))))
    (fun p => Z.mv_iso _ _ (.of_forall fun j => unit_cast _ (shift_unit hT _))) mF ?_ ?_ (fun p y hy => ?_) fun k mk fx => ?_
  · exact (congrArg (ip · (xA B r)) (ex h r)).symm.trans (inner_partitionPoint_atom_eq_one h r _ (fewClasses_ker_residue fun i ω => (PointPlusRowResidue r i.2.2 ω).val) fun _ => le_rfl)
  · rw [bar, eF]
    exact inner_partitionPoint_atom_eq_one h r _ (fewClasses_of_determined c₀ fun i => hc _ _) fun i a b e => congrArg (fun z : ZMod (β S i.1) => (z.val : ZMod (pr i))) e
  · have m := (Z.mv_mem (fun j => (S.ν j).π (atomPerm S p.1 j (p.2.1 j)).symm) _ (size_shift₂ hT r p.1 p.2.2) y).2 hy
    have u : Reg.UnB (R := S.reg) fun j P => intCastMatrix₂ _ (shift (S.T j) (rowShiftVector r p.1 j (p.2.1 j))) :=
      .of_forall fun j _ => unit_cast _ (shift_unit hT _)
    refine ⟨m, ?_⟩
    rw [bar_mv _ (fun _ => shift_unit hT _) hy m,
      ← (B.act_iso (fun j _ => (S.ν j).π (atomPerm S p.1 j (p.2.1 j)).symm) _ u).cone_inner_map_map (xA B r) (bar B y), fixA h r _ p.2.2 u]
  · refine mean_fix (C := c₁) (g := fun c => B.act (fun j P => (S.ν j).π (atomPerm S c j P.1.1).symm) 1) zero_le_one
      (fun c => B.act_iso _ _ unB_one) (fun c => ?_) (by rwa [bar, eF])
    have := B.act_fam (fun j P => (S.ν j).π (atomPerm S c j P.1.1).symm) (fun j P => shift (S.T j) (rowShiftVector r c j P.1.1))
      (.of_forall fun j _ => unit_cast _ (shift_unit hT _)) k mk k mk
      fun p => fx (c, ⟨fun j => (p j).1.1, fun j => (S.MemDyadicInterval j _ (p j).2).2⟩)
    rwa [castMatrix_shift_one hT] at this

end HeightLimitLattices
