import Gln.GaussianModel.AllRanks.Heights.FarCycle.AmpleCube
import Gln.GaussianModel.AllRanks.Heights.FarCycle.LineHeights
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.CubeExponents
import Gln.GaussianModel.MaassForms.Variety.Cut.Rulings
import Gln.GaussianModel.MaassForms.Variety.Degree.EvenSystems
import Gln.GaussianModel.MaassForms.Variety.Order.Main

noncomputable section

namespace Grand.FarCycle.Base
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Lower Finset Real Scalar 𝔸
open Weil (logs)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {N m : ℕ} [HasField N] [rank : Fact (frank N = m + 1)] (C : Base W (embeddingInAlgebraicClosure₂ N) (Fin m)) (d : Densities) {r c : ℝ} {T : Finset (Fin N → ℤ)}

variable (N m) in
def integerVectorCoordinates (t : Fin N → ℤ) : Fin (m + 1) → Fld N := clearedCoords N m (frac 1 t)

def divisor (T : Finset (Fin N → ℤ)) (p : (Fin N → ℤ) → ℝ) (k : ℕ) : Weil.Divisor (Fld N) := ∑ t ∈ T, p t • logs (C.siteAt k (integerVectorCoordinates N m t))

theorem deg_divisor (T p i) : ∀ᶠ k in C.𝒱 i, Weil.deg |C.divisor T p k| ≤ (∑ t ∈ T, |p t|) * (2 * C.unit k) := by
  filter_upwards [T.eventually_all.2 fun t _ => C.eventually_height_siteAt_le_unit i (integerVectorCoordinates N m t)] with k h
  refine (Weil.deg_mono (Weil.abs_sum_le _ _ _)).trans ?_
  rw [map_sum, sum_mul]; refine sum_le_sum fun t mem => ?_
  grw [map_smul, smul_eq_mul, deg_abs_logs, h t mem]

variable [NeZero m]

theorem logs_forms {l : Multiset (Fin N → ℤ)} (h : ∀ t ∈ l, t ∈ T ∧ integerVectorCoordinates N m t ≠ 0) (i) : ∀ᶠ k in C.𝒱 i, logs (C.ev ((l.map (integerVectorCoordinates N m)).map formUnit).prod k) = C.divisor T (l.count ·) k := by
  induction l using Multiset.induction with
  | empty => exact (C.ev_cst i 1).mono (by simp +contextual [divisor])
  | cons t l ih =>
    rw [Multiset.forall_mem_cons] at h
    filter_upwards [ih h.2, C.ev_formUnit h.1.2 i, C.ev_mul (formUnit (integerVectorCoordinates N m t)) ((l.map (integerVectorCoordinates N m)).map formUnit).prod i, C.ev_ne i (formUnit (integerVectorCoordinates N m t)).ne_zero, C.ev_ne i ((l.map (integerVectorCoordinates N m)).map formUnit).prod.ne_zero]
      with k ih e mul a b
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Units.val_mul, mul, Weil.logs_mul a b, ih, e, add_comm]
    simp [divisor, Multiset.count_cons, add_smul, sum_add_distrib, h.1.1]

theorem exists_cube_near {p : Fin (m + 1) → (Fin N → ℤ) → ℝ} (nonneg : ∀ j t, 0 ≤ p j t) (pos : ∀ j, 0 < ∑ t ∈ T, p j t) (one : 1 ≤ r)
    (indep : ∀ v : Fin (m + 1) → _, (∀ j, p j (v j) ≠ 0) → LinearIndependent (Fld N) fun j => integerVectorCoordinates N m (v j)) :
    ∃ (δ : Pos) (z : Fin m → (MvRationalFunctions (Fld N) (Fin m))ˣ) (x y A : _), C.IsCube r x y A ∧ (∀ j i, (InvertibleMatrixClass.emb (C.emb i) (x j) / C.scal δ i (z j)).Size 1 0) ∧
      ∀ j i, ∀ᶠ k in C.𝒱 i, Weil.deg |δ.1 • logs (C.ev (z j) k) - C.divisor T (p j.succ - p 0) k| ≤
        (1 + |r - ∑ t ∈ T, p j.succ t| + (1 + |r - ∑ t ∈ T, p 0 t|)) * (2 * C.unit k) := by
  obtain ⟨D, D0, fine⟩ := ((eventually_gt_atTop 0).and (((tendsto_const_div_atTop_nhds_zero_nat r).mul_const (2 * #T : ℝ)).eventually_le_const (u := 1) (by simp))).exists
  choose l card mem near using fun j => exists_multiset (T := T) (q := (p j · / ∑ t ∈ T, p j t)) (fun t => div_nonneg (nonneg j t) (pos j).le)
    (by rw [← sum_div, div_self (pos j).ne']) D
  replace indep v (h : ∀ j, v j ∈ l j) := indep v fun j => (div_ne_zero_iff.1 (mem j _ (h j)).2).1
  have nonzero j t (z : t ∈ l j) : integerVectorCoordinates N m t ≠ 0 := by
    choose v h using fun j => Multiset.card_pos_iff_exists_mem.1 (D0.trans_eq (card j).symm)
    simpa using (indep (Function.update v j t) (by grind)).ne_zero j
  obtain ⟨δ, e, x, y, A, eq, cube, size⟩ := C.exists_cube (l := fun j => (l j).map (integerVectorCoordinates N m)) (by simpa using card) (by simpa using nonzero)
    (fun v h => by choose u h e using fun j => Multiset.mem_map.1 (h j); exact funext e ▸ indep u h) D0 one
  refine ⟨δ, _, x, y, A, cube, size, fun j i => ?_⟩
  have each j : ∀ᶠ k in C.𝒱 i, Weil.deg |δ.1 • logs (C.ev ((((l j).map (integerVectorCoordinates N m)).map formUnit).prod ^ e).1 k) - C.divisor T (p j) k| ≤ (1 + |r - ∑ t ∈ T, p j t|) * (2 * C.unit k) := by
    filter_upwards [C.logs_forms (T := T) (l := e • l j) (fun t h => have h := Multiset.mem_of_mem_nsmul h; ⟨(mem j t h).1, nonzero j t h⟩) i,
      C.deg_divisor T (fun t => r / D * (l j).count t - p j t) i] with k h le
    rw [Multiset.map_nsmul, Multiset.map_nsmul, Multiset.prod_nsmul] at h
    refine le_trans (le_of_eq ?_) (le.trans (mul_le_mul_of_nonneg_right ?_ (by linarith [C.unit_pos k])))
    · rw [h]; simp [divisor, ← eq, sub_smul, smul_sum, mul_smul]
    have s := pos j
    refine (sum_le_sum (g := fun t => r / D * |(l j).count t - D * (p j t / ∑ t ∈ T, p j t)| + |r - ∑ t ∈ T, p j t| * (p j t / ∑ t ∈ T, p j t)) fun t _ => ?_).trans ?_
    · grw [← abs_of_nonneg (a := r / D) (by positivity), ← abs_of_nonneg (div_nonneg (nonneg j t) s.le), ← abs_mul, ← abs_mul, ← abs_add_le,
        abs_of_nonneg (a := r / D) (by positivity), abs_of_nonneg (div_nonneg (nonneg j t) s.le)]
      exact le_of_eq (congrArg _ (by field))
    · grw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, div_self s.ne', near, fine, mul_one]
  rw [div_pow, div_eq_mul_inv]
  have a := each j.succ; have b := each 0
  generalize (((l j.succ).map (integerVectorCoordinates N m)).map formUnit).prod ^ e = u at a; generalize (((l 0).map (integerVectorCoordinates N m)).map formUnit).prod ^ e = v at b
  filter_upwards [a, b, C.ev_mul u v.1⁻¹ i, C.ev_inv v i, C.ev_ne i u.ne_zero, C.ev_ne i v.ne_zero] with k a b mul inv u0 v0
  grw [add_mul, ← a, ← b, ← abs_neg (_ - C.divisor T (p 0) k), ← Weil.deg_abs_add, Units.val_mul, Units.val_inv_eq_inv_val, mul, inv, Weil.logs_mul u0 (inv_ne_zero v0)]
  exact le_of_eq (by congr 2; simp only [divisor, Pi.sub_apply, sub_smul, sum_sub_distrib, Weil.logs_inv]; module)

variable [HasCopies L] {X Y : ℕ → Sys C.Φ}

theorem rational_of_size {s : ℕ → ℝ} (h : ∀ᶠ n in d.𝒰, ∀ i, (C.height i).Size (X n) (s n) 0) (t : Tendsto (fun n => s n / d.r n) d.𝒰 (𝓝 c)) :
    (C.cycle.family d).Rational X ∧ ∀ i, (C.cycle.family d).deg X i ≤ c :=
  have o : (C.cycle.family d).Over X := h.mono fun _ h => (h 0).over
  o.rational fun i Λ => le_of_tendsto_of_tendsto (o.tendsto_tilt i Λ.cast_nonneg) t <| h.mono fun n h => div_le_div_of_nonneg_right
    (by simpa using (Maass.Height.size_iff_tilt (h i).over).1 (h i) _ (mul_nonneg Λ.cast_nonneg (d.pos n).le)) (d.pos n).le

theorem rational_of_linear (h : ∀ᶠ n in d.𝒰, ∀ i, (C.height i).Size (X n) (c * d.r n) 0) : (C.cycle.family d).Rational X :=
  (C.rational_of_size (c := c) d h (by simp [(d.pos _).ne'])).1

theorem cls_le (h : ∀ᶠ n in d.𝒰, C.Nearly (d.r n) (X n) (Y n)) (x : (C.cycle.family d).Rational X) (y : (C.cycle.family d).Rational Y) :
    (C.cycle.family d).cls Y ≤ (C.cycle.family d).cls X := by
  obtain ⟨P, h⟩ := h.choice
  have ⟨p, z⟩ := C.rational_of_size d (h.mono fun _ => And.left) (d.tendsto.const_div_atTop 3)
  rw [← add_zero ((C.cycle.family d).cls X), ← Varieties.cls_eq_zero fun i => (z i).antisymm (Varieties.deg_nonneg ..), ← Varieties.cls_mul x p]
  exact Varieties.Covers.cls_le (fun ε e => (h.and (d.tendsto.inv_tendsto_atTop.eventually_le_const e)).mono fun _ h => h.1.2.mono h.2) (x.mul p) y

theorem rulings_le {x y : ℕ → Fin m → InvertibleMatrixClass C.Φ} (h : ∀ᶠ n in d.𝒰, C.IsCube (d.r n) (x n) (y n) (X n)) : letI 𝓕 := C.cycle.family d
    ∀ᶠ s in 𝓕.slow, (m : ℝ)⁻¹ • (𝓕.scale s).rulings ≤ 𝓕.up s (∑ j, 𝓕.cls fun n => pairSys C.k (x n j)) := by
  have a := C.rational_of_linear d (h.mono fun _ h => h.size)
  have b (S : Finset (Fin m)) : (C.cycle.family d).Rational (fun n => ∏ j ∈ S, pairSys C.k (x n j)) ∧
      (C.cycle.family d).cls (fun n => ∏ j ∈ S, pairSys C.k (x n j)) = ∑ j ∈ S, (C.cycle.family d).cls fun n => pairSys C.k (x n j) := by
    induction S using Finset.cons_induction with
    | empty => exact ⟨.one, Varieties.cls_one⟩
    | cons j S _ ih =>
      have b := C.rational_of_linear d (h.mono fun _ h => h.size_pair j)
      simp only [prod_cons, sum_cons, ← ih.2]; exact ⟨b.mul ih.1, Varieties.cls_mul b ih.1⟩
  have square := C.cls_le d (h.mono fun _ h => h.square) (a.mul (b univ).1) (a.mul a)
  replace square := le_of_add_le_add_left ((Varieties.cls_mul a a).ge.trans (square.trans_eq (Varieties.cls_mul a (b univ).1)))
  have o j : (C.cycle.family d).Over fun n => pairSys C.k (y n j) := .of_forall fun _ => over_pairSys C.rich _
  have tilt j i (Λ : ℕ) : (C.cycle.family d).tilt (fun n => pairSys C.k (y n j)) i Λ = min (Λ : ℝ) (Pi.single (M := fun _ => ℝ) j 1 i) :=
    tendsto_nhds_unique ((o j).tendsto_tilt i Λ.cast_nonneg) <| tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (by simp) (h.mono fun n h => by
      have p := d.pos n
      have e := cost_sys_pairSys_eq_graph C.rich (y n j) (tiltedCostHeight (C.height i) (Λ * d.r n) rfl)
      simp only [Cost.sys, tiltedCostHeight_toFun, abs_of_nonneg (show 0 ≤ Λ * d.r n by positivity)] at e
      rw [Real.dist_eq, div_sub' p.ne', abs_div, abs_of_pos p, mul_min_of_nonneg _ _ p.le, mul_comm (d.r n) Λ, Maass.Height.tilt, e]
      exact div_le_div_of_nonneg_right (h.tilt j i _ (by positivity)) p.le) (d.tendsto.const_div_atTop 1)
  have q j := (o j).rational fun i Λ => (tilt j i Λ).trans_le (min_le_right ..)
  have deg j : (C.cycle.family d).deg (fun n => pairSys C.k (y n j)) = Pi.single j 1 := funext fun i =>
    ((q j).2 i).antisymm (le_ciSup_of_le ((q j).1.bdd i) 1 (by rw [tilt, Pi.single_apply]; split <;> simp))
  filter_upwards [eventually_all.2 fun j => (q j).1.slow.and <| (Varieties.up_cls (q j).1).and <|
    Varieties.up_mono ((C.cls_le d (h.mono fun _ h => h.axis j) a (q j).1).trans (square.trans_eq (b univ).2))] with s h
  rw [inv_smul_le_iff_of_pos (mod_cast NeZero.pos m), Nat.cast_smul_eq_nsmul]
  refine (sum_le_card_nsmul univ _ _ fun j _ => le_trans ?_ (h j).2.2).trans_eq (by rw [card_fin])
  obtain ⟨even, up, -⟩ := h j
  rw [deg] at even
  rw [up, even.cls_axis, one_smul]

omit [NeZero m] [HasCopies L] in
theorem scalar_line (i q T) (φ : Test (Fin N) ℝ) : ((C.line d i).dir q).scalar 0 (Finset.map ⟨_, frac_injective one_ne_zero⟩ T) φ =
    C.divisor T (fun t => φ (addr (side N (d.r q.unpair.1)) (frac 1 t))) q.unpair.2 := by
  exact (sum_map ..).trans <| sum_congr rfl fun t _ => congrArg (fun z : Fld N => φ (addr (side N (d.r q.unpair.1)) (frac 1 t)) • logs z) <|
    (zero_add _).trans <| (embeddingInAlgebraicClosure₂ N).injective <| ((C.line d i).site_eq q _).symm.trans (C.site_point _ _ _)

omit [HasCopies L] [NeZero m] in
theorem isNumber_of_near {i} {φ : Test (Fin N) ℝ} {T : ℕ → Finset _} {z : ℕ → ℕ → Fld N} {δ e : ℕ → ℝ}
    (cover : ∀ n, Covers (side N (d.r n)) ((T n).map ⟨_, frac_injective one_ne_zero⟩) φ) (t : Tendsto (fun n => e n / d.r n) d.𝒰 (𝓝 0))
    (near : ∀ᶠ n in d.𝒰, ∀ᶠ k in C.𝒱 i, Weil.deg |δ n • logs (z n k) - C.divisor (T n) (fun t => φ (addr (side N (d.r n)) (frac 1 t))) k| ≤ e n * (2 * C.unit k)) :
    letI ν (p : ℕ) := powAt τ (embeddingInAlgebraicClosure₂ N) (z p.unpair.1 p.unpair.2) (δ p.unpair.1)
    ∃ D, (C.line d i).IsNumber ν D ∧ (matrixClass ((C.line d i).number ν) / (C.line d i).rho 0 φ).Size 0 0 := by
  have v : ∀ᶠ q in (C.line d i).𝒰, Covers ((C.line d i).side q) ((T q.unpair.1).map ⟨_, frac_injective one_ne_zero⟩) φ := .of_forall fun _ => cover _
  have num := (C.line d i).origin.isNumber _ v fun _ => hasLogs_powers ..
  refine ⟨_, (num.of_near (fun q => hasLogs_powAt (embeddingInAlgebraicClosure₂ N) (z q.unpair.1 q.unpair.2) (δ q.unpair.1)) fun ε e => ?_).imp_right
    fun a => (a.trans ((C.line d i).origin.size_number_div _ v num.logs)).mono (by simp) (by simp)⟩
  filter_upwards [(C.eventually_pairs d i).2 near, C.unit_line d i, (C.tendsto_pairs d i).eventually (t.eventually_le_const (half_pos e))] with q l unit small
  have := C.unit_pos q.unpair.2
  rw [Pi.zero_apply, scalar_line]
  exact l.trans (by grw [unit, (div_le_iff₀ (d.pos _)).1 small]; linarith)

theorem ample {ψ : Fin (m + 1) → Test (Fin N) ℝ} (h : IsSimplex ψ) (le : c ≤ (m : ℝ)⁻¹) :
    C.cycle.Ample d (fun i => (C.line d i).height) (fun j i => (C.line d i).rho 0 (ψ j.succ - ψ 0)) c := by
  have (n : ℕ) : ∃ T : Finset _, ∀ j, Covers (side N (d.r n)) (T.map ⟨_, frac_injective one_ne_zero⟩) (ψ j) := ⟨cube _ (side N (d.r n) ^ 2), fun j t l z => by
    obtain ⟨u, rfl⟩ := ratToFinite_mem_iff.1 (finite_addr _ t ▸ lives (h.level j).dvd one_ne_zero _ z)
    exact mem_map_of_mem _ ((mem_cube (by positivity)).2 (by simpa [norm_frac] using l))⟩
  choose T cover using this
  have mass j : Tendsto (fun n => (∑ t ∈ T n, ψ j (addr (side N (d.r n)) (frac 1 t))) / d.r n) d.𝒰 (𝓝 1) := by
    simpa [h.integral, side_pow (d.pos _)] using tendsto_sum (ψ j) (tendsto_side.comp d.tendsto) (.of_forall (cover · j))
  have pos := eventually_all.2 fun j => ((mass j).eventually_const_lt one_pos).mono fun n => (div_pos_iff_of_pos_right (d.pos n)).1
  have indep n (v : Fin (m + 1) → _) (z : ∀ j, ψ j (addr (side N (d.r n)) (frac 1 (v j))) ≠ 0) : LinearIndependent (Fld N) fun j => integerVectorCoordinates N m (v j) :=
    have p : 0 < side N (d.r n) := one_pos.trans_le (one_le_side (d.one_le n))
    linearIndependent_clearedCoords (h.indep _ p fun j => by convert z j using 2; ext1; rw [address_shrink p.ne', addr_apply])
  choose! δ z x y A cube size near using fun n pos =>
    C.exists_cube_near (T := T n) (p := fun j t => ψ j (addr (side N (d.r n)) (frac 1 t))) (fun _ _ => h.nonneg _ _) pos (d.one_le n) (indep n)
  have err j : Tendsto (fun n => (1 + |d.r n - ∑ t ∈ T n, ψ j (addr (side N (d.r n)) (frac 1 t))|) / d.r n) d.𝒰 (𝓝 0) := by
    simpa [one_sub_div (d.pos _).ne', abs_div, abs_of_pos (d.pos _), add_div] using (d.tendsto.const_div_atTop 1).add ((mass j).const_sub 1).abs
  refine ⟨fun j n => x n j, fun j => C.imitates d (δ := δ) (z := (z · j)) (pos.mono fun n h => size n h j) fun i => ?_,
    (C.rulings_le d (pos.mono cube)).mono fun s => (smul_le_smul_of_nonneg_right le (Varieties.nef_rulings _).nonneg).trans⟩
  refine C.isNumber_of_near d (T := T) (z := fun n => C.ev (z n j)) (δ := (δ ·)) (fun n t l z => by_contra fun mem => z ?_)
    (by simpa only [add_zero, ← add_div] using (err j.succ).add (err 0)) (pos.mono fun n h => near n h j i)
  simp [not_imp_comm.1 (cover n _ t l) mem]

end Grand.FarCycle.Base
