import Gln.GaussianModel.AllRanks.EntryTimes.Divisors
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.ArrivalTimes
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Gluing

namespace Grand.Label
open Matrix Set Tube Entry Limit Metric
variable {n : ℕ} {P : Type} [Places n P] {N : Window} {U : Chart n N} {c c₀ : Chain n} {a : (Fin n → ℤ) × N.Cell n} {w τ δ : ℝ} {K : Set (N.Point n)}

theorem convex_least (w : ℝ) (hK : IsCompact K) : IsConvex fun p : P => -least (chain p) N 1 w K := isConvex_neg_least one_ne_zero w hK

variable (P N) in
theorem exists_le_entry {r : ℝ} (hr : 0 < r) (R : ℝ) : ∃ C ≥ 0, ∃ δ > 0, ∀ (p : P) w x, 0 < w → w ≤ δ → ‖x.1‖ ≤ R → r ≤ ‖x.1‖ →
    -(C * (1 + |Real.log w|) * majorant p) ≤ entry (chain p) N 1 w x := by
  obtain ⟨C, hC, h⟩ := exists_log_le_entry P (N := N) (((isCompact_closedBall 0 R).diff (isOpen_ball (x := 0) (ε := r))).prod isCompact_univ)
    fun h => h.1.2 (mem_ball_self hr)
  obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  refine ⟨C, hC.le, δ, hδ, fun p w x a b l l' => le_trans ?_ (h ⟨a, b⟩ p x (by simp [l, l']))⟩
  have := majorant_pos p
  rw [Real.log_inv]; gcongr; linarith [neg_le_abs (Real.log w)]

theorem le_least (h : U.IsSharp c) (ne : K.Nonempty) (hw : 0 < w) (l : τ ≤ U.leave c)
    (far : ∀ x ∈ K, ∀ y ∈ U.datum.lattice (U.g c), Within w y x → y ≠ 0 ∧ τ ≤ entryTime c N y) :
    τ ≤ least c N 1 w K ∧ ∀ x ∈ K, least c N 1 w K ≤ entry c N 1 w x := by
  have low : τ ∈ lowerBounds (entry c N 1 w '' K) := forall_mem_image.2 fun x hx => by
    refine (le_entry_of_sharp h.z_eq one_ne_zero hw fun t ht => ⟨h.mem_times (ht.trans_le l), fun y m e => ?_⟩).trans_eq
      (by rw [c.fibreWeight_eq_zero c.leg_prime.not_dvd_one, add_zero])
    obtain ⟨z, b⟩ := far x hx y (atoms_le h (ht.trans_le l) m) e
    exact ht.not_ge (b.trans (entryTime_le h.z_eq m z))
  exact ⟨le_csInf (ne.image _) low, fun x hx => csInf_le ⟨τ, low⟩ ⟨x, hx, rfl⟩⟩

theorem arrivalTime_le_enter (h : U.IsSharp c) (ha : a ∈ U.datum.atoms) (z : a ≠ 0) : arr U a c ≤ U.enter c :=
  entryTime_le h.z_eq (atoms_enter h ▸ point_mem U c ha) (point_ne_zero h z)

theorem exists_arrivalTime_eq_enter (h : U.IsSharp c) (z : U.datum.tors = ⊥) : ∃ j, U.enter c = arr U (atom U (Pi.single j 1)) c := by
  have : NeZero n := ⟨c.dim_ne_zero⟩
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => arr U (atom U (Pi.single j 1)) c
  have l := arrivalTime_le_enter h (atom_mem U _) (atom_single_ne U j)
  refine ⟨j, (h.mem_Ico_iff.2 ⟨h.mem_times (l.trans_lt h.enter_lt), (atoms_le h (l.trans_lt h.enter_lt)).antisymm fun x m => ?_⟩).1.antisymm l⟩
  obtain ⟨t, rfl⟩ := (mem_lattice_clean U z).1 m
  rw [pi_eq_sum_univ' t, map_sum, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_zsmul, map_zsmul]
  exact zsmul_mem ((mem_atoms_iff h.z_eq ((atoms_enter h).ge (point_mem U c (atom_mem U _))) (point_ne_zero h (atom_single_ne U i))).2 (hj i)) _

variable (U) in
def around (a : (Fin n → ℤ) × N.Cell n) (c₀ : Chain n) (δ : ℝ) : Set (N.Point n) := closedBall (pos U c₀ (pt a.1)) δ ×ˢ {a.2}

theorem isCompact_around : IsCompact (around U a c₀ δ) := (isCompact_closedBall _ _).prod isCompact_singleton

theorem nonempty_around (h : 0 < δ) : (around U a c₀ δ).Nonempty := (nonempty_closedBall.2 h.le).prod (singleton_nonempty _)

theorem least_around (h : U.IsSharp c) (ha : a ∈ U.datum.atoms) (z : a ≠ 0) (hδ : 0 < δ) (l : δ ≤ spacing U / 4)
    (near : dist (pos U c (pt a.1)) (pos U c₀ (pt a.1)) ≤ spacing U / 4) : arr U a c ≤ least c N 1 δ (around U a c₀ δ) ∧
      (dist (pos U c (pt a.1)) (pos U c₀ (pt a.1)) ≤ δ → least c N 1 δ (around U a c₀ δ) = arr U a c) ∧
      (3 * δ ≤ dist (pos U c (pt a.1)) (pos U c₀ (pt a.1)) → U.leave c ≤ least c N 1 δ (around U a c₀ δ)) := by
  have eq (x) (hx : x ∈ around U a c₀ δ) (y) (m : y ∈ U.datum.lattice (U.g c)) (e : Within δ y x) : y = Datum.point N (U.g c) a := by
    refine eq_of_within (w := δ + δ + spacing U / 4) h (by linarith) m (point_mem U c ha) ⟨e.1.trans hx.2, ?_⟩
    rw [point_eq, ← dist_eq_norm]
    exact (dist_triangle4 _ x.1 _ _).trans (add_le_add_three ((dist_eq_norm _ _).trans_le e.2) hx.1 ((dist_comm _ _).trans_le near))
  obtain ⟨low, up⟩ := le_least h (nonempty_around hδ) hδ ((arrivalTime_le_enter h ha z).trans h.enter_lt.le) fun x hx y m e => eq x hx y m e ▸ ⟨point_ne_zero h z, le_rfl⟩
  refine ⟨low, fun d => ((up (Datum.point N (U.g c) a) (by rw [point_eq]; exact ⟨d, rfl⟩)).trans ?_).antisymm low, fun d => ?_⟩
  · exact (entryTime_eq_entry h.z_eq (enter_mem h) hδ (fun y m => eq_of_within h (by linarith) (atoms_enter h ▸ m) (zero_mem _))
      (atoms_enter h ▸ point_mem U c ha)).ge
  refine (le_least h (nonempty_around hδ) hδ le_rfl fun x hx y m e => ?_).1
  have := (dist_triangle y.1 x.1 _).trans (add_le_add ((dist_eq_norm _ _).trans_le e.2) hx.1)
  rw [eq x hx y m e, point_eq] at this
  linarith

variable (P U) in
theorem exists_convex_neg_arrivalTime (ha : a ∈ U.datum.atoms) (z : a ≠ 0) (c₀ : Chain n) : ∃ K : P → ℝ, IsConvex K ∧
    ∀ p ∈ placesNotOverInfinity P U, dist (pos U (chain p) (pt a.1)) (pos U c₀ (pt a.1)) ≤ spacing U / 4 → K p = -arr U a (chain p) :=
  have r := div_pos (spacing_pos U) four_pos
  ⟨_, convex_least _ isCompact_around, fun _ hp d => congrArg _ ((least_around hp ha z r le_rfl d).2.1 d)⟩

variable (U) in
theorem dist_single_le (c c₀ j) : dist (pos U c (pt (Pi.single j 1))) (pos U c₀ (pt (Pi.single j 1))) ≤ spacing U / 4 :=
  ((dist_eq_norm _ _).trans_le (norm_pos_sub_le' ..)).trans (by rw [pt_single, Pi.norm_single, norm_one]; linarith [spacing_pos U])

variable (P U) in
theorem exists_convex_single (j) : ∃ K : P → ℝ, IsConvex K ∧ ∀ p ∈ placesNotOverInfinity P U, K p = -arr U (atom U (Pi.single j 1)) (chain p) :=
  (exists_convex_neg_arrivalTime P U (atom_mem U _) (atom_single_ne U j) (chain (Divisors.nonempty P).some)).imp fun _ h => ⟨h.1, fun p hp => h.2 p hp (dist_single_le ..)⟩

theorem exists_far_multiple {v : ℝ} (h : v ≠ _root_.round v) : ∃ k : ℕ, ∀ m : ℤ, 4⁻¹ ≤ |m - k * v| := by
  have p := abs_pos.2 (sub_ne_zero.2 h)
  obtain ⟨k, a, b⟩ : ∃ k : ℕ, 4⁻¹ ≤ k * |v - _root_.round v| ∧ (k - 1) * |v - _root_.round v| < 4⁻¹ :=
    ⟨_, (div_le_iff₀ p).1 (Nat.le_ceil _), (lt_div_iff₀ p).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (by positivity)))⟩
  refine ⟨k, fun m => ?_⟩
  rw [show m - k * v = (m - k * _root_.round v : ℤ) - k * (v - _root_.round v) by push_cast; ring]
  obtain z | z := eq_or_ne (m - k * _root_.round v) 0; · simpa [z] using a
  refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
  have : (1 : ℝ) ≤ |((m - k * _root_.round v : ℤ) : ℝ)| := mod_cast Int.one_le_abs z
  rw [abs_mul, Nat.abs_cast]; linarith [abs_sub_round v]

variable (U) in
theorem exists_far : ∃ K : Set (N.Point n), IsCompact K ∧ ∀ c, U.IsSharp c →
    (∃ x ∈ K, x ∈ c.atoms N (U.leave c)) ∧ ∀ x ∈ K, ∀ y ∈ U.datum.lattice (U.g c), ¬Within (spacing U / 16) y x := by
  obtain ⟨C, hC, le⟩ := exists_norm_pos_le U
  have r := spacing_pos U
  refine ⟨closedBall 0 C ×ˢ univ ∩ {x | ∀ c, U.IsSharp c → ∀ y ∈ U.datum.lattice (U.g c), y.2 = x.2 → spacing U / 8 ≤ ‖y.1 - x.1‖},
    ((isCompact_closedBall _ _).prod isCompact_univ).inter_right ?_, fun c h => ⟨?_, fun x hx y m e => by linarith [hx.2 c h y m e.1, e.2]⟩⟩
  · iterate 4 rw [ofPred_forall]; refine isClosed_iInter fun _ => ?_
    exact isClosed_imp ((isOpen_discrete {a | _ = a}).preimage continuous_snd) (isClosed_le (by fun_prop) (by fun_prop))
  obtain ⟨x, m, out⟩ := SetLike.exists_of_lt (lt_atoms_leave h)
  obtain ⟨v, hv⟩ := pos_surjective h x.1
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ a ∈ U.datum.atoms, a.2 = k • x.2 → 4⁻¹ ≤ ‖pt a.1 - k • v‖ := by
    by_cases! e : ∃ j, v j ≠ _root_.round (v j)
    · obtain ⟨j, e⟩ := e
      exact (exists_far_multiple e).imp fun k hk a _ _ => le_trans (by simpa using hk (a.1 j)) (norm_le_pi_norm _ j)
    obtain ⟨t, rfl⟩ : ∃ t, v = pt t := ⟨_, funext e⟩
    refine ⟨1, fun a ha e => le_of_not_gt fun l => out ⟨a, ha, ?_⟩⟩
    rw [one_smul] at e l
    rw [point_eq, sub_eq_zero.1 (eq_zero_of_norm_pt (t := a.1 - t) (by rw [pt_sub]; linarith)), hv, e]
  let t (j) := ⌊(k • v) j⌋
  have u : ‖k • v - pt t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (Int.abs_fract (a := (k • v) j)).trans_le (Int.fract_lt_one _).le
  refine ⟨(pos U c (k • v - pt t), k • x.2 - (atom U t).2), ⟨⟨mem_closedBall_zero_iff.2 ((le _ _).trans (mul_le_of_le_one_right (by linarith) u)), trivial⟩, ?_⟩, ?_⟩
  · rintro c' h' _ ⟨a, ha, rfl⟩ e
    have := hk _ (add_mem ha (atom_mem U t)) (eq_sub_iff_add_eq.1 e)
    rw [Prod.fst_add, pt_add, atom_fst, ← sub_sub_eq_add_sub] at this
    replace this := (mul_le_mul_of_nonneg_left this r.le).trans (le_norm_pos h' _)
    rw [map_sub (pos U c')] at this
    rw [point_eq]
    linarith [norm_sub_le_norm_sub_add_norm_sub (pos U c' (pt a.1)) (pos U c (k • v - pt t)) (pos U c' (k • v - pt t)),
      norm_pos_sub_le' U c c' (k • v - pt t), mul_le_mul_of_nonneg_left u r.le]
  · convert sub_mem (nsmul_mem m k) ((lt_atoms_leave h).le (point_mem U c (atom_mem U t))) using 1
    rw [point_eq, map_sub, map_nsmul, hv]; rfl

variable (P U)

theorem exists_convex_leave : ∃ K : P → ℝ, IsConvex K ∧ ∀ p ∈ placesNotOverInfinity P U, K p = -U.leave (chain p) := by
  obtain ⟨K, hK, h⟩ := exists_far U
  have r : 0 < spacing U / 16 := div_pos (spacing_pos U) (by norm_num)
  refine ⟨_, convex_least (spacing U / 16) hK, fun p hp => congrArg _ ?_⟩
  obtain ⟨⟨x, hx, m⟩, far⟩ := h _ hp
  obtain ⟨low, up⟩ := le_least hp ⟨x, hx⟩ r le_rfl fun x hx y m e => (far x hx y m e).elim
  exact ((up x hx).trans (entry_le_of_sharp hp.z_eq r (fun t l _ y m => eq_of_within hp (by linarith) (atoms_le hp l m) (zero_mem _)) m
    fun e => far x hx 0 (zero_mem _) ⟨e.1.symm, (norm_sub_rev _ _).trans_le e.2⟩)).antisymm low

theorem separation : Nonempty (Separation (fun p => cols U (chain p)) (placesNotOverInfinity P U) fun p => U.time (chain p)) := by
  obtain ⟨J, hJ⟩ := U.box.hasCompactSupport.exists_bound_of_continuous U.box.smooth.continuous
  choose Y cY eY using exists_convex_single P U
  obtain ⟨L, cL, eL⟩ := exists_convex_leave P U
  obtain ⟨B, sL⟩ := cL.exists_size
  obtain ⟨R, hR⟩ := (isBounded_cols U).exists_norm_le
  have r := spacing_pos U
  obtain ⟨C, hC, δ₀, _, low⟩ := exists_le_entry P N (half_pos r) (R + spacing U)
  refine ⟨.mono (E := fun p => U.leave (chain p) - U.enter (chain p)) ⟨(isBounded_cols U).subset (image_subset_iff.2 fun _ _ => mem_range_self _),
    fun p => ∑ j, -Y j p, .sum fun j _ => (cY j).tame.neg, n * (B + C), min (spacing U / 4) δ₀, by positivity, fun δ ⟨hδ, l⟩ q hq => ?_⟩ subset_rfl
    ((norm_nonneg _).trans (hJ 0)) fun p hp => ?_⟩
  swap; · rw [hp.time_eq, mul_comm]; exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hJ _)) (sub_nonneg.2 hp.enter_lt.le)
  rw [le_min_iff] at l
  let K (j) (p : P) := max (-least (chain p) N 1 δ (around U (atom U (Pi.single j 1)) (chain q) δ)) (L p)
  have size (j) : SizeLE (K j) ((B + C) * (1 + |Real.log δ|)) := fun p => by
    have m := (majorant_pos p).le
    have b := sL.nonneg
    have : -(C * (1 + |Real.log δ|) * majorant p) ≤ least (chain p) N 1 δ (around U (atom U (Pi.single j 1)) (chain q) δ) :=
      le_csInf ((nonempty_around hδ).image _) <| forall_mem_image.2 fun x hx => by
        have d := mem_closedBall_iff_norm.1 hx.1
        have s := le_norm_pos hq (pt (Pi.single j 1))
        rw [atom_fst, pos_single] at d
        rw [pos_single, pt_single, Pi.norm_single, norm_one] at s
        refine low p δ x hδ l.2 ?_ ?_
        · linarith [norm_le_norm_add_norm_sub' x.1 (cols U (chain q) j), (norm_le_pi_norm _ j).trans (hR _ ⟨chain q, rfl⟩)]
        · linarith [norm_le_norm_add_norm_sub x.1 (cols U (chain q) j)]
    have p₁ : 0 ≤ B * |Real.log δ| * majorant p := by positivity
    have p₂ : 0 ≤ C * (1 + |Real.log δ|) * majorant p := by positivity
    exact abs_le.2 ⟨le_max_of_le_right (by linarith [sL.neg_le p]), max_le (by linarith [mul_nonneg b m]) (by linarith [sL.le p])⟩
  refine ⟨fun p => ∑ j, K j p, .sum fun j _ => (convex_least δ isCompact_around).max cL,
    (SizeLE.sum fun j _ => size j).mono (by simp [mul_assoc]), fun p hp => ?_⟩
  have h (j) := least_around hp (atom_mem U _) (atom_single_ne U j) hδ l.1 (dist_single_le U _ (chain q) j)
  have le (j) := arrivalTime_le_enter hp (atom_mem U _) (atom_single_ne U j)
  simp only [atom_fst, pos_single] at h
  simp only [← Finset.sum_add_distrib, K, eL p hp, eY _ p hp, max_neg_neg, neg_neg]
  refine ⟨fun d => Finset.sum_eq_zero fun j _ => ?_, fun d => ?_⟩
  · rw [(h j).2.1 ((dist_le_pi_dist _ _ j).trans d), min_eq_left ((le j).trans hp.enter_lt.le), neg_add_cancel]
  obtain ⟨j, d⟩ := not_forall.1 (mt (dist_pi_lt_iff (by positivity)).2 d.not_gt)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), min_eq_right ((h j).2.2 (not_lt.1 d)), add_right_comm]
  exact add_nonpos (by linarith [le j]) (Finset.sum_nonpos fun i _ => neg_add_nonpos_iff.2 (le_min (h i).1 ((le i).trans hp.enter_lt.le)))

end Grand.Label
