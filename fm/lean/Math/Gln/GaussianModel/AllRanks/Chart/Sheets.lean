import Gln.GaussianModel.AllRanks.Chart.Sharp

noncomputable section

namespace Grand

open MeasureTheory Matrix Tube Set 𝔸

variable {n : ℕ} {N N' N'' : Window} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Chain n} {t : ℝ} {x : Coord n}

namespace Tube

structure Divides (N N' : Window) : Prop where
  den : N.den ∣ N'.den
  mod : N.mod ∣ N'.mod

theorem divides_sym {M M' : ℕ} [NeZero M] [NeZero M'] (h : M ∣ M') : Divides (.sym M) (.sym M') := ⟨h, h⟩

theorem Divides.size (h : Divides N N') : N.size ∣ N'.size := N.den_mul_mod ▸ N'.den_mul_mod ▸ mul_dvd_mul h.den h.mod

theorem Divides.trans (h : Divides N N') (h' : Divides N' N'') : Divides N N'' := ⟨h.den.trans h'.den, h.mod.trans h'.mod⟩

abbrev Divides.reduce (h : Divides N N') : ZMod N'.size →+* ZMod N.size := ZMod.castHom h.size _

theorem Divides.reduce_residue (h : Divides N N') (y) : h.reduce (N'.residue y) = N.residue y := by
  obtain ⟨m, e⟩ := ZMod.intCast_surjective (N'.residue y)
  have := Window.residue_eq_zero N |>.2 (multiples_le_of_dvd h.size ((Window.residue_eq_zero N' (y := y - m)).1 (by simp [e])))
  rw [map_sub, map_intCast, sub_eq_zero] at this
  rw [← e, this, map_intCast]

theorem Datum.mem_lattice_iff {K : Matrix (Fin n) (Fin n) ℤ} {g} {p : N.Point n} : p ∈ (⟨⊥, K.map Int.cast⟩ : Datum n N).lattice g ↔
    ∃ t, p.1 = WithLp.toLp 2 ((N.den : ℝ)⁻¹ • g *ᵥ pt t) ∧ N.InCell (ratToFinite fun i => (N.den : ℚ)⁻¹ * (K *ᵥ t) i) p.2 := by
  have e (t : Fin n → ℤ) : K.map Int.cast *ᵥ (fun i => (t i : ZMod N.size)) = fun i => ((K *ᵥ t) i : ZMod N.size) := by ext; simp [mulVec, dotProduct]
  constructor
  · rintro ⟨⟨t, a⟩, m, rfl⟩
    obtain rfl : a = _ := (sub_eq_zero.1 ((mem_atoms _).1 m)).trans (e t)
    exact ⟨t, rfl, Window.inCell_int _⟩
  · rintro ⟨t, a, b⟩
    exact ⟨(t, p.2), (mem_atoms _).2 (sub_eq_zero.2 ((b.unique (Window.inCell_int _)).trans (e t).symm)), Prod.ext a.symm rfl⟩

theorem Divides.image_eq (h : Divides N N') {d : Datum n N'} (k : d.Clean) {H g} (e : N'.image H = d.lattice g) :
    N.image H = (⟨⊥, d.cell.map h.reduce⟩ : Datum n N).lattice g := by
  obtain ⟨T, A⟩ := d
  obtain ⟨rfl, u⟩ : T = ⊥ ∧ IsUnit A := k
  obtain ⟨K, rfl⟩ : ∃ K : Matrix (Fin n) (Fin n) ℤ, K.map Int.cast = A := ⟨A.map ZMod.cast, by ext; simp⟩
  obtain ⟨m, hm⟩ := h.den
  have z : m ≠ 0 := right_ne_zero_of_mul (hm.symm.trans_ne (NeZero.ne _))
  have r (t) : (N'.den : ℝ)⁻¹ • g *ᵥ pt ((m : ℤ) • t) = (N.den : ℝ)⁻¹ • g *ᵥ pt t := by
    rw [pt_smul, mulVec_smul, smul_smul, hm]; congr 1; push_cast; field_simp
  have f (t : Fin n → ℤ) (i) : (N'.den : ℚ)⁻¹ * (K *ᵥ (m : ℤ) • t) i = (N.den : ℚ)⁻¹ * (K *ᵥ t) i := by
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, hm]; push_cast; field_simp
  ext p
  rw [show (K.map Int.cast).map h.reduce = K.map Int.cast from Matrix.ext fun _ _ => map_intCast h.reduce _, Datum.mem_lattice_iff]
  constructor
  · rintro ⟨y, a, b⟩
    obtain ⟨a', l⟩ := N'.exists_inCell.2 (lattice_inv_le h.den (NeZero.ne _) a.mem)
    obtain ⟨t, v, w⟩ := Datum.mem_lattice_iff.1 (e.le (show (p.1, a') ∈ N'.image H from ⟨y, l, b⟩))
    replace w := a.of_sub (lattice_le_of_dvd h.mod (w.sub_mem l))
    have o : K.map Int.cast *ᵥ (fun i => (t i : ZMod m)) = K.map Int.cast *ᵥ 0 := funext fun i => by
      obtain ⟨j, hj⟩ := algebraMap_mem_multiples.1 (mem_lattice.1 w.mem i)
      have : (K *ᵥ t) i = j * m := by
        have d := NeZero.ne (N.den : ℚ)
        simp only [hm, Nat.cast_mul] at hj; field_simp at hj; exact_mod_cast hj.symm
      simpa [mulVec, dotProduct] using congrArg (Int.cast : ℤ → ZMod m) this
    have i : IsUnit (K.map (Int.cast : ℤ → ZMod m)) := by
      convert u.map (ZMod.castHom ((Dvd.intro_left _ hm.symm).trans (Dvd.intro _ N'.den_mul_mod)) (ZMod m)).mapMatrix
      ext; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, map_intCast]
    choose s hs using fun j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (mulVec_injective_of_isUnit i o) j)
    obtain rfl : t = (m : ℤ) • s := funext hs
    exact ⟨s, r s ▸ v, by simpa only [f] using w⟩
  · rintro ⟨t, v, w⟩
    obtain ⟨y, a, b⟩ := e.ge ((Datum.mem_lattice_iff (p := (p.1, _))).2 ⟨(m : ℤ) • t, (r t).symm ▸ v, Window.inCell_int _⟩)
    exact ⟨y, w.of_sub (lattice_le_of_dvd h.mod (by simpa only [f] using a.sub_mem (Window.inCell_int _))), b⟩

theorem density_level (s : 0 < c.z) (N N' t) : (c.ball N' t).density = (c.ball N t).density := by
  obtain ⟨j, b, k⟩ := c.exists_isBlurred s
  rw [k.ball_eq, k.ball_eq]
  rcases eq_or_ne j n with rfl | z
  · simp [AtomicBall.density_ball, BlurredBall.frame]
  · rw [AtomicBall.density_of_rank (by simpa), AtomicBall.density_of_rank (by simpa)]

theorem exactCut_level (s : 0 < c.z) (N N' k a t) : exactCut N' k a (c.ball N' t) = exactCut N k a (c.ball N t) := by
  rw [exactCut, exactCut, move_ball_eq, move_ball_eq, density_level s N]

theorem total_level (s : 0 < c.z) {W W'} (z : W' 0 = W 0) (h : ∀ t, W' (c.ball N' t) = W (c.ball N t)) : c.total N' W' = c.total N W := by
  simp only [Chain.total, c.times_of_z_pos _ s, z, h]

theorem exactCut_origin (h : n ≠ 0) (k a) : exactCut N k a (0 : AtomicBall n N) = 1 := exactCut_of_rank (by simpa using h.symm) k a

theorem half_level (s : 0 < c.z) {φ : Test (Fin n) ℝ} (f : N.Fits φ) (f' : N'.Fits φ) (k a) : half (exactCut N' k a) φ c = half (exactCut N k a) φ c :=
  total_level s (by simp only [exactCut_origin c.dim_ne_zero, mass_zero]) fun t => by
    rw [exactCut_level s N, ← c.mass_eq_ball _ (mem_times_of_pos s _ t) f, ← c.mass_eq_ball _ (mem_times_of_pos s _ t) f']
    obtain ⟨j, b, k⟩ := c.exists_isBlurred s
    simp only [Chain.mass_apply, k.measure_eq]

theorem hodge_level (s : 0 < c.z) (N N' k a φ) : hodge (exactCut N' k a) φ c = hodge (exactCut N k a) φ c :=
  total_level s (by simp only [exactCut_origin c.dim_ne_zero, zeroMass_sharp isSharp_zero]) fun t => by
    obtain ⟨j, b, k⟩ := c.exists_isBlurred s
    rw [exactCut_level s N]; simp only [AtomicBall.zeroMass, k.ball_eq, AtomicBall.q'_ball, BlurredBall.frame]

theorem inTube_of_mem {R : ℝ} (h : c ∈ OmegaStar N R) : c.InTube := (c.inTube_iff N).2 (h.imp fun _ h => ⟨h.1, h.2.rank_eq⟩)

theorem mirror_z_pos (h : c.InTube) (s : 0 < c.z) : 0 < c.mirror.z := c.mirror.z_nonneg.lt_of_ne' (mt (c.mirror_z_eq_zero h).1 s.ne')

theorem hodge'_level (h : c.InTube) (s : 0 < c.z) (N N' k φ) : hodge' N' k φ c = hodge' N k φ c := hodge_level (mirror_z_pos h s) ..

theorem speed_eq_one (d : N.mod ∣ N'.mod) (m : t ∈ c.times N'.mod) (h : (c.ball N' t).tors = ⊥) {u} (l : u ≤ t) : c.speed N'.mod N.mod u = 1 := by
  rw [c.speed_eq_card N' _ (c.isLowerSet_times _ l m) d, le_bot_iff.1 ((precedes m l).tors.trans_eq h), Nat.cast_eq_one, Nat.card_eq_one_iff_exists]
  exact ⟨⟨0, by simp⟩, fun a => Subtype.ext a.2.1⟩

theorem timeChange_eq_self_of_tors_eq_bot (d : N.mod ∣ N'.mod) (m : t ∈ c.times N'.mod) (h : (c.ball N' t).tors = ⊥) {u} (l : u ≤ t) : c.modulusChangeTime N'.mod N.mod u = u := by
  rw [(c.modulusChangeTime_eq_integral _ _ (c.isLowerSet_times _ l m)).2, setIntegral_eq_zero_of_forall_eq_zero, add_zero]
  exact fun v a => by rw [speed_eq_one d m h (le_trans a l), sub_self]

end Tube

namespace Chart

structure IsSheet (U' : Chart n N') (U : Chart n N) : Prop where
  divides : Divides N N'
  box : U'.box = U.box
  clean : U'.datum.Clean
  datum : U.datum = ⟨⊥, U'.datum.cell.map divides.reduce⟩

variable {U : Chart n N} {U' U₁ : Chart n N'} {U'' : Chart n N''}

theorem ext (a : U'.box = U₁.box) (b : U'.datum = U₁.datum) : U' = U₁ := by cases U'; cases U₁; congr

theorem inTube (h : c ∈ U.patch) : c.InTube := inTube_of_mem (Omega_subset (U.patch_subset h))

theorem meets_iff_blurred {b : BlurredBall n n} (k : c.IsSmoothedChain b) : U.Meets c t x ↔ x ∈ U.box ∧ ∃ γ, x = (b.flow (t / c.z)).coords.act γ ∧
    U.datum = ⟨⊥, b.gf.map N.residue * γ.1.map (Int.cast : ℤ → ZMod N.size)⟩ := by
  constructor
  · intro h
    obtain ⟨γ, a, e⟩ := FramedBall.ball_eq_iff_coords.1 ((k.ball_eq N t).symm.trans h.ball)
    exact ⟨h.mem, γ, h.proper.coords_forms.symm.trans a, Datum.eq_of_atoms rfl e⟩
  · rintro ⟨m, γ, a, e⟩
    exact ⟨mem_times_of_pos k.z_pos _ t, m, (k.ball_eq N t).trans
      (FramedBall.ball_eq_iff_coords.2 ⟨γ, (Box.proper m).coords_forms.trans a, congrArg Datum.atoms e⟩)⟩

theorem exists_isBlurred (h : c ∈ U.patch) (s : 0 < c.z) : ∃ b : BlurredBall n n, c.IsSmoothedChain b := by
  obtain ⟨j, b, k⟩ := c.exists_isBlurred s
  obtain ⟨t, x, h⟩ := h
  obtain rfl : j = n := by simpa [k.ball_eq] using h.heightLE.rank_eq
  exact ⟨b, k⟩

theorem reduce_cell (h : Divides N N') (A : Matrix (Fin n) (Fin n) Zhat) (γ : Matrix (Fin n) (Fin n) ℤ) :
    (A.map N'.residue * γ.map (Int.cast : ℤ → ZMod N'.size)).map h.reduce = A.map N.residue * γ.map (Int.cast : ℤ → ZMod N.size) := by
  simp only [Matrix.map_mul, Matrix.map_map, Function.comp_def, h.reduce_residue, map_intCast]

namespace IsSheet

theorem refl (h : U.datum.Clean) : U.IsSheet U := ⟨⟨dvd_rfl, dvd_rfl⟩, rfl, h, Datum.ext h.1 (by ext; simp)⟩

theorem trans (h' : U''.IsSheet U') (h : U'.IsSheet U) : U''.IsSheet U := ⟨h.divides.trans h'.divides, h'.box.trans h.box, h'.clean, by
  rw [h.datum, h'.datum]; exact Datum.ext rfl (Matrix.ext fun _ _ => RingHom.congr_fun (ZMod.castHom_comp h.divides.size h'.divides.size) _)⟩

theorem clean_base (h : U'.IsSheet U) : U.datum.Clean := h.datum ▸ ⟨rfl, h.clean.2.map h.divides.reduce.mapMatrix⟩

theorem height (h : U'.IsSheet U) : U'.height = U.height := congrArg Box.height h.box

theorem density_ball (h : U'.IsSheet U) (x) : (U'.datum.ball x).density = (U.datum.ball x).density := by
  simp [Datum.ball, AtomicBall.density_ball, h.clean.1, h.clean_base.1]

theorem density (h : U'.IsSheet U) : U'.density = U.density := by rw [Chart.density, h.box, h.density_ball, Chart.density]

theorem adapted (h : U'.IsSheet U) {k} (A : U.Adapted k) : U'.Adapted k := ⟨h.density ▸ A.lower, h.density ▸ A.upper⟩

theorem index (h : U'.IsSheet U) : U'.index = U.index := by simp only [Chart.index, h.density]

theorem modulusChangeTime_eq_self (h : U'.IsSheet U) (m : U'.Meets c t x) {u} (l : u ≤ t) : c.modulusChangeTime N'.mod N.mod u = u :=
  timeChange_eq_self_of_tors_eq_bot h.divides.mod m.time (by simp [m.ball, h.clean.1]) l

theorem before (h : U'.IsSheet U) (m : U'.Meets c t x) {u} (l : u ≤ t) (φ) : c.before N'.mod u φ = c.before N.mod u φ := by
  rw [← c.before_timeChange _ N.mod (c.isLowerSet_times _ l m.time), h.modulusChangeTime_eq_self m l]

theorem meets (h : U'.IsSheet U) (m : U'.Meets c t x) : U.Meets c t x := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · have a := c.timeChange_mem_times _ N.mod m.time
    have b := c.group_timeChange _ N.mod m.time
    rw [h.modulusChangeTime_eq_self m le_rfl] at a b
    refine ⟨a, h.box ▸ m.mem, ?_⟩
    rw [c.ball_of_sharp N s, ← ((U.datum.isSharp_ball m.proper).2 (m.sharp s)).sharp_points, Datum.points_ball _ m.proper, Chain.atoms, b, h.datum]
    congr 1
    exact h.divides.image_eq h.clean (by rw [← Datum.points_ball _ m.proper, ← m.ball, c.points_ball N' s m.time, Chain.atoms])
  obtain ⟨b, k⟩ := exists_isBlurred m.patch s
  obtain ⟨a, γ, e, f⟩ := (meets_iff_blurred k).1 m
  exact (meets_iff_blurred k).2 ⟨h.box ▸ a, γ, e, by rw [h.datum, f, reduce_cell]⟩

theorem patch_subset (h : U'.IsSheet U) : U'.patch ⊆ U.patch := fun _ ⟨_, _, m⟩ => (h.meets m).patch

theorem g_eq (h : U'.IsSheet U) (m : c ∈ U'.patch) : U'.g c = U.g c := by obtain ⟨t, x, m⟩ := m; rw [m.g_eq, (h.meets m).g_eq]

theorem meets_iff (h : U'.IsSheet U) (m : c ∈ U'.patch) (s : 0 < c.z) : U'.Meets c t x ↔ U.Meets c t x := by
  obtain ⟨u, y, m⟩ := m
  refine ⟨h.meets, fun k => ⟨mem_times_of_pos s _ t, h.box ▸ k.mem, ?_⟩⟩
  rw [(h.meets m).eq_flow k, ← m.ball_flow, mul_div_cancel₀ _ s.ne', add_sub_cancel]

theorem unique (h : U'.IsSheet U) (h₁ : U₁.IsSheet U) (s : 0 < c.z) (m : c ∈ U'.patch) (m₁ : c ∈ U₁.patch) : U' = U₁ := by
  obtain ⟨t, x, m⟩ := m
  obtain ⟨γ, a, e⟩ := (Datum.ball_eq_iff m.proper m.proper).1 (m.ball.symm.trans ((h₁.meets_iff m₁ s).2 (h.meets m)).ball)
  replace e := Datum.eq_of_atoms (d := U'.datum.turn γ) h.clean.1 e
  have : γ = 1 := Box.rigid_blurred m.mem one_pos (by rw [Coord.flow_one, ← a]; exact m.mem) U.three_le <| h.clean_base.2.mul_eq_left.1 <| by
    nth_rw 2 [h₁.datum]; rw [e, h.datum]
    simp only [Datum.turn, Matrix.map_mul, Matrix.map_map, Function.comp_def, map_intCast]
  exact ext (h.box.trans h₁.box.symm) (by simp [e, this])

theorem E_eq (h : U'.IsSheet U) (m : c ∈ U'.patch) (s : 0 < c.z) (F : Coord n → V) : U'.E F c = U.E F c := by
  obtain ⟨t, x, m⟩ := m; rw [m.E_eq s, (h.meets m).E_eq s, h.box]

theorem isSharp (h : U'.IsSheet U) (k : U'.IsSharp c) : U.IsSharp c := ⟨h.patch_subset k.mem, k.z_eq⟩

theorem point_eq (h : U'.IsSheet U) (m : c ∈ U'.patch) : U'.point c = U.point c := by rw [point, h.g_eq m, point]

theorem enter_leave (h : U'.IsSheet U) (k : U'.IsSharp c) : U.enter c ≤ U'.enter c ∧ U'.leave c ≤ U.leave c :=
  (Ico_subset_Ico_iff k.enter_lt).1 fun _ m => ((h.isSharp k).meets_iff.1 (h.meets (k.meets m))).1

theorem time_le (h : U'.IsSheet U) (c) : U'.time c ≤ U.time c := by
  by_cases m : c ∈ U'.patch
  swap
  · exact (U'.E_of_notMem m _).trans_le (U.time_nonneg c)
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [IsSharp.time_eq ⟨m, s⟩, (h.isSharp ⟨m, s⟩).time_eq, h.box, h.point_eq m]
    exact mul_le_mul_of_nonneg_right (sub_le_sub (h.enter_leave ⟨m, s⟩).2 (h.enter_leave ⟨m, s⟩).1) (U.box.nonneg _)
  · exact (h.E_eq m s _).le

theorem E_le (h : U'.IsSheet U) {F : Coord n → ℝ} (p : ∀ x ∈ U.box, 0 ≤ F x) (c) : U'.E F c ≤ U.E F c := by
  by_cases m : c ∈ U'.patch
  swap
  · exact (U'.E_of_notMem m _).trans_le (U.E_nonneg p c)
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [U.E_sharp s, U'.E_sharp s, h.g_eq m]
    exact mul_le_mul_of_nonneg_right (h.time_le c) (p _ (h.isSharp ⟨m, s⟩).point_mem)
  · exact (h.E_eq m s _).le

end IsSheet

variable (U N')

theorem injOn_cell : InjOn (fun U' : Chart n N' => U'.datum.cell) {U' | U'.IsSheet U} :=
  fun _ a _ b e => ext (a.box.trans b.box.symm) (Datum.ext (a.clean.1.trans b.clean.1.symm) e)

def sheets : Finset (Chart n N') := (Finite.of_injOn (mapsTo_univ _ _) (injOn_cell N' U) finite_univ).toFinset

variable {U N'}

@[simp] theorem mem_sheets : U' ∈ U.sheets N' ↔ U'.IsSheet U := by simp [sheets]

theorem card_sheets (U : Chart n N) (N') : (U.sheets N').card ≤ N'.size ^ (n * n) :=
  (Finset.card_le_card_of_injOn (t := .univ) _ (fun _ _ => by simp) ((injOn_cell N' U).mono fun _ => mem_sheets.1)).trans_eq <| by
    rw [Finset.card_univ, ← Fintype.card_congr Matrix.of]; simp [pow_mul]

theorem exists_sheet (d : Divides N N') (m : c ∈ U.patch) (s : 0 < c.z) : ∃ U' : Chart n N', U'.IsSheet U ∧ c ∈ U'.patch := by
  obtain ⟨b, k⟩ := exists_isBlurred m s
  obtain ⟨t, x, m⟩ := m
  obtain ⟨a, γ, e, f⟩ := (meets_iff_blurred k).1 m
  have : Meets ⟨U.box, ⟨⊥, b.gf.map N'.residue * γ.1.map (Int.cast : ℤ → ZMod N'.size)⟩, U.three_le.trans (Nat.le_of_dvd (NeZero.pos _) d.size)⟩ c t x :=
    (meets_iff_blurred k).2 ⟨a, γ, e, rfl⟩
  exact ⟨_, ⟨d, by rfl, this.clean s, by rw [f, reduce_cell]⟩, this.patch⟩

theorem sum_sheets (d : Divides N N') (s : 0 < c.z) (F : Coord n → V) : ∑ U' ∈ U.sheets N', U'.E F c = U.E F c := by
  by_cases m : c ∈ U.patch
  · obtain ⟨U', h, k⟩ := exists_sheet d m s
    exact (Finset.sum_eq_single_of_mem U' (mem_sheets.2 h) fun U₁ h₁ z =>
      U₁.E_of_notMem (fun k₁ => z ((mem_sheets.1 h₁).unique h s k₁ k)) F).trans (h.E_eq k s F)
  · rw [U.E_of_notMem m]; exact Finset.sum_eq_zero fun U' h => U'.E_of_notMem (fun k => m ((mem_sheets.1 h).patch_subset k)) F

theorem exists_leg (m : c ∈ U.patch) : ∃ p : ℕ, p.Prime ∧ (∀ a ∈ U.datum.tors, ∃ k : ℕ, p ^ k • a = 0) ∧
    ∀ d : ℕ, ¬p ∣ d → d ∣ N.size → ∀ t a, (t, d • a) ∈ U.datum.atoms → ∀ i, (d : ℤ) ∣ t i := by
  refine ⟨c.leg, c.leg_prime, ?_⟩
  rcases c.z_nonneg.eq_or_lt' with s | s
  · have h : U.IsSharp c := ⟨m, s⟩
    obtain ⟨u, e⟩ := h.mem_Ico_iff.1 ⟨le_rfl, h.enter_lt⟩
    refine ⟨fun a k => ?_, fun d z v t a k i => ?_⟩
    · exact (c.exists_leg_pow_smul N s u (e.ge (h.points_ball.le (h.isSharp_ball.mem_tors.1 (by simpa [ball])))) rfl).imp fun _ => congrArg Prod.snd
    obtain ⟨y, l, w⟩ := c.exists_smul_eq N s z v (e.ge ⟨_, k, rfl⟩) ⟨a, rfl⟩
    obtain ⟨q, -, rfl⟩ := e.le l
    rw [← map_nsmul] at w
    have o : U.g c *ᵥ pt (d • q).1 = U.g c *ᵥ pt t := smul_right_injective _ (inv_ne_zero (NeZero.ne (N.den : ℝ))) (congrArg (·.1.ofLp) w)
    have := congrFun (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 h.det_ne_zero.isUnit) o) i
    exact ⟨q.1 i, (Int.cast_injective this).symm⟩
  obtain ⟨e, u⟩ := clean_of_pos m s
  refine ⟨fun a k => ⟨0, by simpa [e] using k⟩, fun d _ v t a k i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩
  rw [Datum.mem_atoms, e, AddSubgroup.mem_bot, sub_eq_zero] at k
  refine congrFun (mulVec_injective_of_isUnit (u.map (ZMod.castHom v (ZMod d)).mapMatrix) (a₁ := fun i => (t i : ZMod d)) (a₂ := 0) (funext fun j => ?_)) i
  simpa [-ZMod.castHom_apply, mulVec, dotProduct] using (congrArg (ZMod.castHom v (ZMod d)) (congrFun k j)).symm

end Chart

end Grand
