import Gln.GaussianModel.AllRanks.Chain.Structure
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.AdelicFrames
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.LatticesOverField
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections

namespace Grand.Label

open MeasureTheory Filter Topology Set Tube 𝔸 Chain
open Matrix hiding vec

variable {n d M : ℕ} [NeZero M] {N : Window} {c : Chain n} {r : ℝ} {x : Fin n → 𝔸}

structure Horizontal (c : Chain n) : Prop where
  z : c.z = 0
  zp {d : ℕ} : d ≠ 0 → c.zp d = 0

theorem image_lattice {H : AddSubgroup (Fin n → 𝔸)} {g l} (h : ∀ x, x ∈ H ↔ ∃ t, (join g l).1 *ᵥ rat t = x) :
    N.image H = (Datum.clean (.map N.residue l)).lattice g.1 := by
  have e (m : Fin n → ℤ) : (join g l).1 *ᵥ rat (fun i => (N.den : ℚ)⁻¹ * m i) =
      vec (WithLp.toLp 2 ((N.den : ℝ)⁻¹ • g.1 *ᵥ pt m)) (l.1.map Zhat.subtype *ᵥ ratToFinite fun i => (N.den : ℚ)⁻¹ * m i) := by
    rw [← vec_real_finite (rat _), join_mulVec, real_rat, finite_rat, ← mulVec_smul]; congr 3; ext; simp
  ext ⟨u, a⟩
  constructor
  · rintro ⟨y, i, m⟩
    obtain ⟨t, m⟩ := (h _).1 m
    have : ratToFinite t ∈ lattice (Fin n) (N.den : ℚ)⁻¹ := (integralGL_mem_iff ⟨l, rfl⟩).1 (by
      have := congrArg finite m
      rw [Chain.join, joinGL_mulVec, finite_vec, finite_vec, finite_rat] at this
      exact this ▸ i.mem)
    choose s hs using ratToFinite_mem_lattice.1 this
    rw [← funext hs, e] at m
    obtain rfl : _ = y := congrArg finite m
    exact ⟨(s, a), (Datum.mem_atoms _).2 (sub_eq_zero.2 (i.unique (inCell_mulVec (N.inCell_int s) l.1))), Prod.ext (congrArg real m) rfl⟩
  · rintro ⟨⟨s, b⟩, m, ⟨⟩⟩
    obtain rfl : b = l.1.map N.residue *ᵥ fun i => s i := sub_eq_zero.1 ((Datum.mem_atoms _).1 m)
    exact ⟨_, inCell_mulVec (N.inCell_int s) l.1, (h _).2 ⟨_, e s⟩⟩

namespace Horizontal

variable (h : Horizontal c)
include h

theorem scale_eq (S : c.Atomic r) (z : d ≠ 0) : c.fwd.scale d r = r := by
  have b := c.beginsSharp h.z
  have o : (d : ℚ) ≠ 0 := mod_cast z
  have le := b.scale_le S z
  have zero : c.anomaly d = 0 := (max_eq_left (b.anomaly_nonneg z)).symm.trans (h.zp z)
  obtain ⟨e, k⟩ := b.exists_time_eq 1
  refine le.antisymm (((b.timed 1).mono.le_iff_le S (S.mono le)).1 (sub_nonneg.1 ?_))
  have t := c.tendsto_upto_atBot (φ := shrink d (origin n) - origin n) (by simp [shrink_apply o])
  refine le_of_tendsto t ?_
  filter_upwards [eventually_le_atBot e, eventually_le_atBot r] with a l g
  have : (c.fwd.green a r).real (box 0 (1 : ℕ)) ≤ (c.fwd.green (c.fwd.scale d a) (c.fwd.scale d r)).real (box 0 (1 : ℕ)) := by
    refine ENNReal.toReal_mono (isCompact_box ..).measure_ne_top ?_
    rw [← c.fwd.map_smul o]
    refine (measure_mono fun x m => ?_).trans (Measure.le_map_apply (continuous_const_smul _).aemeasurable _)
    rw [mem_box_zero] at m
    exact mem_box_zero.2 ⟨by rw [map_smul, m.1, smul_zero], by rw [map_smul, Nat.cast_smul_eq_nsmul]; exact nsmul_mem m.2 d⟩
  rw [map_sub, c.upto_shrink o, zero, k a l r g S, k _ ((b.scale_le (S.mono g) z).trans l) _ ((c.fwd.scale d).monotone g) (S.mono le)]
  linarith

theorem smul_mem (S : c.Atomic r) (q : ℚ) (m : x ∈ c.fwd.stab r) : q • x ∈ c.fwd.stab r := by
  rw [← (c.carries_scale (Nat.cast_ne_zero.2 q.den_nz)).mem_stab_iff, h.scale_eq S q.den_nz, scalarGL_mulVec, smul_smul, q.den_mul_eq_num, Int.cast_smul_eq_zsmul]
  exact zsmul_mem m _

theorem eq_zero (S : c.Atomic r) (m : x ∈ c.fwd.stab r) (e : real x = 0) : x = 0 := by
  obtain ⟨D, z, i⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
  obtain ⟨b, g, B⟩ := S.exists_gt
  refine ext_parts (e.trans (map_zero _).symm) (funext fun j => eq_zero_of_multiples fun d o => ?_)
  have := mem_lattice_of_map (mul_ne_zero o z) ((c.beginsSharp h.z).box_ne_zero B g (q := (D : ℚ)⁻¹) (by simpa))
    (by rw [c.fwd.map_smul (by positivity), h.scale_eq S (mul_ne_zero o z), h.scale_eq B (mul_ne_zero o z)]) (m r b le_rfl) (mem_box_zero.2 ⟨e, i⟩)
  simpa [z] using mem_lattice.1 this j

variable [HasField n] {U : Chart n (.sym M)} (dv : fieldLevel n ∣ M) (f : c.IsFixed) (s : U.IsSharp c)
include dv f s

theorem exists_lattice : ∃ r, c.Atomic r ∧ ∃ G ∈ linearGL n, ∀ x, x ∈ c.fwd.stab r ↔ ∃ t, G.1 *ᵥ rat t = x := by
  obtain ⟨r, S, e⟩ := c.exists_time s.meets_enter.time
  replace e : c.group M (U.enter c) = c.fwd.stab r := e ▸ S.group_time M
  obtain ⟨L, key, unit⟩ := exists_address s
  simp only [e] at key unit
  obtain ⟨l, rfl⟩ : IsUnit L := (isUnit_iff_isUnit_det _).2 <| isUnit_of_residue fun m _ => by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 (unit m fun _ => h.smul_mem S _)
  obtain ⟨g, eg⟩ : ∃ g : GL (Fin n) ℝ, g.1 = U.g c := ⟨.mkOfDetNeZero _ s.det_ne_zero, rfl⟩
  have int (t : Fin n → ℤ) : (join g l).1 *ᵥ rat (fun i => t i) = address (U.g c) l t := by
    ext <;> simp [address_apply, Chain.join, joinGL, mulVec, dotProduct, Prod.fst_sum, Prod.snd_sum, eg]
  have mem (t) : (join g l).1 *ᵥ rat t ∈ c.fwd.stab r := by
    rw [pi_eq_sum_univ' t, map_sum, mulVec_sum]
    refine sum_mem fun j _ => ?_
    have := h.smul_mem S (t j) (h.smul_mem S M (key (Pi.single j 1)))
    rw [smul_inv_smul₀ (NeZero.ne _), ← int, ← mulVec_smul, ← map_smul] at this
    convert this using 4
    ext; simp [Pi.single_apply]
  have inj {x y} (a : x ∈ c.fwd.stab r) (b : y ∈ c.fwd.stab r) (e : real x = real y) : x = y := sub_eq_zero.1 (h.eq_zero S (sub_mem a b) (by simp [e]))
  have mem' (t) : (join g l * ratGL U.frame).1 *ᵥ rat t ∈ c.fwd.stab r := by rw [Units.val_mul, ← mulVec_mulVec, rationalGL_mulVec]; exact mem _
  refine ⟨r, S, join g l * ratGL U.frame, mem_linearGL.2 fun a => ?_, fun x => ⟨fun m => ?_, fun ⟨t, e⟩ => e ▸ mem' t⟩⟩
  · have re : realGL (join g l * ratGL U.frame * multGL n a) = realGL (multGL n a * (join g l * ratGL U.frame)) := by
      have := Chart.commute_g dv f s.mem a
      rw [← eg] at this
      simp only [map_mul, multGL_eq, realGL_rationalGL, Units.ext_iff, Units.val_mul, val_map_unitsMulGL]; exact this
    generalize join g l * ratGL U.frame = G at mem' re
    obtain ⟨D, z, i⟩ := (divisible_ne_zero.and (eventually_isIntegral a.1)).exists
    have same (t : Fin n → ℚ) : (G * multGL n a).1 *ᵥ rat t = (multGL n a * G).1 *ᵥ rat t := by
      refine inj ?_ ?_ (by simp only [real_mulVec, realMap_apply]; exact congr(WithLp.toLp 2 ($(re).1 *ᵥ _))) <;> rw [Units.val_mul, ← mulVec_mulVec]
      · rw [multGL_mulVec_rat]; exact mem' _
      have : (D : ℚ)⁻¹ • multIn n 𝔸 (D * a.1) *ᵥ _ ∈ _ := h.smul_mem S (D : ℚ)⁻¹ (e.le (f.int_mem_group M h.z ⟨_, i⟩ (e.ge (mem' t))))
      rwa [← smul_mulVec, ← map_smul, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by simpa), ← val_multGL] at this
    refine Units.ext (ext_of_mulVec_single fun j => ?_)
    convert same (Pi.single j 1) <;> ext : 1 <;> simp [Pi.single_apply]
  obtain ⟨D, z, i⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
  have v := h.smul_mem S D m
  rw [← vec_real_finite x, ← WithLp.toLp_ofLp _ (real x), smul_vec, ← e] at v
  obtain ⟨t, ht⟩ := (mem_reals_enter s).1 ⟨_, one_le_lattice (NeZero.ne _) (by simpa [z] using 𝔸.smul_mem_lattice D i), v⟩
  refine ⟨U.frame⁻¹.1 *ᵥ ((D : ℚ)⁻¹ • (M : ℚ)⁻¹ • fun i => (t i : ℚ)), inj (mem' _) m ?_⟩
  rw [Units.val_mul, ← mulVec_mulVec, rationalGL_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec, map_smul, map_smul, mulVec_smul, mulVec_smul, int, address_apply,
    smul_vec, smul_vec, real_vec]
  simp only [Rat.cast_inv, Rat.cast_natCast] at ht ⊢
  rw [ht, inv_smul_smul₀ (by simpa)]

theorem exists_isBall {G} (m : G ∈ linearGL n) : ∃ A ∈ linearGL n, ∃ t ∈ (A • c).times N.mod, IsBall G ((A • c).ball N t) := by
  obtain ⟨r, S, G₀, m₀, e⟩ := h.exists_lattice dv f s
  obtain ⟨g, δ, _, ⟨l, rfl⟩, eG⟩ := exists_joinGL_mul G
  have k := c.carries_smul (G * G₀⁻¹)
  have S' : ((G * G₀⁻¹) • c).Atomic r := k.atomic.2 S
  refine ⟨_, mul_mem m (inv_mem m₀), _, S'.time_mem N.mod, δ⁻¹, g, l, by simp [eG, Chain.join], ?_⟩
  have p := proper_mk g.det_ne_zero
  rw [ball_of_sharp _ _ (by simpa using h.z), Chain.atoms, S'.group_time N.mod, ← ((Datum.isSharp_ball _ p).2 ⟨rfl, rfl⟩).sharp_points, Datum.points_ball _ p]
  refine congrArg _ (image_lattice fun x => ?_)
  refine (k.symm.mem_stab_iff (s := r)).symm.trans ((e _).trans ?_)
  rw [(mulVec_surjective_iff_isUnit.2 δ.isUnit).exists (p := fun t => (join g l).1 *ᵥ rat t = x)]
  refine exists_congr fun t => ?_
  rw [← (mulEquiv (G * G₀⁻¹)).injective.eq_iff]
  change (G * G₀⁻¹).1 *ᵥ _ = (G * G₀⁻¹).1 *ᵥ _ ↔ _
  rw [← rationalGL_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Units.mul_inv, one_mulVec, ← Units.val_mul, inv_mul_cancel_right, eG]; rfl

end Grand.Label.Horizontal
