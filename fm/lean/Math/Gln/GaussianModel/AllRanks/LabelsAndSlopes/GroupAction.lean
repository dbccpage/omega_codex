import Gln.GaussianModel.AllRanks.LabelsAndSlopes.ConvexDivisors
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.LatticesOverField

namespace Grand.Label

open Matrix Set Tube Limit 𝔸

variable {n : ℕ} {P 𝕜 : Type} [RCLike 𝕜] {N : Window} {U U' : Chart n N} {c : Chain n} {g : GL (Fin n) ℝ} {k : GL (Fin n) Zhat} {R : ℝ}

theorem join_inv_smul (g k) (c : Chain n) : Chain.join g⁻¹ k⁻¹ • Chain.join (n := n) g k • c = c := by
  rw [show Chain.join g⁻¹ k⁻¹ = (Chain.join g k)⁻¹ from Units.ext rfl, inv_smul_smul]

variable (U U' g k c) in
structure Moves : Prop where
  clean : U.datum.Clean
  sharp : U.IsSharp c
  sharp' : U'.IsSharp (Chain.join g k • c)
  ball : U'.ball (Chain.join g k • c) = (U.ball c).act g (.map N.residue k)

variable (U U' g k c) in
noncomputable def share : ℝ := U'.ω ((U.ball c).act g (.map N.residue k))

theorem heightLE_moved (s : U.IsSharp c) (h : (Coord.mk g.1 0 0).HeightLE R) : (Coord.mk (g.1 * U.g c) 0 0).HeightLE (R * (2 * U.height)) :=
  heightLE_mul h (Box.heightLE s.point_mem)

theorem heightLE_act (cl : U.datum.Clean) (s : U.IsSharp c) (h : (Coord.mk g.1 0 0).HeightLE R) (k) : ((U.ball c).act g k).HeightLE (R * (2 * U.height)) := by
  obtain ⟨u, e⟩ := exists_act_eq cl s g k
  exact e ▸ (Datum.heightLE_ball _ (heightLE_moved s h).proper).2 ⟨1, by simpa using heightLE_moved s h⟩

theorem moves_of_share (cl : U.datum.Clean) (s : U.IsSharp c) (ne : share U U' c g k ≠ 0) : Moves U U' c g k := by
  have e := c.smul_ball N g k (U.enter c - c.G ((Chain.join g k)⁻¹ • Chain.origin n))
  rw [sub_add_cancel, s.meets_enter.ball] at e
  obtain ⟨x, m⟩ := Chart.exists_meets (U := U') ((c.mem_times_smul N.mod g k).2 (by rw [sub_add_cancel]; exact s.meets_enter.time)) (by rw [e]; exact ne)
  have s' : U'.IsSharp (Chain.join g k • c) := ⟨m.patch, by simpa using s.z_eq⟩
  exact ⟨cl, s, s', by rw [Chart.ball, ← (s'.meets_iff.1 m).2, ← m.ball, e]; rfl⟩

namespace Moves

variable (h : Moves U U' c g k)
include h

theorem clean' : U'.datum.Clean := by
  obtain ⟨u, e⟩ := exists_act_eq h.clean h.sharp g (.map N.residue k)
  obtain ⟨γ, -, e⟩ := (Datum.ball_eq_iff (heightLE_moved h.sharp (exists_heightLE_mk g).choose_spec).proper h.sharp'.proper).1 (h.ball.trans e).symm
  rw [Datum.eq_of_atoms rfl e]
  exact Datum.clean_clean (u * .map (Int.castRingHom _) γ)

theorem symm : Moves U' U (Chain.join g k • c) g⁻¹ k⁻¹ := by
  refine ⟨h.clean', h.sharp', by rw [join_inv_smul]; exact h.sharp, ?_⟩
  obtain ⟨u, e⟩ := h.clean.exists_eq
  rw [join_inv_smul, h.ball, Chart.ball, e, Chart.point, act_clean h.sharp.det_ne_zero,
    act_clean (det_mul g.1 (U.g c) ▸ mul_ne_zero g.det_ne_zero h.sharp.det_ne_zero), map_inv, inv_mul_cancel_left, Units.inv_mul_cancel_left]

theorem le : U'.enter (Chain.join g k • c) ≤ U.enter c - c.G ((Chain.join g k)⁻¹ • Chain.origin n) ∧
    U.leave c - c.G ((Chain.join g k)⁻¹ • Chain.origin n) ≤ U'.leave (Chain.join g k • c) :=
  (Ico_subset_Ico_iff (sub_lt_sub_right h.sharp.enter_lt _)).1 fun t ht =>
    have a := h.sharp.meets (add_mem_Ico_iff_left.2 ht)
    h.sharp'.mem_Ico ((c.mem_times_smul N.mod g k).2 a.time) (by rw [c.smul_ball N g k, a.ball, h.ball]; rfl)

theorem times : U'.enter (Chain.join g k • c) = U.enter c - c.G ((Chain.join g k)⁻¹ • Chain.origin n) ∧
    U'.leave (Chain.join g k • c) = U.leave c - c.G ((Chain.join g k)⁻¹ • Chain.origin n) := by
  obtain ⟨a, b⟩ := h.le
  obtain ⟨a', b'⟩ := h.symm.le
  rw [join_inv_smul] at a' b'
  constructor <;> linarith

theorem share_eq : share U U' c g k = U'.box.ω (U'.point (Chain.join g k • c)) := by
  rw [share, ← h.ball, ← h.sharp'.meets_enter.ω_eq, h.sharp'.meets_enter.ball]; rfl

theorem share_mul : share U' U (Chain.join g k • c) g⁻¹ k⁻¹ * U'.time (Chain.join g k • c) = share U U' c g k * U.time c := by
  rw [h.share_eq, h.symm.share_eq, join_inv_smul, h.sharp.time_eq, h.sharp'.time_eq, h.times.1, h.times.2]; ring

theorem shows {G} (s : U.Shows G (U.g c)) : U'.Shows (Chain.join g k * G) (U'.g (Chain.join g k • c)) :=
  (shows_iff h.sharp').2 (h.ball ▸ ((shows_iff h.sharp).1 s).act g k)

end Moves

variable [HasField n] [Setting n P]

variable (P U U' g k) in
theorem exists_share : ∃ w : P → ℝ, U.IsLabel w ∧ (U.datum.Clean → ∀ p, U.IsSharp (chain p) → w p = share U U' (chain p) g k) := by
  classical
  by_cases cl : U.datum.Clean
  swap; · exact ⟨_, U.isLabel_point (F := fun _ => (0 : ℝ)) contDiff_const, fun a => (cl a).elim⟩
  obtain ⟨u, e⟩ := cl.exists_eq
  obtain ⟨R, r⟩ := exists_heightLE_mk g
  refine ⟨_, U.isLabel_point (F := fun x => ∑ γ ∈ turns n (R * (2 * U.height) * (2 * U'.height)),
    if ((Datum.clean (.map N.residue k * u)).turn γ).atoms = U'.datum.atoms then U'.box.ω (.mk (g.1 * x.g * ofInt γ.1) 0 0) else 0) (.sum fun γ _ => ?_), fun _ p s => ?_⟩
  · split_ifs
    · exact (contDiff_infty.1 U'.box.smooth 2).comp
        (Chart.sharpLinear ∘ₗ LinearMap.mulRight ℝ (ofInt γ.1) ∘ₗ LinearMap.mulLeft ℝ g.1 ∘ₗ Chart.gLinear).toContinuousLinearMap.contDiff
    · exact contDiff_const
  have l := heightLE_moved s r
  rw [share, Chart.ball, e, Chart.point, act_clean s.det_ne_zero, Chart.ω, Datum.ball, Datum.sum_ball]
  simp only [Datum.frame_datum, Datum.frame_forms, l.proper.coords_forms, Coord.g_mk, ← act_mk]
  refine (finsum_eq_sum_of_support_subset _ fun γ z => ?_).symm
  exact mem_turns l.1 (Box.heightLE (Box.mem_of_ne _ (l.act γ) (ite_ne_right_iff.1 z).2)).1

variable (U) in
noncomputable def degree (D : P → 𝕜) : ℂ := num (cls (z : P → ℝ) * cls D * (cls (first P U) * cls (last P U)) ^ (frank n - 1))

theorem degree_smul {A : linearGL n} (eA : A.1 = Chain.join g k) {D D' : P → 𝕜} (t : Tame D) (t' : Tame D') (e : ∀ p, z p = 0 → D' (A • p) = D p)
    (h : ∀ p, z p = 0 → D p ≠ 0 → Moves U U' (chain p) g k) : degree U D = ((absDet A.1 ^ frank n)⁻¹ : ℝ) * degree U' D' := by
  have sym := isSymmetry_smul (P := P) A
  have ch (p : P) : chain (A • p) = Chain.join g k • chain p := eA ▸ chain_smul A p
  have same {u u' : P → ℝ} (tu : Tame u) (tu' : Tame u')
      (e : ∀ p, Moves U U' (chain p) g k → u' (A • p) = u p - (chain p).G ((Chain.join g k)⁻¹ • Chain.origin n)) :=
    ((livesOn_z.mul_cls D).congr (sym.tame tu') (tu.sub (tame_G _)) fun p hp => e p (h p hp.1 hp.2)).trans
      (congrArg _ (show _ = cls u by rw [cls_sub tu (tame_G _), cls_G, sub_zero]))
  rw [degree, degree, ← num_pull]
  simp only [map_mul, map_pow, pull_cls, z_smul]
  rw [livesOn_z.congr (sym.tame t') t e]
  refine congrArg _ (mul_pow_congr ?_ _)
  have a := same (tame_first P U) (tame_first P U') fun p h => by
    rw [first_eq h.clean' _ (show U'.IsSharp _ from ch p ▸ h.sharp'), first_eq h.clean p h.sharp, ch, h.times.1]
  have b := same (tame_last P U) (tame_last P U') fun p h => by
    rw [last_eq _ (show U'.IsSharp _ from ch p ▸ h.sharp'), last_eq p h.sharp, ch, h.times.2]
  linear_combination -cls (last P U) * a - (cls fun p => first P U' (A • p)) * b

end Grand.Label
