import Gln.GaussianModel.AllRanks.Chain.GroupAction

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n j : ℕ} (c : Chain n) {t : ℝ} {x : Fin n → 𝔸} (N : Window) (M : ℕ) [NeZero M]

theorem smul_G (h : GL (Fin n) 𝔸) (φ) :
    (h • c).G φ = c.G (h⁻¹ • φ) - φ 0 * c.G (h⁻¹ • origin n) - (∫ x, φ x) * c.G (h⁻¹ • Test.mirror (origin n)) := by
  have := (c.carries_smul h).G_eq (φ := φ - (∫ x, φ x) • Test.mirror (origin n)) (by rw [← Test.mirror_apply_zero, map_sub, map_smul]; simp)
  simp [smul_sub, smul_comm h⁻¹, integral_origin c.dim_ne_zero] at this; linarith

theorem smul_val (h : GL (Fin n) 𝔸) (φ : Exponent n) : (h • c).val φ = c.val (h⁻¹ • φ) := by simp [smul_G]

@[simp] theorem smul_anomaly (h : GL (Fin n) 𝔸) (k) : (h • c).anomaly k = c.anomaly k := by
  obtain rfl | z := eq_or_ne k 0
  · simp [anomaly, shrink]
  have i := integral_origin c.dim_ne_zero
  have e : h⁻¹ • shrink k (origin n) = shrink k (h⁻¹ • origin n) := by ext; simp only [Test.act_apply, shrink_apply z, mulVec_smul]
  rw [anomaly, (c.carries_smul h).G_eq ((integral_shrink z _).trans i), e, c.G_shrink_of_integral z (integral_act_eq_zero _ i)]; simp [shrink_apply z]

@[simp] theorem smul_z (h : GL (Fin n) 𝔸) : (h • c).z = c.z := by simp [z]
@[simp] theorem smul_fibreWeight (h : GL (Fin n) 𝔸) (p) : (h • c).zp p = c.zp p := by simp [zp]

def join (g : GL (Fin n) ℝ) (k : GL (Fin n) Zhat) : GL (Fin n) 𝔸 := joinGL g (GeneralLinearGroup.map Zhat.subtype k)

section

variable {N} (g : GL (Fin n) ℝ) (k : GL (Fin n) (ZMod N.size))

def movePoint : N.Point n →+ N.Point n := .mk' (fun x => (WithLp.toLp 2 (g.1 *ᵥ x.1), k.1 *ᵥ x.2)) fun _ _ => by simp [mulVec_add]

theorem movePoint_inv (x) : movePoint g⁻¹ k⁻¹ (movePoint g k x) = x := by
  simp only [movePoint, AddMonoidHom.mk'_apply, mulVec_mulVec, Units.inv_mul, one_mulVec]

theorem sharp_act {B : AtomicBall n N} (h : B.IsSharp) : (B.act g k).IsSharp ∧ (B.act g k).points = B.points.map (movePoint g k) := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  refine ⟨⟨h.1, show g.1 * f.q' * g.1ᵀ = 0 by simp [((AtomicBall.isSharp_ball f).1 h).2]⟩, ?_⟩
  have e (a : f.Atom) : (f.act g k).addr (a.1, ⟨_, a.2, a.2.2, rfl⟩) = movePoint g k (f.addr a) :=
    Prod.ext (congrArg (WithLp.toLp 2) (mulVec_mulVec (f.coord a) g.1 f.g).symm) <|
      show (k.1 * f.cell) *ᵥ _ + k.1 *ᵥ a.2.1 = k.1 *ᵥ (f.cell *ᵥ _ + _) by rw [mulVec_add, mulVec_mulVec]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨⟨t, _, a, m, rfl⟩, rfl⟩; exact ⟨_, ⟨_, rfl⟩, (e (t, ⟨a, m⟩)).symm⟩
  · rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, e a⟩

theorem act_zero_ball : (0 : AtomicBall n N).act g k = 0 :=
  congrArg FramedBall.ball (FramedBall.ext (Subsingleton.elim _ _) rfl (show g.1 * 0 * g.1ᵀ = 0 by simp) (AddSubgroup.map_bot _) (Subsingleton.elim _ _))

theorem sharp_map (L : AddSubgroup (N.Point n)) : AtomicBall.sharp (L.map (movePoint g k)) = (AtomicBall.sharp L).act g k := by
  by_cases h : ∃ B : AtomicBall n N, B.IsSharp ∧ B.points = L
  · obtain ⟨B, s, rfl⟩ := h
    rw [← (sharp_act g k s).2, (sharp_act g k s).1.sharp_points, s.sharp_points]
  rw [AtomicBall.sharp, AtomicBall.sharp, dite_eq_right h, act_zero_ball, dite_eq_right]
  exact fun ⟨B, s, e⟩ => h ⟨_, (sharp_act g⁻¹ k⁻¹ s).1, by rw [(sharp_act _ _ s).2, e]; ext; simp only [AddSubgroup.mem_map, exists_exists_and_eq_and, movePoint_inv, exists_eq_right]⟩

end

variable (g : GL (Fin n) ℝ) (k : GL (Fin n) Zhat)

theorem join_mulVec (u y) : (join g k).1 *ᵥ vec u y = vec (WithLp.toLp 2 (g.1 *ᵥ u)) (k.1.map Zhat.subtype *ᵥ y) := mulVec_vec _ u y

omit [NeZero M] in
theorem preimage_join : ((join g k).1 *ᵥ ·) ⁻¹' zeroAtom n M = zeroAtom n M := Set.ext fun x => by
  have z {R : Type} [CommRing R] (g : GL (Fin n) R) {v} : g.1 *ᵥ v = 0 ↔ v = 0 := (mulVec_injective_of_isUnit g.isUnit).eq_iff' (mulVec_zero _)
  rw [mem_preimage, ← vec_real_finite x, join_mulVec]
  exact or_congr (and_congr ((WithLp.toLp_eq_zero 2).trans ((z g).trans (WithLp.ofLp_eq_zero 2))) (integralGL_mem_iff ⟨k, rfl⟩)) (z (GeneralLinearGroup.map Zhat.subtype k))

theorem mem_times_smul : t ∈ (join g k • c).times M ↔ t + c.G ((join g k)⁻¹ • origin n) ∈ c.times M := (c.carries_smul _).mem_times (preimage_join M g k)

theorem smul_mass (t φ) : (join g k • c).mass M t φ = c.mass M (t + c.G ((join g k)⁻¹ • origin n)) ((join g k)⁻¹ • φ) :=
  (c.carries_smul _).mass_eq (preimage_join M g k) t φ

theorem mem_group_smul : (join g k).1 *ᵥ x ∈ (join g k • c).group M t ↔ x ∈ c.group M (t + c.G ((join g k)⁻¹ • origin n)) :=
  (c.carries_smul _).mem_group (preimage_join M g k)

theorem SmoothedBallAction.act_flow (b : BlurredBall n j) (a) : (b.act g k).flow a = (b.flow a).act g k :=
  BlurredBall.ext rfl rfl (by simp [BlurredBall.flow, BlurredBall.act, BallForms.flow, BallForms.act]) rfl

variable {c} in
theorem IsSmoothedChain.of_measure {b : BlurredBall n j} (p : 0 < c.z) (e : ∀ t, (b.flow (t / c.z)).measure = c.measure 1 t) : c.IsSmoothedChain b := by
  obtain ⟨_, b', h⟩ := c.exists_isBlurred p
  simp only [h.measure_eq] at e
  obtain ⟨ρ, h⟩ := h.2
  exact ⟨p, ρ, ⟨p, (SmoothedBallAction.exists_atom_eq (b := b) (b' := b') (by simpa using e 0)).1 ▸ h.ne_zero, h.mono, h.lower, by simpa only [e] using h.upto_sub, h.carried⟩, h.tendsto⟩

variable {c} in
theorem IsSmoothedChain.smul {b : BlurredBall n j} (h : c.IsSmoothedChain b) :
    (join g k • c).IsSmoothedChain ((b.flow (c.G ((join g k)⁻¹ • origin n) / c.z)).act g k) := .of_measure (by simpa using h.1) fun t => by
  rw [SmoothedBallAction.map_measure_eq (b := b.flow (c.G ((join g k)⁻¹ • origin n) / c.z)) (b' := (b.flow (c.G ((join g k)⁻¹ • origin n) / c.z)).act g k)
    (join g k) (.refl _) rfl (fun _ => rfl) (fun _ => (mulVec_mulVec _ g.1 b.g).symm)
    (fun t => (congrArg (· *ᵥ ratToFinite t) (Matrix.map_mul (L := k.1) (M := b.gf) (f := Zhat.subtype))).trans (mulVec_mulVec ..).symm), smul_z, SmoothedBallAction.flow_flow, ← add_div, ← h.measure_eq 1]
  exact (Integrates.map_mulVec (c.integrable _ _) _).ext (integrable _ _ _) fun φ => (integral_map_mulVec _ φ).trans (c.smul_mass 1 g k t φ).symm

variable {N} in
theorem inCell_mulVec {y a} (h : N.InCell y a) (A : Matrix (Fin n) (Fin n) Zhat) : N.InCell (A.map Zhat.subtype *ᵥ y) (A.map N.residue *ᵥ a) := by
  refine .of_sub (y := A.map Zhat.subtype *ᵥ N.lift a) ?_ (by rw [← mulVec_sub]; exact integral_mulVec_mem A h)
  convert N.inCell_residue (A *ᵥ fun i => (a i).val) using 1
  · ext i; simp [Window.lift, Test.cellPoint, mulVec, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_left_comm, -ZMod.natCast_val]
  · ext i; simp only [mulVec, dotProduct, map_sum, map_mul, map_natCast, ZMod.natCast_zmod_val, Matrix.map_apply]

theorem smul_atoms (t) : (join g k • c).atoms N t = (c.atoms N (t + c.G ((join g k)⁻¹ • origin n))).map (movePoint g (GeneralLinearGroup.map N.residue k)) := by
  refine le_antisymm ?_ ?_
  · rintro x ⟨y, i, m⟩
    refine ⟨movePoint g⁻¹ (GeneralLinearGroup.map N.residue k)⁻¹ x, ⟨_, inCell_mulVec i k⁻¹.1, ?_⟩, movePoint_inv g⁻¹ _⁻¹ x⟩
    rw [← c.mem_group_smul]
    exact mem_of_eq_of_mem ((congrArg _ (join_mulVec g⁻¹ k⁻¹ x.1 y).symm).trans (inv_mulVec_mulVec (join g k)⁻¹ _)) m
  rintro _ ⟨x, ⟨y, i, m⟩, rfl⟩
  exact ⟨_, inCell_mulVec i k.1, mem_of_eq_of_mem (join_mulVec g k x.1 y).symm ((c.mem_group_smul _ g k).2 m)⟩

theorem smul_ball (t) :
    (join g k • c).ball N t = (c.ball N (t + c.G ((join g k)⁻¹ • origin n))).act g (GeneralLinearGroup.map N.residue k) := by
  obtain s | ⟨_, b, h⟩ := c.sharp_or_blurred
  · rw [c.ball_of_sharp N s.z_eq_zero, ball_of_sharp _ N (by simpa using s.z_eq_zero), smul_atoms, sharp_map]
  rw [h.ball_eq, (h.smul g k).ball_eq, SmoothedBallAction.act_flow, smul_z, SmoothedBallAction.flow_flow, ← add_div]
  exact congrArg FramedBall.ball (FramedBall.ext rfl rfl rfl (AddSubgroup.map_bot _).symm Matrix.map_mul)

theorem smul_total {F : AtomicBall n N → ℝ} (h : F 0 = 0) :
    (join g k • c).total N F = c.total N fun B => F (B.act g (GeneralLinearGroup.map N.residue k)) := by
  classical
  refine .trans ?_ (integral_add_right_eq_self _ (c.G ((join g k)⁻¹ • origin n)))
  simp [total, act_zero_ball, h, indicator_apply, mem_times_smul, smul_ball]

end Grand.Chain
