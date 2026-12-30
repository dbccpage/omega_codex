import Gln.GaussianModel.AllRanks.Ample.Balls
noncomputable section
namespace Grand.Ample.Inner
open Tube Entry Matrix 𝔸
variable {n j : ℕ} {N N' : Window}

theorem tsum_comp_hom {G H : Type} [AddCommGroup G] [AddCommGroup H] (π : G →+ H) (s : Function.Surjective π) [Finite π.ker] (g : H → ℝ) :
    ∑' a, g (π a) = Nat.card π.ker * ∑' b, g b := by
  have := Fintype.ofFinite π.ker
  choose σ hσ using s
  let e : π.ker × H ≃ G := ⟨fun p => p.1 + σ p.2, fun a => (⟨a - σ (π a), by simp [hσ]⟩, π a),
    fun p => by simp [hσ, AddMonoidHom.mem_ker.1 p.1.2], fun a => by simp⟩
  rw [← e.tsum_eq, tsum_congr (g := fun p => g p.2) fun p => by simp [e, hσ, AddMonoidHom.mem_ker.1 p.1.2]]
  by_cases h : Summable g
  · have := (summable_prod_of_nonneg (f := fun p : π.ker × H => |g p.2|) fun _ => abs_nonneg _).2 ⟨fun _ => h.abs, .of_finite⟩
    rw [this.of_abs.tsum_prod]; simp only [tsum_const, nsmul_eq_mul]
  · rw [tsum_eq_zero_of_not_summable h, tsum_eq_zero_of_not_summable fun k => h (k.prod_factor 0), mul_zero]

structure Finer (N N' : Window) : Prop where
  den : N'.den = N.den
  mod : N.mod ∣ N'.mod

namespace Finer
variable (h : Finer N N') (f : FramedBall n N' j)
include h in
theorem size : N.size ∣ N'.size := by rw [← N.den_mul_mod, ← N'.den_mul_mod, h.den]; exact mul_dvd_mul_left _ h.mod

def cast : ZMod N'.size →+* ZMod N.size := ZMod.castHom h.size _

def cell : N'.Cell n →+ N.Cell n := h.cast.toAddMonoidHom.compLeft _

theorem cell_apply (a : N'.Cell n) (k) : h.cell a k = h.cast (a k) := rfl

theorem cast_residue (y) : h.cast (N'.residue y) = N.residue y := by
  obtain ⟨m, e⟩ := ZMod.intCast_surjective (N'.residue y)
  obtain ⟨x, hx, k⟩ := mem_multiples.1 ((N'.residue_eq_zero (y := y - m)).1 (by simp [e]))
  obtain ⟨d, hd⟩ := h.size
  have := (N.residue_eq_zero (y := y - m)).2 (mem_multiples.2 ⟨d • x, nsmul_mem hx d, by rw [← k, hd, Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℚ d]⟩)
  rw [map_sub, sub_eq_zero] at this
  rw [this, ← e, map_intCast, map_intCast]

theorem inCell {y} {a : N'.Cell n} (k : N'.InCell y a) : N.InCell y (h.cell a) := by
  choose v hv e using fun i => mem_multiples.1 (mem_lattice.1 (Window.exists_inCell.1 ⟨a, k⟩) i)
  obtain rfl : (N'.den : ℚ)⁻¹ • v = y := funext e
  rw [k.unique (Window.inCell_residue fun i => ⟨v i, hv i⟩), h.den]
  convert Window.inCell_residue (N := N) fun i => ⟨v i, hv i⟩
  exact h.cast_residue _

def frame : FramedBall n N j := ⟨f.toBallForms, f.tors.map h.cell, f.cell.map h.cast⟩

def atom : f.Atom →+ (h.frame f).Atom := .prodMap (.id _) (h.cell.addSubgroupMap f.tors)

theorem atom_surjective : Function.Surjective (h.atom f) := Function.surjective_id.prodMap (h.cell.addSubgroupMap_surjective f.tors)

theorem coord_atom (a) : (h.frame f).coord (h.atom f a) = f.coord a := by ext; simp only [FramedBall.coord_apply, h.den]; rfl

theorem addr_atom (a) : (h.frame f).addr (h.atom f a) = ((f.addr a).1, h.cell (f.addr a).2) := by
  refine Prod.ext (congrArg f.pos (h.coord_atom f a)) ?_
  simp only [FramedBall.addr_snd, map_add]; congr 1; ext k
  simp only [cell_apply, mulVec, dotProduct, map_sum, map_mul, map_intCast]; rfl

def order (T : AddSubgroup (N'.Cell n)) : ℝ := Nat.card {a // a ∈ T ∧ h.cell a = 0}

theorem one_le_order (T : AddSubgroup (N'.Cell n)) : 1 ≤ h.order T := Nat.one_le_cast.2 (Nat.card_pos_iff.2 ⟨⟨0, by simp⟩, inferInstance⟩)

theorem order_le (T : AddSubgroup (N'.Cell n)) : h.order T ≤ N'.size ^ n := (Nat.cast_le.2 (Finite.card_subtype_le _)).trans (by simp)

theorem theta (F : N.Point n → ℝ → ℝ) : f.ball.theta (fun x => F (x.1, h.cell x.2)) = h.order f.tors * (h.frame f).ball.theta F := by
  let e : (h.atom f).ker ≃ {a // a ∈ f.tors ∧ h.cell a = 0} := ⟨fun a => ⟨a.1.2, a.1.2.2, congrArg (·.2.1) (AddMonoidHom.mem_ker.1 a.2)⟩,
    fun a => ⟨(0, ⟨a, a.2.1⟩), Prod.ext rfl (Subtype.ext a.2.2)⟩, fun a => Subtype.ext (Prod.ext (congrArg (·.1) (AddMonoidHom.mem_ker.1 a.2)).symm rfl), fun _ => rfl⟩
  have := Finite.of_equiv _ e.symm
  rw [order, ← Nat.card_congr e, AtomicBall.theta_ball (h.frame f), ← tsum_comp_hom _ (h.atom_surjective f)]
  simp only [addr_atom, coord_atom]; rfl

variable {c : Chain n} {t r : ℝ}
theorem speed (m : t ∈ c.times N'.mod) : c.speed N'.mod N.mod t = h.order (c.ball N' t).tors := by
  rw [c.speed_eq_card N' N.mod m h.mod]
  exact congrArg _ (Nat.card_congr (.subtypeEquivRight fun a => and_congr_right' (Window.inCell_zero.symm.trans
    ⟨(h.inCell (Window.inCell_lift a)).unique, fun e => e ▸ h.inCell (Window.inCell_lift a)⟩)))

theorem exists_frame (m : t ∈ c.times N'.mod) :
    ∃ j, ∃ f : FramedBall n N' j, f.ball = c.ball N' t ∧ (h.frame f).ball = c.ball N (c.modulusChangeTime N'.mod N.mod t) := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · obtain ⟨j, f, e⟩ := (c.ball N' t).exists_frame
    have k : (h.frame f).ball.IsSharp := show f.ball.IsSharp from e ▸ isSharp_of_z s N' t
    have p : f.addr.range = N'.image (c.group N'.mod t) := (congrArg AtomicBall.points e).trans (c.points_ball N' s m)
    refine ⟨j, f, e, ?_⟩
    rw [c.ball_of_sharp N s, ← k.sharp_points, Chain.atoms, c.group_timeChange _ _ m]
    refine congrArg _ (AddSubgroup.ext fun x => ⟨?_, fun ⟨y, a, b⟩ => ?_⟩)
    · rintro ⟨a, rfl⟩
      obtain ⟨a, rfl⟩ := h.atom_surjective f a
      obtain ⟨y, u, v⟩ := p.le ⟨a, rfl⟩
      exact (h.addr_atom f a).symm ▸ ⟨y, h.inCell u, v⟩
    obtain ⟨u, hu⟩ := Window.exists_inCell.2 (h.den ▸ Window.exists_inCell.1 ⟨_, a⟩ : y ∈ lattice _ (N'.den : ℚ)⁻¹)
    obtain ⟨v, hv⟩ := p.ge (x := (x.1, u)) ⟨y, hu, b⟩
    exact ⟨h.atom f v, (h.addr_atom f v).trans (by rw [hv, (h.inCell hu).unique a])⟩
  obtain ⟨j, b, k⟩ := c.exists_isBlurred s
  refine ⟨j, _, (k.ball_eq N' t).symm, ?_⟩
  rw [c.timeChange_eq_of_z_pos _ _ s, k.ball_eq]
  exact congrArg _ (FramedBall.ext rfl rfl rfl (AddSubgroup.map_bot _) (Matrix.ext fun _ _ => h.cast_residue _))

include h in
theorem moderate_iff (m : t ∈ c.times N'.mod) (hr : 0 < r) : Moderate r (c.ball N (c.modulusChangeTime N'.mod N.mod t)) ↔ Moderate r (c.ball N' t) := by
  obtain ⟨j, f, a, b⟩ := h.exists_frame m
  rw [← a, ← b, moderate_ball _ hr, moderate_ball _ hr, (h.atom_surjective f).forall]
  simp only [len, addr_atom, coord_atom]; rfl

def datum (d : Datum n N') : Datum n N := ⟨d.tors.map h.cell, d.cell.map h.cast⟩

theorem datum_turn (d : Datum n N') (γ) : h.datum (d.turn γ) = (h.datum d).turn γ :=
  Datum.ext rfl (by ext; simp [datum, Datum.turn, Matrix.mul_apply])

theorem datum_congr {d d' : Datum n N'} (e : d'.atoms = d.atoms) : (h.datum d').atoms = (h.datum d).atoms :=
  have ⟨a, b⟩ := Datum.atoms_eq_iff.1 e
  Datum.atoms_eq_iff.2 ⟨congrArg (AddSubgroup.map h.cell) a, fun k => ⟨_, b k, funext fun _ => map_sub h.cast ..⟩⟩
end Finer
end Grand.Ample.Inner
