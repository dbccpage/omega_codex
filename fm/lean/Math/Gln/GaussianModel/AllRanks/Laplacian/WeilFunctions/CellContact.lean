import Gln.GaussianModel.AllRanks.Laplacian.WeilFunctions.ScaleLimits

noncomputable section
namespace Grand.Laplace
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology FunField Pointwise
open Maass (HaarGroup PPoint Profile)

variable {E : Type} [VField E] {G : HaarGroup} {F : FunField (lin E) G}

variable (F) in
structure Cell where
  T : Maass.Frame F.K G F.P
  (ψ α : Profile G)
  mem : T ∈ F.var.frames
  pos : 0 < α.mass
  width : T.width = ψ.mass + α.mass

namespace Cell
variable (c : Cell F) {c' : Cell F} {L : Lin} [Tensor L] {σ : PartialFieldEmb F.var.const L} {p q r : PPoint F.var.field L} {g : G} {K : Set G} {x : F.Space} {e τ : ℝ}

theorem le : c.α.mass ≤ c.T.width := by simp [c.width]

def sys : F.System := cell c.mem c.pos c.le

theorem sys_B : c.sys.B = c.T.K (c.α.about F.var.pt) := rfl
theorem unit_eq : c.sys.unit = c.T.unit * c.α.mass := cell_unit ..
theorem emb_N : F.emb c.sys.N = c.T.K 0 := F.emb_down (F.var.const_K_zero c.mem)

def poles : Set G := (tsupport c.α)⁻¹ * tsupport c.ψ

theorem isCompact_poles : IsCompact c.poles := c.α.hasCompactSupport.isCompact.inv.mul c.ψ.hasCompactSupport

theorem moves (a : q.Extends σ) (b : r.Extends σ) (n : exc (q (c.T.K (c.ψ.about F.var.pt))) (r c.sys.B) ≠ c.sys.unit) : ∃ g ∈ c.poles, F.var.Moves g q r := by
  contrapose! n
  have k (g g') (u : 0 < c.ψ g) (v : 0 < c.α g') := n _ (mul_mem_mul (inv_mem_inv.2 (subset_tsupport _ v.ne')) (subset_tsupport _ u.ne'))
  have := F.var.rk_inf_K (σ := σ) c.mem (y := (cond · q r)) (Bool.forall_bool.2 ⟨b, a⟩) (ψ := (cond · c.ψ c.α)) (by
    rintro (_ | _) (_ | _) ne g g' u v m
    exacts [ne rfl, k g' g v u fun ι _ A f => by simp [show q _ = r _ from m ι _ (F.field _), F.var.tr_tr _ _ f, mul_assoc, F.var.tr_one f], k g g' u v m, ne rfl])
  simp only [Fintype.univ_bool, Finset.inf_insert, Finset.inf_singleton, cond] at this
  rw [inf_eq_right.2 (inf_le_left.trans ((q.mono (F.field _) (F.field _) (c.T.K_le _)).trans_eq (a.eq (F.var.const_K_zero c.mem))))] at this
  simp [excess_eq_rank_sub_rank_inf₂, sys_B, this, q.rk_eq (F.field _), c.T.rk_K, c.width, unit_eq]

variable [F.Line]

def Covers (K : Set G) : Prop := ∀ g ∈ K, c.T.K (c.ψ.about 0) ≤ c.T.K (c.α.about (g • 0))

def VirtualPointIsTorsion (σ : PartialFieldEmb F.var.const L) (g : G) (p : PPoint F.var.field L) : Prop := ∀ (ι : Type) [Finite ι] (A : F.K.Sub ι), p A = σ (F.var.val (g • 0) A)

theorem const_at (g : G) {ι : Type} [Finite ι] (A : F.K.Sub ι) : F.var.const (F.var.val (g • 0) A) := F.var.const_val (F.rational_zero.smul g) (F.field A)

theorem exists_at (σ : PartialFieldEmb F.var.const L) (g : G) : ∃ p, VirtualPointIsTorsion σ g p ∧ p.Extends σ :=
  ⟨σ.toPPoint.comp (F.var.val (g • 0)) fun _ _ _ _ => const_at .., fun _ _ _ => rfl, F.var.const_le, fun c => congrArg (σ ·) (F.var.val_const _ c)⟩

theorem at_pole (b : p.Extends σ) (n : exc (σ (c.T.K (c.ψ.about 0))) (p c.sys.B) ≠ c.sys.unit) : ∃ g ∈ c.poles, VirtualPointIsTorsion σ g p := by
  obtain ⟨z, e, a⟩ := exists_at σ (1 : G)
  refine (c.moves a b (by rwa [e, F.var.val_K _ c.mem, one_smul])).imp fun g h => ⟨h.1, fun ι _ A => ?_⟩
  rw [h.2 ι A (F.field A), e, F.var.val_tr _ _ (F.field A), one_smul]

variable {c} in
theorem Covers.exc (v : c.Covers K) (m : g ∈ K) (a : VirtualPointIsTorsion σ g p) : exc (σ (c.T.K (c.ψ.about 0))) (p c.sys.B) = 0 := by
  rw [a, excess_eq_zero₂]
  exact σ.toPPoint.mono (by simpa [F.var.val_K _ c.mem] using const_at (1 : G) (c.T.K (c.ψ.about F.var.pt))) (const_at ..)
    ((v g m).trans_eq (F.var.val_K _ c.mem _).symm)

def top (e : ℝ) : 𝒪 E := sat (F.down (F.curve.KernelAtInfinity c.T e))

theorem emb_top (e) : F.emb (ran (c.top e : E)) = F.curve.KernelAtInfinity c.T e := by rw [top, ran_sat, F.emb_down (F.var.const_kernelAtInfty c.mem e)]
theorem top_le (e) : ran (c.top e : E) ≤ c.sys.N := (Emb.le_iff F.emb.toEmb).1 ((c.emb_top e).trans_le ((F.curve.kernelAtInfty_le c.mem.1 e).trans_eq c.emb_N.symm))

variable [NoncompactSpace G] [Divisible G]

def lattice (b : F.Rat) : 𝒪 E := sat ((F.point b).pt (c.T.K (c.ψ.about F.var.pt)))

theorem emb_lattice (b) : F.emb (ran (c.lattice b : E)) = c.T.K (c.ψ.about b.1) := by rw [lattice, ran_sat, emb_point, F.var.val_K _ c.mem]
theorem lattice_le (b) : ran (c.lattice b : E) ≤ c.sys.N := (Emb.le_iff F.emb.toEmb).1 ((c.emb_lattice b).trans_le ((c.T.K_le _).trans_eq c.emb_N.symm))
theorem const_K (b : F.Rat) : F.var.const (c.T.K (c.ψ.about b.1)) := c.emb_lattice b ▸ F.const_emb _

theorem point_const (b : F.Rat) {A : F.K.Sub Unit} (h : F.var.const A) : (F.point b).pt A = F.down A := by simp [VPoint.pt_const _ h, ValuedFieldHom.id]

theorem lattice_zero (b : F.Rat) : sat ((F.point b).pt (c.T.K (c.ψ.about 0))) = c.lattice 0 :=
  congrArg sat ((point_const b (c.const_K 0)).trans (by rw [← emb_lattice, down_emb, lattice, ran_sat]))

theorem onto (n : x ∉ (fun g => (F.point (F.tor g)).space) '' c.poles) : c.sys.OntoAt (c.lattice 0) x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  refine (c.sys.ontoAt_iff y).2 (by_contra fun h => n ?_)
  obtain ⟨g, m, a⟩ := c.at_pole y.extends (by rwa [← F.down_emb (ran _), emb_lattice] at h)
  exact ⟨g, m, ((y.space_eq_iff (F.point_hom _)).2 fun ι _ B => (a ι B).trans (by rw [emb_point]; exact (y.pt_const (const_at ..)).symm)).symm⟩

theorem onto_top (p : 0 ≤ e) (l : e ≤ c.ψ.mass) (n : x ≠ F.inf) : c.sys.OntoAt (c.top e) x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  have := Maass.Curve.Var.rk_inf_kernelAtInfty y.extends (mt VPoint.space_eq_inf.2 n) c.mem c.α p
  have r := congrArg rk (c.emb_top e)
  rw [Emb.rk_eq, F.curve.rk_kernelAtInfty c.mem.1 p, max_eq_left (by linarith [c.width, c.pos])] at r
  rw [max_eq_left (by linarith [c.width])] at this
  rw [System.ontoAt_iff, excess_eq_rank_sub_rank_inf₂, Emb.rk_eq, r, top, ran_sat, inf_comm, unit_eq]
  exact (congrArg _ this).trans (by ring)

def Deep (τ : ℝ) (b : F.Rat) (x : F.Space) (s : ℝ) : Prop := τ < c.sys.tail (c.lattice b) s x

theorem deep_iff {b s} : c.Deep τ b x s ↔ x.rksQuot s c.sys.B (c.lattice b) < (1 - τ) * c.sys.unit := by
  rw [Deep, System.tail, lt_sub_comm, div_lt_iff₀ c.sys.unit_pos]

theorem at_of_sum (h : F.var.IsSum p q r) (a : q.Extends σ) (n : ¬F.var.IsInfty q) (m : F.var.Moves g q r) : VirtualPointIsTorsion σ g p := by
  obtain ⟨z, e, -⟩ := exists_at σ g
  refine fun ι _ A => (h.cancel (.symm (Maass.Curve.Var.isSum_actual Line.base (F.rational_zero.smul g) fun ι _ Y f => ?_)) a n (F.field A)).trans (e ι A)
  exact ⟨(e ι Y).trans (a.eq (const_at ..)).symm, by rw [m ι Y f, F.var.tr_apply, Translates.smul_eq g, add_comm]⟩

theorem Covers.deep {t b x} (v : c'.Covers K) (m : g ∈ K) (a : VirtualPointIsTorsion σ g p) (e : q.Extends σ) (T : Tracks t b x q p) : ¬∀ i, ¬c'.Deep 2⁻¹ 0 (x i) (t i) := fun h => by
  have := T.le (A := c'.T.K (c'.ψ.about 0)) 1 fun i => by rw [lattice_zero, one_mul]; exact not_lt.1 (mt c'.deep_iff.2 (h i))
  rw [show q (c'.T.K (c'.ψ.about 0)) = σ (c'.T.K (c'.ψ.about 0)) from e.eq (c'.const_K 0), v.exc m a] at this
  linarith [c'.sys.unit_pos]

theorem tame (v : c'.Covers c.poles) (thin : c.α.mass ≤ c.ψ.mass) {Z : Set F.Space} (z : IsClosed Z) (n : F.inf ∉ Z) (τ0 : 0 < τ) :
    ∃ C ≥ 1, ∀ b, (F.point b).space ∈ Z → ∀ x, ∀ s ≥ 1, c.Deep τ b (F.shift b x) (C * s) → c'.Deep 2⁻¹ 0 x s := by
  by_contra! H
  choose b mem x t one big small using fun i : ℕ => H (i + 1) (by simp)
  obtain ⟨L, _, σ, p, q, r, e, sum, P, Q, R⟩ := exists_tracks one b x
  have u := c.sys.unit_pos
  obtain ⟨g, m, mv⟩ := c.moves e (sum.extends e).2 ((R.ge fun i => (c.deep_iff.1 (big i)).le).trans_lt (by nlinarith)).ne
  refine v.deep m (at_of_sum sum e (fun f => ?_) mv) e P small
  obtain ⟨C, l, C0⟩ := ((c.sys.eventually_tail_le (c.top_le _) z (fun _ h => c.onto_top c.pos.le thin (ne_of_mem_of_not_mem h n)) one_half_pos).and
    (eventually_ge_atTop 0)).exists
  have := Q.le (A := F.curve.KernelAtInfinity c.T c.α.mass) (B := c.sys.B) C fun i => by
    rw [point_const _ (F.var.const_kernelAtInfty c.mem _)]
    exact (le_div_iff₀ u).1 (sub_le_comm.1 ((c.sys.antitone_tail _ _ (le_mul_of_one_le_right C0 (one i))).trans (l _ (mem i))))
  rw [f _ c.sys.B (F.field _), sys_B, F.var.infty_K c.mem, excess_self₃] at this
  linarith

theorem ultra (v : c'.Covers (c.poles / c.poles)) :
    ∃ C ≥ 1, ∀ a x, ∀ s ≥ 1, c.Deep 2⁻¹ 0 x (C * s) → c.Deep 2⁻¹ 0 (F.shift a x) (C * s) → c'.Deep 2⁻¹ 0 (F.point a).space s := by
  by_contra! H
  choose b x t one big big' small using fun i : ℕ => H (i + 1) (by simp)
  obtain ⟨L, _, σ, p, q, r, e, sum, P, Q, R⟩ := exists_tracks one b x
  have k {x p} (T : Tracks t b x q p) (f : p.Extends σ) (big : ∀ i : ℕ, c.Deep 2⁻¹ 0 (x i) ((i + 1) * t i)) : ∃ g ∈ c.poles, VirtualPointIsTorsion σ g p := by
    have := T.ge (A := c.T.K (c.ψ.about 0)) fun i => by rw [lattice_zero]; exact (c.deep_iff.1 (big i)).le
    rw [show q (c.T.K (c.ψ.about 0)) = σ (c.T.K (c.ψ.about 0)) from e.eq (c.const_K 0)] at this
    exact c.at_pole f (by linarith [c.sys.unit_pos])
  obtain ⟨g, m, a⟩ := k P (sum.extends e).1 big
  obtain ⟨g', m', a'⟩ := k R (sum.extends e).2 big'
  refine v.deep (div_mem_div m' m) (at_of_sum sum.symm (sum.extends e).1 (fun f => ?_) fun ι _ A f => ?_) e Q small
  · exact F.var.not_isInfty_val (g • 0) fun ι _ A h => dist_eq_zero.1 <|
      (σ.dist_eq (const_at ..) (const_at ..)).symm.trans (dist_eq_zero.2 ((a ι _).symm.trans ((f ι A h).trans (a ι _))))
  rw [a, a', F.var.val_tr _ _ f, smul_smul, div_mul_cancel]

end Grand.Laplace.Cell
