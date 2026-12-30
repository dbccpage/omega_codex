import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.K
variable {P R : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
  [CompactSpace P] [TotallyDisconnectedSpace P] [Group R] [TopologicalSpace R]
  [IsTopologicalGroup R] [CompactSpace R] [TotallyDisconnectedSpace R]

theorem hat_ind {G : Type} [Group G] {S : Set (Hat G)} (c : IsClosed S)
    (h : ∀ g, Hat.of g ∈ S) (w : Hat G) : w ∈ S :=
  Hat.dense.induction_on w c h

theorem hat_ext {G T : Type} [Group G] [TopologicalSpace T] [T2Space T] {u v : Hat G → T}
    (hu : Continuous u) (hv : Continuous v) (h : ∀ g, u (Hat.of g) = v (Hat.of g)) (w : Hat G) :
    u w = v w := hat_ind (isClosed_eq hu hv) h w

theorem f2_ind (S : Subgroup F2) (c : IsClosed (S : Set F2)) (hx : fx ∈ S) (hy : fy ∈ S)
    (w : F2) : w ∈ S := by
  refine hat_ind c (fun g => ?_) w
  induction g using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => rw [map_one]; exact S.one_mem
  | of i => fin_cases i; exacts [hx, hy]
  | inv_of i h => rw [map_inv]; exact S.inv_mem h
  | mul a b ha hb => rw [map_mul]; exact S.mul_mem ha hb

theorem f2_ext {T : Type} [Group T] [TopologicalSpace T] [T2Space T] (u v : F2 →ₜ* T)
    (hx : u fx = v fx) (hy : u fy = v fy) (w : F2) : u w = v w :=
  f2_ind (u.toMonoidHom.eqLocus v.toMonoidHom) (isClosed_eq u.continuous v.continuous) hx hy w

@[simp] theorem ev_x (a b : P) : ev a b fx = a := by simp [ev, fx, Hat.lift_of]
@[simp] theorem ev_y (a b : P) : ev a b fy = b := by simp [ev, fy, Hat.lift_of]

theorem ev_map (u : P →ₜ* R) (a b : P) (w : F2) : u (ev a b w) = ev (u a) (u b) w :=
  f2_ext (u.comp (ev a b)) (ev (u a) (u b)) (by simp) (by simp) w

theorem ev_id (w : F2) : ev fx fy w = w :=
  f2_ext (ev fx fy) (ContinuousMonoidHom.id _) (by simp) (by simp) w

theorem ev_mem (S : Subgroup P) (c : IsClosed (S : Set P)) {a b : P} (ha : a ∈ S) (hb : b ∈ S)
    (w : F2) : ev a b w ∈ S :=
  f2_ind (S.comap (ev a b).toMonoidHom) (c.preimage (ev a b).continuous)
    (by simpa using ha) (by simpa using hb) w

theorem ev_prod (a b : P × R) (w : F2) : ev a b w = (ev a.1 b.1 w, ev a.2 b.2 w) :=
  Prod.ext (ev_map (ContinuousMonoidHom.fst P R) a b w) (ev_map (ContinuousMonoidHom.snd P R) a b w)

theorem profinitePow_of (g : P) (k : Multiplicative ℤ) : zp g (Hat.of k) = g ^ k.toAdd := by
  simp [zp, Hat.lift_of]

theorem continuous_profinitePow (g : P) : Continuous (zp g) := (Hat.lift (zpowersHom P g)).continuous
theorem profinitePow_mul (g : P) (j k : ProfiniteInt₃) : zp g (j * k) = zp g j * zp g k := map_mul (Hat.lift _) j k
theorem profinitePow_inv (g : P) (j : ProfiniteInt₃) : zp g j⁻¹ = (zp g j)⁻¹ := map_inv (Hat.lift _) j
theorem profinitePow_one (g : P) : zp g 1 = 1 := map_one (Hat.lift _)

theorem map_profinitePow (u : P →ₜ* R) (g : P) (m : ProfiniteInt₃) : u (zp g m) = zp (u g) m :=
  hat_ext (u.continuous.comp (continuous_profinitePow g)) (continuous_profinitePow _) (fun k => by simp [profinitePow_of]) m

theorem lp_map (u : P →ₜ* R) (g : P) (m : ProfiniteInt₃) : u (lp g m) = lp (u g) m := by
  simp [lp, map_profinitePow]

theorem profinitePow_mem_of_isClosed (S : Subgroup P) (c : IsClosed (S : Set P)) {a : P} (ha : a ∈ S) (m : ProfiniteInt₃) :
    zp a m ∈ S :=
  hat_ind (c.preimage (continuous_profinitePow a)) (fun k => by
    show zp a _ ∈ S
    rw [profinitePow_of]; exact S.zpow_mem ha _) m

theorem prod_profinitePow (a : P × R) (m : ProfiniteInt₃) : zp a m = (zp a.1 m, zp a.2 m) :=
  Prod.ext (map_profinitePow (ContinuousMonoidHom.fst P R) a m) (map_profinitePow (ContinuousMonoidHom.snd P R) a m)

theorem one_profinitePow (m : ProfiniteInt₃) : zp (1 : P) m = 1 :=
  hat_ext (continuous_profinitePow _) continuous_const (fun k => by simp [profinitePow_of]) m

theorem mul_profinitePow_of_commute {a b : P} (h : Commute a b) (m : ProfiniteInt₃) : zp (a * b) m = zp a m * zp b m :=
  hat_ext (continuous_profinitePow _) ((continuous_profinitePow _).mul (continuous_profinitePow _)) (fun k => by simp [profinitePow_of, h.mul_zpow]) m

def cj (g : P) : P →ₜ* P :=
  ⟨(MulAut.conj g).toMonoidHom, (continuous_const.mul continuous_id).mul continuous_const⟩
omit [CompactSpace P] [TotallyDisconnectedSpace P] in
@[simp] theorem profiniteConj_apply (g a : P) : cj g a = g * a * g⁻¹ := rfl

theorem ev_conj (g a b : P) (w : F2) :
    ev (g * a * g⁻¹) (g * b * g⁻¹) w = g * ev a b w * g⁻¹ := (ev_map (cj g) a b w).symm
theorem zp_conj_eq_conj_zp (g a : P) (m : ProfiniteInt₃) : zp (g * a * g⁻¹) m = g * zp a m * g⁻¹ :=
  (map_profinitePow (cj g) a m).symm
theorem lp_conj (g a : P) (m : ProfiniteInt₃) : lp (g * a * g⁻¹) m = g * lp a m * g⁻¹ :=
  (lp_map (cj g) a m).symm

theorem comm_ev {g a b : P} (ha : Commute g a) (hb : Commute g b) (w : F2) :
    Commute g (ev a b w) := by
  have := ev_conj g a b w
  rw [ha.mul_inv_cancel, hb.mul_inv_cancel] at this
  exact mul_inv_eq_iff_eq_mul.1 this.symm
theorem commute_profinitePow_right {g a : P} (ha : Commute g a) (m : ProfiniteInt₃) : Commute g (zp a m) := by
  have := zp_conj_eq_conj_zp g a m
  rw [ha.mul_inv_cancel] at this
  exact mul_inv_eq_iff_eq_mul.1 this.symm

def o : ProfiniteInt₃ := Hat.of (Multiplicative.ofAdd 1)
theorem zp_o_eq_self (g : P) : zp g o = g := by simp [o, profinitePow_of]
theorem generator_profinitePow (m : ProfiniteInt₃) : zp o m = m :=
  hat_ext (continuous_profinitePow _) continuous_id (fun k => by
    rw [profinitePow_of, o, ← map_zpow]; congr 1; simp [← ofAdd_zsmul]) m
theorem profiniteInt_commute (j k : ProfiniteInt₃) : Commute j k := by
  rw [← generator_profinitePow j, ← generator_profinitePow k]
  exact commute_profinitePow_right (commute_profinitePow_right (Commute.refl o) j).symm k
theorem zp_zp_assoc (g : P) (j k : ProfiniteInt₃) : zp (zp g j) k = zp g (zp j k) :=
  (map_profinitePow (Hat.lift (zpowersHom P g)) j k).symm

theorem ev_der {a b : P} (h : Commute a b) {f : F2}
    (hf : f ∈ (commutator F2).topologicalClosure) : ev a b f = 1 := by
  have c : ∀ v w, Commute (ev a b v) (ev a b w) := fun v w =>
    comm_ev (comm_ev (Commute.refl a) h v).symm (comm_ev h.symm (Commute.refl b) v).symm w
  refine Subgroup.topologicalClosure_minimal (t := (ev a b).toMonoidHom.ker) _ ?_ ?_ hf
  · rw [commutator_def, Subgroup.commutator_le]
    intro v _ w _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact commutatorElement_eq_one_iff_commute.2 (c v w)
  · exact isClosed_eq (ev a b).continuous continuous_const

theorem sep {a b : P} (h : ∀ (K : Type) [Group K] [Finite K] [TopologicalSpace K]
    [DiscreteTopology K] (u : P →ₜ* K), u a = u b) : a = b := by
  by_contra hne
  have h1 : (1 : P) ∈ ({a⁻¹ * b}ᶜ : Set P) := fun e => hne (inv_mul_eq_one.1 e.symm)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_compl_singleton h1
  have i1 : DiscreteTopology (P ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen'
  have i2 : Finite (P ⧸ N.toSubgroup) := finite_of_compact_of_discrete
  have := @h (P ⧸ N.toSubgroup) _ i2 _ i1 ⟨QuotientGroup.mk' _, continuous_quot_mk⟩
  exact hN (QuotientGroup.eq.1 this) rfl

end PadicSections.GrothendieckTeichmullerTheory.K
