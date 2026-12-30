import Gln.GaussianModel.ArthurParameters.BottSamelson.Lattice

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
open Word Loop
open scoped LaurentSeries PowerSeries
variable {b : n} {g p : GL n R⸨X⸩} {N : ℕ} {v : n → R⸨X⸩}

variable (C R) in
def minus : Gauge ι R⸨X⸩ where
  toFun μ :=
    { carrier := {x | ∀ j, (if 0 ≤ μ ⬝ᵥ C.reg then 0 else 1) ≤ j → x.coeff j = 0}
      zero_mem' := by simp
      add_mem' := by simp +contextual
      neg_mem' := by simp }
  mul p q j l := by_contra fun ne => by
    obtain ⟨i, x, k, y, e⟩ := HahnSeries.support_mul_subset ne
    have := mt (p i) x; have := mt (q k) y
    simp only [add_dotProduct] at e l; omega

variable (R) in
def NegativeUnipotentIwahori : Subgroup (GL n R⸨X⸩) := G.group (minus R C)

theorem map_mem_negativeUnipotentIwahori (f : R →+* S) (h : p ∈ G.NegativeUnipotentIwahori R) : GeneralLinearGroup.map (Loop.map f) p ∈ G.NegativeUnipotentIwahori S :=
  G.map_mem_group (F := minus R C) (F' := minus S C) (Loop.map f) (fun _ _ m j l => by simp [m j l]) h

theorem eq_one_of_negativeUnipotentIwahori (h : p ∈ G.NegativeUnipotentIwahori R) (m : p ∈ G.I (loop R)) : p = 1 :=
  Units.ext <| ext fun a b => sub_eq_zero.1 <| HahnSeries.ext <| funext fun j => (le_or_gt _ _).elim (h.2 a b j) (mem_pow.1 (m.2 a b) j)

structure Birkhoff (g p : GL n R⸨X⸩) : Prop where
  minus : p ∈ G.NegativeUnipotentIwahori R
  plus : p⁻¹ * g ∈ G.I (loop R)

namespace Birkhoff
variable {G} (h : G.Birkhoff g p)
include h

theorem unique {q} (k : G.Birkhoff g q) : p = q :=
  inv_mul_eq_one.1 (G.eq_one_of_negativeUnipotentIwahori (mul_mem (inv_mem h.1) k.1) (by simpa [mul_assoc] using mul_mem h.2 (inv_mem k.2)))

theorem map (f : R →+* S) : G.Birkhoff (.map (Loop.map f) g) (.map (Loop.map f) p) :=
  ⟨G.map_mem_negativeUnipotentIwahori f h.1, by rw [← map_inv, ← map_mul]; exact (maps f).mem_group G h.2⟩

theorem lattice (b) : G.lattice b g = G.lattice b p := by simpa using G.lattice_mul b p h.2
end Birkhoff

theorem proj_eq_zero : proj (G.depth b) v = 0 ↔ ∀ a, v a ∈ minus R C (G.wt a - G.wt b) :=
  funext_iff.trans (forall_congr' fun a => (HahnSeries.ext_iff.trans funext_iff).trans (forall_congr' fun j => by rw [proj_apply]; simp [depth]))

theorem proj_act (h : p ∈ G.NegativeUnipotentIwahori R) (v) : proj (G.depth b) (act p (proj (G.depth b) v)) = proj (G.depth b) (act p v) := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, proj_eq_zero]
  have := (G.proj_eq_zero (b := b) (v := proj (G.depth b) v - v)).1 (by simp [proj_eq (proj_mem _)])
  exact fun a => sum_mem fun c _ => by simpa using h.2.order (minus R C).mul a c _ _ (this c)

theorem exists_birkhoff [IsDomain R] (m : g ∈ G.scheme _) {X : Matrix n n R⸨X⸩} (plus : ∀ a b, X a b ∈ (loop R).pow (G.depth b a))
    (fit : G.Fits (minus R C) (g.1 * X - 1)) : ∃ p, G.Birkhoff g p := by
  have field (K : Type) [Field K] (g) (m : g ∈ G.scheme K⸨X⸩) (X : Matrix n n K⸨X⸩) (plus : ∀ a b, X a b ∈ (loop K).pow (G.depth b a))
      (fit : G.Fits (minus K C) (g.1 * X - 1)) : ∃ p ∈ G.scheme K⸨X⸩, g.1 * X = p := by
    have has (a : C.AffRoot) (p : ¬a.Pos) : G.HasRoot (loop K) (G.NegativeUnipotentIwahori K) a := fun c => by
      obtain ⟨d, e⟩ := (t_dvd (c := .C c.constantCoeff - c)).2 (by simp)
      refine ⟨d, ?_⟩
      rw [← e, add_sub_cancel, affineRootSL2_upper]
      exact (G.x_mem_group _).2 fun j l => by rw [τ_zpow]; simp [show j ≠ a.level by unfold AffRoot.Pos Root.Pos at p; have := C.isRegular_reg a.root; omega]
    obtain ⟨w, u, p, i, q, rfl⟩ := G.exists_inCell (loop K) (fun a => (em' a.Pos).imp (has a) fun p => has _ (by simpa)) m
    have fit : G.Fits (minus K C) ((G.affLift (loop K) w).1 * (i.1 * X) - 1) := by
      convert (((inv_mem p).2.mul fit).add fit).add (inv_mem p).2 using 1
      simp only [Units.val_mul, mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left, one_mul, mul_one]; abel
    have plus (a b) : (i.1 * X) a b ∈ (loop K).pow (G.depth b a) :=
      sum_mem fun c _ => Disc.mul_mem _ ((G.mem_I_iff.1 q).2 a c) (plus c b) (by simp only [depth, sub_dotProduct]; omega)
    refine ⟨u, p.1, ?_⟩
    simp only [Units.val_mul, mul_assoc]
    generalize i.1 * X = Y at *
    have entry (a b) : ((G.affLift (loop K) w).1 * Y) a b ∈ (loop K).pow (G.wt a ⬝ᵥ w.shift + if G.wt b ⬝ᵥ C.reg ≤ G.wt a ⬝ᵥ w.lin.co C.reg then 0 else 1) :=
      sum_mem fun c _ => by
        simp only [affLift, Units.val_mul, coe_cochar, diagonal_mul]
        by_cases z : (G.lift w.lin : GL n K⸨X⸩) a c = 0
        · simp [z]
        exact Disc.mul_mem _ (Disc.mul_mem _ (Disc.zpow_mem _ _) (((G.mem_hyper _).1 (G.lift_mem_hyper (loop K) _)).2 a c) le_rfl) (plus c b)
          (by simp [G.wt_lift _ a c z, depth])
    have key (b) := mt (mem_pow.1 (entry b b) 0) fun e => by simpa [e] using fit b b 0 (by simp)
    have z : w.shift = 0 := neg_eq_zero.1 (G.eq_zero_of_nonneg fun b => by have := key b; rw [dotProduct_neg]; omega)
    have l := sub_eq_zero.1 (G.eq_zero_of_nonneg (ν := w.lin.co C.reg - C.reg) fun b => by have := key b; simp only [z, dotProduct_zero, dotProduct_sub] at *; omega)
    rw [show (G.affLift (loop K) w).1 * Y = 1 from ext fun a b => sub_eq_zero.1 <| HahnSeries.ext <| funext fun j => (le_or_gt _ _).elim (fit a b j) <|
      mem_pow.1 (sub_mem (by simpa [z, l, depth] using entry a b) ((G.mem_I_iff.1 (one_mem _)).2 a b)) j, mul_one]
  let f := algebraMap R (FractionRing R)
  have inj : Function.Injective (Loop.map f) := fun _ _ e => HahnSeries.ext (funext fun j => IsFractionRing.injective R _ congr(($e).coeff j))
  obtain ⟨p, mem, e⟩ := field _ _ (G.map_mem_scheme (Loop.map f) m) (X.map (Loop.map f)) (fun a b => (maps f).mem_pow (plus a b)) fun a b j l => by
    rw [coe_map, ← Matrix.map_mul, ← Matrix.map_one (Loop.map f) (map_zero _) (map_one _), ← Matrix.map_sub _ (map_sub _)]
    exact congr(f $(fit a b j l)).trans (map_zero f)
  rw [coe_map, ← Matrix.map_mul] at e
  have d : (g.1 * X).det = 1 := inj (by rw [RingHom.map_det, RingHom.mapMatrix_apply, e, G.det_eq_one mem, map_one])
  obtain ⟨q, e'⟩ := (isUnit_iff_isUnit_det (g.1 * X)).2 (d ▸ isUnit_one)
  have s : q ∈ G.scheme _ := G.mem_scheme_of_map _ inj (by convert mem; exact Units.ext (by rw [coe_map, e', e]))
  refine ⟨q, ⟨s, e' ▸ fit⟩, inv_mem_iff.1 (G.mem_I_iff.2 ⟨inv_mem (mul_mem (inv_mem s) m), ?_⟩)⟩
  rwa [_root_.mul_inv_rev, inv_inv, Units.val_mul, e', Units.inv_mul_cancel_left]

variable (b N) in
def top (p : G.inside b N) : window n N := ⟨p, Finset.mem_of_mem_filter _ p.2⟩

namespace IsBasis
variable {G} {V : Matrix (window n N) (G.inside b N) R} (h : G.IsBasis b g N V)
include h

theorem exists_trunc (m : v ∈ G.lattice b g) : ∃ c, V *ᵥ c = trunc _ v := by
  obtain ⟨u, p, e⟩ := embed_trunc (W := window n N) (ψ := fun _ => N + 1) (G.lattice_le b h.1 m) (by simp; omega)
  exact (h.mem _).1 (e ▸ add_mem m (G.le_lattice b h.2 p))

theorem isUnit_top (B : G.Birkhoff g p) : IsUnit (V.submatrix (G.top b N) id).det := (isUnit_iff_isUnit_det _).1 <| mulVec_surjective_iff_isUnit.1 fun y => by
  obtain ⟨c, e⟩ := h.exists_trunc (v := act p (proj (G.depth b) (act p⁻¹ (embed _ y)))) (by simp [B.lattice, mem_lattice, proj_mem])
  refine ⟨c, funext fun q => (congr_fun e (G.top b N q)).trans ?_⟩
  simpa [trunc_apply, proj_apply, top, embed_apply, (Finset.mem_filter.1 q.2).2.not_gt] using congr(($(G.proj_act (b := b) B.1 (act p⁻¹ (embed _ y))) q.1.1).coeff q.1.2)

theorem exists_column (u : IsUnit (V.submatrix (G.top b N) id).det) : ∃ v ∈ G.lattice b g, ∀ a, v a - (1 : Matrix n n _) a b ∈ minus R C (G.wt a - G.wt b) := by
  obtain ⟨c, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 u) (trunc _ fun a => (1 : Matrix n n R⸨X⸩) a b)
  refine ⟨_, (h.mem _).2 ⟨c, rfl⟩, fun a j l => ?_⟩
  rw [HahnSeries.coeff_sub, sub_eq_zero, embed_apply]
  split_ifs with m
  · exact congr_fun e ⟨_, Finset.mem_filter.2 ⟨m, l⟩⟩
  · by_cases e : a = b <;> simp [e, one_apply, show j ≠ 0 from fun z => m (by simp [z])]

theorem coeff_mul_top (B : G.Birkhoff g p) (q : window n N) : (p q.1.1 b).coeff q.1.2 * (V.submatrix (G.top b N) id).det =
    (V.submatrix (Function.update (G.top b N) ⟨(b, 0), by simp [inside, depth]⟩ q) id).det := by
  obtain ⟨c, e⟩ := h.exists_trunc (v := act p (Pi.single b 1)) <| by
    simpa [B.lattice, mem_lattice] using show Pi.single b 1 ∈ above R (G.depth b) from mem_above.2 fun a => by by_cases e : a = b <;> simp [e, depth, Disc.one_mem]
  replace e (q) : V q ⬝ᵥ c = (p q.1.1 b).coeff q.1.2 := (congr_fun e q).trans (by simp [act, trunc_apply])
  set i : G.inside b N := ⟨(b, 0), by simp [inside, depth]⟩
  set A := V.submatrix (G.top b N) id
  have f : A *ᵥ c = Pi.single i 1 := funext fun r => (e (G.top b N r)).trans <| (sub_eq_zero.1 (B.1.2 r.1.1 b r.1.2 (Finset.mem_filter.1 r.2).2)).trans <| by
    by_cases e : r.1.1 = b <;> simp [e, i, one_apply, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff]
  have := congr(c ⬝ᵥ $(Aᵀ.mulVec_cramer (V q)))
  rw [dotProduct_mulVec, vecMul_transpose, f, single_one_dotProduct, cramer_transpose_apply, dotProduct_smul, dotProduct_comm, e, det_transpose] at this
  rw [mul_comm, ← smul_eq_mul, ← this]
  congr 1; ext r s; by_cases e : r = i <;> simp [e, A]

end IsBasis
end ArthurParameters.Chevalley
