import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Descent.Congruence
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.CA IsLocalRing Gal Filter FlagPathCongruence
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {R R' : Type} [CommRing R] [CommRing R']

namespace OperatorDuality
variable (t : Fin n → R) {y : Mat n R}

def rf : Mat n R →ₗ[R] Mat n R := ⟨⟨fun y => .of fun i k => y k.rev i.rev, fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem antidiagReflect_apply (y : Mat n R) (i k) : rf y i k = y k.rev i.rev := rfl
theorem antidiagReflect_one : rf (1 : Mat n R) = 1 := by ext; simp [antidiagReflect_apply, Matrix.one_apply, eq_comm]
theorem rf_rf_eq_self (y : Mat n R) : rf (rf y) = y := by ext; simp [antidiagReflect_apply]
theorem antidiagReflect_sub_one_mem {I : Ideal R} (h : ∀ i k, (y - 1) i k ∈ I) (i k) : (rf y - 1) i k ∈ I := by rw [← antidiagReflect_one]; exact h _ _

theorem rf_omul_eq_omul_rev (x y : Mat n R) : rf (triangularAlgebraMul t x y) = triangularAlgebraMul (t ∘ Fin.rev) (rf y) (rf x) := by
  ext i k
  refine (Fintype.sum_equiv Fin.revPerm _ _ fun m => ?_).symm
  have : cst (t ∘ Fin.rev) i m k = cst t k.rev m.rev i.rev := Fintype.prod_equiv Fin.revPerm _ _ fun j =>
    if_congr (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega) rfl rfl
  rw [this, mul_right_comm]; rfl

theorem toMat_rev_rf_eq_rf_toMat (y : Mat n R) : toMat (t ∘ Fin.rev) (rf y) = rf (toMat t y) := by
  ext i k
  have : wt (t ∘ Fin.rev) i k = wt t k.rev i.rev := Fintype.prod_equiv Fin.revPerm _ _ fun j =>
    if_congr (by simp only [Fin.revPerm_apply, Fin.val_rev]; omega) rfl rfl
  rw [toMat_apply, this]; rfl

theorem charpoly_antidiagReflect (y : Mat n R) : (rf y).charpoly = y.charpoly := (Matrix.charpoly_reindex Fin.revPerm y.transpose).trans y.charpoly_transpose

def oinv (y : Mat n R) : Mat n R := (Ot.of t).symm (Ring.inverse (Ot.of t y))

theorem orderInv_mul_cancel (h : IsUnit (Ot.of t y)) : triangularAlgebraMul t (oinv t y) y = 1 := Ring.inverse_mul_cancel _ h
theorem omul_oinv_eq_one_of_isUnit (h : IsUnit (Ot.of t y)) : triangularAlgebraMul t y (oinv t y) = 1 := Ring.mul_inverse_cancel _ h

theorem cg_oinv_of_cg {I : Ideal R} {z} (h : IsUnit (Ot.of t y)) (k : IsUnit (Ot.of t z)) (c : MatCongruent I y z) : MatCongruent I (oinv t y) (oinv t z) := by
  have := ((MatCongruent.refl (oinv t y)).mul c.symm t).mul (.refl (oinv t z)) t
  rwa [orderInv_mul_cancel t h, one_orderMul, orderMul_assoc, omul_oinv_eq_one_of_isUnit t k, orderMul_one] at this

theorem map_oinv_of_isLocalHom (f : R →+* R') [IsLocalHom f] (y : Mat n R) : (oinv t y).map f = oinv (f ∘ t) (y.map f) := by
  have u : IsUnit (Ot.of (f ∘ t) (y.map f)) ↔ IsUnit (Ot.of t y) := by
    rw [Ot.isUnit_iff, Ot.isUnit_iff, ← map_toMat, ← isUnit_map_iff f, f.map_det]; rfl
  by_cases h : IsUnit (Ot.of t y)
  · rw [← orderMul_one (f ∘ t) ((oinv t y).map f), ← omul_oinv_eq_one_of_isUnit _ (u.2 h), ← orderMul_assoc, ← map_orderMul, orderInv_mul_cancel t h]; simp
  · simp [oinv, Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (u.not.2 h)]
end OperatorDuality
open OperatorDuality

@[simps] def Rep.dual (P : Rep p n R) : Rep p n R := ⟨P.t ∘ Fin.rev, fun g => rf (P.x g⁻¹), fun w => rf (oinv P.t (P.j w)), fun w g i => P.δ w g⁻¹ i.rev⟩

theorem Rep.dual_map (P : Rep p n R) (f : R →+* R') [IsLocalHom f] : P.dual.map f = (P.map f).dual :=
  Rep.ext rfl rfl (funext fun w => congrArg rf (map_oinv_of_isLocalHom P.t f (P.j w))) rfl

variable [IsCNL R] {P : Rep p n R} {F : Fld E} {N : Set (Place p)} {S : F.Lev}

theorem OperatorDuality.j_unit (h : IsRep E F.G N P) {w} (m : w ∈ pPlaces p) (t) : IsUnit (Ot.of t (P.j w)) := MatCongruent.unit (y := 1) (cg_iff.2 (h.j_mem w m)) isUnit_one

theorem IsRep.dual (h : IsRep E F.G N P) : IsRep E F.G N P.dual where
  t_mem _ := h.t_mem _
  x_mem _ m := antidiagReflect_sub_one_mem (h.x_mem _ (inv_mem m))
  j_mem w m := antidiagReflect_sub_one_mem <| (cg_iff (y := 1)).1 <| by
    simpa [oinv] using cg_oinv_of_cg (z := 1) P.t (j_unit h m _) isUnit_one (cg_iff.2 (h.j_mem w m))
  mul g a k b := by simp only [Rep.dual, mul_inv_rev, h.mul _ (inv_mem b) _ (inv_mem a), rf_omul_eq_omul_rev]
  cont i k := (h.cont k.rev i.rev).imp fun _ c => ⟨c.1, fun g => c.2.1 g⁻¹, fun e g => (continuous_inv.tendsto g).eventually (c.2.2 e g⁻¹)⟩
  unr w o g m := by rw [Rep.dual_x, h.unr w o _ (inv_mem m), antidiagReflect_one]
  flag w m g k := by
    have m' : g • w ∈ pPlaces p := by simpa
    obtain ⟨b, t, e, d⟩ := h.flag _ m' _ (inv_mem k)
    have s : g • w ∈ E.P ↔ w ∈ E.P := by
      have k : g ∈ E.E.toSubgroup := F.le k
      exact ⟨fun ⟨a, m, e⟩ => ⟨g⁻¹ * a, mul_mem (inv_mem k) m, by rw [mul_smul, e, inv_smul_smul]⟩, fun ⟨a, m, e⟩ => ⟨g * a, mul_mem k m, by rw [mul_smul, e]⟩⟩
    simp only [s] at t
    refine ⟨rf b, fun i k o => t _ _ (by simpa only [Out, Fin.rev_lt_rev] using o), ?_, fun k i => ?_⟩
    · simp only [Rep.dual, ← rf_omul_eq_omul_rev]; congr 1
      rw [← orderMul_one P.t (P.x _), ← omul_oinv_eq_one_of_isUnit _ (j_unit h m' P.t), ← orderMul_assoc _ (P.x _), e, inv_smul_smul, orderMul_assoc, ← orderMul_assoc, orderInv_mul_cancel _ (j_unit h m _), one_orderMul]
    rw [show g • w = w from k] at d
    exact d (inv_mem k) _
  tors w m g k o _ := h.tors w m _ (inv_mem k) (by unfold cl at o ⊢; rw [dif_pos k] at o; rw [dif_pos (inv_mem k)]; exact o.inv) _

variable [Algebra ℤ_[p] R]

theorem IsAlg.dual {e} (h : IsAlg E F.G e P) : IsAlg E F.G e P.dual := fun w g m => (h w _ (inv_mem m)).imp
  (fun h o => by rw [Rep.dual_x, ← inv_pow, h o, antidiagReflect_one]) fun h o i => by
    have := h o i.rev
    rwa [map_inv, inv_zpow', ← mul_neg, show -(2 * (i.rev.1 : ℤ) - n) = 2 * i.1 - n by rw [Fin.val_rev]; omega] at this

theorem IsTuple.dual (h : IsTuple S P) : IsTuple S P.dual :=
  { h with
    toIsRep := h.toIsRep.dual
    t_dvd := fun _ => h.t_dvd _
    alg := h.alg.imp fun _ => .dual
    spans := fun L => (h.spans L).imp fun c k y => by
      rw [← rf_rf_eq_self y, ← map_smul]
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span rf (k _))
      rintro _ ⟨_, ⟨g, m, rfl⟩, rfl⟩
      exact ⟨g⁻¹, Subgroup.inv_mem _ m, by simp⟩ }

theorem IsApprox.dual {Q' Z} (h : IsApprox S P Q' Z) : IsApprox S P.dual Q' fun m => (Z m).dual :=
  { h with
    tuple := h.tuple.mono fun _ => .dual
    alg := h.alg.imp fun _ h => h.mono fun _ => .dual
    t := fun m => congrArg (· ∘ Fin.rev) (h.t m)
    x := fun s m e => (h.x s⁻¹ (by rw [map_inv]; exact inv_mem m) e).mono fun _ h i k => by simpa [antidiagReflect_apply] using h k.rev i.rev
    j := fun w m r e => by
      filter_upwards [h.tuple, h.j w m r e, h.j w m r 1] with a t c o i k
      rw [pow_one] at o
      have u := j_unit t.toIsRep m P.t
      rw [Rep.dual_j, h.t]
      exact cg_iff.1 (cg_oinv_of_cg P.t u ((cg_iff.2 o).symm.unit u) (cg_iff.2 c)) _ _ }

theorem Rep.dual_alg [Algebra ℤ_[p] R'] (f : R →ₐ[ℤ_[p]] R') [l : IsLocalHom f] (P : Rep p n R) : P.dual.map f = (P.map f).dual :=
  have : IsLocalHom f.toRingHom := ⟨l.1⟩; P.dual_map f.toRingHom

theorem IsFamily.dual (h : IsFamily S P) : IsFamily S P.dual :=
  { h with
    toIsRep := h.toIsRep.dual
    thin := fun r k => h.thin r fun 𝔞 e l t => k 𝔞 e l fun w m => (t w m).imp fun g ⟨a, b, c⟩ => ⟨a, b, antidiagReflect_sub_one_mem <| (cg_iff (y := 1)).1 <| by
      have o : P.x 1 = 1 := MatCongruent.eq_one (t := P.t) (cg_iff.2 (h.x_mem 1 (one_mem _))) (by simpa using h.mul 1 (one_mem _) 1 (one_mem _))
      have := (MatCongruent.refl (P.x g.1⁻¹)).mul ((cg_iff (y := 1)).2 c).symm P.t
      rwa [orderMul_one, ← h.mul _ (inv_mem g.2) _ g.2, inv_mul_cancel, o] at this⟩
    dense := fun r ne => by
      obtain ⟨O, _, _, _, _, _, z, l, k, Q', Z, a⟩ := h.dense r ne
      exact ⟨O, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, z, l, k, Q', fun m => (Z m).dual, by simpa only [Rep.dual_alg z] using a.dual⟩ }

end ArtinAllFields.EF.MC
