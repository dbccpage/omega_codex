import Gln.GaussianModel.Cohomology.State.Restriction.Chart
import Gln.GaussianModel.Cohomology.State.Restriction.HilbertFunction

noncomputable section
namespace GaussianCohomology.State.Restrict
open RamanujanBound Variety Window Function Finset TensorProduct
open Module (finrank)
open MvPolynomial (aeval homogeneousSubmodule homogeneousComponent)
variable {k R B : Type} [Field k] [Ring R] [Algebra k R] [Ring B] [Algebra k B] {r : ℕ} {X T : Variety k} {c : Chart T B} [Fintype c.idx] [DecidableEq c.idx]
  (S : X.System (Fin (r + 1))) (C : Complexes k r) (φ : Map X T) (o : Over r c)

structure Resolves : Prop where
  ample : X.VeryAmple S.deg
  span : Submodule.span k (.range S.val) = X.deg S.deg
  zero (a) : (C.F.d 0 a C.b).aeval S.val = 0
  mem {p : Poly k r} {j} : p.IsHomogeneous (j + 1) → p.aeval S.val = 0 → p ∈ Ideal.span (.range (C.F.d 0 · C.b))

structure Embeds : Prop where
  closed : T.irr.map φ.ring ≤ X.irr.radical
  realised : Realised c
  pos (i) : 0 < o.deg i
  deg (i) : φ.deg (c.deg i) = o.deg i • S.deg
  form {i j} (a : c.Arrow i j) : φ.ring (c.form a) = (o.poly a).aeval S.val

variable (c) in
def dims (a : X.G) : ℝ := ∑ i, finrank k (X.deg (φ.deg (c.deg i) + a))

variable {U : Type} [AddCommGroup U] [Module R U] [Module k U] [IsScalarTower k R U] [φ.Linear]

def reduce : U ⊗[k] Poly k r →ₗ[k] X.A ⊗[k] U := TensorProduct.lift (TensorProduct.mk k X.A U ∘ₗ (aeval S.val).toLinearMap).flip

@[simp] theorem reduce_tmul (u : U) (p : Poly k r) : reduce S (u ⊗ₜ p) = p.aeval S.val ⊗ₜ u := rfl

theorem reduce_act (p) (z : U ⊗[k] Poly k r) : reduce S ((free k R r U).act p z) = p.aeval S.val • reduce S z :=
  z.inductionOn (by simp [smul_tmul']) fun _ _ a b => by simp only [map_add, a, b, smul_add]

variable (R U) in
def toPart (g : T.G) (a : X.G) : U ⊗[k] X.deg (φ.deg g + a) ≃ₗ[R] ((X.freeOn R U a).push φ).Part g :=
  (X.O.timesPart R U _).trans (((X.freeOn R U a).pushPart φ g).trans ((X.O.times R U).twistPart a _)).symm

variable {S C φ o} [Module.Finite R U] {m t : ℤ}

theorem good_push (l : T.irr.map φ.ring ≤ X.irr.radical) {M : X.Mod} {g} (h : M.Good (φ.deg g)) : (φ.push M).Good g := by
  have bij (g) : Set.BijOn (φ.fromPush M) ((φ.push M).deg g) (M.deg (φ.deg g)) :=
    ⟨fun _ => φ.fromPush_mem, fun _ a _ b => φ.push_eq a b, fun x m => ⟨_, φ.toPush_mem M ⟨x, m⟩, φ.fromPush_toPush ..⟩⟩
  have b (i) := φ.mapH_bijOn l _ bij i g
  have c := h.bijOn.comp (bij g)
  refine ⟨⟨fun _ => (φ.push M).toH.map_mem, fun _ a _ b e => c.injOn a b ?_, fun y m => ?_⟩, fun i => eq_bot_iff.2 fun x m => (b _).injOn m (zero_mem _) ?_⟩
  · exact (φ.mapH_toH ..).symm.trans ((congrArg _ e).trans (φ.mapH_toH ..))
  · obtain ⟨x, a, e⟩ := c.surjOn ((b 0).mapsTo m)
    exact ⟨x, a, (b 0).injOn ((φ.push M).toH.map_mem a) m ((φ.mapH_toH ..).trans e)⟩
  · exact Eq.trans ((h.higher i).le ((b _).mapsTo m)) (map_zero _).symm

namespace Resolves
variable (h : Resolves S C)
include h

theorem map_forms {j} (l : 0 < j) : (homogeneousSubmodule _ k j).map (aeval S.val).toLinearMap = X.deg (j • S.deg) := by
  rw [h.ample.deg_eq l, ← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow, MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, ← h.span,
    ← Set.range_comp]
  simp [comp_def]

theorem reduce_eq_zero {z} (e : z ∈ (freeDeg k R r U m).deg (t + C.F.twist C.b)) {j : ℕ} (q : t + C.F.twist C.b - m = (j + 1 : ℕ)) :
    reduce S z = 0 ↔ (freeDeg k R r U m).Bounds C.F t fun _ : C.F.ι 0 => z := by
  refine ⟨fun a => free_bounds (fun b => by rwa [C.one b]) fun ψ => ?_, fun ⟨w, _, e⟩ => ?_⟩
  · have : (slice ψ z).aeval S.val = TensorProduct.rid k X.A (ψ.lTensor _ (reduce S z)) := TensorProduct.inductionOn z (by simp) fun _ _ a b => by simp only [map_add, a, b]
    obtain ⟨w, e⟩ := Ideal.mem_span_range_iff_exists_fun.1 (h.mem ((forms_nat (j + 1)).le (q ▸ slice_mem ψ e)) (by simp [this, a]))
    exact ⟨w, funext fun b => by rwa [C.one b]⟩
  · rw [← show _ = z from congrFun e C.b, WindowAlgebraModule.mat_apply, map_sum]
    exact sum_eq_zero fun a _ => by rw [reduce_act, h.zero, zero_smul]

theorem exists_part {g a} {j : ℕ} (l : 0 < j) (q : t - m = j) (e : φ.deg g + a = j • S.deg) : ∃ θ : free k R r U →ₗ[R] ((X.freeOn R U a).push φ).Part g,
    (∀ z ∈ (freeDeg k R r U m).deg t, φ.fromPush (X.freeOn R U a).toMod (θ z).val = reduce S z) ∧ ((freeDeg k R r U m).deg t).map θ = ⊤ := by
  have map := e ▸ h.map_forms l
  let σ := ((aeval S.val).toLinearMap ∘ₗ homogeneousComponent j).codRestrict (X.deg (φ.deg g + a)) fun p => map.le ⟨_, MvPolynomial.homogeneousComponent_mem j p, rfl⟩
  have val {p} (m : p ∈ homogeneousSubmodule _ k j) : (σ p).1 = p.aeval S.val := by simp [σ, MvPolynomial.homogeneousComponent_of_mem m]
  refine ⟨toPart R φ U g a ∘ₗ AlgebraTensorModule.lTensor R U σ, fun z m => free_induction m (fun u p m => ?_) fun _ _ a b => ?_,
    Submodule.eq_top_iff'.2 ((toPart R φ U g a).surjective.forall.2 fun z => z.inductionOn (fun u x => ?_) fun _ _ a b => by rw [map_add]; exact add_mem a b)⟩
  · exact (φ.fromPush_toPush _ _).trans (congrArg (· ⊗ₜ[k] u) (val ((forms_nat j).le (q ▸ m))))
  · rw [map_add, map_add, ← a, ← b]; exact map_add ..
  · obtain ⟨p, m, e⟩ := map.ge x.2
    exact ⟨u ⊗ₜ p, tmul_mem u (q ▸ (forms_nat j).ge m), congrArg (fun x => toPart R φ U g a (u ⊗ₜ x)) (Subtype.ext ((val m).trans e))⟩

variable [Norm R] [Neumann R] (emb : Embeds S φ o)
include emb

theorem exists_cuts {s a : ℕ} (q : m + a = s + C.F.twist C.b) : ∃ V f f', c.Restricts ((X.freeOn R U (a • S.deg)).push φ) V f ∧ Cuts o C s (freeDeg k R r U m) V f' ∧
    Module.Finite R V ∧ (Module.Projective R U → Module.Projective R V) ∧ rdim R V = rdim R U * dims c φ (a • S.deg) := by
  obtain ⟨V, f, res, ⟨e⟩⟩ := emb.realised.exists_restricts o ((X.freeOn R U (a • S.deg)).push φ)
  have deg (i) : φ.deg (c.deg i) + a • S.deg = (o.deg i + a) • S.deg := by rw [emb.deg, add_smul]
  have pos (i) := Nat.add_pos_left (emb.pos i) a
  choose θ val top using fun i => h.exists_part (R := R) (U := U) (m := m) (t := s + o.deg i + C.F.twist C.b) (pos i) (by omega) (deg i)
  have fin (i) : Module.Finite k (X.deg (φ.deg (c.deg i) + a • S.deg)) := by rw [deg, ← h.map_forms (pos i), ← forms_nat]; infer_instance
  have e := (LinearEquiv.piCongrRight fun i => toPart R φ U (c.deg i) (a • S.deg)).trans e
  refine ⟨V, f, fun i => f i ∘ₗ θ i, res, ⟨fun {i z} m => ?_, fun i => by rw [Submodule.map_comp, top, Submodule.map_top, res.range], fun {i j z} p m => res.act p _ _ ?_⟩,
    .equiv e, fun _ => .of_equiv ((DirectSum.linearEquivFunOnFintype ..).trans e), by simp [← realModuleDim_congr e, rdim_tensor_eq_mul_finrank, dims, mul_sum]⟩
  · rw [← h.reduce_eq_zero m (j := o.deg i + a - 1) (by have := pos i; omega), ← val i z m, LinearMap.comp_apply, map_eq_zero_iff _ (res.inj i)]
    exact ⟨fun e => by rw [e]; exact map_zero _, fun e => Rep.Part.ext (φ.push_eq (θ i z).2 (zero_mem _) (e.trans (map_zero _).symm))⟩
  · refine φ.push_eq (θ j _).2 (Mod.smul_mem' _ (emb.realised.mem p) (θ i z).2 (sub_add_cancel ..)) ?_
    rw [val j _ (Grading.act_mem _ (o.mem p) m (by ring)), reduce_act, LinearMap.map_smulₛₗ, val i z m, emb.form]

theorem value [X.Projective] [T.Projective] {W : Window T B}
    (res : ∀ {M : T.Rep R} {V f}, M.IsSheaf → (∀ g, ∀ j > (0 : ℤ), φ.deg g = j • S.deg → M.Good g) → c.Restricts M V f → W.test.Regular V ∧ W.clMod V = M.cl)
    {s L : ℕ} (le : r + (r + 2) ≤ s) (le' : s ≤ L) (top : ∀ i, s + o.deg i + C.D ≤ L) {Z : WindowAlgebraModule k R (Poly k r)} [Module.Projective R Z] {g : Grading Z} (nice : g.Nice C s L r (r + 2))
    {V : WindowAlgebraModule k R B} [Module.Finite R V] [Module.Projective R V] {f} (cuts : Cuts o C s g V f) (H : ℕ → ℝ) (e : ∀ t ≤ L, r ≤ t → rdim R (g.deg t) = H t) :
    W.test.Regular V ∧ W.clMod V = ClassSpace.push φ (total r (fun j => ClassSpace.twist ((s + C.F.twist C.b - j) • S.deg) 1) H) ∧
      rdim R V = total r (fun j => dims c φ ((s + C.F.twist C.b - j) • S.deg)) H := by
  refine (cuts.value W.test (fun V => (W.clMod V, rdim R V))
    (fun j => (ClassSpace.push φ (ClassSpace.twist ((s + C.F.twist C.b - j) • S.deg) 1), dims c φ ((s + C.F.twist C.b - j) • S.deg))) (by omega) (fun i => mod_cast top i)
    (fun _ _ _ _ _ _ _ _ s a b => Prod.ext (clMod_add s a b) (realDim_add_of_exact s.exact s.inj s.surj)) (fun m l U _ _ _ _ _ p => ?_) nice le_rfl (w := betti r H) fun t l => ?_).imp_right
    fun e => by simpa [total_apply, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] using e
  · obtain ⟨V, f, f', a, b, fin, proj, dim⟩ := h.exists_cuts (R := R) (U := U) (m := m) (s := s) (a := s + C.F.twist C.b - m) emb (by omega)
    have coh : X.Coherent X.O := ⟨⊤, Module.Finite.fg_top, fun m => Subsingleton.elim 0 m ▸ zero_mem _⟩
    have sheaf := (Rep.isSheaf_times (R := R) U coh).twist ((s + C.F.twist C.b - m) • S.deg)
    obtain ⟨reg, cl⟩ := res (ClassSpace.isSheaf_push_of_le φ emb.closed sheaf) (fun g j l e => good_push emb.closed <| (Mod.good_twist ..).2 <| ClassSpace.Line.good_copies _ <| by
      lift j to ℕ using l.le
      rw [e, natCast_zsmul, ← add_smul]; exact h.ample.good (by omega)) a
    refine ⟨V, f', fin, proj p, b, reg, Prod.ext (cl.trans ?_) dim⟩
    rw [← ClassSpace.push_cl_of_le φ emb.closed sheaf, ← ClassSpace.twist_cl, ClassSpace.cl_times coh, map_smul, map_smul]; rfl
  · rw [coeff_betti]; split_ifs with a
    · exact (e t (by omega) a).symm
    · rw [nice.bot (by omega)]; exact realDim_of_subsingleton.symm

end Resolves
end GaussianCohomology.State.Restrict
