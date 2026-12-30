import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.RootCount.CharacterTraceSum
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.TwistedLift
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module LinearMap ProPGrothendieck.IR ProPGrothendieck.SO.C
open ProPGrothendieck.SO.U (IsSaturatedLatticePreimage Kb)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
theorem r2_tw {K E : Type} [Field K] [AddCommGroup E] [Module K E] {W W' : Submodule K E} (e : W = W') (F : E → E) {T : End K W} {T' : End K W'} (h : ∀ w, (T w).1 = F w.1) (h' : ∀ w, (T' w).1 = F w.1) :
    trace K W T = trace K W' T' := by
  subst e
  exact congrArg _ (LinearMap.ext fun w => Subtype.ext ((h w).trans (h' w).symm))
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V W B : Subgroup Y.Q} {u : MulAut Y.Q} {v : V →* V}
theorem r2_B (oW : IsOpen (W : Set Y.Q)) (le : W ≤ V) [(W.subgroupOf V).Normal] [Fintype (V ⧸ W.subgroupOf V)] {I : Type} [Fintype I] [DecidableEq I] {l : I → Y.Q → ℤ_[p]} {x : I → Y.Q} (b : IsDualBasisOfForms W l x)
    (cv : Continuous v) (vO : ∀ y, v y ∈ W.subgroupOf V ↔ y ∈ W.subgroupOf V) (x₀ : V) (hv : ∀ y : V, (v y : Y.Q) = u y) :
    Module.Finite ℂ_[p] (rmB p (W.subgroupOf V)) ∧ trace ℂ_[p] _ (rmA p cv vO x₀) = trace ℂ_[p] _ (funLeft ℂ_[p] ℂ_[p] (rmT vO x₀)) + zC p (mx l x (conj x₀.1 * u)).trace := by
  have := trace_rmA_eq_trace_add_sum (p := p) cv vO x₀ (oW.preimage continuous_subtype_val) (l := fun a (s : V) => zC p (l a s)) (x := fun a => ⟨x a, le (b.1 a).2.1⟩)
    (fun a => ⟨SurfaceActionWeightCriterion.continuous_zC.comp ((b.1 a).1.1.comp continuous_subtype_val), fun s m t w => (congrArg (zC p) ((b.1 a).1.2.2 _ m _ w)).trans (map_add _ _ _), (b.1 a).2.1, fun c => (congrArg (zC p) ((b.1 a).2.2 c)).trans (by simp [apply_ite])⟩)
    (fun g cg a s m => by
      obtain ⟨G, G1, G2⟩ := IR.exists_extension_of_continuous_additive₂ oW (f := fun y : W => g ⟨y, le y.2⟩) (cg.comp (continuous_subtype_val.subtype_mk _)) fun y z => a ⟨y, le y.2⟩ y.2 ⟨z, le z.2⟩ z.2
      exact (G2 ⟨s, m⟩).symm.trans ((b.2 G G1 s).trans (Finset.sum_congr rfl fun c _ => congrArg _ (G2 ⟨x c, (b.1 c).2.1⟩))))
  refine ⟨this.1, this.2.2.trans (congrArg _ ?_)⟩
  rw [Matrix.trace, map_sum]
  exact Finset.sum_congr rfl fun a _ => congrArg (fun z => zC p (l a z)) (by simp [hv])
theorem r2_k1 (o : IsOpen (V : Set Y.Q)) (kb : Kb V u B) {r : ℕ} {c : Fin r → V} (rt : SO.U.HasRootsOnCharacters V u B c) (hv : ∀ y : V, (v y : Y.Q) = u y) {ψ : V →* ℂ_[p]} (cψ : Continuous ψ) (n : ψ ≠ 1) (kψ : B.subgroupOf V ≤ ψ.ker)
    (T : End ℂ_[p] (affineAlongCharacter ψ)) (hT : ∀ β y, (T β).1 y = β.1 (v y)) : trace ℂ_[p] _ T = 1 + ∑ j, ψ (c j) ∧ finrank ℂ_[p] (ContinuousTwistedCocycles ψ) = r + 1 := by
  have e : affineAlongCharacter ψ = ContinuousTwistedCocycles ψ := Submodule.ext fun β => ⟨fun h => mem_Zc_iff_continuous_cocycle.2 ⟨h.1, fun s y => by
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 n
    have z : β 1 = 0 := by
      have := h.2 t 1
      rw [mul_one] at this
      exact (mul_eq_zero.1 (show (ψ t - 1) * β 1 = 0 by linear_combination -this)).resolve_left (sub_ne_zero.2 ht)
    rw [h.2, z, sub_zero]⟩, fun h => ⟨(mem_Zc_iff_continuous_cocycle.1 h).1, fun s y => by rw [(mem_Zc_iff_continuous_cocycle.1 h).2, twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 h).2, sub_zero]⟩⟩
  have cv : Continuous v := continuous_induced_rng.2 ((kb.1.comp continuous_subtype_val).congr fun y => (hv y).symm)
  have iv := SO.U.character_lift_eq kb kψ hv
  let K : End ℂ_[p] (ContinuousTwistedCocycles ψ) := (funLeft ℂ_[p] ℂ_[p] v).restrict fun _ => IR.comp_mem_continuousTwistedCocycles₂ cv (map_mul v) iv
  obtain ⟨A, on⟩ := SO.U.t1_on (ψ := ψ) (k := v) cv (map_mul v) iv
  have := (SO.U.t1_fd o cψ n).1
  have d : ∀ a, LinearMap.det (a • 1 - K) = ∏ i, (a - (Fin.cons 1 (fun j => ψ (c j)) : Fin (r + 1) → ℂ_[p]) i) := fun a => by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [← rt v ψ A a hv cψ n kψ on]
    exact SO.U.det_smul_sub_eq_sub_one_mul_det_quotient a (b := ⟨_, character_sub_one_mem_Zc cψ⟩) (fun w => n (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun (congrArg Subtype.val w) y))) (Subtype.ext (funext fun y => congrArg (· - 1) (iv y))) (W := (TwistedCoboundaries ψ).submoduleOf _)
      (Submodule.ext fun c => (Submodule.mem_span_singleton.trans ((exists_congr fun _ => Subtype.ext_iff).trans Submodule.mem_span_singleton.symm)).symm) fun z => let ⟨_, a, b⟩ := on z; b.trans (congrArg _ (Subtype.ext a))
  obtain ⟨t, f⟩ := trace_eq_sum_and_finrank_eq_of_charpoly K _ d
  exact ⟨(r2_tw e (fun w => w ∘ v) (fun β => funext (hT β)) fun _ => rfl).trans (t.trans (by rw [Fin.sum_univ_succ]; simp)), f⟩
theorem r2_k0 (o : IsOpen (V : Set Y.Q)) (cu : Continuous u) (ku : ∀ y, u y ∈ V ↔ y ∈ V) {N} (lg : IsUnipotentLogarithm V u N) (hv : ∀ y : V, (v y : Y.Q) = u y) {h : ℕ} {x : Fin h ⊕ Fin h → V} (s : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr))
    {ψ : V →* ℂ_[p]} (hψ : ∀ y, ψ y = 1) (T : End ℂ_[p] (affineAlongCharacter ψ)) (hT : ∀ β y, (T β).1 y = β.1 (v y)) : trace ℂ_[p] _ T = 2 * h + 1 := by
  classical
  obtain ⟨l, b⟩ := exists_dual_basis_of_isProPSurfaceGroup Y o s
  have cv : Continuous v := continuous_induced_rng.2 ((cu.comp continuous_subtype_val).congr fun y => (hv y).symm)
  have nn : (V.subgroupOf V).Normal := by rw [Subgroup.subgroupOf_self]; infer_instance
  have ss : Subsingleton (V ⧸ V.subgroupOf V) := ⟨QuotientGroup.mk_surjective.forall₂.2 fun a b => QuotientGroup.eq.2 (a⁻¹ * b).2⟩
  have := Fintype.ofFinite (V ⧸ V.subgroupOf V)
  have vO : ∀ y, v y ∈ V.subgroupOf V ↔ y ∈ V.subgroupOf V := fun y => iff_of_true (v y).2 y.2
  obtain ⟨fB, t⟩ := r2_B o le_rfl b cv vO 1 hv
  have e : affineAlongCharacter ψ = rmB p (V.subgroupOf V) := Submodule.ext fun β => ⟨fun a => ⟨a.1, fun s _ y => by rw [a.2, hψ, one_mul]⟩, fun a => ⟨a.1, fun s y => by rw [a.2 s s.2, hψ, one_mul]⟩⟩
  rw [r2_tw e (fun w => w ∘ v) (fun β => funext (hT β)) (T' := rmA p cv vO 1) (fun β => funext fun y => congrArg β.1 (one_mul _)), t, trace_funLeft_eq_card_fixed]
  have : Unique {y : V ⧸ V.subgroupOf V // rmT vO 1 y = y} := ⟨⟨⟨1, Subsingleton.elim _ _⟩⟩, fun _ => Subsingleton.elim _ _⟩
  rw [Nat.card_unique, OneMemClass.coe_one, map_one, one_mul]
  obtain ⟨m, g, -⟩ := lg
  have a := (Eo_aeval_pb_iff_aeval_matrix b cu ⟨o, ku⟩ ((Polynomial.X - 1) ^ m)).1 (by simpa using g)
  have nil : IsNilpotent ((zC p).mapMatrix (mx l (Subtype.val ∘ x) u) - 1) := ⟨m, by simpa using a⟩
  have z := (Matrix.isNilpotent_trace_of_isNilpotent nil).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_sum, Fintype.card_fin, show ((zC p).mapMatrix (mx l (Subtype.val ∘ x) u)).trace = zC p (mx l (Subtype.val ∘ x) u).trace by simp [Matrix.trace, map_sum]] at z
  rw [sub_eq_zero.1 z]
  push_cast; ring
end ProPGrothendieck.SO.A.B
