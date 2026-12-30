import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.PairingCommuting
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.Part04

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {X : Subgroup Y.Q → Subgroup Y.Q} {V V' : Subgroup Y.Q}
theorem t0_s (O : Subgroup Y.Q) (i : ℕ) : FrattiniTowerStep X O (i + 1) = FrattiniTowerStep X (FrattiniTowerStep X O i) 1 := Function.iterate_succ_apply' _ _ _
theorem t0_ad (O : Subgroup Y.Q) (i j : ℕ) : FrattiniTowerStep X O (j + i) = FrattiniTowerStep X (FrattiniTowerStep X O i) j := Function.iterate_add_apply _ _ _ _
theorem t0_one {A : Type} [AddGroup A] [TopologicalSpace A] {f : Y.Q → A} (h : IsZeroExtendedHom V f) : f 1 = 0 := by simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
theorem t0_mem {y} : y ∈ FrattiniTowerStep X V 1 ↔ y ∈ V ∧ ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → (∀ b ∈ X V, f b = 0) → f y = 0 := by
  let S : Subgroup Y.Q :=
    { carrier := {y ∈ V | ∀ f : Y.Q → ZMod p, IsZeroExtendedHom V f → (∀ b ∈ X V, f b = 0) → f y = 0}
      mul_mem' := fun {a b} u v => ⟨mul_mem u.1 v.1, fun f h k => by rw [h.2.2 _ u.1 _ v.1, u.2 f h k, v.2 f h k, add_zero]⟩
      one_mem' := ⟨one_mem _, fun f h _ => t0_one h⟩
      inv_mem' := fun {a} u => ⟨inv_mem u.1, fun f h k => by simpa [t0_one h, u.2 f h k] using (h.2.2 a u.1 a⁻¹ (inv_mem u.1)).symm⟩ }
  exact (by rw [Subgroup.closure_eq] : y ∈ Subgroup.closure (S : Set Y.Q) ↔ y ∈ S)
theorem t0_le1 : FrattiniTowerStep X V 1 ≤ V := fun _ m => (t0_mem.1 m).1
theorem t0_x1 (h : X V ≤ V) : X V ≤ FrattiniTowerStep X V 1 := fun y m => t0_mem.2 ⟨h m, fun _ _ k => k y m⟩
theorem forms_mod_p_basis (o : IsOpen (V : Set Y.Q)) {h : ℕ} {x : Fin h ⊕ Fin h → V} {l} (s : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (b : IsDualBasisOfForms (p := p) V l (Subtype.val ∘ x)) {f : Y.Q → ZMod p} (a : IsZeroExtendedHom V f) {y} (m : y ∈ V) :
    f y = ∑ i, PadicInt.toZMod (l i y) * f (x i) :=
  mem_closed_subgroup_of_generators_mem₃ o s ((MonoidHom.mk' (fun y : V => Multiplicative.ofAdd (f y)) fun u v => a.2.2 _ u.2 _ v.2).eqLocus (.mk' (fun y : V => .ofAdd (∑ i, PadicInt.toZMod (l i y) * f (x i))) fun u v =>
    congrArg Multiplicative.ofAdd (by simp only [Subgroup.coe_mul, (b.1 _).1.2.2 _ u.2 _ v.2, map_add, add_mul, Finset.sum_add_distrib]; rfl)))
    (isClosed_eq (f := fun y : V => f y) (g := fun y : V => ∑ i, PadicInt.toZMod (l i y) * f (x i)) (a.1.comp continuous_subtype_val)
      (continuous_finsetSum _ fun i _ => ((continuous_padicInt_toZMod₄.comp (b.1 i).1.1).comp continuous_subtype_val).mul continuous_const))
    (fun j => congrArg Multiplicative.ofAdd (by simp [show ∀ i j, l i (x j) = if i = j then 1 else 0 from fun i => (b.1 i).2.2, apply_ite PadicInt.toZMod])) ⟨y, m⟩
theorem t0_o1 (o : IsOpen (V : Set Y.Q)) : IsOpen (FrattiniTowerStep X V 1 : Set Y.Q) := by
  obtain ⟨h, x, l, s, b⟩ := exists_surface_generators_dual_basis Y o
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset ((o.inter (isOpen_iInter_of_finite fun i => (isOpen_discrete {(0 : ZMod p)}).preimage (continuous_padicInt_toZMod₄.comp (b.1 i).1.1))).mem_nhds
    ⟨one_mem _, Set.mem_iInter.2 fun i => by simp [t0_one (b.1 i).1]⟩) fun y m => t0_mem.2 ⟨m.1, fun f a _ => (forms_mod_p_basis o s b a m.1).trans (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (Set.mem_iInter.1 m.2 i) _)⟩)
theorem t0_op (o : IsOpen (V : Set Y.Q)) (i : ℕ) : IsOpen (FrattiniTowerStep X V i : Set Y.Q) := i.rec o fun i q => t0_s V i ▸ t0_o1 q
theorem frattiniTowerStep_succ_le (i : ℕ) : FrattiniTowerStep X V (i + 1) ≤ FrattiniTowerStep X V i := t0_s V i ▸ t0_le1
theorem t0_le (i : ℕ) : FrattiniTowerStep X V i ≤ V := i.rec le_rfl fun i q => (frattiniTowerStep_succ_le i).trans q
theorem t0_m1 (o : IsOpen (V : Set Y.Q)) {k : MulAut Y.Q} (c : Continuous k) (ks : PreservesSubgroupFamily X k) (e : V.map k.toMonoidHom = V) : (FrattiniTowerStep X V 1).map k.toMonoidHom = FrattiniTowerStep X V 1 := by
  have kv : ∀ {w}, k w ∈ V ↔ w ∈ V := fun {w} => ⟨fun q => by
    rw [← e] at q
    obtain ⟨w', a, r⟩ := q
    exact k.injective r ▸ a, fun q => e ▸ Subgroup.mem_map_of_mem _ q⟩
  have le : (FrattiniTowerStep X V 1).map k.toMonoidHom ≤ FrattiniTowerStep X V 1 := by
    rintro _ ⟨y, m, rfl⟩
    have t := t0_mem.1 m
    refine t0_mem.2 ⟨kv.2 t.1, fun f a z => t.2 (f ∘ k) ⟨a.1.comp c, fun w n => a.2.1 _ (mt kv.1 n), fun u hu v hv => (congrArg f (map_mul k u v)).trans (a.2.2 _ (kv.2 hu) _ (kv.2 hv))⟩ fun b hb => z _ ?_⟩
    have := ks V o b hb
    rwa [e] at this
  have := (FrattiniTowerStep X V 1).quotient_finite_of_isOpen (t0_o1 o)
  have r := Subgroup.relIndex_mul_index le
  rw [show ((FrattiniTowerStep X V 1).map k.toMonoidHom).index = _ from Subgroup.index_map_equiv _ k] at r
  exact le.antisymm (Subgroup.relIndex_eq_one.1 (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite) (r.trans (one_mul _).symm)))
theorem t0_mp (o : IsOpen (V : Set Y.Q)) {k : MulAut Y.Q} (c : Continuous k) (ks : PreservesSubgroupFamily X k) (e : V.map k.toMonoidHom = V) (i : ℕ) : (FrattiniTowerStep X V i).map k.toMonoidHom = FrattiniTowerStep X V i :=
  i.rec e fun i q => by rw [t0_s]; exact t0_m1 (t0_op o i) c ks q
end ProPGrothendieck.SO.U
