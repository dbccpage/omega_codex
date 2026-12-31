import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.HomomorphismsExtend
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RingFiltration

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
theorem fox_exists_walk_sum_eq_apply_rel_sub_apply_one {G : Type} [Group G] {g : ℕ} (x : Fin g ⊕ Fin g → G) : ∃ u v : Fin g ⊕ Fin g → G,
    (∀ S : Subgroup G, (∀ k, u k * (v k)⁻¹ ∈ S) → ∀ k, x k ∈ S) ∧
    (∀ (M : Type) [CommGroup M] (t : G →* M) i, t (u (.inl i)) = 1 ∧ t (v (.inl i)) = t (x (.inr i)) ∧ t (u (.inr i)) = t (x (.inl i)) ∧ t (v (.inr i)) = 1) ∧
    ∀ (A : Type) [AddCommGroup A] (f : G → A), ∑ k, (f (u k * x k) - f (u k) - (f (v k * x k) - f (v k))) = f (rel (x ∘ .inl) (x ∘ .inr)) - f 1 := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, x = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
  obtain ⟨P, h, k⟩ := SurfaceGroupOuterActions.C.exists_prefix_sum_telescope (fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) 1
  refine ⟨Sum.elim P fun i => P i * a i, Sum.elim (fun i => P i * (a i * b i * (a i)⁻¹)) fun i => P i * (a i * b i * (a i)⁻¹ * (b i)⁻¹), fun S s => ?_, fun M _ t i => ?_, fun A _ f => ?_⟩
  · have e : ∀ i, P i ∈ S → a i ∈ S ∧ b i ∈ S := fun i m => by
      have e1 := mul_mem (mul_mem (inv_mem m) (s (.inl i))) m
      have e2 := mul_mem (mul_mem e1 (mul_mem (mul_mem (inv_mem m) (s (.inr i))) m)) (inv_mem e1)
      have e3 : a i ∈ S := by convert e2 using 1; simp only [Sum.elim_inl, Sum.elim_inr]; group
      exact ⟨e3, by convert mul_mem (mul_mem (inv_mem e3) (inv_mem e1)) e3 using 1; simp only [Sum.elim_inl]; group⟩
    have := h S (one_mem _) fun i m => mul_mem (mul_mem (mul_mem (e i m).1 (e i m).2) (inv_mem (e i m).1)) (inv_mem (e i m).2)
    rintro (i | i)
    exacts [(e i (this i)).1, (e i (this i)).2]
  · have : t (P i) = 1 := h t.ker (one_mem _) (fun i _ => by simp) i
    simp [this]
  · have := k A f
    rw [one_mul] at this
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
    simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, inv_mul_cancel, mul_one]
    abel
section
variable {V A : Type} [Group V] [AddCommGroup A]
def isNormalizedTwoCocycle (z : V → V → A) : Prop := (∀ a, z 1 a = 0) ∧ ∀ a b c, z a b + z (a * b) c = z b c + z a (b * c)
@[ext] structure jsE {z : V → V → A} (h : isNormalizedTwoCocycle z) where
  s : A
  g : V
instance {z : V → V → A} (h : isNormalizedTwoCocycle z) : Mul (jsE h) := ⟨fun a b => ⟨a.s + b.s + z a.g b.g, a.g * b.g⟩⟩
instance {z : V → V → A} (h : isNormalizedTwoCocycle z) : One (jsE h) := ⟨⟨0, 1⟩⟩
instance {z : V → V → A} (h : isNormalizedTwoCocycle z) : Inv (jsE h) := ⟨fun a => ⟨-a.s - z a.g⁻¹ a.g, a.g⁻¹⟩⟩
instance {z : V → V → A} (h : isNormalizedTwoCocycle z) : Group (jsE h) := Group.ofLeftAxioms
  (fun a b c => jsE.ext (show a.s + b.s + z a.g b.g + c.s + z (a.g * b.g) c.g = a.s + (b.s + c.s + z b.g c.g) + z a.g (b.g * c.g) by
    linear_combination (norm := abel1) h.2 a.g b.g c.g) (mul_assoc _ _ _))
  (fun a => jsE.ext (show 0 + a.s + z 1 a.g = a.s by simp [h.1]) (one_mul _))
  fun a => jsE.ext (show -a.s - z a.g⁻¹ a.g + a.s + z a.g⁻¹ a.g = 0 by abel) (inv_mul_cancel _)
theorem twoCocycle_split_on_freeGroup {I : Type} (x : I → V) {z : V → V → A} (h : isNormalizedTwoCocycle z) : ∃ E : FreeGroup I → A, ∀ a b, E (a * b) = E a + E b + z (FreeGroup.lift x a) (FreeGroup.lift x b) := by
  let φ := FreeGroup.lift fun i => (⟨0, x i⟩ : jsE h)
  have : (MonoidHom.mk' (fun a : jsE h => a.g) fun _ _ => rfl).comp φ = FreeGroup.lift x := FreeGroup.ext_hom _ _ fun i => by simp [φ]
  exact ⟨fun a => (φ a).s, fun a b => by rw [← this]; simp only [map_mul]; rfl⟩
end
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [TotallyDisconnectedSpace V] {g : ℕ} {x : Fin g ⊕ Fin g → V}
theorem twoCocycle_split_of_relation_eq_zero (hP : ProP p V) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) {z : V → V → ℂ_[p]} (c : Continuous fun w : V × V => z w.1 w.2) (h : isNormalizedTwoCocycle z) {E : FreeGroup (Fin g ⊕ Fin g) → ℂ_[p]}
    (hE : ∀ a b, E (a * b) = E a + E b + z (FreeGroup.lift x a) (FreeGroup.lift x b)) (r : E (rel (.of ∘ .inl) (.of ∘ .inr)) = 0) :
    ∃ e : V → ℂ_[p], Continuous e ∧ ∀ a b, e (a * b) = e a + e b + z a b := by
  set π := FreeGroup.lift x
  let B : ℕ → AddSubgroup ℂ_[p] := fun n => (IsUltrametricDist.ball_openAddSubgroup ℂ_[p] (show 0 < 1 / (n + 1 : ℝ) by positivity)).toAddSubgroup
  have b : ∀ n t, t ∈ B n ↔ ‖t‖ < 1 / (n + 1 : ℝ) := fun n t => mem_ball_zero_iff
  let N : ℕ → Subgroup (FreeGroup (Fin g ⊕ Fin g)) := fun n =>
    { carrier := {f | ∀ a b, E (a * f * b) - E (a * b) ∈ B n}
      one_mem' := fun a b => by simp
      mul_mem' := fun {f f'} s t a b => by simpa [mul_assoc] using add_mem (t (a * f) b) (s a b)
      inv_mem' := fun {f} s a b => by simpa [mul_assoc] using neg_mem (s (a * f⁻¹) b) }
  have : ∀ n, (N n).Normal := fun n => ⟨fun f s y a b => by simpa [mul_assoc] using s (a * y) (y⁻¹ * b)⟩
  have k : ∀ a f b, E (a * f * b) - E (a * b) = E f + z (π f) (π b) + (z (π a) (π f * π b) - z (π a) (π b)) := fun a f b => by rw [mul_assoc, hE, hE, hE, map_mul]; ring
  refine Exists.elim (PadicSimpsonCocycles.exists_continuous_extension_of_freeGroup x sf N (fun i j o f s a y => (b _ _).2 (((b _ _).1 (s a y)).trans_le (by gcongr))) (fun n => ?_) (fun n a y => ?_) E _ tendsto_one_div_add_atTop_nhds_zero_nat
    fun n f f' s => by rw [dist_comm, dist_eq_norm]; simpa using ((b _ _).1 (s f 1)).le) fun e ⟨c1, c2⟩ => ?_
  rotate_left 2
  · have dr := SurfaceGroupOuterActions.A.denseRange_freeGroup_lift_of_isProPSurfaceGroup hP sf
    rw [Sum.elim_comp_inl_inr] at dr
    exact ⟨e, c1, dr.induction_on₂ (p := fun a b => e (a * b) = e a + e b + z a b) (isClosed_eq (by fun_prop) (((c1.comp continuous_fst).add (c1.comp continuous_snd)).add c))
      fun a b => by rw [← map_mul, c2, c2, c2, hE]⟩
  swap
  · rw [k, r, PadicSimpsonCocycles.map_surface_relator₃, show π ∘ .of ∘ .inl = x ∘ .inl from funext fun i => FreeGroup.lift_apply_of, show π ∘ .of ∘ .inr = x ∘ .inr from funext fun i => FreeGroup.lift_apply_of, sf.2.1]
    simp [h.1]
  have o : IsOpen (B n : Set ℂ_[p]) := Metric.isOpen_ball
  have t : ∀ᶠ u in 𝓝 (1 : V), ∀ w ∈ (Set.univ : Set (V × V)), z u w.2 ∈ B n ∧ z w.1 (u * w.2) - z w.1 w.2 ∈ B n := isCompact_univ.eventually_forall_of_forall_eventually fun w _ =>
    ((c.comp (f := fun q : V × V × V => (q.1, q.2.2)) (by fun_prop)).continuousAt.eventually_mem (o.mem_nhds (by simp [h.1]))).and
      (((c.comp (f := fun q : V × V × V => (q.2.1, q.1 * q.2.2)) (by fun_prop)).sub (c.comp continuous_snd)).continuousAt.eventually_mem (o.mem_nhds (by simp)))
  obtain ⟨W, w1, w2, w3⟩ := mem_nhds_iff.1 t
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one w2 w3
  have u : ∀ f, π f ∈ U → ∀ a b, z (π f) b ∈ B n ∧ z a (π f * b) - z a b ∈ B n := fun f m a b => w1 (hU m) (a, b) trivial
  obtain ⟨j, hj⟩ := hP U.toSubgroup U.isOpen U.isNormal'
  let D := U.toSubgroup.comap π
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : D.FiniteIndex := ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  let θ : D →* Multiplicative (ℂ_[p] ⧸ B n) := .mk' (fun f => .ofAdd (E f)) fun a b => by
    rw [← ofAdd_add, Subgroup.coe_mul, hE, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 (u a a.2 1 _).1, add_zero]; rfl
  have m : θ.ker ≤ (N n).subgroupOf D := fun f s a y => by
    rw [k]; exact add_mem (add_mem ((QuotientAddGroup.eq_zero_iff _).1 s) (u _ f.2 1 _).1) (u _ f.2 _ _).2
  have q : ∀ f, ∃ i, θ f ^ p ^ i = 1 := fun f => by
    obtain ⟨i, s⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (SurfaceGroupOuterActions.A.r1_p (p := p))).mul_const (E f)).eventually_mem (o.mem_nhds (by simp))).exists
    exact ⟨i, (QuotientAddGroup.eq_zero_iff (p ^ i • E f)).2 (by simpa using s)⟩
  have : Finite θ.range := CommGroup.finite_of_fg_isMulTorsion _ fun ⟨_, f, s⟩ => by
    obtain ⟨i, s'⟩ := q f
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ i, pow_pos (Fact.out : p.Prime).pos _, Subtype.ext (s ▸ s')⟩
  have := Subgroup.finiteIndex_of_le m
  have : (N n ⊓ D).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (inf_le_right : N n ⊓ D ≤ D), Subgroup.inf_relIndex_right]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero Subgroup.FiniteIndex.index_ne_zero⟩
  have := Subgroup.finiteIndex_of_le (inf_le_left : N n ⊓ D ≤ _)
  refine ⟨inferInstance, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨i, s⟩ := q ⟨a ^ p ^ j, show π _ ∈ U.toSubgroup by rw [map_pow, ← hj]; exact Subgroup.pow_index_mem _ _⟩
  refine ⟨j + i, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, pow_add, pow_mul]
  exact m ((map_pow _ _ _).trans s)
theorem exists_obstruction_two_cocycle_coboundary (hP : ProP p V) (sf : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) : ∃ u v : Fin g ⊕ Fin g → V,
    (∀ S : Subgroup V, IsClosed (S : Set V) → (∀ k, u k * (v k)⁻¹ ∈ S) → ∀ y, y ∈ S) ∧
    (∀ (M : Type) [CommGroup M] (t : V →* M) i, t (u (.inl i)) = 1 ∧ t (v (.inl i)) = t (x (.inr i)) ∧ t (u (.inr i)) = t (x (.inl i)) ∧ t (v (.inr i)) = 1) ∧
    (∀ (z : V → V → ℂ_[p]) (e : V → ℂ_[p]), (∀ a b, e (a * b) = e a + e b + z a b) → ∑ k, (z (u k) (x k) - z (v k) (x k)) = 0) ∧
    ∀ z : V → V → ℂ_[p], (Continuous fun w : V × V => z w.1 w.2) → isNormalizedTwoCocycle z → ∑ k, (z (u k) (x k) - z (v k) (x k)) = 0 → ∃ e : V → ℂ_[p], Continuous e ∧ ∀ a b, e (a * b) = e a + e b + z a b := by
  obtain ⟨u, v, a, b, c⟩ := fox_exists_walk_sum_eq_apply_rel_sub_apply_one (FreeGroup.of : Fin g ⊕ Fin g → _)
  set π := FreeGroup.lift x
  have o : ∀ i, π (.of i) = x i := fun i => FreeGroup.lift_apply_of
  refine ⟨π ∘ u, π ∘ v, fun S s k => SurfaceGroupOuterActions.M.mk_dense hP sf S s fun i => ?_, fun M _ t i => by simpa [o] using b M (t.comp π) i, fun z e k => ?_, fun z s k t => ?_⟩
  · rw [Sum.elim_comp_inl_inr, ← o]
    exact a (S.comap π) (fun j => by simpa using k j) i
  · have := c _ (e ∘ π)
    simp only [Function.comp_apply, map_mul, o, k] at this
    rw [PadicSimpsonCocycles.map_surface_relator₃, show π ∘ .of ∘ .inl = x ∘ .inl from funext fun i => o _, show π ∘ .of ∘ .inr = x ∘ .inr from funext fun i => o _, sf.2.1, map_one, sub_self] at this
    exact (Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply]; ring).trans this
  · obtain ⟨E, hE⟩ := twoCocycle_split_on_freeGroup x k
    refine twoCocycle_split_of_relation_eq_zero hP sf s k hE ?_
    have e1 : E 1 = 0 := by simpa [k.1] using hE 1 1
    have := c _ E
    rw [e1, sub_zero] at this
    rw [← this, ← t]
    exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp_apply, hE, FreeGroup.lift_apply_of]; ring
end ProPGrothendieck.IR
