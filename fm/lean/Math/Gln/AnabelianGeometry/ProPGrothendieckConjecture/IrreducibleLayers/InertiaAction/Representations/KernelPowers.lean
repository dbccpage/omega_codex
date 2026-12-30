import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.ConjugationByPoint

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Multiplicative Module ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open ProPGrothendieck.MarkedExtensions₂ (HyperbolicMarkedExtension)
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem xa_cst {Y : Type} [TopologicalSpace Y] [T2Space Y] {φ : ℤ_[p] → Y} (c : Continuous φ) (h : ∀ s, φ (s + 1) = φ s) (s) : φ s = φ 0 :=
  congrFun (PadicInt.denseRange_natCast.equalizer c continuous_const (funext fun k => show φ k = φ 0 from k.rec (by simp) fun k i => by rw [Nat.cast_succ, h, i])) s
section
variable {C V V' : Type} [Field C] [AddCommGroup V] [Module C V] [AddCommGroup V'] [Module C V']
theorem xa_ae {S : End C V} {T : End C V'} {f : V →ₗ[C] V'} (h : ∀ v, f (S v) = T (f v)) (P : Polynomial C) (v) : f (Polynomial.aeval S P v) = Polynomial.aeval T P (f v) := by
  induction P using Polynomial.induction_on generalizing v with
  | C a => simp
  | add P Q a b => simp [a, b]
  | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, map_mul _ _ Polynomial.X, End.mul_apply, End.mul_apply, i, Polynomial.aeval_X, Polynomial.aeval_X, h]
variable [Module.Finite C V]
theorem xa_inv (z : (End C V)ˣ) (h : z.1.IsSemisimple) : z.inv.IsSemisimple := by
  obtain ⟨b, e⟩ := LinearMap.surjective_of_injective (f := LinearMap.mulLeft C (⟨z, Algebra.self_mem_adjoin_singleton C _⟩ : Algebra.adjoin C {z.1})) (fun a b e => Subtype.ext (z.mul_right_inj.1 (congrArg Subtype.val e))) 1
  exact h.of_mem_adjoin_singleton ((show z.inv = b from Units.inv_eq_of_mul_eq_one_right (congrArg Subtype.val e)) ▸ b.2)
theorem xa_ad [PerfectField C] (z : (End C V)ˣ) (h : z.1.IsSemisimple) : End.IsSemisimple (LinearMap.mulLeft C z.1 * LinearMap.mulRight C z.inv) := by
  refine End.IsSemisimple.mul_of_commute (LinearMap.commute_mulLeft_right _ _) (End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree ?_) (End.isSemisimple_of_squarefree_aeval_eq_zero (xa_inv z h).minpoly_squarefree ?_)
  · exact (Polynomial.aeval_algHom_apply (Algebra.lmul C _) z.1 _).trans (by simp)
  · have : ∀ (P : Polynomial C) a, Polynomial.aeval (LinearMap.mulRight C z.inv) P a = a * Polynomial.aeval z.inv P := fun P a => by
      induction P using Polynomial.induction_on' with
      | add P Q s t => simp only [map_add, LinearMap.add_apply, s, t, mul_add]
      | monomial k b => simp [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact LinearMap.ext fun a => by rw [this, minpoly.aeval, mul_zero]; rfl
end
theorem xa_q {C V : Type} [Field C] [PerfectField C] [AddCommGroup V] [Module C V] [Module.Finite C V] (A : Subalgebra C (End C V)) (Z : (End C V)ˣ) (ν : End C V) (s : Z.1.IsSemisimple) (zA : ∀ a ∈ A, Z * a * Z.inv ∈ A) (m : ν ∈ A)
    (c : ∀ a ∈ A, Commute ν a) (d : Commute ν Z) : ∃ (R : Type) (_ : Ring R) (_ : Algebra C R) (_ : Module.Finite C R) (π : A →ₐ[C] R) (α : R ≃ₐ[C] R) (f : End C V →ₗ[C] R), Function.Surjective π ∧
      (∀ a, π a = 0 ↔ ∃ b ∈ A, a.1 = b * ν) ∧ (∀ a ∈ A, α (f a) = f (Z * a * Z.inv)) ∧ End.IsSemisimple α.toLinearMap ∧ ∀ a : A, f a = π a := by
  let I : Ideal A := Ideal.span {⟨ν, m⟩}
  have hI : ∀ a, a ∈ I ↔ ∃ b ∈ A, a.1 = b * ν := fun a => Ideal.mem_span_singleton'.trans ⟨fun ⟨b, e⟩ => ⟨b, b.2, e ▸ rfl⟩, fun ⟨b, u, e⟩ => ⟨⟨b, u⟩, Subtype.ext e.symm⟩⟩
  have : I.IsTwoSided := ⟨fun b h => ((hI _).1 h).elim fun a e => (hI _).2 ⟨a * b, mul_mem e.1 b.2, by rw [Subalgebra.coe_mul, e.2, mul_assoc, (c b b.2).eq, mul_assoc]⟩⟩
  let β : A →ₐ[C] A := ((MulSemiringAction.toAlgHom C _ (ConjAct.toConjAct Z)).comp A.val).codRestrict A fun a => zA a a.2
  have bs : Function.Surjective β := LinearMap.surjective_of_injective (f := β.toLinearMap) fun a b e => Subtype.ext (MulAction.injective (ConjAct.toConjAct Z) (congrArg Subtype.val e))
  let π := Ideal.Quotient.mkₐ C I
  have hπ := Ideal.Quotient.mkₐ_surjective C I
  have : Module.Finite C (A ⧸ I) := .of_surjective π.toLinearMap hπ
  let α := Ideal.Quotient.liftₐ I (π.comp β) fun a h => ((hI _).1 h).elim fun b e => Ideal.Quotient.eq_zero_iff_mem.2 ((hI _).2 ⟨_, zA b e.1, show Z * a.1 * Z.inv = _ by
    rw [e.2, ← mul_assoc, mul_assoc, mul_assoc _ Z.inv]; exact congrArg _ d.units_inv_right⟩)
  have as : Function.Surjective α := .of_comp (g := π) (hπ.comp bs)
  obtain ⟨r, e⟩ := A.val.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have hf : ∀ a : A, π (r a) = π a := fun a => congrArg π (LinearMap.congr_fun e a)
  refine ⟨_, _, _, this, π, .ofBijective α ⟨(LinearMap.injective_iff_surjective (f := α.toLinearMap)).2 as, as⟩, π.toLinearMap ∘ₗ r, hπ, fun a => Ideal.Quotient.eq_zero_iff_mem.trans (hI a),
    fun a u => (congrArg α (hf ⟨a, u⟩)).trans (hf (β ⟨a, u⟩)).symm, End.isSemisimple_of_squarefree_aeval_eq_zero (xa_ad Z s).minpoly_squarefree (LinearMap.ext (hπ.forall.2 fun a => ?_)), hf⟩
  refine (xa_ae (S := β.toLinearMap) (f := π.toLinearMap) (fun _ => rfl) _ a).symm.trans ((congrArg π (Subtype.ext ?_)).trans (map_zero π))
  exact (xa_ae (f := A.val.toLinearMap) (fun a => mul_assoc _ _ _) _ a).trans (LinearMap.congr_fun (minpoly.aeval _ _) _)
variable {g n : ℕ} {X : HyperbolicMarkedExtension p g n} {N : Type} [Group N] [TopologicalSpace N] [Pf N] (q : N →ₜ* X.E) (c : Multiplicative ℤ_[p] →ₜ* N) (k : ℕ) (U : Subgroup N)
def Gd : Prop := IsOpen (U : Set N) ∧ U.Normal ∧ (∀ s, c (ofAdd (p ^ k * s)) ∈ U) ∧ ∀ x ∈ U, q x = 1 → ∃ s, c (ofAdd (p ^ k * s)) = x
def lf (e : X.E) : N := if h : ∃ x ∈ U, q x = e then h.choose else 1
variable {q c k U} (sj : Function.Surjective q) (cq : ∀ x, (q x = 1 ↔ ∃ s, c s = x) ∧ ∀ s, x * c (ofAdd s) * x⁻¹ = c (ofAdd (X.χ (X.M.π (q x)) * s)))
omit [Pf N] in
theorem lift_mem_and_map_lift {e} (h : ∃ x ∈ U, q x = e) : lf q U e ∈ U ∧ q (lf q U e) = e := by rw [lf, dif_pos h]; exact h.choose_spec
include cq in
theorem xa_U {V} (v : V ∈ 𝓝 (1 : N)) : ∀ᶠ k in atTop, ∃ U, Gd q c k U ∧ (U : Set N) ⊆ V := by
  obtain ⟨V₀, v0⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 v)
  filter_upwards [eventually_pow_mul_mem_openSubgroup c V₀.toOpenSubgroup] with k h
  let C := (Ideal.span {(p : ℤ_[p]) ^ k}).toAddSubgroup.toSubgroup.map c.toMonoidHom
  have m : ∀ x, x ∈ C ↔ ∃ s, c (ofAdd (p ^ k * s)) = x := fun x => ⟨fun ⟨r, a, e⟩ => (Ideal.mem_span_singleton (x := r.toAdd).1 a).imp fun s t => (congrArg (c ∘ ofAdd) t.symm).trans e, fun ⟨s, e⟩ => ⟨_, Ideal.mem_span_singleton (α := ℤ_[p]).2 ⟨s, rfl⟩, e⟩⟩
  have : C.Normal := ⟨fun x a y => by obtain ⟨s, rfl⟩ := (m x).1 a; exact (m _).2 ⟨_, by rw [(cq y).2, mul_left_comm]⟩⟩
  have o : IsOpen (C.comap c.toMonoidHom : Set (Multiplicative ℤ_[p])) := Subgroup.isOpen_of_mem_nhds (g := 1) _ (mem_of_superset (Metric.closedBall_mem_nhds (0 : ℤ_[p]) (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) (-k : ℤ)))
    fun s a => ⟨s, (PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 (mem_closedBall_zero_iff.1 a), rfl⟩)
  obtain ⟨U₀, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (V₀.isOpen.inter (o.isClosed_compl.isCompact.image c.continuous).isClosed.isOpen_compl) ⟨V₀.one_mem, fun ⟨s, a, e⟩ => a (show c s ∈ C from e.symm ▸ one_mem C)⟩
  refine ⟨U₀.toSubgroup ⊔ C, ⟨Subgroup.isOpen_mono le_sup_left U₀.isOpen, inferInstance, fun s => Subgroup.mem_sup_right ((m _).2 ⟨s, rfl⟩), fun x a e => (m x).1 ?_⟩,
    fun x a => interior_subset (v0 ((sup_le (fun y b => (u b).1) fun y b => ((m y).1 b).elim fun s t => t ▸ h s : _ ≤ V₀.toSubgroup) a))⟩
  obtain ⟨y, b, w, d, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 a
  obtain ⟨s, rfl⟩ := (cq y).1.1 (by rwa [map_mul, (cq w).1.2 (d.imp fun _ => And.right), mul_one] at e)
  exact mul_mem (not_not.1 fun r => (u b).2 ⟨s, r, rfl⟩) d
include sj in
theorem xa_op : IsOpenMap q := q.toMonoidHom.isOpenMap_of_sigmaCompact sj q.continuous
variable (gd : Gd q c k U)
include gd
omit [Pf N] in
theorem exists_lf_apply_eq_mul {x} (h : x ∈ U) : ∃ s, lf q U (q x) = x * c (ofAdd (p ^ k * s)) := by
  obtain ⟨a, b⟩ := lift_mem_and_map_lift (q := q) ⟨x, h, rfl⟩
  exact (gd.2.2.2 _ (mul_mem (inv_mem h) a) (by simp [b])).imp fun s e => by rw [e, mul_inv_cancel_left]
theorem invariant_mul_and_lf_of_invariant {Y : Type} [TopologicalSpace Y] [T2Space Y] {Φ : N → Y} (cΦ : Continuous Φ) {G : Subgroup N} (m : ∀ s, c s ∈ G) (h : ∀ x ∈ U ⊓ G, Φ (x * c (ofAdd (p ^ k))) = Φ x) {x} (a : x ∈ U ⊓ G) :
    (∀ s, Φ (x * c (ofAdd (p ^ k * s))) = Φ x) ∧ Φ (lf q U (q x)) = Φ x := by
  have : ∀ s, Φ (x * c (ofAdd (p ^ k * s))) = Φ x := fun s => (xa_cst (cΦ.comp (continuous_const.mul (c.continuous.comp (continuous_ofAdd.comp (continuous_const_mul _)))))
    (fun s => by simpa [mul_add, ofAdd_add, mul_assoc] using h _ (mul_mem a ⟨gd.2.2.1 s, m _⟩)) s).trans (by simp)
  exact ⟨this, (exists_lf_apply_eq_mul gd a.1).elim fun s e => e ▸ this s⟩
def xO : OpenSubgroup X.E := ⟨U.map q.toMonoidHom, xa_op sj _ gd.1⟩
abbrev yO : OpenSubgroup X.F := (xO sj gd).comap X.M.j.toMonoidHom X.M.j.continuous
theorem lf_mem_ker_and_section_of_mem_yO {y} (h : y ∈ yO sj gd) : lf q U (X.M.j y) ∈ U ⊓ (X.M.π.comp q).toMonoidHom.ker ∧ q (lf q U (X.M.j y)) = X.M.j y :=
  ⟨⟨(lift_mem_and_map_lift h).1, (congrArg X.M.π (lift_mem_and_map_lift h).2).trans (Mx_proj_comp_j _ _)⟩, (lift_mem_and_map_lift h).2⟩
variable {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : N →* Matrix ι ι ℚ_[p]} (cρ : Continuous ρ)
include cq cρ
theorem xa_am {V : Type} [AddCommGroup V] [Module ℂ_[p] V] [Module.Finite ℂ_[p] V] (Φ : End ℂ_[p] (ι → ℂ_[p]) →ₗ[ℂ_[p]] V)
    (h : ∀ x ∈ U ⊓ (X.M.π.comp q).toMonoidHom.ker, Φ (li (ρ (x * c (ofAdd (p ^ k))))) = Φ (li (ρ x))) : IsAdmissibleFunction (yO sj gd) fun y => Φ (li (ρ (lf q U (X.M.j y)))) := by
  set G := U ⊓ (X.M.π.comp q).toMonoidHom.ker
  have := gd.2.1
  have cm : ∀ s, c s ∈ (X.M.π.comp q).toMonoidHom.ker := fun s => (congrArg X.M.π ((cq _).1.2 ⟨s, rfl⟩)).trans (map_one _)
  let A : Submodule ℚ_[p] (Dual ℚ_[p] (Matrix ι ι ℚ_[p])) := ⨅ x ∈ G, LinearMap.ker (LinearMap.applyₗ (ρ (x * c (ofAdd (p ^ k))) - ρ x))
  have mA : ∀ μ, μ ∈ A ↔ ∀ x ∈ G, μ (ρ (x * c (ofAdd (p ^ k)))) = μ (ρ x) := fun μ => by simp [A, sub_eq_zero]
  have I := fun μ (a : μ ∈ A) x (b : x ∈ G) => invariant_mul_and_lf_of_invariant gd (Φ := fun x => μ (ρ x)) (μ.continuous_of_finiteDimensional.comp cρ) cm ((mA μ).1 a) b
  obtain ⟨T, T1, T0⟩ : ∃ T : Dual ℚ_[p] (Matrix ι ι ℚ_[p]) →ₗ[ℚ_[p]] X.F → ℚ_[p], (∀ μ, ∀ y ∈ yO sj gd, T μ y = μ (ρ (lf q U (X.M.j y)))) ∧ ∀ μ, ∀ y ∉ yO sj gd, T μ y = 0 :=
    ⟨LinearMap.pi fun y => if y ∈ yO sj gd then LinearMap.applyₗ (ρ (lf q U (X.M.j y))) else 0, fun μ y w => by rw [LinearMap.pi_apply, if_pos w]; rfl, fun μ y w => by rw [LinearMap.pi_apply, if_neg w]; rfl⟩
  clear_value A
  have st : ∀ (a b : N) (t : X.F → X.F), (∀ x, a * x * b ∈ G ↔ x ∈ G) → (∀ y, X.M.j (t y) = q a * X.M.j y * q b) → ∀ f ∈ A.map T, f ∘ t ∈ A.map T := by
    rintro a b t u v _ ⟨μ, m, rfl⟩
    refine ⟨μ ∘ₗ LinearMap.mulLeftRight _ (ρ a, ρ b), (mA _).2 fun x w => ?_, funext fun y => ?_⟩
    · have := (I μ m _ ((u x).2 w)).1 (X.χ (X.M.π (q b⁻¹)))
      rw [mul_comm (_ ^ k : ℤ_[p]), ← (cq _).2] at this
      simpa [mul_assoc] using this
    by_cases w : y ∈ yO sj gd
    · have e : q (a * lf q U (X.M.j y) * b) = X.M.j (t y) := by rw [v, map_mul, map_mul, (lf_mem_ker_and_section_of_mem_yO sj gd w).2]
      have o := (u _).2 (lf_mem_ker_and_section_of_mem_yO sj gd w).1
      have := (I μ m _ o).2
      rw [e] at this
      rw [T1 _ _ w, Function.comp, T1 _ (t y) ⟨_, o.1, e⟩, this, map_mul ρ, map_mul ρ]; rfl
    · have : t y ∉ yO sj gd := fun r => w ⟨a⁻¹ * lf q U (X.M.j (t y)) * b⁻¹, ((u _).1 (by simpa only [mul_assoc, mul_inv_cancel_left, inv_mul_cancel, mul_one] using (lf_mem_ker_and_section_of_mem_yO sj gd r).1)).1, by
        change q _ = X.M.j y
        rw [map_mul, map_mul, (lf_mem_ker_and_section_of_mem_yO sj gd r).2, v]; simp [mul_assoc]⟩
      rw [T0 _ _ w, Function.comp, T0 _ _ this]
  refine ⟨inferInstance, A.map T, ⟨inferInstance, fun f m => ⟨?_, ?_, fun x u => ⟨st _ 1 _ (fun y => by rw [mul_one, G.mul_mem_cancel_left (lf_mem_ker_and_section_of_mem_yO sj gd u).1]) (fun y => by simp [(lf_mem_ker_and_section_of_mem_yO sj gd u).2]) f m,
    st 1 _ _ (fun y => by rw [one_mul, G.mul_mem_cancel_right (lf_mem_ker_and_section_of_mem_yO sj gd u).1]) (fun y => by simp [(lf_mem_ker_and_section_of_mem_yO sj gd u).2]) f m⟩⟩, .of_forall (sj.forall.2 fun e => st e e⁻¹ _ (fun _ => Subgroup.Normal.mem_comm_iff inferInstance |>.trans (by simp))
      fun y => by rw [j_kernelConj, map_inv])⟩, fun l => ?_⟩
  · obtain ⟨μ, m, rfl⟩ := m
    refine continuous_iff_isClosed.2 fun K a => ?_
    have : T μ ⁻¹' K = X.M.j ⁻¹' (q '' (G ∩ (μ ∘ ρ) ⁻¹' K)) ∪ ((yO sj gd : Set X.F)ᶜ ∩ (fun _ => 0) ⁻¹' K) := Set.ext fun y => by
      by_cases w : y ∈ yO sj gd
      · refine .trans ⟨fun r => ⟨_, ⟨(lf_mem_ker_and_section_of_mem_yO sj gd w).1, by rwa [Set.mem_preimage, T1 _ _ w] at r⟩, (lf_mem_ker_and_section_of_mem_yO sj gd w).2⟩, fun ⟨x, r, e⟩ => ?_⟩ (or_iff_left fun r => r.1 w).symm
        rw [Set.mem_preimage, T1 _ _ w, ← e, (I μ m x r.1).2]; exact r.2
      · exact .trans (by rw [Set.mem_preimage, T0 _ _ w]; exact (and_iff_right w).symm) (or_iff_right fun ⟨x, r, e⟩ => w ⟨x, r.1.1, e⟩).symm
    rw [this]
    exact ((((((U.isClosed_of_isOpen gd.1).inter (isClosed_singleton.preimage (X.M.π.comp q).continuous)).inter (a.preimage (μ.continuous_of_finiteDimensional.comp cρ))).isCompact.image q.continuous).isClosed).preimage X.M.j.continuous).union
      ((yO sj gd).isOpen.isClosed_compl.inter (a.preimage continuous_const))
  · obtain ⟨μ, -, rfl⟩ := m
    exact T0 μ
  let ν : Matrix ι ι ℚ_[p] →ₗ[ℚ_[p]] ℂ_[p] := (l ∘ₗ Φ ∘ₗ toLin'.toLinearMap).restrictScalars _ ∘ₗ (Algebra.linearMap ℚ_[p] ℂ_[p]).mapMatrix
  let β := Module.finBasis ℚ_[p] (LinearMap.range ν)
  have : (yO sj gd : Set X.F).indicator (l ∘ fun y => Φ (li (ρ (lf q U (X.M.j y))))) = ∑ i, (β i).1 • (algebraMap ℚ_[p] ℂ_[p] ∘ T (β.coord i ∘ₗ ν.rangeRestrict)) := funext fun y => by
    by_cases w : y ∈ yO sj gd
    · rw [Set.indicator_of_mem w]
      refine (congrArg Subtype.val (β.sum_repr (ν.rangeRestrict (ρ (lf q U (X.M.j y)))))).symm.trans ?_
      rw [Finset.sum_apply, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, Function.comp, T1 _ _ w, smul_eq_mul, mul_comm, ← Algebra.smul_def]; rfl
    · rw [Set.indicator_of_notMem w]; simp [T0 _ _ w]
  rw [this]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, (mA _).2 fun x w => congrArg (β.coord i) (Subtype.ext (congrArg l (h x w))), rfl⟩, rfl⟩)
end ProPGrothendieck.IR.J2
