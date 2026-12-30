import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.Correspondences.Germ

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero.N
open IntermediateField Module Filter Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.L0 (Qb chi)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {r : ℕ} (C : Fin r → IntermediateField (Qb p) F)
section
variable {G : Type} (S : Submodule ℂ_[p] (G → ℂ_[p]))
abbrev cpDistribMulAction : DistribMulAction ℂ_[p] S := Module.toDistribMulAction
abbrev cpMulAction : MulAction ℂ_[p] S := (cpDistribMulAction S).toMulAction
abbrev cpModuleAddMonoid : AddMonoid S := AddCommMonoid.toAddMonoid
abbrev cpModuleAddZeroClass : AddZeroClass S := (cpModuleAddMonoid S).toAddZeroClass
abbrev cpDistribSMul : DistribSMul ℂ_[p] S := DistribMulAction.toDistribSMul
abbrev qpDistribMulAction : DistribMulAction ℚ_[p] S := Module.toDistribMulAction
abbrev qpMulAction : MulAction ℚ_[p] S := (qpDistribMulAction S).toMulAction
end
attribute [local instance] cpDistribMulAction cpMulAction cpModuleAddMonoid cpModuleAddZeroClass cpDistribSMul qpDistribMulAction qpMulAction
set_option synthInstance.maxHeartbeats 100000
def linearFormGerms (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) : CurveHomProduct p C →ₗ[ℚ_[p]] Fin r → PadicGermSpace p (Qb p) F where
  toFun w i := functionGerm (C i) (f ∘ (w i).1)
  map_add' _ _ := funext fun _ => (congrArg _ (funext fun _ => f.map_add _ _)).trans (map_add _ _ _)
  map_smul' c w := funext fun i => (congrArg _ (funext fun _ => f.map_smul _ _)).trans ((functionGerm (C i)).map_smul c (f ∘ (w i).1))
def j1M (g : Qb p → Qb p) (E : End ℚ_[p] (Fin r → PadicGermSpace p (Qb p) F)) : Prop := ∃ A : Fin r → Fin r → End ℚ_[p] (PadicGermSpace p (Qb p) F), (∀ i j, A i j ∈ RationalSpanOfAutomorphismsOver p g) ∧ ∀ x i, E x i = ∑ j, A i j (x j)
def actsOnGermsByMatrix (g : Qb p → Qb p) (E : End ℂ_[p] (CurveHomProduct p C)) : Prop := ∃ A, j1M g A ∧ ∀ f w, linearFormGerms C f (E w) = A (linearFormGerms C f w)
variable {C} {g g' : Qb p → Qb p}
theorem linearFormGerms_smul (f : ℂ_[p] →ₗ[ℚ_[p]] ℚ_[p]) (c : ℂ_[p]) (w : CurveHomProduct p C) : linearFormGerms C f (c • w) = linearFormGerms C (f ∘ₗ LinearMap.mulLeft _ c) w := rfl
theorem exists_linearFormGerms_eq_smul (cv : ∀ i, Cv (C i) ∅) {x : Fin r → PadicGermSpace p (Qb p) F} (h : ∀ i, x i ∈ GermSpanOfClasses p (C i)) : ∃ w, ∀ f, linearFormGerms C f w = f 1 • x := by
  choose l m e using fun i => (j1_hg (cv i)).1 (h i)
  refine ⟨fun i => ⟨_, j1_up (m i) 1⟩, fun f => funext fun i => ?_⟩
  rw [Pi.smul_apply, ← e, ← map_smul]
  exact congrArg (functionGerm (C i)) (funext fun u => (f.map_smul (l i u) 1).trans (mul_comm _ _))
theorem matrix_entries_pi_comp_proj (s : Fin r → Fin r) {b : Fin r → End ℚ_[p] (PadicGermSpace p (Qb p) F)} (h : ∀ i, b i ∈ RationalSpanOfAutomorphismsOver p g) : j1M g (LinearMap.pi fun i => b i ∘ₗ LinearMap.proj (s i)) :=
  ⟨fun i j => if j = s i then b i else 0, fun i j => by dsimp only; split_ifs; exacts [h i, zero_mem _], fun x i => by rw [Finset.sum_eq_single (s i) (fun j _ n => by simp [n]) (by simp)]; simp⟩
theorem actsOnGermsByMatrix_sum_smul {I : Type} (s : Finset I) (q : I → ℚ) {E : I → End ℂ_[p] (CurveHomProduct p C)} (h : ∀ t, actsOnGermsByMatrix C g (E t)) : actsOnGermsByMatrix C g (∑ t ∈ s, (q t : ℂ_[p]) • E t) := by
  choose A m e using h
  choose M m n using m
  refine ⟨∑ t ∈ s, (q t : ℚ_[p]) • A t, ⟨fun i j => ∑ t ∈ s, (q t : ℚ_[p]) • M t i j, fun i j => sum_mem fun t _ => (RationalSpanOfAutomorphismsOver p g).smul_mem ⟨_, SubfieldClass.ratCast_mem _ (q t)⟩ (m t i j), fun x i => ?_⟩, fun f w => ?_⟩
  · simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply, n, Finset.smul_sum]
    exact Finset.sum_comm
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, ← e]
    exact Finset.sum_congr rfl fun t _ => by rw [← map_ratCast (algebraMap ℚ_[p] ℂ_[p]), algebraMap_smul, map_smul]
theorem j1_ac (a b : ConstantPreservingAutomorphisms (Qb p) F) : ac p (a * b) = ac p a * ac p b := LinearMap.ext fun x => x.inductionOn fun f => congrArg Germ.ofFun (funext fun u => congrArg f (by group))
theorem mul_mem_endomorphisms_over_comp {A B : End ℚ_[p] (PadicGermSpace p (Qb p) F)} (a : A ∈ RationalSpanOfAutomorphismsOver p g) (b : B ∈ RationalSpanOfAutomorphismsOver p g') : A * B ∈ RationalSpanOfAutomorphismsOver p (g ∘ g') := by
  induction a, b using Submodule.span_induction₂ with
  | mem_mem _ _ a b =>
    obtain ⟨a, rfl, rfl⟩ := a
    obtain ⟨b, rfl, rfl⟩ := b
    exact Submodule.subset_span ⟨a * b, rfl, j1_ac a b⟩
  | zero_left => simp
  | zero_right => simp
  | add_left _ _ _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | add_right _ _ _ _ _ _ a b => rw [mul_add]; exact add_mem a b
  | smul_left c _ _ _ _ a => exact Submodule.smul_mem _ c a
  | smul_right c x y _ _ a => rw [show x * c • y = c • (x * y) from mul_smul_comm c.1 x y]; exact Submodule.smul_mem _ c a
theorem j1M.mul {A B : End ℚ_[p] (Fin r → PadicGermSpace p (Qb p) F)} (a : j1M g A) (b : j1M g' B) : j1M (g ∘ g') (A * B) := by
  obtain ⟨a, m, e⟩ := a
  obtain ⟨b, n, o⟩ := b
  refine ⟨fun i j => ∑ k, a i k * b k j, fun i j => sum_mem fun k _ => mul_mem_endomorphisms_over_comp (m i k) (n k j), fun x i => ?_⟩
  simp only [End.mul_apply, LinearMap.sum_apply, e, o, map_sum]
  exact Finset.sum_comm
theorem actsOnGermsByMatrix.mul {A B : End ℂ_[p] (CurveHomProduct p C)} (a : actsOnGermsByMatrix C g A) (b : actsOnGermsByMatrix C g' B) : actsOnGermsByMatrix C (g ∘ g') (A * B) :=
  let ⟨_, m, e⟩ := a; let ⟨_, n, o⟩ := b; ⟨_, m.mul n, fun f w => (e f _).trans (congrArg _ (o f w))⟩
theorem actsOnGermsByMatrix.pw {A B : End ℂ_[p] (CurveHomProduct p C)} (a : actsOnGermsByMatrix C g A) (b : actsOnGermsByMatrix C id B) (n : ℕ) : actsOnGermsByMatrix C g (A * B ^ n) := by
  induction n with
  | zero => simpa using a
  | succ n h => rw [pow_succ, ← mul_assoc]; exact h.mul b
variable [IsAlgClosed F]
theorem linearFormGerms_mem_germSpanOfClasses (rb : CompleteCurveMapsFreeValues) (cv : ∀ i, Cv (C i) ∅) (f w i) : linearFormGerms C f w i ∈ GermSpanOfClasses p (C i) := (j1_hg (cv i)).2 ⟨_, j1_dn rb (cv i) f _, rfl⟩
theorem eq_of_linearFormGerms_eq (rb : CompleteCurveMapsFreeValues) (ge : GermsNatural) (cv : ∀ i, Cv (C i) ∅) {w w' : CurveHomProduct p C} (h : ∀ f, linearFormGerms C f w = linearFormGerms C f w') : w = w' := funext fun i => Subtype.ext (funext fun u => by
  obtain ⟨e, he⟩ := (ge p F _ (cv i)).2.1
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 fun f => ?_)
  have k := fun w => (he ⟨_, j1_dn rb (cv i) f w⟩ _).1 (isGermOf_functionGerm _)
  rw [map_sub, sub_eq_zero]
  exact congrFun (congrArg Subtype.val (e.injective (Subtype.ext ((k _).symm.trans ((congrFun (h f) i).trans (k _)))))) u)
theorem linearFormGerms_symmetry_apply (rb : CompleteCurveMapsFreeValues) (ge : GermsNatural) (cv : ∀ i, Cv (C i) ∅) {σ a ρ} (h : IsCurvePermutingAction C g σ a ρ) {i} {b : ConstantPreservingAutomorphisms (Qb p) F} (e : b.1.1 = a i) (f w) : linearFormGerms C f (ρ w) (σ i) = ac p b (linearFormGerms C f w i) :=
  functionGerm_eq_of_isGermOf (cv _) ((((ge p F _ (cv i)).2.2 _ b (cv (σ i)) (fun z m => e ▸ ((h i).2.1 z).2 m) ⟨_, j1_dn rb (cv i) f _⟩ _ (isGermOf_functionGerm _)).2.1 ⟨_, j1_dn rb (cv _) f _⟩).1
    fun u v o => congrArg f ((h i).2.2 w u v (e ▸ o)))
theorem actsOnGermsByMatrix_of_symmetry (rb : CompleteCurveMapsFreeValues) (ge : GermsNatural) (cv : ∀ i, Cv (C i) ∅) {σ a ρ} (h : IsCurvePermutingAction C g σ a ρ) {b : Fin r → ConstantPreservingAutomorphisms (Qb p) F} (e : ∀ i, (b i).1.1 = a i ∧ (b i).1.2 = g) : actsOnGermsByMatrix C g ρ :=
  ⟨_, matrix_entries_pi_comp_proj σ.symm (b := fun i => ac p (b (σ.symm i))) fun i => Submodule.subset_span ⟨_, (e _).2, rfl⟩, fun f w => funext fun i => by
    have := linearFormGerms_symmetry_apply rb ge cv h (e (σ.symm i)).1 f w
    rwa [σ.apply_symm_apply] at this⟩
theorem actsOnGermsByMatrix_id_of_correspondence (cv : ∀ i, Cv (C i) ∅) {E} (h : E ∈ CurveCorrespondenceOperators p C) : actsOnGermsByMatrix C id E := by
  obtain ⟨i, j, a, N, c, h1, h2⟩ := h
  have := (cv j).2.2.2.1
  have : CompactSpace (Ge (C j)) := compactSpace_geometricGroup₂
  have : Finite (Ge (C j) ⧸ N.toSubgroup) := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
  have := Fintype.ofFinite (Ge (C j) ⧸ N.toSubgroup)
  let b := fun t : Ge (C j) ⧸ N.toSubgroup => ((⟨(a.toRingEquiv, 1), a.commutes⟩ : ConstantPreservingAutomorphisms (Qb p) F) * liftTrivialOnConstants t.out)⁻¹
  refine ⟨_, matrix_entries_pi_comp_proj (fun _ => i) (b := fun k => if k = j then ∑ t, ac p (b t) else 0) fun k => ?_, fun f w => funext fun k => ?_⟩
  · split_ifs
    exacts [sum_mem fun t _ => Submodule.subset_span ⟨_, rfl, rfl⟩, zero_mem _]
  show functionGerm _ (f ∘ (E w k).1) = (if k = j then ∑ t, ac p (b t) else 0) (functionGerm _ (f ∘ (w i).1))
  split_ifs with o
  · subst o
    obtain ⟨φ, e, hφ⟩ := isGermOf_functionGerm (f ∘ (w i).1)
    obtain ⟨φ', e', hφ'⟩ := isGermOf_functionGerm (f ∘ (E w k).1)
    rw [e, e', LinearMap.sum_apply]
    refine (Germ.coe_eq.2 ?_).trans (map_sum (Germ.coeAddHom _) (fun t u => φ ((b t)⁻¹ * u * b t)) _)
    filter_upwards [j1_ev (cv k) (N.isOpen.mem_nhds N.toSubgroup.one_mem)] with u ⟨v, m, o⟩
    rw [hφ' u v o, Function.comp_apply, (h2 w).2 ⟨v, m⟩, finsum_eq_sum_of_fintype, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => (hφ _ _ fun z => ?_).symm
    have := h1 (MulAut.conjNormal (H := N.toSubgroup) t.out ⟨v, m⟩) (a.symm z)
    rw [a.apply_symm_apply] at this
    exact (congrArg (fun x => a (t.out.1 x)) (o _)).trans this.symm
  · rw [(h2 w).1 k o]
    exact (congrArg _ (funext fun _ => f.map_zero)).trans (map_zero _)
theorem exists_correspondence_parts_sum_pow_smul (cv : ∀ i, Cv (C i) ∅) {Z : Subfield ℂ_[p]} {N : ℕ} {θ : ℂ_[p]} (hZ : ∀ z ∈ Z, ∃ q : Fin N → ℚ, z = ∑ t, (q t : ℂ_[p]) * θ ^ t.1) {ε} (h : ε ∈ Submodule.span Z (CurveCorrespondenceOperators p C)) :
    ∃ a : Fin N → End ℂ_[p] (CurveHomProduct p C), (∀ t, actsOnGermsByMatrix C id (a t)) ∧ ε = ∑ t, θ ^ t.1 • a t := by
  obtain ⟨n, z, E, rfl⟩ := Submodule.mem_span_set'.1 h
  choose q hq using fun k => hZ _ (z k).2
  refine ⟨_, fun t => actsOnGermsByMatrix_sum_smul Finset.univ (q · t) fun k => actsOnGermsByMatrix_id_of_correspondence cv (E k).2, ?_⟩
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  show (z k).1 • (E k).1 = _
  rw [hq, Finset.sum_smul]
  simp only [smul_smul, mul_comm]
end ProPGrothendieck.AbsoluteGenusZero.N
