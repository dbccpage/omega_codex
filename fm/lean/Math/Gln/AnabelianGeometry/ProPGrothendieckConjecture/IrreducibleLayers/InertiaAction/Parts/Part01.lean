import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology FreeAbelianGroup
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {Γ A M : Type} [Group Γ] [Ring A] [AddCommGroup M] [Module A M] (φ : Γ →* A)
def isTwistedCocycle (c : Γ → M) : Prop := ∀ s t, c (s * t) = c s + φ s • c t
variable {φ} {c c' : Γ → M}
theorem isTwistedCocycle_apply_one (h : isTwistedCocycle φ c) : c 1 = 0 := by simpa using h 1 1
theorem isTwistedCocycle_apply_inv (h : isTwistedCocycle φ c) (s : Γ) : c s⁻¹ = -(φ s⁻¹ • c s) := eq_neg_of_add_eq_zero_left (by rw [← h, inv_mul_cancel, isTwistedCocycle_apply_one h])
theorem twistedCocycle_commutator (h : isTwistedCocycle φ c) (a b : Γ) : c (a * b * a⁻¹ * b⁻¹) = (-φ a * (φ b - 1) * φ a⁻¹) • c a + (φ (a * b * a⁻¹) * (φ a - 1) * φ b⁻¹) • c b := by
  have e1 : -φ a * (φ b - 1) * φ a⁻¹ = 1 - φ (a * b) * φ a⁻¹ := by
    rw [neg_mul, ← mul_neg, neg_sub, mul_sub, sub_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, map_mul]
  have e2 : φ (a * b * a⁻¹) * (φ a - 1) * φ b⁻¹ = φ a - φ (a * b * a⁻¹) * φ b⁻¹ := by
    rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, inv_mul_cancel_right, mul_inv_cancel_right]
  rw [e1, e2, h, h, h, isTwistedCocycle_apply_inv h, isTwistedCocycle_apply_inv h, sub_smul, sub_smul, mul_smul, mul_smul, one_smul, smul_neg, smul_neg]
  abel
theorem twistedCocycle_ofFn_prod_eq_zero (h : isTwistedCocycle φ c) {n : ℕ} (f : Fin n → Γ) (z : ∀ i, c (f i) = 0) : c (List.ofFn f).prod = 0 := by
  induction n with
  | zero => simpa using isTwistedCocycle_apply_one h
  | succ n ih => rw [List.ofFn_succ, List.prod_cons, h, z, ih _ fun i => z _, smul_zero, add_zero]
theorem twistedCocycle_ofFn_prod_eq_smul (h : isTwistedCocycle φ c) {n : ℕ} (f : Fin n → Γ) (i : Fin n) (z : ∀ j ≠ i, c (f j) = 0) : ∃ g, c (List.ofFn f).prod = φ g • c (f i) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, h]
    induction i using Fin.cases with
    | zero => exact ⟨1, by rw [twistedCocycle_ofFn_prod_eq_zero h _ fun j => z _ j.succ_ne_zero, smul_zero, add_zero, map_one, one_smul]⟩
    | succ i =>
      obtain ⟨g, e⟩ := ih (fun j => f j.succ) i fun j o => z _ (by simpa using o)
      exact ⟨f 0 * g, by rw [e, z _ i.succ_ne_zero.symm, zero_add, map_mul, mul_smul]⟩
theorem freeAbelianGroup_hom_mem_of_of_mem {E : Type} [AddCommGroup E] (T : AddSubgroup E) {α : Type} (L : FreeAbelianGroup α →+ E) (h : ∀ g, L (of g) ∈ T) (a) : L a ∈ T := by
  induction a using FreeAbelianGroup.induction_on with
  | zero => simp
  | of g => exact h g
  | neg g e => simpa using e
  | add _ _ a b => simpa using add_mem a b
end
section
variable {I A M : Type} [Fintype I] [DecidableEq I] [Ring A] [AddCommGroup M] [Module A M] {φ : FreeGroup I →* A}
def tmF (D : FreeGroup I → I → FreeAbelianGroup (FreeGroup I)) : Prop := isTwistedCocycle ofMulHom D ∧ ∀ i, D (.of i) = Pi.single i 1
omit [Fintype I] in
theorem exists_fox_derivative : ∃ D, tmF (I := I) D := by
  let μ : FreeGroup I →* Equiv.Perm (I → FreeAbelianGroup (FreeGroup I)) := FreeGroup.lift fun i =>
    (MulAction.toPerm (ofMulHom.toHomUnits (FreeGroup.of i))).trans (Equiv.addLeft (Pi.single i 1))
  have g : ∀ i m, μ (.of i) m = Pi.single i 1 + of (FreeGroup.of i) • m := fun i m => by rw [FreeGroup.lift_apply_of]; rfl
  have k : ∀ s m, μ s m = μ s 0 + of s • m := fun s => by
    induction s with
    | C1 => simp [of_one]
    | of i => simp [g]
    | inv_of i _ =>
      refine fun m => (μ (.of i)).injective ?_
      have q : ∀ m, μ (.of i) (μ (FreeGroup.of i)⁻¹ m) = m := fun m => by rw [map_inv]; exact Equiv.apply_symm_apply _ m
      rw [q, g, smul_add, ← add_assoc, ← g, q, smul_smul, of_mul_of, mul_inv_cancel, of_one, one_smul, zero_add]
    | mul s t a b => intro m; rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, a, b, a (μ t 0), smul_add, smul_smul, of_mul_of, add_assoc]
  exact ⟨(μ · 0), fun s t => by beta_reduce; rw [map_mul, Equiv.Perm.mul_apply, k]; rfl, fun i => by simp [g]⟩
variable {D : FreeGroup I → I → FreeAbelianGroup (FreeGroup I)} (hD : tmF D)
include hD
theorem isTwistedCocycle_sum_foxDerivative (φ : FreeGroup I →* A) (ξ : I → M) : isTwistedCocycle φ (fun s => ∑ j, lift φ (D s j) • ξ j) ∧ ∀ i, ∑ j, lift φ (D (.of i) j) • ξ j = ξ i := by
  rw [← liftMonoid_coe]
  refine ⟨fun s t => ?_, fun i => ?_⟩
  · simp only [hD.1 s t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]
    rw [liftMonoid_coe, ofMulHom_coe, lift_apply_of]
  · rw [hD.2, Finset.sum_eq_single i (fun j _ o => by rw [Pi.single_eq_of_ne o, map_zero, zero_smul]) (by simp), Pi.single_eq_same, map_one, one_smul]
theorem twistedCocycle_eq_fox_sum {c : FreeGroup I → M} (h : isTwistedCocycle φ c) (s : FreeGroup I) : c s = ∑ j, lift φ (D s j) • c (.of j) := by
  obtain ⟨a, b⟩ := isTwistedCocycle_sum_foxDerivative hD φ fun j => c (.of j)
  induction s with
  | C1 => rw [isTwistedCocycle_apply_one h]; exact (isTwistedCocycle_apply_one a).symm
  | of i => exact (b i).symm
  | inv_of i e => rw [isTwistedCocycle_apply_inv h, e]; exact (isTwistedCocycle_apply_inv a _).symm
  | mul s t e f => rw [h, e, f]; exact (a s t).symm
theorem fox_derivative_cocycle_and_generator_values (φ : FreeGroup I →* A) (j : I) : isTwistedCocycle φ (fun s => lift φ (D s j)) ∧ ∀ i, lift φ (D (.of i) j) = (Pi.single j 1 : I → A) i := by
  have := isTwistedCocycle_sum_foxDerivative hD φ (Pi.single j (1 : A))
  simpa only [Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_eq_mul, mul_ite, mul_one, mul_zero] using this
end
def tmR (h k : ℕ) : FreeGroup (Fin h ⊕ Fin h ⊕ Fin k) := CuspidalExtension.rel (fun i => .of (.inl i)) (fun i => .of (.inr (.inl i))) fun i => .of (.inr (.inr i))
theorem isUnit_foxDerivative_surfaceRelation {h k : ℕ} {A : Type} [Ring A] (φ : FreeGroup (Fin h ⊕ Fin h ⊕ Fin k) →* A) {D} (hD : tmF D) :
    (∀ i, (IsUnit (φ (.of (.inl i)) - 1) → IsUnit (lift φ (D (tmR h k) (.inr (.inl i))))) ∧ (IsUnit (φ (.of (.inr (.inl i))) - 1) → IsUnit (lift φ (D (tmR h k) (.inl i))))) ∧
      ∀ i, IsUnit (lift φ (D (tmR h k) (.inr (.inr i)))) := by
  have u : ∀ g, IsUnit (φ g) := fun g => (Group.isUnit g).map φ
  refine ⟨fun i => ⟨fun o => ?_, fun o => ?_⟩, fun i => ?_⟩
  · obtain ⟨a, b⟩ := fox_derivative_cocycle_and_generator_values hD φ (.inr (.inl i))
    obtain ⟨g, e⟩ := twistedCocycle_ofFn_prod_eq_smul a _ i fun j n => (twistedCocycle_commutator a (.of (.inl j)) (.of (.inr (.inl j)))).trans (by simp [b, n])
    refine (congrArg IsUnit (a _ _)).mpr ?_
    beta_reduce
    rw [twistedCocycle_ofFn_prod_eq_zero a (fun j => .of (.inr (.inr j))) fun j => by simp [b], e, twistedCocycle_commutator a]
    simpa [b, -map_mul] using (u g).mul (((u _).mul o).mul (u _))
  · obtain ⟨a, b⟩ := fox_derivative_cocycle_and_generator_values hD φ (.inl i)
    obtain ⟨g, e⟩ := twistedCocycle_ofFn_prod_eq_smul a _ i fun j n => (twistedCocycle_commutator a (.of (.inl j)) (.of (.inr (.inl j)))).trans (by simp [b, n])
    refine (congrArg IsUnit (a _ _)).mpr ?_
    beta_reduce
    rw [twistedCocycle_ofFn_prod_eq_zero a (fun j => .of (.inr (.inr j))) fun j => by simp [b], e, twistedCocycle_commutator a]
    simpa [b, -map_mul] using (u g).mul (((u _).mul o).mul (u _))
  · obtain ⟨a, b⟩ := fox_derivative_cocycle_and_generator_values hD φ (.inr (.inr i))
    obtain ⟨g, e⟩ := twistedCocycle_ofFn_prod_eq_smul a (fun j => .of (.inr (.inr j))) i fun j n => by simp [b, n]
    refine (congrArg IsUnit (a _ _)).mpr ?_
    beta_reduce
    rw [twistedCocycle_ofFn_prod_eq_zero a _ fun j => (twistedCocycle_commutator a (.of (.inl j)) (.of (.inr (.inl j)))).trans (by simp [b]), e]
    simpa [b, -map_mul] using (u _).mul (u g)
section
variable {p : ℕ} [Fact p.Prime] {I G : Type} [Fintype I] [DecidableEq I] [Group G] [TopologicalSpace G] (π : FreeGroup I →* G) (r : FreeGroup I)
variable (p) in
def isOneRelatorPresentation : Prop := DenseRange π ∧ π r = 1 ∧ (∀ U : OpenSubgroup G, ∃ e, U.toSubgroup.index = p ^ e) ∧
  ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ μ : FreeGroup I →* D, μ r = 1 → ∃ t : G →* D, IsLocallyConstant t ∧ t.comp π = μ
variable (p) in
def smallSumsIdeal (N : OpenNormalSubgroup G) (n : ℕ) : Ideal (FreeAbelianGroup (FreeGroup I)) := Submodule.span _ (insert (p ^ n • 1) {a | ∃ s, π s ∈ N ∧ a = of s - 1})
variable {π r}
omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
theorem lift_mem_of_mem_smallSums {E : Type} [AddCommGroup E] (T : AddSubgroup E) {N n} (f : G → E) (h : ∀ g, p ^ n • f g ∈ T) (h' : ∀ g, ∀ y ∈ N, f (g * y) - f g ∈ T) {a} (m : a ∈ smallSumsIdeal p π N n) : lift (f ∘ π) a ∈ T := by
  suffices ∀ z, lift (f ∘ π) (z * a) ∈ T by simpa using this 1
  induction m using Submodule.span_induction with
  | mem a o =>
    refine freeAbelianGroup_hom_mem_of_of_mem T ((lift (f ∘ π)).comp (AddMonoidHom.mulRight a)) fun g => ?_
    obtain rfl | ⟨s, o, rfl⟩ := o
    · change lift (f ∘ π) (of g * _) ∈ T
      rw [mul_smul_comm, mul_one, map_nsmul, lift_apply_of]
      exact h _
    · change lift (f ∘ π) (of g * _) ∈ T
      rw [mul_sub, mul_one, of_mul_of, map_sub, lift_apply_of, lift_apply_of, Function.comp_apply, map_mul]
      exact h' _ _ o
  | zero => simp
  | add a b _ _ e f => intro z; rw [mul_add, map_add]; exact add_mem (e z) (f z)
  | smul a b _ e => intro z; rw [smul_eq_mul, ← mul_assoc]; exact e _
variable [Pf G] (P : isOneRelatorPresentation p π r) {D : FreeGroup I → I → FreeAbelianGroup (FreeGroup I)} (hD : tmF D) (v : G →* G)
include P hD
theorem exists_lift_fox_sub_mem_smallSums (N : OpenNormalSubgroup G) (n : ℕ) : ∃ (w : I → FreeGroup I) (m : _), (∀ i, (v (π (.of i)))⁻¹ * π (w i) ∈ N) ∧ ∀ j, D (FreeGroup.lift w r) j - m * D r j ∈ smallSumsIdeal p π N n := by
  let K : Submodule (FreeAbelianGroup (FreeGroup I)) (I → FreeAbelianGroup (FreeGroup I)) := Submodule.pi Set.univ (fun _ => smallSumsIdeal p π N n) ⊔ Submodule.span _ {D r}
  have k0 : ∀ y, (∀ j, y j ∈ smallSumsIdeal p π N n) → K.mkQ y = 0 := fun y o => (Submodule.Quotient.mk_eq_zero K).2 (Submodule.mem_sup_left fun j _ => o j)
  have s1 : ∀ g s, π s ∈ N → of (g * s) - of g ∈ smallSumsIdeal p π N n := fun g s o => by
    have := Submodule.smul_mem (smallSumsIdeal p π N n) (of g) (Submodule.subset_span (.inr ⟨s, o, rfl⟩))
    rwa [smul_eq_mul, mul_sub, mul_one, of_mul_of] at this
  have k1 : ∀ y : _ ⧸ K, p ^ n • y = 0 := K.mkQ_surjective.forall.2 fun y => by
    rw [← map_nsmul]
    refine k0 _ fun j => ?_
    have := Submodule.smul_mem (smallSumsIdeal p π N n) (y j) (Submodule.subset_span (.inl rfl))
    rwa [smul_eq_mul, mul_smul_comm, mul_one] at this
  have k2 : ∀ s, π s ∈ N → ∀ y : _ ⧸ K, of s • y = y := fun s o => K.mkQ_surjective.forall.2 fun y => by
    rw [← sub_eq_zero, ← map_smul, ← map_sub]
    refine k0 _ fun j => freeAbelianGroup_hom_mem_of_of_mem (smallSumsIdeal p π N n).toAddSubgroup (AddMonoidHom.mulLeft (of s) - .id _) (fun g => ?_) (y j)
    have := s1 g (g⁻¹ * s * g) (by rw [map_mul, map_mul, map_inv]; exact N.isNormal'.conj_mem' _ o (π g))
    rwa [← mul_assoc, mul_inv_cancel_left, ← of_mul_of] at this
  obtain ⟨e, he⟩ := P.2.2.1 N.toOpenSubgroup
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  have : Finite (_ ⧸ K) := by
    let q := fun g => (QuotientGroup.mk (π g) : G ⧸ N.toSubgroup)
    let b := fun z : I × (G ⧸ N.toSubgroup) => K.mkQ (Pi.single z.1 (of (Function.invFun q z.2)))
    have : Module.Finite ℤ (_ ⧸ K) := ⟨Submodule.fg_def.2 ⟨_, Set.finite_range b, eq_top_iff.2 (K.mkQ_surjective.forall.2 fun y _ => by
      rw [← Finset.univ_sum_single y, map_sum]
      refine sum_mem fun j _ => freeAbelianGroup_hom_mem_of_of_mem (Submodule.span ℤ (Set.range b)).toAddSubgroup (K.mkQ.toAddMonoidHom.comp (AddMonoidHom.single (fun _ => _) j)) (fun g => Submodule.subset_span ⟨(j, q g), ?_⟩) (y j)
      change K.mkQ _ = K.mkQ (Pi.single j (of g))
      rw [← sub_eq_zero, ← map_sub, ← Pi.single_sub]
      refine k0 _ fun i => ?_
      have := s1 g (g⁻¹ * Function.invFun q (q g)) (by rw [map_mul, map_inv]; exact QuotientGroup.eq.1 (Function.invFun_eq (f := q) ⟨g, rfl⟩).symm)
      rw [mul_inv_cancel_left] at this
      rw [Pi.single_apply]
      split_ifs
      exacts [this, zero_mem _])⟩⟩
    exact Module.finite_of_fg_torsion _ fun y => ⟨⟨(p ^ n : ℕ), mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne p)))⟩, (natCast_zsmul _ _).trans (k1 y)⟩
  let μ : FreeGroup I →* Equiv.Perm (_ ⧸ K) := .mk' (fun s => (MulAction.toPerm (ofMulHom.toHomUnits s)).trans (Equiv.addLeft (K.mkQ (D s)))) fun s t => Equiv.ext fun y => by
    change K.mkQ (D (s * t)) + of (s * t) • y = K.mkQ (D s) + of s • (K.mkQ (D t) + of t • y)
    rw [hD.1, map_add, map_smul, smul_add, smul_smul, of_mul_of, add_assoc]; rfl
  have m1 : ∀ s, π s ∈ N → μ s = Equiv.addLeft (K.mkQ (D s)) := fun s o => Equiv.ext fun y => congrArg (K.mkQ (D s) + ·) (k2 s o y)
  obtain ⟨t, t1, t2⟩ := P.2.2.2 μ.range (by
    rintro ⟨_, s, rfl⟩
    refine ⟨e + n, Subtype.ext ?_⟩
    change μ s ^ _ = 1
    rw [pow_add, pow_mul, ← map_pow, m1 _ (by rw [map_pow, ← he]; exact N.toSubgroup.pow_index_mem _)]
    exact Equiv.ext fun y => by rw [Equiv.Perm.coe_pow, Equiv.coe_addLeft, add_left_iterate, k1]; exact zero_add y) μ.rangeRestrict
    (Subtype.ext ((m1 r (by rw [P.2.1]; exact one_mem _)).trans (by
      rw [show K.mkQ (D r) = 0 from (Submodule.Quotient.mk_eq_zero K).2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)), Equiv.addLeft_zero]; rfl)))
  have ex : ∀ z : G, ∃ s, z⁻¹ * π s ∈ N ∧ t (π s) = t z := fun z => P.1.exists_mem_open (s := {y | z⁻¹ * y ∈ N} ∩ {y | t y = t z})
    ((N.isOpen.preimage (continuous_const_mul _)).inter (t1.isOpen_fiber _)) ⟨z, by simp, rfl⟩
  choose w w1 w2 using ex
  have a : (t.comp π).comp (FreeGroup.lift fun i => w (v (π (.of i)))) = t.comp (v.comp π) := FreeGroup.ext_hom _ _ fun i => by simp [w2]
  have b := congrArg (fun z : μ.range => z.1 0) (DFunLike.congr_fun (t2 ▸ a) r)
  simp only [MonoidHom.comp_apply, P.2.1, map_one] at b
  replace b : K.mkQ (D (FreeGroup.lift (fun i => w (v (π (.of i)))) r)) + of (FreeGroup.lift (fun i => w (v (π (.of i)))) r) • (0 : _ ⧸ K) = 0 := b
  rw [smul_zero, add_zero] at b
  obtain ⟨y, y1, _, y2, y3⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero K).1 b)
  obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.1 y2
  exact ⟨_, m, fun i => w1 _, fun j => by rw [← y3]; simpa using y1 j trivial⟩
omit P hD in
def tmB {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E] (b : ℝ) (h : 0 ≤ b) : AddSubgroup E where
  carrier := {x | ‖x‖ ≤ b}
  add_mem' u v := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le u v)
  zero_mem' := by simpa using h
  neg_mem' u := by simpa using u
theorem foxDerivativeLimit_key : ∃ (κ : Type) (U : Ultrafilter κ) (w : κ → I → FreeGroup I) (m : κ → _), (∀ i, Tendsto (fun z => π (w z i)) U (𝓝 (v (π (.of i))))) ∧
    ∀ f : G → ℂ_[p], Continuous f → ∀ j, Tendsto (fun z => lift (f ∘ π) (D (FreeGroup.lift (w z) r) j - m z * D r j)) U (𝓝 0) := by
  choose w m h1 h2 using exists_lift_fox_sub_mem_smallSums P hD v
  have : Nonempty (OpenNormalSubgroup G) := ⟨⟨⊤, Subgroup.normal_top⟩⟩
  let F : Filter (OpenNormalSubgroup G × ℕ) := atBot ×ˢ atTop
  have ev : ∀ W ∈ 𝓝 (1 : G), ∀ᶠ z in F, ∀ y ∈ z.1, y ∈ W := fun W o => by
    obtain ⟨V, a, b, c⟩ := mem_nhds_iff.1 o
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one b c
    exact ((eventually_le_atBot N).prod_inl _).mono fun z e y q => a (hN (e q))
  refine ⟨_, Ultrafilter.of F, fun z => w z.1 z.2, fun z => m z.1 z.2, fun i => .mono_left (fun W o => ?_) (Ultrafilter.of_le F), fun f c j => .mono_left ?_ (Ultrafilter.of_le F)⟩
  · exact (ev _ ((continuous_const_mul (v (π (.of i)))).continuousAt.preimage_mem_nhds (by simpa using o))).mono fun z e => by simpa using e _ (h1 z.1 z.2 i)
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε e => ?_
  obtain ⟨b, hb⟩ := (isCompact_range c).isBounded.exists_norm_le
  have u : ∀ᶠ y in 𝓝 (1 : G), ∀ g ∈ Set.univ, ‖f (g * y) - f g‖ < ε / 2 := isCompact_univ.eventually_forall_of_forall_eventually fun g _ =>
    ContinuousAt.eventually_lt (f := fun z : G × G => ‖f (z.2 * z.1) - f z.2‖) (by fun_prop) continuousAt_const (by simpa using e)
  have q : ‖(p : ℂ_[p])‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have u' : ∀ᶠ n : ℕ in atTop, ‖(p : ℂ_[p])‖ ^ n * b < ε / 2 :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) q).mul_const b).eventually_lt_const (by simpa using e)
  filter_upwards [ev _ u, u'.prod_inr atBot] with z a a'
  refine lt_of_le_of_lt (lift_mem_of_mem_smallSums (tmB (ε / 2) (half_pos e).le) f (fun g => ?_) (fun g y o => (a y o g trivial).le) (h2 z.1 z.2 j)) (half_lt_self e)
  refine le_trans ?_ a'.le
  rw [nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left (hb _ ⟨g, rfl⟩) (by positivity)
end
end ProPGrothendieck.IR.J2
