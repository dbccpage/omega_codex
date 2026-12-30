import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.Unipotence

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace PadicInt
open ProPGrothendieck.SurfaceGroupOuterActions.C (Up toZMod_eq_zero_iff_norm_lt_one isLocallyConstant_toZMod₃)
section
variable {p : ℕ} [Fact p.Prime] {X : Fr p} (N : Subgroup X.Q) (K : Type) [NormedField K]
def leftAdditiveFunctions : Submodule K (X.Q → K) where
  carrier := {f | Continuous f ∧ ∀ n ∈ N, ∀ y, f (n * y) = f n + f y}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun n m y => by simp only [Pi.add_apply, a.2 n m, b.2 n m]; ring⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun n m y => by simp only [Pi.smul_apply, a.2 n m, smul_add]⟩
def cosetDifferenceMap : (X.Q → K) →ₗ[K] (X.Q ⧸ N) × X.I → K := .pi fun x => .proj (x.1.out * X.z x.2) - .proj x.1.out
variable {N K} [N.Normal] {f : X.Q → K}
omit [N.Normal] in
theorem leftAdditive_map_one (h : f ∈ leftAdditiveFunctions N K) : f 1 = 0 := by simpa using h.2 1 (one_mem _) 1
theorem leftAdditive_sub_eq_of_coset_eq (h : f ∈ leftAdditiveFunctions N K) {x x' : X.Q} (e : (x : X.Q ⧸ N) = x') (y) : f (x * y) - f x = f (x' * y) - f x' := by
  obtain ⟨n, m, rfl⟩ : ∃ n ∈ N, x = n * x' := ⟨x / x', QuotientGroup.eq_iff_div_mem.1 e, by simp⟩
  rw [mul_assoc, h.2 n m, h.2 n m]; ring
theorem cosetDifferenceMap_apply (h : f ∈ leftAdditiveFunctions N K) (x : X.Q) (k) : cosetDifferenceMap N K f (x, k) = f (x * X.z k) - f x := leftAdditive_sub_eq_of_coset_eq h (QuotientGroup.out_eq' _) _
theorem translate_sub_mem_leftAdditiveFunctions₂ (h : f ∈ leftAdditiveFunctions N K) (x : X.Q) : (fun y => f (x * y) - f x) ∈ leftAdditiveFunctions N K := ⟨(h.1.comp (continuous_const_mul x)).sub continuous_const, fun n m y => by
  have := h.2 _ (‹N.Normal›.conj_mem n m x)
  have a := this (x * y)
  have b := this x
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at a b
  simp only [a, b]; ring⟩
theorem norm_le_norm_cosetDifferenceMap₂ [IsUltrametricDist K] [Fintype (X.Q ⧸ N)] (h : f ∈ leftAdditiveFunctions N K) (y) : ‖f y‖ ≤ ‖cosetDifferenceMap N K f‖ := by
  simpa [leftAdditive_map_one h] using mem_closed_subgroup_of_frame_generators ⟨⟨⟨{y | ∀ x, ‖f (x * y) - f x‖ ≤ ‖cosetDifferenceMap N K f‖}, fun {a b} s t x => by
      rw [← sub_add_sub_cancel _ (f (x * a)), ← mul_assoc]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (t _) (s _))⟩, fun x => by simp⟩, fun {a} s x => by
      simpa [norm_sub_rev] using s (x * a⁻¹)⟩
    (by
      show IsClosed {y | ∀ x, _}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le (translate_sub_mem_leftAdditiveFunctions₂ h x).1.norm continuous_const) (fun k x => cosetDifferenceMap_apply h x k ▸ norm_le_pi_norm _ _) y 1
theorem finiteDimensional_leftAdditiveFunctions₂ [IsUltrametricDist K] [Fintype (X.Q ⧸ N)] : FiniteDimensional K (leftAdditiveFunctions N K) :=
  .of_injective (cosetDifferenceMap N K ∘ₗ (leftAdditiveFunctions N K).subtype) ((injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (funext fun y =>
    norm_le_zero_iff.1 ((norm_le_norm_cosetDifferenceMap₂ f.2 y).trans_eq (norm_eq_zero.2 e))))
theorem exists_leftAdditive_extension (o : IsOpen (N : Set X.Q)) (c : Continuous f) (h : ∀ x ∈ N, ∀ y ∈ N, f (x * y) = f x + f y) : ∃ s ∈ leftAdditiveFunctions N K, ∀ n ∈ N, s n = f n := by
  have m : ∀ y : X.Q, y / (y : X.Q ⧸ N).out ∈ N := fun y => QuotientGroup.eq_iff_div_mem.1 (QuotientGroup.out_eq' _).symm
  have k : ∀ n ∈ N, ∀ y : X.Q, f (n * y / ((n * y : X.Q) : X.Q ⧸ N).out) = f n + f (y / (y : X.Q ⧸ N).out) := fun n u y => by
    rw [← h n u _ (m y), QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 u, one_mul, mul_div_assoc]
  have e : ∀ n ∈ N, f (n / (n : X.Q ⧸ N).out) - f (1 / ((1 : X.Q) : X.Q ⧸ N).out) = f n := fun n u => by
    have := k n u 1
    rw [mul_one] at this
    rw [this]; ring
  refine ⟨fun y => f (y / (y : X.Q ⧸ N).out) - f (1 / ((1 : X.Q) : X.Q ⧸ N).out), ⟨(c.comp (continuous_id.div' ((ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N o).comp Quotient.out).continuous)).sub continuous_const, fun n u y => ?_⟩, e⟩
  simp only [e n u, k n u]; ring
end
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
theorem eq_apply_one_of_generator_invariant₂ {A : Type} {g : X.Q → A} (c : IsLocallyConstant g) (h : ∀ x k, g (x * X.z k) = g x) (y) : g y = g 1 := by
  simpa using mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{y | ∀ x, g (x * y) = g x}, fun a b x => by rw [← mul_assoc, b, a]⟩, fun x => by rw [mul_one]⟩ (by
    show IsClosed {y | ∀ x, _}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => (c.comp_continuous (continuous_const_mul x)).isClosed_fiber _) (fun k x => h x k) y 1
theorem exists_leftAdditive_generator_differences {N : Subgroup X.Q} [N.Normal] (o : IsOpen (N : Set X.Q)) (c : (X.Q ⧸ N) × X.I → ℤ_[p]) :
    ∃ f : X.Q → ℤ_[p], Continuous f ∧ (∀ n ∈ N, ∀ y, f (n * y) = f n + f y) ∧ ∀ (x : X.Q) k, f (x * X.z k) = f x + c (x, k) := by
  have := Subgroup.quotient_finite_of_isOpen N o
  obtain ⟨m, e⟩ := X.pro N o ‹_›
  have key (n : ℕ) : ∃ f : X.Q → ZMod (p ^ n), IsLocallyConstant f ∧ f 1 = 0 ∧ (∀ n ∈ N, ∀ y, f (n * y) = f n + f y) ∧ ∀ (x : X.Q) k, f (x * X.z k) = f x + toZModPow n (c (x, k)) := by
    obtain ⟨t, ⟨t1, t2⟩, -⟩ := X.fr (RegularWreathProduct (Multiplicative (ZMod (p ^ n))) (X.Q ⧸ N)) (.of_card (n := n * p ^ m + m) (by
      rw [RegularWreathProduct.card, ← Subgroup.index_eq_card, e, pow_add, pow_mul]; simp)) fun k => ⟨fun x => .ofAdd (toZModPow n (c (x⁻¹, k))), X.z k⟩
    have r : ∀ q, (t q).right = q := DFunLike.congr_fun ((X.fr _ (.of_card e) _).unique (y₁ := RegularWreathProduct.rightHom.comp t) (y₂ := QuotientGroup.mk' N)
      ⟨t1.comp (·.right), funext fun k => congrArg (·.right) (congrFun t2 k)⟩ ⟨ProSigmaSurfaceGroups.isLocallyConstant_quotient_mk_of_isOpen₈ N o, rfl⟩)
    refine ⟨fun q => ((t q).left 1).toAdd, t1.comp fun w => (w.left 1).toAdd, by simp, fun u a y => ?_, fun x k => ?_⟩
    · simp [r, (QuotientGroup.eq_one_iff u).2 a]
    · simp [r, show t (X.z k) = _ from congrFun t2 k]
  choose t t1 t0 t2 t3 using key
  choose f hf using fun q => FinitelyGeneratedFields.et_lim (t · q) fun n => sub_eq_zero.1 ((eq_apply_one_of_generator_invariant₂ (((t1 (n + 1)).comp (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)))).sub (t1 n))
    (fun x k => by
      simp only [Pi.sub_apply, Function.comp, t3, map_add]
      rw [ZMod.castHom_apply (toZModPow _ _), cast_toZModPow n (n + 1) n.le_succ]; ring) q).trans (by simp [t0]))
  exact ⟨f, (FinitelyGeneratedFields.et_cont_iff f).2 fun n => by simpa only [hf] using t1 n, fun u a y => ext_of_toZModPow.1 fun n => by rw [map_add, hf, hf, hf, t2 n u a],
    fun x k => ext_of_toZModPow.1 fun n => by rw [map_add, hf, hf, t3]⟩
theorem continuous_automorphism_action (e : X.E) : Continuous (X.κ e) := X.con.2.2.comp (Continuous.prodMk_right e)
theorem hom_zmod_action_eq {ψ : X.Q → ZMod p} (c : IsLocallyConstant ψ) (h : ∀ a b, ψ (a * b) = ψ a + ψ b) (e : X.E) (q) : ψ (X.κ e q) = ψ q := by
  choose s hs using ZMod.ringHom_surjective (toZMod (p := p))
  obtain ⟨l, lc, la, lb⟩ := exists_leftAdditive_generator_differences (N := ⊤) isOpen_univ fun x => s (ψ (X.z x.2))
  have k (y) : ψ y - toZMod (l y) = 0 := (eq_apply_one_of_generator_invariant₂ (c.sub (isLocallyConstant_toZMod₃.comp_continuous lc)) (fun x k => by simp [h, lb, hs]) y).trans (by
    simp [show ψ 1 = 0 by simpa using h 1 1, show l 1 = 0 by simpa using la 1 trivial 1])
  have := k (X.κ e q / q)
  rw [toZMod_eq_zero_iff_norm_lt_one.2 ((norm_lt_one_iff_dvd (l _)).2 (X.sm e (.mk' (fun y => .ofAdd (l y)) fun a => la a trivial) lc q)), sub_zero] at this
  rw [← div_mul_cancel (X.κ e q) q, h, this, zero_add]
theorem isLocallyConstant_iteratedDifference_append₂ {h : X.Q → ZMod p} (c : IsLocallyConstant h) (l : List X.Q) (y) : IsLocallyConstant fun q => IteratedDifference₂ (l ++ [q]) h y := by
  induction l generalizing y with
  | nil => exact (c.comp_continuous (continuous_id.mul continuous_const)).sub (.const _)
  | cons x l ih => exact (ih _).sub (ih _)
theorem iteratedDifference_comp_action_sub_eq_zero₂ (e : X.E) (k : ℕ) : ∀ h : X.Q → ZMod p, IsLocallyConstant h → (∀ l : List X.Q, l.length = k + 1 → IteratedDifference₂ l h = 0) →
    ∀ l : List X.Q, l.length = k → IteratedDifference₂ l (h ∘ X.κ e - h) = 0 := by
  induction k with
  | zero =>
    intro h _ K l n
    obtain rfl := List.length_eq_zero_iff.1 n
    funext y
    simpa [IteratedDifference₂] using congrFun (K [X.κ e y * y⁻¹] rfl) y
  | succ k ih =>
    intro h c K l n
    obtain ⟨l, x, rfl⟩ := (List.eq_nil_or_concat' l).resolve_left (by rintro rfl; simp at n)
    have n' : l.length = k := by simpa using n
    have E : IteratedDifference₂ [x] (h ∘ X.κ e - h) = (IteratedDifference₂ [X.κ e x] h ∘ X.κ e - IteratedDifference₂ [X.κ e x] h) + (IteratedDifference₂ [X.κ e x] h - IteratedDifference₂ [x] h) := funext fun y => by
      simp only [IteratedDifference₂, Pi.sub_apply, Pi.add_apply, Function.comp, map_mul]; ring
    rw [B.dl_append, E, B.iteratedDifference_add₄, ih (IteratedDifference₂ [X.κ e x] h) ((c.comp_continuous (continuous_const.mul continuous_id)).sub c) (fun m a => by rw [← B.dl_append]; exact K _ (by simp [a])) l n',
      zero_add, B.iteratedDifference_sub₅, ← B.dl_append, ← B.dl_append, sub_eq_zero]
    refine funext fun y => hom_zmod_action_eq (isLocallyConstant_iteratedDifference_append₂ c l y) (fun a b => ?_) e x
    have : IteratedDifference₂ [a * b] h = IteratedDifference₂ [b, a] h + (IteratedDifference₂ [a] h + IteratedDifference₂ [b] h) := funext fun y => by simp only [IteratedDifference₂, Pi.add_apply, mul_assoc]; ring
    rw [B.dl_append, this, B.iteratedDifference_add₄, B.iteratedDifference_add₄, ← B.dl_append, ← B.dl_append, ← B.dl_append, K _ (by simp [n']), zero_add, Pi.add_apply]
theorem unipotent_of_leftAdditive_dual_basis {N : Subgroup X.Q} [N.Normal] {L : ℕ} (ly : DifferencesVanishAtLength N L) {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : X.E →* Matrix ι ι ℚ_[p]} {φ : ι → X.Q → ℚ_[p]} {x : ι → X.Q}
    (tf : TransformsBy₂ ρ φ) (law : ∀ i, ∀ n ∈ N, ∀ y, φ i (n * y) = φ i n + φ i y) (hx : ∀ i j, φ i (x j) = if i = j then 1 else 0) (b : ∀ i q, ‖φ i q‖ ≤ 1) : Up ρ (L + 1) := by
  refine ⟨fun s i j => by simpa [hx] using (congrArg norm ((tf.2 j).2 s (x i))).ge.trans (b j _), fun l n i j => ?_⟩
  have key (l : List X.E) : ∀ k, l.length + k = L + 1 → ∃ f : X.Q → ℤ_[p], Continuous f ∧ (∀ q, (f q : ℚ_[p]) = ∑ i, (l.map fun s => ρ s - 1).prod i j * φ i q) ∧
      ∀ m : List X.Q, m.length = k → IteratedDifference₂ m (toZMod ∘ f) = 0 := by
    induction l with
    | nil =>
      intro k n
      let f : X.Q → ℤ_[p] := fun q => ⟨φ j q, b j q⟩
      have w (n) (a : n ∈ N) (y) : f (n * y) = f n + f y := Subtype.ext (law j n a y)
      refine ⟨f, (tf.2 j).1.subtype_mk _, fun q => by simp [f, one_apply], fun m a => ?_⟩
      obtain _ | ⟨u, m⟩ := m
      · simp at a n; omega
      funext y
      have := ly ((fun v => (toZMod ∘ f) (v * (y⁻¹ * u * y))) - toZMod ∘ f) (fun v q a => by
        simp only [Pi.sub_apply, Function.comp]
        rw [show v * q = v * q * v⁻¹ * v by simp, mul_assoc _ v, w _ (Subgroup.Normal.conj_mem ‹_› q a v), w _ (Subgroup.Normal.conj_mem ‹_› q a v), map_add, map_add]
        ring) m (by simp at a n; omega)
      rw [B.iteratedDifference_sub₅, B.iteratedDifference_mul_right₃] at this
      simpa [IteratedDifference₂, mul_assoc] using congrFun this y
    | cons s l ih =>
      intro k n
      obtain ⟨f, c, v, K⟩ := ih (k + 1) (by simp at n; omega)
      refine ⟨f ∘ X.κ s⁻¹ - f, (c.comp (continuous_automorphism_action _)).sub c, fun q => ?_, fun m a => ?_⟩
      · rw [List.map_cons, List.prod_cons, sub_mul, one_mul]
        simp only [Pi.sub_apply, Function.comp, PadicInt.coe_sub, v, (tf.2 _).2, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, mul_left_comm]
      · rw [← iteratedDifference_comp_action_sub_eq_zero₂ s⁻¹ k _ (isLocallyConstant_toZMod₃.comp_continuous c) K m a]
        congr 1
        exact funext fun y => map_sub _ _ _
  obtain ⟨f, -, v, K⟩ := key l 0 n
  have := toZMod_eq_zero_iff_norm_lt_one.1 (congrFun (K [] rfl) (x i))
  rw [PadicInt.norm_def, v] at this
  simpa [hx] using this
end ProPGrothendieck.SurfaceGroupOuterActions.K
