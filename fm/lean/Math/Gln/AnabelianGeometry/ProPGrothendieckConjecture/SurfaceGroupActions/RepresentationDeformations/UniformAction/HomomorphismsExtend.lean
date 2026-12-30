import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.TameDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.GoodThickening

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix NormedSpace
theorem exists_prefix_sum_telescope {G : Type} [Group G] : ∀ {g : ℕ} (c : Fin g → G) (t : G), ∃ P : Fin g → G, (∀ S : Subgroup G, t ∈ S → (∀ i, P i ∈ S → c i ∈ S) → ∀ i, P i ∈ S) ∧
    ∀ (A : Type) [AddCommGroup A] (f : G → A), ∑ i, (f (P i * c i) - f (P i)) = f (t * (List.ofFn c).prod) - f t
  | 0, _, t => ⟨fun _ => t, fun _ h _ _ => h, by simp⟩
  | g + 1, c, t => by
    obtain ⟨P, h, k⟩ := exists_prefix_sum_telescope (fun i => c i.succ) (t * c 0)
    refine ⟨Fin.cons t P, fun S s m => Fin.cases s (h S (mul_mem s (m 0 s)) fun i => m i.succ), fun A _ f => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, k, List.ofFn_succ, List.prod_cons, mul_assoc]
    abel
theorem fox_exists_relation_difference_sum_eq_zero {G : Type} [Group G] {g : ℕ} (a b : Fin g → G) (r : rel a b = 1) : ∃ u v : Fin g ⊕ Fin g → G,
    (∀ S : Subgroup G, (∀ k, u k * (v k)⁻¹ ∈ S) → ∀ k, Sum.elim a b k ∈ S) ∧
    ∀ (A : Type) [AddCommGroup A] (f : G → A), ∑ k, (f (u k * Sum.elim a b k) - f (u k) - (f (v k * Sum.elim a b k) - f (v k))) = 0 := by
  obtain ⟨P, h, k⟩ := exists_prefix_sum_telescope (fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹) 1
  refine ⟨Sum.elim P fun i => P i * a i, Sum.elim (fun i => P i * (a i * b i * (a i)⁻¹)) fun i => P i * (a i * b i * (a i)⁻¹ * (b i)⁻¹), fun S s => ?_, fun A _ f => ?_⟩
  · have e : ∀ i, P i ∈ S → a i ∈ S ∧ b i ∈ S := fun i m => by
      have e1 := mul_mem (mul_mem (inv_mem m) (s (.inl i))) m
      have e2 := mul_mem (mul_mem e1 (mul_mem (mul_mem (inv_mem m) (s (.inr i))) m)) (inv_mem e1)
      have e3 : a i ∈ S := by convert e2 using 1; simp only [Sum.elim_inl, Sum.elim_inr]; group
      exact ⟨e3, by convert mul_mem (mul_mem (inv_mem e3) (inv_mem e1)) e3 using 1; simp only [Sum.elim_inl]; group⟩
    have := h S (one_mem _) fun i m => mul_mem (mul_mem (mul_mem (e i m).1 (e i m).2) (inv_mem (e i m).1)) (inv_mem (e i m).2)
    rintro (i | i)
    exacts [(e i (this i)).1, (e i (this i)).2]
  · have := k A f
    unfold rel at r
    rw [r, mul_one, sub_self] at this
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, mul_assoc, inv_mul_cancel, mul_one]
    abel
theorem mem_range_iff_second_differential_eq_zero {K F I V : Type} [Field K] [Group F] [Fintype F] [Fintype I] [AddCommGroup V] [Module K V] (u v : I → F)
    (h : Subgroup.closure (Set.range fun k => u k * (v k)⁻¹) = ⊤) (i : V →ₗ[K] F × I → K) (inj : Function.Injective i)
    (z : ∀ w x, ∑ k, (i w (x * u k, k) - i w (x * v k, k)) = 0) (d : Fintype.card F * Fintype.card I + 1 ≤ Module.finrank K V + Fintype.card F) (c) :
    c ∈ i.range ↔ ∀ x, ∑ k, (c (x * u k, k) - c (x * v k, k)) = 0 := by
  classical
  let D : (F × I → K) →ₗ[K] F → K := .pi fun x => ∑ k, (.proj (x * u k, k) - .proj (x * v k, k))
  have D1 : ∀ c x, D c x = ∑ k, (c (x * u k, k) - c (x * v k, k)) := fun c x => by simp [D]
  have D2 : ∀ s w : F, Pi.single w (1 : K) - Pi.single (w * s) 1 ∈ D.range := fun s => by
    induction (h ▸ Subgroup.mem_top s : s ∈ Subgroup.closure _) using Subgroup.closure_induction with
    | mem s m =>
      obtain ⟨k, rfl⟩ := m
      refine fun w => ⟨Pi.single (w * u k, k) 1, funext fun x => ?_⟩
      rw [D1, Finset.sum_eq_single k (fun j _ n => by simp [n]) (by simp)]
      simp [Pi.single_apply, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    | one => simp
    | mul s t _ _ a b => exact fun w => by simpa [mul_assoc] using add_mem (a w) (b (w * s))
    | inv s _ a => exact fun w => by simpa using neg_mem (a (w * s⁻¹))
  have D3 : D.range ⊔ K ∙ Pi.single 1 (1 : K) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun K F).span_eq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    simpa using add_mem (Submodule.mem_sup_left (D2 w⁻¹ w)) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self (R := K) (Pi.single (1 : F) (1 : K))))
  have D4 := Submodule.finrank_add_le_finrank_add_finrank D.range (K ∙ Pi.single 1 (1 : K))
  rw [D3, finrank_span_singleton (by simp), finrank_top, Module.finrank_fintype_fun_eq_card] at D4
  have D5 := D.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod] at D5
  rw [Submodule.eq_of_le_of_finrank_le (S₁ := i.range) (S₂ := D.ker) (by rintro _ ⟨w, rfl⟩; exact funext fun x => (D1 _ x).trans (z w x)) (by rw [LinearMap.finrank_range_of_inj inj]; omega)]
  simp only [LinearMap.mem_ker, funext_iff, D1, Pi.zero_apply]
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
theorem sub_eq_sub_of_coset_eq_of_leftAdditive (h : f ∈ leftAdditiveFunctions N K) {x x' : X.Q} (e : (x : X.Q ⧸ N) = x') (y) : f (x * y) - f x = f (x' * y) - f x' := by
  obtain ⟨n, m, rfl⟩ : ∃ n ∈ N, x = n * x' := ⟨x / x', QuotientGroup.eq_iff_div_mem.1 e, by simp⟩
  rw [mul_assoc, h.2 n m, h.2 n m]; ring
theorem cosetDifferenceMap_apply (h : f ∈ leftAdditiveFunctions N K) (x : X.Q) (k) : cosetDifferenceMap N K f (x, k) = f (x * X.z k) - f x := sub_eq_sub_of_coset_eq_of_leftAdditive h (QuotientGroup.out_eq' _) _
theorem translate_sub_mem_leftAdditiveFunctions (h : f ∈ leftAdditiveFunctions N K) (x : X.Q) : (fun y => f (x * y) - f x) ∈ leftAdditiveFunctions N K := ⟨(h.1.comp (continuous_const_mul x)).sub continuous_const, fun n m y => by
  have := h.2 _ (‹N.Normal›.conj_mem n m x)
  have a := this (x * y)
  have b := this x
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at a b
  simp only [a, b]; ring⟩
theorem norm_le_norm_cosetDifferenceMap [IsUltrametricDist K] [Fintype (X.Q ⧸ N)] (h : f ∈ leftAdditiveFunctions N K) (y) : ‖f y‖ ≤ ‖cosetDifferenceMap N K f‖ := by
  simpa [leftAdditive_map_one h] using mem_of_isClosed_of_generators_mem₄ ⟨⟨⟨{y | ∀ x, ‖f (x * y) - f x‖ ≤ ‖cosetDifferenceMap N K f‖}, fun {a b} s t x => by
      rw [← sub_add_sub_cancel _ (f (x * a)), ← mul_assoc]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (t _) (s _))⟩, fun x => by simp⟩, fun {a} s x => by
      simpa [norm_sub_rev] using s (x * a⁻¹)⟩
    (by
      show IsClosed {y | ∀ x, _}
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_le (translate_sub_mem_leftAdditiveFunctions h x).1.norm continuous_const) (fun k x => cosetDifferenceMap_apply h x k ▸ norm_le_pi_norm _ _) y 1
theorem finiteDimensional_leftAdditiveFunctions [IsUltrametricDist K] [Fintype (X.Q ⧸ N)] : FiniteDimensional K (leftAdditiveFunctions N K) :=
  .of_injective (cosetDifferenceMap N K ∘ₗ (leftAdditiveFunctions N K).subtype) ((injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (funext fun y =>
    norm_le_zero_iff.1 ((norm_le_norm_cosetDifferenceMap f.2 y).trans_eq (norm_eq_zero.2 e))))
theorem exists_leftAdditiveFunctions_extension (o : IsOpen (N : Set X.Q)) (c : Continuous f) (h : ∀ x ∈ N, ∀ y ∈ N, f (x * y) = f x + f y) : ∃ s ∈ leftAdditiveFunctions N K, ∀ n ∈ N, s n = f n := by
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
end ProPGrothendieck.SurfaceGroupOuterActions.C
