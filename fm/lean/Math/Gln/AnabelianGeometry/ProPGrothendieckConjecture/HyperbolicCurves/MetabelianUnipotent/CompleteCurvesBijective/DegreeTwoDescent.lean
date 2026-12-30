import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField Filter
open scoped TensorProduct
theorem finrank_eq_two_of_quadratic_generator {E K : Type} [Field E] [Field K] [Algebra E K] {w : K} (g : E⟮w⟯ = ⊤) {a b : E} (q : w ^ 2 = algebraMap E K a + algebraMap E K b * w)
    (n : w ∉ (algebraMap E K).range) : Module.finrank E K = 2 := by
  let f : Polynomial E := .X ^ 2 - .C b * .X - .C a
  have m : f.Monic := by unfold f; monicity!
  have d : f.natDegree ≤ 2 := by unfold f; compute_degree
  have z : Polynomial.aeval w f = 0 := by simp [f, q]
  have i : IsIntegral E w := ⟨f, m, z⟩
  rw [← finrank_top', ← g, adjoin.finrank i]
  exact le_antisymm ((Polynomial.natDegree_le_of_dvd (minpoly.dvd E w z) m.ne_zero).trans d) ((minpoly.two_le_natDegree_iff i).2 n)
theorem not_mem_adjoin_sq_of_transcendental {k K : Type} [Field k] [Field K] [Algebra k K] {t : K} (h : Transcendental k t) : t ∉ k⟮t ^ 2⟯ := fun m => by
  obtain ⟨r, s, e⟩ := (mem_adjoin_simple_iff k t).1 m
  have t0 : t ≠ 0 := fun o => h (o ▸ isAlgebraic_zero)
  have s0 : Polynomial.aeval (t ^ 2) s ≠ 0 := fun o => t0 (by rw [e, o, div_zero])
  rw [eq_div_iff s0] at e
  have q : Polynomial.expand k 2 s * .X = Polynomial.expand k 2 r := transcendental_iff_injective.1 h (by simp [Polynomial.expand_aeval, ← e, mul_comm])
  have := congrArg Polynomial.natDegree q
  rw [Polynomial.natDegree_mul_X ((Polynomial.expand_ne_zero two_pos).2 fun o => s0 (by simp [o])), Polynomial.natDegree_expand, Polynomial.natDegree_expand] at this
  omega
variable {k k' K U : Type} [Field k] [Field k'] [Field K] [Field U] [Algebra k K] [Algebra k' U]
section
variable [Algebra k k'] [Algebra k U] [IsScalarTower k k' U] (J : K →ₐ[k] U) {I : Type} (B : Module.Basis I k K) (ld : LinearIndependent k' (J ∘ B))
theorem nonempty_algHom_of_finiteType_isAlgClosed₃ [IsAlgClosed k] (R : Type) [CommRing R] [Nontrivial R] [Algebra k R] [Algebra.FiniteType k R] : Nonempty (R →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  exact ⟨(IsAlgClosed.lift (R := k) (M := k) (S := R ⧸ m)).comp (Ideal.Quotient.mkₐ k m)⟩
include ld
theorem exists_graph_specialization_constants (R : Subalgebra k k') (ρ : R →ₐ[k] k) : ∃ Γ : Subring (U × K), (∀ x ∈ Γ, x.1 = 0 → x.2 = 0) ∧ (∀ z, (J z, z) ∈ Γ) ∧
    (∀ c : R, (algebraMap k' U c, algebraMap k K (ρ c)) ∈ Γ) ∧ ∀ x ∈ Γ, x.2 ≠ 0 → x⁻¹ ∈ Γ := by
  let μ : R ⊗[k] K →ₐ[R] U := Algebra.TensorProduct.lift (Algebra.ofId R U) J fun _ _ => .all _ _
  let π : R ⊗[k] K →ₐ[k] K := Algebra.TensorProduct.lift ((Algebra.ofId k K).comp ρ) (.id k K) fun _ _ => .all _ _
  have i : Function.Injective μ := by
    have l : LinearIndependent R (μ.toLinearMap ∘ Algebra.TensorProduct.basis R B) := by
      convert ld.restrict_scalars' R using 1
      ext i
      simp [μ]
    exact LinearMap.injective_of_linearIndependent (Algebra.TensorProduct.basis R B).span_eq l
  let G := (μ.toRingHom.prod π.toRingHom).range
  have f : ∀ x ∈ G, x.1 = 0 → x.2 = 0 := by
    rintro _ ⟨a, rfl⟩ e
    obtain rfl : a = 0 := (map_eq_zero_iff μ i).1 e
    exact map_zero π
  let Γ : Subring (U × K) :=
    { carrier := {x | ∃ b ∈ G, b.2 ≠ 0 ∧ x * b ∈ G}
      mul_mem' := fun {x y} ⟨a, a1, a2, a3⟩ ⟨b, b1, b2, b3⟩ => ⟨a * b, mul_mem a1 b1, mul_ne_zero a2 b2, by convert mul_mem a3 b3 using 1; ring⟩
      one_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      add_mem' := fun {x y} ⟨a, a1, a2, a3⟩ ⟨b, b1, b2, b3⟩ => ⟨a * b, mul_mem a1 b1, mul_ne_zero a2 b2, by convert add_mem (mul_mem a3 b1) (mul_mem b3 a1) using 1; ring⟩
      zero_mem' := ⟨1, one_mem _, one_ne_zero, by simp⟩
      neg_mem' := fun {x} ⟨a, a1, a2, a3⟩ => ⟨a, a1, a2, by simpa using a3⟩ }
  have le : ∀ x ∈ G, x ∈ Γ := fun x m => ⟨1, one_mem _, one_ne_zero, by simpa using m⟩
  have g : ∀ x ∈ Γ, x.1 = 0 → x.2 = 0 := fun x ⟨a, _, a2, a3⟩ e => (mul_eq_zero.1 (f _ a3 (by simp [e]))).resolve_right a2
  refine ⟨Γ, g, fun z => le _ ⟨1 ⊗ₜ z, by simp [μ, π]⟩, fun c => le _ ⟨c ⊗ₜ 1, by simp [μ, π]; rfl⟩, fun x m n => ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := id m
  refine ⟨_, a3, mul_ne_zero n a2, ?_⟩
  convert a1 using 1
  exact Prod.ext (inv_mul_cancel_left₀ (fun o => n (g x m o)) _) (inv_mul_cancel_left₀ n _)
theorem exists_specialization_graphs_eventually [IsAlgClosed k] (gen : adjoin k' (Set.range J) = ⊤) : ∃ Γ : Finset k' → Subring (U × K), (∀ T, (∀ x ∈ Γ T, ∀ y ∈ Γ T, x.1 = y.1 → x.2 = y.2) ∧ ∀ z, (J z, z) ∈ Γ T) ∧
    (∀ c, ∀ᶠ T in atTop, ∃ d, (algebraMap k' U c, algebraMap k K d) ∈ Γ T) ∧ ∀ f, ∀ᶠ T in atTop, ∃ z, (f, z) ∈ Γ T := by
  classical
  choose Γ g1 g2 g3 g4 using fun T : Finset k' => have := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset (R := k) T)
    exists_graph_specialization_constants J B ld (Algebra.adjoin k (T : Set k')) (nonempty_algHom_of_finiteType_isAlgClosed₃ _).some
  have g0 : ∀ T, ∀ x ∈ Γ T, ∀ y ∈ Γ T, x.1 = y.1 → x.2 = y.2 := fun T x a y b e => sub_eq_zero.1 (g1 T _ (sub_mem a b) (sub_eq_zero.2 e))
  have c : ∀ c, ∀ᶠ T in atTop, ∃ d, (algebraMap k' U c, algebraMap k K d) ∈ Γ T := fun c =>
    (eventually_ge_atTop {c}).mono fun T m => ⟨_, g3 T ⟨c, Algebra.subset_adjoin (m (Finset.mem_singleton_self c))⟩⟩
  have r : ∀ a ∈ Algebra.adjoin k' (Set.range J), ∀ᶠ T in atTop, ∃ z, (a, z) ∈ Γ T ∧ (z = 0 → a = 0) := fun a m => by
    have : a ∈ Submodule.span k' (Set.range (J ∘ B)) := by
      have e : (Submonoid.closure (Set.range J) : Set U) = Set.range J := congrArg SetLike.coe (Submonoid.closure_eq (MonoidHom.mrange J))
      rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, e] at m
      refine Submodule.span_le.2 ?_ m
      rintro _ ⟨z, rfl⟩
      refine Submodule.span_subset_span k k' _ ?_
      rw [Set.range_comp]
      exact Submodule.apply_mem_span_image_of_mem_span J.toLinearMap (B.mem_span z)
    obtain ⟨v, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 this
    filter_upwards [(eventually_all_finset v.support).2 fun i _ => (c (v i)).and (c (v i)⁻¹)] with T h
    choose! d hd using fun i m => (h i m).1
    refine ⟨∑ i ∈ v.support, d i • B i, ?_, fun o => Finset.sum_eq_zero fun i m => ?_⟩
    · convert sum_mem fun i m => mul_mem (hd i m) (g2 T (B i)) using 1
      exact Prod.ext (by simp [Finsupp.sum, Prod.fst_sum, Algebra.smul_def]) (by simp [Prod.snd_sum, Algebra.smul_def])
    · obtain ⟨e, he⟩ := (h i m).2
      have := g0 T _ (mul_mem (hd i m) he) 1 (one_mem _) (by simp [Finsupp.mem_support_iff.1 m])
      simp [linearIndependent_iff'.1 B.linearIndependent _ d o i m] at this
  refine ⟨Γ, fun T => ⟨g0 T, g2 T⟩, c, fun f => ?_⟩
  obtain ⟨a, a1, b, b1, rfl⟩ := mem_adjoin_iff_div.1 (gen.ge (mem_top (x := f)))
  filter_upwards [r a a1, r b b1] with T ⟨y, hy, _⟩ ⟨z, hz, n⟩
  by_cases o : z = 0
  · exact ⟨0, by rw [n o, div_zero]; exact zero_mem _⟩
  · exact ⟨y * z⁻¹, by rw [div_eq_mul_inv]; exact mul_mem hy (g4 T _ hz o)⟩
end
theorem exists_finrank_eq_two_of_constant_extension [IsAlgClosed k] {ι : k →+* k'} {J : K →+* U} (c : Cx ι J) (fg : (⊤ : IntermediateField k K).FG) [Algebra.Transcendental k K] {t : U}
    (h : Module.finrank k'⟮t⟯ U = 2) : ∃ x : K, Module.finrank k⟮x⟯ K = 2 := by
  classical
  let _ := ι.toAlgebra
  let _ := ((algebraMap k' U).comp ι).toAlgebra
  have : IsScalarTower k k' U := .of_algebraMap_eq fun _ => rfl
  obtain ⟨Γ, g, g1, g2⟩ := exists_specialization_graphs_eventually (k' := k') ⟨J, c.cst⟩ (Module.Basis.ofVectorSpace k K) (linearIndependent_iff_finset_linearIndependent.2 fun s =>
    (linearIndependent_equiv s.equivFin.symm).1 (c.ld _ _ ((Module.Basis.ofVectorSpace k K).linearIndependent.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)))) c.gen
  have a : ∀ e ∈ k'⟮t⟯, ∀ᶠ T in atTop, ∀ x, (t, x) ∈ Γ T → ∃ y ∈ k⟮x⟯, (e, y) ∈ Γ T := fun e m => by
    induction m using adjoin_induction with
    | mem y m => exact .of_forall fun T x o => ⟨x, mem_adjoin_simple_self _ _, m ▸ o⟩
    | algebraMap d => exact (g1 d).mono fun T ⟨b, o⟩ x _ => ⟨_, IntermediateField.algebraMap_mem _ b, o⟩
    | add y z _ _ h1 h2 => exact (h1.and h2).mono fun T o x n => let ⟨_, a, b⟩ := o.1 x n; let ⟨_, a', b'⟩ := o.2 x n; ⟨_, add_mem a a', add_mem b b'⟩
    | mul y z _ _ h1 h2 => exact (h1.and h2).mono fun T o x n => let ⟨_, a, b⟩ := o.1 x n; let ⟨_, a', b'⟩ := o.2 x n; ⟨_, mul_mem a a', mul_mem b b'⟩
    | inv y _ h1 =>
      filter_upwards [h1, g2 y⁻¹] with T o ⟨z, hz⟩ x n
      obtain ⟨u, a, b⟩ := o x n
      by_cases y0 : y = 0
      · exact ⟨0, zero_mem _, by rw [y0, inv_zero]; exact zero_mem _⟩
      · exact ⟨z, (show z = u⁻¹ from eq_inv_of_mul_eq_one_right ((g T).1 _ (mul_mem b hz) 1 (one_mem _) (mul_inv_cancel₀ y0))) ▸ inv_mem a, hz⟩
  obtain ⟨w, hw⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := k'⟮t⟯) (M := U) (by omega) one_ne_zero
  have b : ∀ e, ∀ᶠ T in atTop, ∀ x v y, (t, x) ∈ Γ T → (w, v) ∈ Γ T → (e, y) ∈ Γ T → ∃ α β : k⟮x⟯, y = algebraMap _ K α + algebraMap _ K β * v := fun e => by
    have := (hw.span_eq_top_of_card_eq_finrank (by simp [h])).ge (Submodule.mem_top (x := e))
    rw [Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at this
    obtain ⟨α, β, rfl⟩ := this
    filter_upwards [a α α.2, a β β.2] with T h1 h2 x v y m1 m2 m3
    obtain ⟨u, u1, u2⟩ := h1 x m1
    obtain ⟨z, z1, z2⟩ := h2 x m1
    exact ⟨⟨u, u1⟩, ⟨z, z1⟩, (g T).1 _ m3 _ (add_mem u2 (mul_mem z2 m2)) (by simp [Algebra.smul_def])⟩
  obtain ⟨S, hS⟩ := fg
  obtain ⟨T, ⟨⟨x, hx⟩, v, hv⟩, h1, h2⟩ := (((g2 t).and (g2 w)).and ((b (w ^ 2)).and ((eventually_all_finset S).2 fun s _ => b (J s)))).exists
  obtain ⟨α, β, e⟩ := h1 x v (v ^ 2) hx hv (pow_mem hv 2)
  have top : k⟮x⟯⟮v⟯ = ⊤ := eq_top_iff.2 fun z _ => (hS.ge.trans (adjoin_le_iff.2 fun s m => by
    obtain ⟨α, β, e⟩ := h2 s m x v s hx hv ((g T).2 s)
    change s ∈ k⟮x⟯⟮v⟯
    rw [e]
    exact add_mem (IntermediateField.algebraMap_mem _ α) (mul_mem (IntermediateField.algebraMap_mem _ β) (mem_adjoin_simple_self _ v))) : _ ≤ k⟮x⟯⟮v⟯.restrictScalars k) mem_top
  by_cases n : v ∈ (algebraMap k⟮x⟯ K).range
  · have all : ∀ z, z ∈ k⟮x⟯ := fun z => by
      obtain ⟨y, rfl⟩ := mem_bot.1 ((top.ge.trans (adjoin_simple_le_iff.2 (mem_bot.2 n))) (mem_top (x := z)))
      exact y.2
    have tr : Transcendental k x := fun o => by
      obtain ⟨z, hz⟩ := Algebra.Transcendental.transcendental (R := k) (A := K)
      exact hz (isAlgebraic_iff.1 ((isAlgebraic_adjoin_simple o.isIntegral).isAlgebraic ⟨z, all z⟩))
    refine ⟨x ^ 2, finrank_eq_two_of_quadratic_generator (w := x) (eq_top_iff.2 fun z _ => (adjoin_simple_le_iff.2 (mem_adjoin_simple_self k⟮x ^ 2⟯ x) : _ ≤ k⟮x ^ 2⟯⟮x⟯.restrictScalars k) (all z))
      (a := ⟨_, mem_adjoin_simple_self _ _⟩) (b := 0) (by simp) fun ⟨y, o⟩ => not_mem_adjoin_sq_of_transcendental tr (by have := y.2; rwa [show y.1 = x from o] at this)⟩
  · exact ⟨x, finrank_eq_two_of_quadratic_generator top e n⟩
end ProPGrothendieck.HyperbolicCurves
