import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Reductions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.AlgebraicConstants
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.FunctionsBaseChange
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.FiniteOrderCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower Module TensorProduct ProPGrothendieck.AbsoluteGenusZero.N
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
variable {p : ℕ} [Fact p.Prime] {G E : Type} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
theorem exists_idempotent_range_eq_injective {D : Type} [Group D] [TopologicalSpace D] (j : D →* E) (je : Topology.IsEmbedding j) (ψ : D →* ℂ_[p]) [Finite (D ⧸ ψ.ker)] {S : Set ψ.ker} {S' : Set G}
    (f : G →* ψ.ker) (fs : Function.Surjective f) (bij : Set.BijOn (· ∘ f) (PadicComplexHoms p S) (PadicComplexHoms p S')) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* Module.End ℂ_[p] H)
    (hS : ∀ (e : E) (x y : ψ.ker), j y = e * j x * e⁻¹ → x ∈ S → y ∈ S) (hΓ : ∀ e, e ∈ Γ ↔ ∀ x, ∃ y, j y = e * j x * e⁻¹ ∧ ψ y = ψ x)
    (hH : ∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p S ∧ ∀ (d : D) x, l (MulAut.conjNormal d x) = ψ d * l x)
    (hη : ∀ (e : Γ) (l : H) (x y : ψ.ker), j y.1 = e.1 * j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) (h0 : H ≠ ⊥) :
    ∃ (ρ : Γ →* Module.End ℂ_[p] (Fin 1 → Submodule.span ℂ_[p] (PadicComplexHoms p S'))) (ε : Module.End ℂ_[p] _) (T : H →ₗ[ℂ_[p]] _),
      (∀ (e : Γ) l u v, j (f v) = e * j (f u) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u) ∧ (∀ e, Commute ε (ρ e) ∧ T ∘ₗ η e = ρ e ∘ₗ T) ∧
      ε ∈ Submodule.span (Subfield.closure (Set.range ψ)) (ρ '' {e | e.1 ∈ j.range}) ∧ ε * ε = ε ∧ ε ≠ 0 ∧ ε.range = T.range ∧ Function.Injective T := by
  have hc : ∀ (e : Γ) (x : ψ.ker), ∃ y : ψ.ker, j y = e * j x * e.1⁻¹ := fun e x => let ⟨y, a, b⟩ := (hΓ _).1 e.2 x; ⟨⟨y, b.trans x.2⟩, a⟩
  obtain ⟨ρ, hρ⟩ := exists_conj_representation_span_hc (p := p) (j.comp ψ.ker.subtype) (je.comp .subtypeVal) f bij Γ fun e x => let ⟨y, a⟩ := hc e x; ⟨y, a, hS e x y a⟩
  replace hρ : ∀ (e : Γ) l u v, j (f v) = e * j (f u) * e.1⁻¹ → (ρ e l 0).1 v = (l 0).1 u := hρ
  have hu : ∀ (e : Γ) v, ∃ u, j (f v) = e * j (f u) * e.1⁻¹ := fun e v => by
    obtain ⟨y, a⟩ := hc e⁻¹ (f v)
    obtain ⟨u, rfl⟩ := fs y
    exact ⟨u, by simp [a, mul_assoc]⟩
  have ex : ∀ a b : Fin 1 → Submodule.span ℂ_[p] (PadicComplexHoms p S'), (∀ v, (a 0).1 v = (b 0).1 v) → a = b := fun a b h =>
    funext fun i => Subsingleton.elim 0 i ▸ Subtype.ext (funext h)
  have cj : ∀ d x, ψ (d * x * d⁻¹) = ψ x := fun d x => by rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]
  let g : D →* Γ := j.codRestrict Γ fun d => (hΓ _).2 fun x => ⟨d * x * d⁻¹, by simp, cj d x⟩
  have r1 : ∀ d, ψ d = 1 → ρ.comp g d = 1 := fun d m => LinearMap.ext fun l => ex _ _ fun v => by
    obtain ⟨t, e⟩ := fs ⟨d, m⟩
    refine (hρ (g d) l (t⁻¹ * v * t⁻¹⁻¹) v (by simp [e, g, mul_assoc])).trans (hc_apply_conj (mem_hc_of_mem_span _) _ _)
  obtain ⟨ε, a, b, c⟩ := exists_idempotent_mean_twisted_action (Subfield.closure (Set.range ψ)) ψ (ρ.comp g) r1 fun d => Subfield.subset_closure ⟨d, rfl⟩
  let T : H →ₗ[ℂ_[p]] (Fin 1 → Submodule.span ℂ_[p] (PadicComplexHoms p S')) := LinearMap.pi fun _ =>
    (LinearMap.funLeft ℂ_[p] ℂ_[p] f).restrict fun l m => Submodule.subset_span (bij.1 ((hH l).1 m).1)
  have hT : ∀ l v, (T l 0).1 v = l.1 (f v) := fun _ _ => rfl
  have cn : ∀ (d : D) u v, j (f v) = g d * j (f u) * (g d).1⁻¹ ↔ f v = MulAut.conjNormal d (f u) := fun d u v => by
    rw [Subtype.ext_iff, ← je.injective.eq_iff]; simp [g]
  have rg : ε.range = T.range := SetLike.ext fun w => (c w).trans ⟨fun h => by
    obtain ⟨l, o, e⟩ := bij.2.2 (mem_hc_of_mem_span (w 0))
    refine ⟨⟨l, (hH l).2 ⟨o, fun d x => ?_⟩⟩, ex _ _ (congrFun e)⟩
    obtain ⟨u, rfl⟩ := fs x
    obtain ⟨v, k⟩ := fs (MulAut.conjNormal d (f u))
    have := congrFun (congrArg (·.1) (congrFun (h d) 0)) v
    rw [← k]
    exact (congrFun e v).trans (this.symm.trans (congrArg (ψ d * ·) ((hρ _ w u v ((cn d u v).2 k)).trans (congrFun e u).symm))), by
    rintro ⟨l, rfl⟩ d
    refine ex _ _ fun v => ?_
    obtain ⟨u, k⟩ := hu (g d) v
    rw [hT, (cn d u v).1 k, ((hH _).1 l.2).2]
    exact congrArg (ψ d * ·) (hρ _ _ u v k)⟩
  refine ⟨ρ, ε, T, hρ, fun e => ⟨?_, LinearMap.ext fun l => ex _ _ fun v => ?_⟩, Submodule.span_mono ?_ a, b, fun z => h0 ?_, rg,
    fun a b h => Subtype.ext (funext (fs.forall.2 fun v => by rw [← hT, h, hT]))⟩
  · refine Submodule.span_induction (p := fun A _ => Commute A (ρ e)) ?_ (Commute.zero_left _) (fun _ _ _ _ => Commute.add_left) (fun r _ _ h => h.smul_left r) a
    rintro _ ⟨d, rfl⟩
    obtain ⟨y, k, o⟩ := (hΓ _).1 e.2 d
    have := r1 (y * d⁻¹) (by rw [map_mul, o, ← map_mul, mul_inv_cancel, map_one])
    have k' : e * g d = g (y * d⁻¹) * (g d * e) := Subtype.ext (by simp [g, k])
    show ρ _ * _ = _ * ρ _
    rw [← map_mul, ← map_mul, k', map_mul ρ (g (y * d⁻¹))]
    exact ((congrArg (· * _) this).trans (one_mul _)).symm
  · obtain ⟨u, k⟩ := hu e v
    exact (hη e l _ _ k).trans (hρ e (T l) u v k).symm
  · rintro _ ⟨d, rfl⟩
    exact ⟨g d, ⟨d, rfl⟩, rfl⟩
  · refine eq_bot_iff.2 fun l m => funext fun x => ?_
    obtain ⟨v, rfl⟩ := fs x
    have : T ⟨l, m⟩ = 0 := by simpa [z] using rg.ge ⟨_, rfl⟩
    exact congrFun (congrArg (·.1) (congrFun this 0)) v
open Multiplicative ProPGrothendieck.CuspidalExtension in
omit [IsTopologicalGroup E] in
theorem exists_linearEquiv_span_padicComplexHoms (S : Set G) [FiniteDimensional ℚ_[p] (H1 p S)] (h : ∀ l ∈ PadicComplexHoms p S, l ∈ (functionsBaseChange ℂ_[p] (H1 p S).subtype).range) :
    ∃ J : ℂ_[p] ⊗[ℚ_[p]] H1 p S ≃ₗ[ℂ_[p]] Submodule.span ℂ_[p] (PadicComplexHoms p S), ∀ t, (J t).1 = functionsBaseChange ℂ_[p] (H1 p S).subtype t :=
  exists_linearEquiv_of_injective_range_eq (functionsBaseChange_injective _ Subtype.val_injective) (le_antisymm (by rintro _ ⟨t, rfl⟩; exact Submodule.subset_span (tensor_to_functions_mem_padicComplexHoms (functionsBaseChange_tmul _) (·.2) t)) (Submodule.span_le.2 h))
theorem finiteDimensional_h1_and_hc_subset_baseChange_range (S : Set G) (s : Finset G) (d : Dense (Subgroup.closure (s : Set G) : Set G)) : FiniteDimensional ℚ_[p] (H1 p S) ∧ ∀ l ∈ PadicComplexHoms p S, l ∈ (functionsBaseChange ℂ_[p] (H1 p S).subtype).range := by
  have q : ∀ {V : Type} [NormedAddCommGroup V] (l : G → V) (W : AddSubgroup V), IsClosed (W : Set V) → Continuous l → (∀ x y, l (x * y) = l x + l y) → (∀ x ∈ s, l x ∈ W) → ∀ x, l x ∈ W := fun l W c a b e x =>
    closure_minimal ((Subgroup.closure_le (W.toSubgroup.comap (MonoidHom.mk' (fun x => Multiplicative.ofAdd (l x)) b))).2 e) (c.preimage a) (d x)
  refine ⟨.of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] (Subtype.val : s → G) ∘ₗ (H1 p S).subtype) ((injective_iff_map_eq_zero _).2 fun l e => Subtype.ext (funext
    (q l.1 ⊥ isClosed_singleton (h1_mem.1 l.2).1 (h1_mem.1 l.2).2.1 fun x m => congrFun e ⟨x, m⟩))), fun l ⟨a, b, c⟩ => ?_⟩
  have := FiniteDimensional.span_of_finite ℚ_[p] (s.finite_toSet.image l)
  have m := q l (Submodule.span ℚ_[p] (l '' s)).toAddSubgroup (Submodule.closed_of_finiteDimensional _) a b fun x m => Submodule.subset_span ⟨x, m, rfl⟩
  let B := finBasis ℚ_[p] (Submodule.span ℚ_[p] (l '' s))
  refine ⟨∑ i, (B i).1 ⊗ₜ ⟨fun x => B.coord i ⟨l x, m x⟩, h1_mem.2 ⟨(B.coord i).continuous_of_finiteDimensional.comp (a.subtype_mk _), fun x y => by
    rw [← map_add]; exact congrArg _ (Subtype.ext (b x y)), fun x o => (congrArg _ (Subtype.ext (c x o))).trans (map_zero _)⟩⟩, funext fun x => ?_⟩
  simp only [map_sum, Finset.sum_apply, functionsBaseChange_tmul]
  exact (Submodule.coe_sum _ (fun i => B.repr ⟨l x, m x⟩ i • B i) _).symm.trans (congrArg Subtype.val (B.sum_repr ⟨l x, m x⟩))
theorem exists_intertwining_retraction {r : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {χ : B →* ℤ_[p]ˣ} (X : Mx χ 0 r P E)
    (O : OpenSubgroup P) (ψ : O →* ℂ_[p]) (Γ : Subgroup E) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Γ →* End ℂ_[p] H) (lc : IsLocallyConstant ψ)
    (hΓ : ∀ e, e ∈ Γ ↔ ∀ x : O, ∃ y : O, X.j y = e * X.j x * e⁻¹ ∧ ψ y = ψ x)
    (hH : ∀ l, l ∈ H ↔ l ∈ PadicComplexHoms p {x : ψ.ker | x.1.1 ∈ ⋃₀ CuspidalInertiaGroups X.S} ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x)
    (hη : ∀ (e : Γ) (l : H) (x y : ψ.ker), X.j y.1 = e.1 * X.j x.1 * e.1⁻¹ → (η e l).1 y = l.1 x) (h0 : H ≠ ⊥) : IsOpen (Γ : Set E) ∧ ∃ (N : OpenSubgroup P) (V : Submodule ℚ_[p] (N → ℚ_[p]))
      (c : Γ → N → N) (A : Γ → End ℚ_[p] V) (ρ : Γ →* End ℂ_[p] (ℂ_[p] ⊗[ℚ_[p]] V)) (T : H →ₗ[ℂ_[p]] ℂ_[p] ⊗[ℚ_[p]] V) (Q : ℂ_[p] ⊗[ℚ_[p]] V →ₗ[ℂ_[p]] H), V = H1 p {x : N | x.1 ∈ ⋃₀ CuspidalInertiaGroups X.S} ∧ FiniteDimensional ℚ_[p] V ∧
      (∀ e, (∀ x, X.j (c e x) = e * X.j x * e.1⁻¹) ∧ (∀ l, (A e l).1 = l.1 ∘ c e) ∧ ρ e⁻¹ = (A e).baseChange ℂ_[p] ∧ Q ∘ₗ ρ e = η e ∘ₗ Q) ∧ Q ∘ₗ T = 1 ∧
      T ∘ₗ Q ∈ Submodule.span (Subfield.closure (Set.range ψ)) (ρ '' {e | X.π e = 1}) := by
  classical
  have je := (X.j.continuous.isClosedEmbedding X.inj).isEmbedding
  have ko : IsOpen (ψ.ker : Set O) := lc.isOpen_fiber 1
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  have := ψ.ker.quotient_finite_of_isOpen ko
  let N : OpenSubgroup P := ⟨ψ.ker.map O.toSubgroup.subtype, O.isOpen.isOpenMap_subtype_val _ ko⟩
  have nO : ∀ x : N, x.1 ∈ O := fun ⟨_, y, _, e⟩ => e ▸ y.2
  let f : N →* ψ.ker := (N.toSubgroup.subtype.codRestrict O nO).codRestrict _ fun ⟨_, _, m, e⟩ => by subst e; exact m
  let g : ψ.ker → N := fun y => ⟨_, y.1, y.2, rfl⟩
  choose κ hκ using fun (e : E) q => (X.ex (e * X.j q * e⁻¹)).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
  have kc : Continuous fun z : E × P => κ z.1 z.2 := je.continuous_iff.2 ((show Continuous fun z : E × P => z.1 * X.j z.2 * z.1⁻¹ by fun_prop).congr fun z => (hκ _ _).symm)
  refine ⟨Γ.isOpen_of_mem_nhds (g := 1) ((isCompact_univ.eventually_forall_of_forall_eventually (P := fun e x => κ e x * x⁻¹ ∈ N) fun x _ => (kc.mul continuous_snd.inv).continuousAt.eventually_mem
    (N.isOpen.mem_nhds (show κ 1 x * x⁻¹ ∈ N by rw [show κ 1 x = x from X.inj (by simp [hκ]), mul_inv_cancel]; exact N.one_mem))).mono fun e h => (hΓ e).2 fun x => ?_), ?_⟩
  · obtain ⟨y, m, w⟩ := h x trivial
    exact ⟨y * x, (congrArg X.j (eq_mul_inv_iff_mul_eq.1 w)).trans (hκ _ _), by rw [map_mul, show ψ y = 1 from m, one_mul]⟩
  obtain ⟨ρ, ε, T, hρ, hT, sp, e1, -, e3, ti⟩ := exists_idempotent_range_eq_injective (S' := {x : N | x.1 ∈ ⋃₀ CuspidalInertiaGroups X.S}) (X.j.toMonoidHom.comp O.toSubgroup.subtype) (je.comp .subtypeVal) ψ f (fun y => ⟨g y, rfl⟩)
    ⟨fun l ⟨a, b, c⟩ => ⟨a.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _), fun x y => b (f x) (f y), fun x => c (f x)⟩, fun l _ l' _ e => funext fun y => congrFun e (g y),
      fun l ⟨a, b, c⟩ => ⟨l ∘ g, ⟨a.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _), fun x y => b (g x) (g y), fun x => c (g x)⟩, rfl⟩⟩ Γ H η (fun e x y => conj_mem_sUnion_inertia X e _ _) hΓ hH hη h0
  obtain ⟨s, hs⟩ : ∃ s : Finset N, Dense (Subgroup.closure (s : Set N) : Set N) := by
    obtain ⟨D, d, fg⟩ : ∃ D : Subgroup P, Dense (D : Set P) ∧ D.FG := ⟨_, X.S.dense, (Subgroup.fg_iff _).2 ⟨_, rfl, Set.toFinite _⟩⟩
    have : Group.FG D := (Group.fg_iff_subgroup_fg D).2 fg
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    have := N.toSubgroup.finiteIndex_of_finite_quotient
    let i : N.toSubgroup.subgroupOf D →* N := (D.subtype.comp (Subgroup.subtype _)).codRestrict _ (·.2)
    obtain ⟨s, e⟩ := (Group.fg_iff_subgroup_fg _).1 (Group.fg_range i)
    exact ⟨s, e ▸ (d.preimage N.isOpen.isOpenMap_subtype_val).mono fun x m => ⟨⟨⟨_, m⟩, x.2⟩, rfl⟩⟩
  obtain ⟨fd, su⟩ := finiteDimensional_h1_and_hc_subset_baseChange_range (p := p) {x : N | x.1 ∈ ⋃₀ CuspidalInertiaGroups X.S} s hs
  obtain ⟨J, hJ⟩ := exists_linearEquiv_span_padicComplexHoms _ su
  have kN : ∀ (e : Γ) (x : N), κ e x ∈ N := fun e x => let ⟨y, a, b⟩ := (hΓ _).1 e.2 (f x); ⟨y, b.trans (f x).2, X.inj (a.trans (hκ _ _).symm)⟩
  let c : Γ → N → N := fun e x => ⟨_, kN e x⟩
  let A : Γ → End ℚ_[p] (H1 p {x : N | x.1 ∈ ⋃₀ CuspidalInertiaGroups X.S}) := fun e => (LinearMap.funLeft ℚ_[p] ℚ_[p] (c e)).restrict fun l m => let ⟨a, b, d⟩ := h1_mem.1 m
    h1_mem.2 ⟨a.comp ((kc.comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _), fun x y => (congrArg l (Subtype.ext (X.inj (by simp [c, hκ])))).trans (b (c e x) (c e y)),
      fun x o => d _ (conj_mem_sUnion_inertia X e _ _ (hκ _ _) o)⟩
  let φ := (LinearEquiv.funUnique (Fin 1) ℂ_[p] _).trans J.symm
  obtain ⟨L, hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 ti)
  have tl : ∀ v, T (L (ε v)) = ε v := fun v => by
    obtain ⟨l, w⟩ := e3.le ⟨v, rfl⟩
    rw [← w]; exact congrArg T (DFunLike.congr_fun hL l)
  refine ⟨N, _, c, A, (φ.conjAlgEquiv ℂ_[p] : End ℂ_[p] _ →* End ℂ_[p] _).comp ρ, φ.toLinearMap ∘ₗ T, L ∘ₗ ε ∘ₗ φ.symm.toLinearMap, rfl, fd,
    fun e => ⟨fun x => hκ _ _, fun _ => rfl, LinearMap.ext fun t => J.symm_apply_eq.2 (Subtype.ext (funext fun x => ?_)), LinearMap.ext fun t => ti ?_⟩, LinearMap.ext fun l => ti ?_, ?_⟩
  · rw [hJ, functionsBaseChange_baseChange_comp _ (D := c e) fun _ => rfl, ← hJ]
    exact hρ e⁻¹ _ (c e x) x (show X.j x = _ * X.j (κ e x) * _ by simp [hκ, mul_assoc])
  · refine (tl _).trans (Eq.trans ?_ ((DFunLike.congr_fun (hT e).2 _).trans (congrArg (ρ e) (tl _))).symm)
    exact (congrArg ε (φ.symm_apply_apply _)).trans (DFunLike.congr_fun (hT e).1 _)
  · obtain ⟨v, w⟩ := e3.ge ⟨l, rfl⟩
    exact (tl _).trans ((congrArg ε ((φ.symm_apply_apply _).trans w.symm)).trans ((DFunLike.congr_fun e1 v).trans w))
  rw [show _ ∘ₗ _ = φ.conj ε from LinearMap.ext fun t => congrArg φ (tl _)]
  exact Submodule.span_mono (by rintro _ ⟨_, ⟨e, ⟨d, w⟩, rfl⟩, rfl⟩; exact ⟨e, (X.ex _).2 ⟨_, w⟩, rfl⟩) (Submodule.apply_mem_span_image_of_mem_span (φ.conj.toLinearMap.restrictScalars _) sp)
theorem auxiliary_claim_holds : FrobeniusTracesOnLayerModule := by
  intro p _ n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X _ aa O ψ Γ H η a b c d h0
  obtain ⟨o, N, _, c, A, ρ, T, Q, rfl, fd, h, qt, sp⟩ := exists_intertwining_retraction X O ψ Γ H η a b c d h0
  obtain ⟨M, m, tr⟩ := (aa N).2
  refine ⟨o, M, m, fun e ⟨w, q, u, v, y, z⟩ => ?_⟩
  have : FiniteDimensional ℂ_[p] H := .of_surjective Q fun l => ⟨T l, DFunLike.congr_fun qt l⟩
  rw [← mul_one (η e⁻¹), ← qt, End.mul_eq_comp, ← LinearMap.comp_assoc, ← (h _).2.2.2, LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  refine eventually_trace_mem_of_mem_span ρ _ (pure e⁻¹) ?_ sp
  rintro _ ⟨x, i, rfl⟩
  obtain ⟨t, j⟩ := tr w q _ _ _ u v y z ⟨(x⁻¹ * e).1, by simp [show X.π x = 1 from i], (h _).1⟩ (h _).2.1
  exact ⟨t, by rw [← map_mul, show e⁻¹ * x = (x⁻¹ * e)⁻¹ by simp, (h _).2.2.1, LinearMap.trace_baseChange, j, map_ratCast]⟩
end ProPGrothendieck.AbsoluteGenusZero
