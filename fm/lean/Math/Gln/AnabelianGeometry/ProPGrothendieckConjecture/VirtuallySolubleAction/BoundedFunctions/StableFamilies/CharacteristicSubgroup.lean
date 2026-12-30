import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.ParametricLinearSystems
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.ValueProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule LinearMap Module Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical commutatorElement
section
variable {X C : Type} [Field C] {R : Subring (X → C)}
theorem parametric_linear_system_spread_basis [IsDomain R] (uf : UniqueFactorizationMonoid R) {d : R} {I M : Type} [Fintype I] [AddCommGroup M] [Module C M] (b : Basis I C M) (T : Set (X → M → C → C))
    (m : ∀ E ∈ T, (∀ x, IsLinearMap C fun w : M × C => E x w.1 w.2) ∧ (E · 0 1) ∈ RegularAwayFromZeros R d ∧ ∀ i, (E · (b i) 0) ∈ RegularAwayFromZeros R d) {s u : X → Prop}
    (h : ∀ x, d.1 x ≠ 0 → (s x ↔ ∃ σ, ∀ E ∈ T, E x σ 1 = 0) ∧ (u x ↔ ∀ σ, (∀ E ∈ T, E x σ 0 = 0) → σ = 0)) {y} (o : d.1 y ≠ 0) : (∃ (φ : R) (z : X), φ.1 z ≠ 0 ∧ ((∀ x, φ.1 x ≠ 0 → s x) ∨ ∀ x, φ.1 x ≠ 0 → ¬ s x)) ∧
      (u y → ∃ φ : R, φ.1 y ≠ 0 ∧ ∀ x, φ.1 x ≠ 0 → u x) ∧ ∀ (φ : R) z, φ.1 z ≠ 0 → (∀ x, φ.1 x ≠ 0 → s x) → (∀ f : R, Prime f → f.1 y = 0 → ∃ x, f.1 x = 0 ∧ d.1 x ≠ 0 ∧ u x) → s y := by
  have k : ∀ (E : T) x c ε, E.1 x (b.equivFun.symm c) ε = (fun i => E.1 x (b i) 0) ⬝ᵥ c + ε * E.1 x 0 1 := fun E x c ε => by
    have := congrArg (((m E E.2).1 x).mk' _) (show (b.equivFun.symm c, ε) = ∑ i, c i • (b i, 0) + ε • (0, 1) by ext <;> simp [Prod.fst_sum, Prod.snd_sum])
    simpa only [map_add, map_sum, map_smul, IsLinearMap.mk'_apply, smul_eq_mul, dotProduct, mul_comm] using this
  refine parametric_linear_system_spread uf (fun (E : T) x i => E.1 x (b i) 0) (fun E x => -E.1 x 0 1) (fun E => ⟨neg_mem (m E E.2).2.1, (m E E.2).2.2⟩) (fun x q => ⟨(h x q).1.trans (b.equivFun.symm.surjective.exists.trans ?_), (h x q).2.trans (b.equivFun.symm.surjective.forall.trans ?_)⟩) o
  · simp only [Subtype.forall', k, one_mul, add_eq_zero_iff_eq_neg]
  · simp only [Subtype.forall', k, zero_mul, add_zero, map_eq_zero_iff _ b.equivFun.symm.injective]
theorem mulVec_apply_mem_functionSubring {I J : Type} [Fintype J] {P : X → Matrix I J C} {v : X → J → C} (a : ∀ i j, (P · i j) ∈ R) (b : ∀ j, (v · j) ∈ R) (i) : (fun x => (P x *ᵥ v x) i) ∈ R := sum_fun_mem_subring fun j => mul_mem (a i j) (b j)
theorem bilinear_apply_mem_subring {I J : Type} [Fintype I] [Fintype J] {σ : X → (I → C) →ₗ[C] (J → C) →ₗ[C] J → C} (h : ∀ a b i, (fun x => σ x (Pi.single a 1) (Pi.single b 1) i) ∈ R) {v : X → I → C} {c : X → J → C} (a : ∀ j, (v · j) ∈ R) (b : ∀ j, (c · j) ∈ R) (i) :
    (fun x => σ x (v x) (c x) i) ∈ R := by
  convert sum_fun_mem_subring fun s => sum_fun_mem_subring fun t => mul_mem (b s) (mul_mem (a t) (h t s i)) using 2 with x
  conv_lhs => rw [pi_eq_sum_univ' (v x), pi_eq_sum_univ' (c x)]
  simp [Finset.mul_sum]
end
section
variable {p : ℕ} [Fact p.Prime] {O V J : Type} [Group O] [TopologicalSpace O] [Group V] [TopologicalSpace V]
theorem exists_monoidHom_vl_eq_apply (j : O →* V) : ∃ θ : O →* Br p V, ∀ Ψ y, vl Ψ (θ y) = Ψ.1 (j y) := ⟨⟨⟨fun y => ⟨fun Ψ => Ψ.1 (j y), Algebra.subset_adjoin ⟨(· (j y)), subset_span ⟨fun _ => .single (j y) 1, fun _ _ => by simp⟩, rfl⟩⟩,
  Subtype.ext (funext fun Ψ => (Ψ.1.comp j).map_one)⟩, fun u v => Subtype.ext (funext fun Ψ => (Ψ.1.comp j).map_mul u v)⟩, fun _ _ => rfl⟩
theorem exists_bounded_sections_span_eq {N} {ψ : Pt p V → Pt p O} {A} (h : IsBoundedStableFamily N ψ A) (m : ∀ y, (fun Ψ : ContinuousCharacterPoint p V => ψ Ψ.1 y) ∈ Br p V) : ∃ (T : Type) (s : T → ContinuousCharacterPoint p V → O → ℂ_[p]), (∀ t y, (s t · y) ∈ Br p V) ∧ ∀ Ψ, A Ψ.1 = span _ (Set.range (s · Ψ)) := by
  obtain ⟨s, a, b⟩ := h
  refine ⟨Option s, fun t Ψ => t.elim (⇑(ψ Ψ.1) - 1) (·.1 Ψ.1), fun t y => ?_, fun Ψ => ?_⟩
  · cases t with
    | none => exact sub_mem (m y) (one_mem _)
    | some t => exact Algebra.subset_adjoin ⟨_, a _ t.2 y, rfl⟩
  rw [(b Ψ.1 Ψ.2).1, Option.range_eq, span_insert, Set.image_eq_range]; rfl
theorem exists_matrix_pj_mem_rd [Fintype J] {R : Subring (ContinuousCharacterPoint p V → ℂ_[p])} [IsDomain R] (x : J → O) {T : Type} {s : T → ContinuousCharacterPoint p V → O → ℂ_[p]} (m : ∀ t y, (s t · y) ∈ R) {A : ContinuousCharacterPoint p V → Submodule ℂ_[p] (O → ℂ_[p])} (e : ∀ Ψ, A Ψ = span _ (Set.range (s · Ψ)))
    (i : ∀ Ψ, ∀ c ∈ A Ψ, c ∘ x = 0 → c = 0) {φ : R} {y z} (n : φ.1 z ≠ 0) (h : ∀ Ψ, φ.1 Ψ ≠ 0 → finrank ℂ_[p] (A Ψ) = finrank ℂ_[p] (A y)) {d : R} (o : d.1 y ≠ 0) :
    ∃ (c : R) (P : ContinuousCharacterPoint p V → Matrix J J ℂ_[p]), d ∣ c ∧ c.1 y ≠ 0 ∧ ∀ c', c ∣ c' → (∀ i j, (P · i j) ∈ RegularAwayFromZeros R c') ∧ ∀ Ψ, c'.1 Ψ ≠ 0 → ProjectsOntoValues x (A Ψ) (P Ψ).mulVecLin := by
  have k : ∀ Ψ, span _ (Set.range (s · Ψ ∘ x)) = (A Ψ).map (funLeft ℂ_[p] ℂ_[p] x) := fun Ψ => by rw [e, Submodule.map_span, ← Set.range_comp]; rfl
  have r : ∀ Ψ, finrank ℂ_[p] (span ℂ_[p] (Set.range (s · Ψ ∘ x))) = finrank ℂ_[p] (A Ψ) := fun Ψ => by
    rw [k, ← range_domRestrict]; exact finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun c q => Subtype.ext (i Ψ _ c.2 q))
  obtain ⟨c, P, a, b, f, g⟩ := exists_projector_onto_family_of_generic_rank (fun t Ψ => s t Ψ ∘ x) (fun t j => le_localisedSubring (m t _)) o n fun Ψ q => ((r Ψ).trans ((h Ψ q).trans (r y).symm)).le
  refine ⟨c, P, a, b, ?_⟩
  rintro _ ⟨c', rfl⟩
  exact ⟨fun i j => rd_le_rd_of_dvd ⟨_, rfl⟩ (f i j), fun Ψ q => ⟨fun w => ((k Ψ).le (g Ψ (left_ne_zero_of_mul q) w).1).imp fun _ t => ⟨t.1, t.2.symm⟩, fun c t => (g Ψ (left_ne_zero_of_mul q) _).2 ((k Ψ).ge ⟨c, t, rfl⟩)⟩⟩
theorem cocycle_eq_zero_of_comp_eq_zero [IsTopologicalGroup O] [Fintype J] {x : J → O} {χ : O →* MvPowerSeries J ℤ_[p]} (u : IsUniversalCharacterBasis x χ) {ψ : Pt p O} (c) (m : c ∈ ContinuousTwistedCocycles ψ) (o : c ∘ x = 0) : c = 0 :=
  have k := mem_continuousTwistedCocycles_iff₂.1 m
  have c1 : c 1 = 0 := by simpa using k.2 1 1
  funext (mem_closed_subgroup_of_generators_mem₄ u ⟨⟨⟨{y | c y = 0}, fun {a b} s t => by simp [k.2, show c a = 0 from s, show c b = 0 from t]⟩, c1⟩, fun {a} s => by simpa [c1, show c a = 0 from s] using (k.2 a⁻¹ a).symm⟩ (isClosed_eq k.1 continuous_const) (congrFun o))
theorem mem_coboundaries_of_comp_eq_zero_of_finiteIndex (j : O →* V) [j.range.FiniteIndex] {ω : Pt p V} (v) (m : v ∈ ContinuousTwistedCocycles ω) (o : v ∘ j = 0) : v ∈ TwistedCoboundaries ω := by
  have k := (mem_continuousTwistedCocycles_iff₂.1 m).2
  have := Fintype.ofFinite (V ⧸ j.range)
  have f : ∀ y : V, v (y : V ⧸ j.range).out = v y := fun y => by
    obtain ⟨⟨_, t, rfl⟩, e⟩ := QuotientGroup.mk_out_eq_mul j.range y
    rw [e, k, show v (j t) = 0 from congrFun o t, mul_zero, add_zero]
  refine mem_span_singleton.2 ⟨-(∑ q : V ⧸ j.range, v q.out) / Fintype.card (V ⧸ j.range), funext fun g => ?_⟩
  have t := Fintype.sum_equiv (MulAction.toPerm g) (fun q : V ⧸ j.range => v g + ω g * v q.out) (fun q => v q.out) fun q => by rw [← k, ← f]; exact congrArg (v ·.out) (MulAction.Quotient.coe_smul_out _ g q)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at t
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination -t
theorem cocycle_one_apply_eq_of_mem_nn [IsTopologicalGroup V] {G : Subgroup (MulAut V)} {U : Subgroup V} (op : IsOpen (U : Set V)) {k} (m : k ∈ HomologyTrivialStabilizer p G U) {f : U → ℂ_[p]} (z : f ∈ ContinuousTwistedCocycles (1 : Pt p U)) (y y' : U) (e : y'.1 = k y) : f y' = f y := by
  have t := mem_continuousTwistedCocycles_iff₂.1 z
  have a : ∀ y : U, Function.extend Subtype.val f 0 y.1 = f y := Subtype.val_injective.extend_apply _ _
  have b : ∀ y ∉ U, Function.extend Subtype.val f 0 y = 0 := fun y n => Function.extend_apply' _ _ _ fun ⟨w, q⟩ => n (q ▸ w.2)
  have l : IsZeroExtendedHom U (Function.extend Subtype.val f 0 : V → ℂ_[p]) := ⟨continuous_iff_continuousAt.2 fun y => (em (y ∈ U)).elim (fun n => (op.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨y, n⟩)).1 ((t.1.congr fun w => (a w).symm).continuousAt))
    fun n => continuousAt_const.congr (Filter.mem_of_superset ((U.isClosed_of_isOpen op).isOpen_compl.mem_nhds n) fun w q => (b w q).symm), b, fun u s w q => (a (⟨u, s⟩ * ⟨w, q⟩)).trans (by rw [t.2, a ⟨u, s⟩, a ⟨w, q⟩]; simp)⟩
  rw [← a, ← a, e]
  generalize (Function.extend Subtype.val f 0 : V → ℂ_[p]) = l' at l ⊢
  refine congrFun (Subgroup.closure_induction (p := fun (k : MulAut V) _ => l' ∘ k = l') (fun _ q => q.2 _ l) rfl (fun _ b _ _ s w => (congrArg (· ∘ b) s).trans w) (fun c _ s => (congrArg (· ∘ ⇑c⁻¹) s).symm.trans (funext fun w => congrArg l' (c.apply_symm_apply w))) m.2) y
theorem comp_eq_self_of_mem_commutator {K : Type} [Group K] (r : K →* MulAut O) {ω : Pt p O} (f : ∀ k y, ω (r k y) = ω y) {v : O → ℂ_[p]} (h : ∀ k, v ∘ r k - v ∈ TwistedCoboundaries ω) : ∀ k ∈ commutator K, v ∘ r k = v := by
  choose t e using fun k => mem_span_singleton.1 (h k)
  replace e : ∀ k y, v (r k y) = v y + t k * (ω y - 1) := fun k y => eq_add_of_sub_eq' (congrFun (e k) y).symm
  refine (Subgroup.commutator_le (H₃ := ⟨⟨⟨{k | v ∘ r k = v}, fun {a b} s w => by rw [Set.mem_setOf, map_mul]; exact (congrArg (· ∘ r b) s).trans w⟩, by simp⟩, fun {c} s => by
    rw [Set.mem_setOf, map_inv]; exact (congrArg (· ∘ ⇑(r c)⁻¹) s).symm.trans (funext fun w => congrArg v ((r c).apply_symm_apply w))⟩)).2 fun a _ b _ => funext ((r (b * a)).surjective.forall.2 fun y => ?_)
  change v ((r _ * r _) y) = _
  rw [← map_mul, show ⁅a, b⁆ * (b * a) = a * b by group]
  simp only [map_mul, MulAut.mul_apply, e, f]; ring
theorem exists_le_cr_of_ub [IsTopologicalGroup V] [CompactSpace V] [Fintype J] {x : J → (⊤ : Subgroup V)} {χ : _ →* MvPowerSeries J ℤ_[p]} (u : IsUniversalCharacterBasis x χ) {U : Subgroup V} (op : IsOpen (U : Set V)) : ∃ N ≤ U, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup N := by
  have := U.quotient_finite_of_isOpen op
  let _ : TopologicalSpace (Equiv.Perm (V ⧸ U)) := ⊥
  have : DiscreteTopology (Equiv.Perm (V ⧸ U)) := ⟨rfl⟩
  have : Finite (V →ₜ* Equiv.Perm (V ⧸ U)) := .of_injective (fun f i => f (x i)) fun f f' e => DFunLike.ext _ _ fun y =>
    mem_closed_subgroup_of_generators_mem₄ u ((f.toMonoidHom.eqLocus f'.toMonoidHom).comap (Subgroup.subtype _)) ((isClosed_eq f.continuous f'.continuous).preimage continuous_subtype_val) (congrFun e) ⟨y, trivial⟩
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  refine ⟨⨅ f : V →ₜ* Equiv.Perm (V ⧸ U), f.toMonoidHom.ker, (iInf_le _ ⟨MulAction.toPermHom V _, continuous_of_continuousAt_one _ (continuousAt_const.congr (Filter.mem_of_superset ((U.normalCore.isOpen_of_isClosed_of_finiteIndex
    (U.normalCore_isClosed (U.isClosed_of_isOpen op))).mem_nhds (one_mem _)) fun y m => (U.normalCore_eq_ker.le m).symm))⟩).trans (U.normalCore_eq_ker.ge.trans U.normalCore_le), ?_, fun k c y m => Subgroup.mem_iInf.2 fun f => Subgroup.mem_iInf.1 m (f.comp ⟨k.toMonoidHom, c⟩)⟩
  rw [Subgroup.coe_iInf]
  exact isOpen_iInter_of_finite fun f => (isOpen_discrete {1}).preimage f.continuous
end
end ProPGrothendieck.VirtuallySolubleAction
