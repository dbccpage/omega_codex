import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.GradedSimple
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.CocycleRank
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.SaturatedIdeal

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped Classical
section
variable (C : Type) {R : Type} [Field C] [Ring R] [Algebra C R]
theorem exists_smul_zero_and_smul_id_of_simple_noniso (M N : Type) [AddCommGroup M] [Module R M] [Module C M] [IsScalarTower C R M] [Module.Finite C M] [AddCommGroup N] [Module R N] [Module C N] [IsScalarTower C R N] [Module.Finite C N]
    [IsSimpleModule R M] [IsSimpleModule R N] (h : IsEmpty (M ≃ₗ[R] N)) : ∃ r : R, (∀ n : N, r • n = 0) ∧ ∀ m : M, r • m = m := by
  have : IsSemisimpleModule R (M × N) := by
    have := IsSemisimpleModule.sup (IsSemisimpleModule.range (LinearMap.inl R M N)) (IsSemisimpleModule.range (LinearMap.inr R M N))
    rw [LinearMap.sup_range_inl_inr] at this
    exact .congr topEquiv.symm
  have h1 : ∀ f : M →ₗ[R] N, f = 0 := fun f => by_contra fun n => h.1 (.ofBijective f (LinearMap.bijective_of_ne_zero n))
  have h2 : ∀ f : N →ₗ[R] M, f = 0 := fun f => by_contra fun n => h.1 (LinearEquiv.ofBijective f (LinearMap.bijective_of_ne_zero n)).symm
  obtain ⟨T, hT⟩ := Module.finite_def.1 (inferInstance : Module.Finite C (M × N))
  obtain ⟨r, hr⟩ := jacobson_density (R := R) (M := M × N) ⟨(LinearMap.inl R M N ∘ₗ LinearMap.fst R M N).toAddHom, fun s v => by
    have a : (s (v.1, 0)).2 = 0 := LinearMap.congr_fun (h1 (.snd R M N ∘ₗ s ∘ₗ .inl R M N)) v.1
    have b : (s (0, v.2)).1 = 0 := LinearMap.congr_fun (h2 (.fst R M N ∘ₗ s ∘ₗ .inr R M N)) v.2
    have c : s v = s (v.1, 0) + s (0, v.2) := by rw [← map_add]; simp
    show ((s v).1, 0) = s (v.1, 0)
    exact Prod.ext (by simp [c, b]) a.symm⟩ T
  have e := LinearMap.congr_fun (LinearMap.ext_on hT (f := LinearMap.inl C M N ∘ₗ LinearMap.fst C M N) (g := Algebra.lsmul C C (M × N) r) hr)
  exact ⟨r, fun n => (congrArg Prod.snd (e (0, n))).symm, fun m => (congrArg Prod.fst (e (m, 0))).symm⟩
variable {C} {F : Type} [AddCommGroup F] [Module R F]
def cyI (S' S : Submodule R F) (r : R) : Prop := ∀ c ∈ S, r • c ∈ S'
theorem subquotient_ann_one_sub_mul {B Z : Submodule R F} {r s : R} (h : cyI B Z (1 - r)) (h' : cyI B Z (1 - s)) : cyI B Z (1 - r * s) := fun c m => by
  rw [show 1 - r * s = (1 - r) + r * (1 - s) by noncomm_ring, add_smul, mul_smul]
  exact add_mem (h c m) (smul_mem _ r (h' c m))
theorem rel_of_covBy_chain {α : Type} [PartialOrder α] {B Z : α} (d : α → ℕ) (hd : ∀ a b, a < b → b ≤ Z → d a < d b) (Q : α → α → Prop) (r : ∀ a, Q a a) (t : ∀ a b c, Q a b → Q b c → Q a c)
    (h : ∀ a b, B ≤ a → a ⋖ b → b ≤ Z → Q a b) (l : B ≤ Z) : Q B Z := by
  suffices ∀ n a b, B ≤ a → a ≤ b → b ≤ Z → d b - d a < n → Q a b from this _ _ _ le_rfl l le_rfl (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun _ _ _ _ _ o => absurd o (by omega)
  | succ n ih =>
    intro a b u v w o
    obtain rfl | v := v.eq_or_lt
    · exact r a
    by_cases c : a ⋖ b
    · exact h a b u c w
    obtain ⟨c, x, y⟩ := (not_covBy_iff v).1 c
    have := hd a c x (y.le.trans w)
    have := hd c b y w
    exact t a c b (ih a c u x.le (y.le.trans w) (by omega)) (ih c b (u.trans x.le) y.le w (by omega))
theorem exists_common_separating_scalar {ι κ : Type} {T : Set ι} (f : T.Finite) {S' S : ι → Submodule R F} {U' U : κ → Submodule R F} (h : ∀ i ∈ T, ∃ r, cyI (S' i) (S i) r ∧ ∀ k, cyI (U' k) (U k) (1 - r)) :
    ∃ r, (∀ i ∈ T, cyI (S' i) (S i) r) ∧ ∀ k, cyI (U' k) (U k) (1 - r) := by
  induction T, f using Set.Finite.induction_on with
  | empty => exact ⟨1, by simp, fun k c _ => by simp⟩
  | insert _ _ ih =>
    obtain ⟨a, a1, a2⟩ := h _ (.inl rfl)
    obtain ⟨b, b1, b2⟩ := ih fun i m => h i (.inr m)
    exact ⟨a * b, Set.forall_mem_insert.2 ⟨fun c m => mul_smul a b c ▸ a1 _ (smul_mem _ b m), fun i n c m => mul_smul a b c ▸ smul_mem _ a (b1 i n c m)⟩, fun k => subquotient_ann_one_sub_mul (a2 k) (b2 k)⟩
variable [Module C F] [IsScalarTower C R F]
theorem exists_separating_scalar_of_ann_ne {B Z B' Z' : Submodule R F} (f : Module.Finite C Z) (f' : Module.Finite C Z') (l : B ≤ Z) (l' : B' ≤ Z')
    (h : ∀ S' S T' T, B ≤ S' → S' ⋖ S → S ≤ Z → B' ≤ T' → T' ⋖ T → T ≤ Z' → cyI S' S ≠ cyI T' T) : ∃ r, cyI B' Z' r ∧ cyI B Z (1 - r) := by
  have fd : ∀ {S Z : Submodule R F}, Module.Finite C Z → S ≤ Z → Module.Finite C S := fun _ l => .of_injective ((inclusion l).restrictScalars C) (inclusion_injective l)
  have ch : ∀ {B Z B' Z' : Submodule R F}, Module.Finite C Z → B ≤ Z → (∀ a b, B ≤ a → a ⋖ b → b ≤ Z → ∃ r, cyI B' Z' r ∧ cyI a b (1 - r)) → ∃ r, cyI B Z r ∧ cyI B' Z' (1 - r) := fun {B Z B' Z'} f l h =>
    rel_of_covBy_chain (fun S => finrank C (S.restrictScalars C)) (fun (a b : Submodule R F) u v => have : Module.Finite C (b.restrictScalars C) := fd f v
        finrank_lt_finrank_of_lt (show a.restrictScalars C < b.restrictScalars C from (restrictScalarsEmbedding C R F).strictMono u))
      (fun a b => ∃ r, cyI a b r ∧ cyI B' Z' (1 - r)) (fun a => ⟨1, fun c m => by simpa using m, fun c _ => by simp⟩) (fun a b c ⟨r, r1, r2⟩ ⟨s, s1, s2⟩ => ⟨r * s, fun c m => mul_smul r s c ▸ r1 _ (s1 c m), subquotient_ann_one_sub_mul r2 s2⟩)
      (fun a b u v w => (h a b u v w).elim fun r o => ⟨1 - r, o.2, by simpa using o.1⟩) l
  refine ch f' l' fun T' T a b c => ch f l fun S' S u v w => ?_
  have := fd f w
  have := fd f' c
  have := (covBy_iff_quot_is_simple v.le).1 v
  have := (covBy_iff_quot_is_simple b.le).1 b
  have k : ∀ (S' S : Submodule R F) r, cyI S' S r ↔ ∀ x : S ⧸ S'.comap S.subtype, r • x = 0 := fun S' S r =>
    ⟨fun o x => Quotient.induction_on _ x fun c => (Quotient.mk_eq_zero _).2 (o c c.2), fun o c m => (Quotient.mk_eq_zero (S'.comap S.subtype) (x := r • (⟨c, m⟩ : S))).1 (o (Submodule.Quotient.mk ⟨c, m⟩))⟩
  obtain ⟨r, r1, r2⟩ := exists_smul_zero_and_smul_id_of_simple_noniso C (R := R) (S ⧸ S'.comap S.subtype) (T ⧸ T'.comap T.subtype) ⟨fun e => h S' S T' T u v w a b c (funext fun r => propext (by
    rw [k, k, e.surjective.forall]; simp only [← map_smul, e.map_eq_zero_iff]))⟩
  exact ⟨r, (k _ _ r).2 r1, (k _ _ _).2 fun x => by rw [sub_smul, one_smul, r2, sub_self]⟩
end
section
variable {A C K J E : Type} [CommRing A] [Field C] [AddCommGroup E] [Module C E] (ρ : K → E) (R : K → J → A)
theorem valueSpan_span_range_eq_map (e : A →+* C) (l : E →ₗ[C] J → C) (h : ∀ k, l (ρ k) = e ∘ R k) : vs e (span A (Set.range R)) = (span C (Set.range ρ)).map l := by
  rw [valueSpan_span, map_span, ← Set.range_comp, ← Set.range_comp]
  exact congrArg _ (congrArg _ (funext fun k => (h k).symm))
variable [IsDomain A] [IsNoetherianRing A] [Finite J]
theorem comp_mem_valueSpan_off_hypersurface {e₀ : A →+* C} (i : Function.Injective e₀) (W : Submodule A (J → A)) {τ} (h : e₀ ∘ τ ∈ vs e₀ W) : ∃ d ≠ 0, ∀ e : A →+* C, e d ≠ 0 → e ∘ τ ∈ vs e W := by
  have P : (Ideal.span {(0 : A)}).IsPrime := by simpa using Ideal.isPrime_bot
  obtain ⟨a, a0, h1⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P W (.inl rfl)
  obtain ⟨b, b0, h2⟩ := finrank_valueSpan_eq_off_hypersurface (C := C) P (W ⊔ span A {τ}) (.inl rfl)
  obtain ⟨d, d0, m⟩ := exists_smul_mem_of_le_of_finrank_le (le_sup_left : W ≤ W ⊔ span A {τ}) (by
    rw [← h1 e₀ ((map_ne_zero_iff _ i).2 (by simpa using a0)), ← h2 e₀ ((map_ne_zero_iff _ i).2 (by simpa using b0)), valueSpan_sup, valueSpan_span, sup_eq_left.2 (span_le.2 (by simpa using h))]) (mem_sup_right (mem_span_singleton_self τ))
  refine ⟨d, d0, fun e n => (smul_mem_iff _ n).1 ?_⟩
  convert comp_mem_valueSpan e m using 1
  ext; simp
theorem exists_spanning_family_of_comp_eq_zero {J' : Type} (f : J' → J) : ∃ d ≠ 0, ∃ (n : ℕ) (g : Fin n → J → A), ∀ (e : A →+* C) (l : E →ₗ[C] J → C), e d ≠ 0 → (∀ k, l (ρ k) = e ∘ R k) →
    (∀ i, ∃ a ∈ span C (Set.range ρ), l a ∘ f = 0 ∧ l a = e ∘ g i) ∧ ∀ a ∈ span C (Set.range ρ), l a ∘ f = 0 → ∃ η : Fin n → C, ∑ i, η i • e ∘ g i = l a := by
  obtain ⟨d, d0, h⟩ := valueSpan_inf_ker_off_hypersurface (C := C) (span A (Set.range R)) (LinearMap.funLeft A A f)
  obtain ⟨n, g, hg⟩ := fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (span A (Set.range R) ⊓ LinearMap.ker (LinearMap.funLeft A A f)))
  refine ⟨d, d0, n, g, fun e l o k => ?_⟩
  have := h e o (LinearMap.funLeft C C f) fun _ _ => rfl
  rw [← hg, valueSpan_span, valueSpan_span_range_eq_map ρ R e l k, ← Set.range_comp] at this
  refine ⟨fun i => ?_, fun a m z => (mem_span_range_iff_exists_fun C).1 (this.ge ⟨mem_map_of_mem m, z⟩)⟩
  obtain ⟨⟨a, m, q⟩, z⟩ := this.le (subset_span ⟨i, rfl⟩)
  exact ⟨a, m, q ▸ z, q⟩
end
variable {p : ℕ} [Fact p.Prime] {U V : Type} [Group U] [TopologicalSpace U] [Group V] [TopologicalSpace V]
def characterOfInverse (ψ : Pt p U) : Pt p U := ⟨⟨fun y => ψ y⁻¹, by simp⟩, fun a b => show ψ (a * b)⁻¹ = ψ a⁻¹ * ψ b⁻¹ by rw [mul_inv_rev, map_mul, mul_comm]⟩
omit [TopologicalSpace U] in
theorem characterOfInverse_mul_self (ψ : Pt p U) : characterOfInverse ψ * ψ = 1 := MonoidHom.ext fun y => (map_mul ψ y⁻¹ y).symm.trans (by simp)
theorem Th_and_Gp_transfer_of_surjective [IsTopologicalGroup V] (fv : HasFreeFiniteRankHomology p V) [CompactSpace U] (j : U → V) (ω : Pt p V → Pt p U) {ζ} (m : ζ ∈ FiniteOrderCharacters₂ p U) (c : Continuous j) (e : ∀ Ψ y, ω Ψ y = Ψ (j y) * ζ y)
    (s : ∀ ψ : Pt p U, Continuous ψ → ∃ Ψ : Pt p V, Continuous Ψ ∧ ω Ψ = ψ) : (∀ R : Pt p U → Prop, HoldsOffThinSet R → HoldsOffThinSet fun Ψ => R (ω Ψ)) ∧ ∀ Ψ, IsGenericPointOf Set.univ Ψ → IsGenericPointOf Set.univ (ω Ψ) := by
  have k : ∀ Ψ : Pt p V, Continuous Ψ → Continuous (ω Ψ) := fun Ψ o => ((o.comp c).mul m.continuous).congr fun y => (e Ψ y).symm
  have t : ∀ R : Pt p U → Prop, HoldsOffThinSet R → HoldsOffThinSet fun Ψ => R (ω Ψ) := fun R ⟨φ, a, ⟨ψ, _, b, n⟩, h⟩ => by
    obtain ⟨Ψ, d, rfl⟩ := s ψ b
    exact ⟨φ ∘ ω, (boundedRingNoetherianFactorial_holds p V fv).2.2.2.2.2 U j ω ζ m c e φ a, ⟨Ψ, trivial, d, n⟩, fun Ψ _ o n => h _ trivial (k Ψ o) n⟩
  exact ⟨t, fun Ψ g => ⟨trivial, k Ψ g.2.1, fun R r => g.2.2 _ (t R r)⟩⟩
variable [IsTopologicalGroup U]
theorem holdsOffThinSet_and_generic_mul_finiteOrder (fv : HasFreeFiniteRankHomology p U) {ζ} (m : ζ ∈ FiniteOrderCharacters₂ p U) : (∀ R : Pt p U → Prop, HoldsOffThinSet R → HoldsOffThinSet fun Ψ => R (Ψ * ζ)) ∧ ∀ Ψ, IsGenericPointOf Set.univ Ψ → IsGenericPointOf Set.univ (Ψ * ζ) :=
  have := fv.1
  Th_and_Gp_transfer_of_surjective fv id (· * ζ) m continuous_id (fun _ _ => rfl) fun ψ c => ⟨ψ * characterOfInverse ζ, c.mul (m.continuous.comp continuous_inv), by rw [mul_assoc, characterOfInverse_mul_self, mul_one]⟩
omit [IsTopologicalGroup U] in
theorem one_mem_finiteOrderCharacters₂ : (1 : Pt p U) ∈ FiniteOrderCharacters₂ p U := IsLocallyConstant.const 1
omit [IsTopologicalGroup U] in
theorem continuous_character_coprod {ψ χ : Pt p U} (a : Continuous ψ) (b : Continuous χ) : Continuous (ψ.coprod χ) := (a.comp continuous_fst).mul (b.comp continuous_snd)
theorem Gp_of_Gp_coprod [CompactSpace U] (fv : HasFreeFiniteRankHomology p (U × U)) : (∀ R : Pt p U → Prop, HoldsOffThinSet R → HoldsOffThinSet fun Ψ : Pt p (U × U) => R (Ψ.comp (.inl _ _))) ∧ ∀ ψ χ : Pt p U, IsGenericPointOf Set.univ (ψ.coprod χ) → IsGenericPointOf Set.univ ψ ∧ IsGenericPointOf Set.univ (χ.coprod ψ) ∧ IsGenericPointOf Set.univ ((ψ * χ).coprod ψ) := by
  have l : ∀ Ψ : Pt p (U × U), Continuous Ψ → Continuous (Ψ.comp (.inl _ _)) ∧ Continuous (Ψ.comp (.inr _ _)) := fun Ψ c => ⟨c.comp (.prodMk_left 1), c.comp (.prodMk_right 1)⟩
  have a := Th_and_Gp_transfer_of_surjective fv (fun y : U => (y, 1)) (·.comp (.inl _ _)) one_mem_finiteOrderCharacters₂ (.prodMk_left 1) (by simp) fun ψ c => ⟨ψ.coprod 1, continuous_character_coprod c continuous_const, by simp⟩
  have b := Th_and_Gp_transfer_of_surjective fv Prod.swap (fun Ψ => (Ψ.comp (.inr _ _)).coprod (Ψ.comp (.inl _ _))) one_mem_finiteOrderCharacters₂ continuous_swap (fun Ψ y => by simp [← map_mul, Prod.swap])
    fun Ψ c => ⟨_, continuous_character_coprod (l Ψ c).2 (l Ψ c).1, by simp⟩
  have c := Th_and_Gp_transfer_of_surjective fv (fun y : U × U => (y.1 * y.2, y.1)) (fun Ψ => (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)).coprod (Ψ.comp (.inl _ _))) one_mem_finiteOrderCharacters₂ (by fun_prop) (fun Ψ y => by simp [← map_mul])
    fun Ψ c => ⟨(Ψ.comp (.inr _ _)).coprod (characterOfInverse (Ψ.comp (.inr _ _)) * Ψ.comp (.inl _ _)), continuous_character_coprod (l Ψ c).2 (((l Ψ c).2.comp continuous_inv).mul (l Ψ c).1), by
      simp only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr]
      rw [← mul_assoc, mul_comm _ (characterOfInverse _), characterOfInverse_mul_self, one_mul, MonoidHom.coprod_unique]⟩
  exact ⟨a.1, fun ψ χ g => ⟨by simpa using a.2 _ g, by simpa using b.2 _ g, by simpa using c.2 _ g⟩⟩
theorem comp_mulEquiv_mem_sat_cocycles (fv : HasFreeFiniteRankHomology p U) (k : U ≃* U) (c : Continuous k) (c' : Continuous k.symm) (ψ : Pt p U) : ∀ s ∈ sat ContinuousTwistedCocycles ψ, s ∘ k ∈ sat ContinuousTwistedCocycles (ψ.comp k) := by
  have := fv.1
  refine (sup_le (span_le.2 ?_) (span_le.2 ?_) : sat ContinuousTwistedCocycles ψ ≤ (sat ContinuousTwistedCocycles (ψ.comp k)).comap (LinearMap.funLeft _ _ k))
  · rintro _ rfl
    exact mem_sup_left (subset_span rfl)
  rintro _ ⟨s, a, b, -, rfl⟩
  have z : ∀ χ : Pt p U, Continuous χ → s (χ.comp k.symm) ∘ k ∈ ContinuousTwistedCocycles χ := fun χ o =>
    have := mem_Zc_iff_continuous_cocycle.1 (b (χ.comp k.symm) (o.comp c'))
    mem_Zc_iff_continuous_cocycle.2 ⟨this.1.comp c, fun u v => by simp [this.2]⟩
  exact mem_sup_right (subset_span ⟨fun χ => s (χ.comp k.symm) ∘ k, fun y => (boundedRingNoetherianFactorial_holds p U fv).2.2.2.2.2 U k.symm (·.comp k.symm) 1 one_mem_finiteOrderCharacters₂ c' (by simp) _ (a (k y)), z, Th_of_forall_continuous z,
    congrArg (s · ∘ k) (MonoidHom.ext fun y => by simp)⟩)
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] {U O : Subgroup Q}
theorem finite_characters_trivial_on_subgroup₂ (h : IsOpenAbelianQuotient O U) : {ζ : Pt p U | ζ.comp (Subgroup.inclusion h.2.1) = 1}.Finite ∧ ∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion h.2.1) = 1 → ζ ∈ FiniteOrderCharacters₂ p U := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen (Subgroup.isOpen_mono h.2.1 h.1)).isCompact
  have : (O.subgroupOf U).Normal := ⟨fun y m u => show u.1 * y * u.1⁻¹ ∈ O by simpa [commutatorElement_def] using mul_mem (h.2.2 (Subgroup.commutator_mem_commutator u.2 y.2)) m⟩
  have o : IsOpen (O.subgroupOf U : Set U) := h.1.preimage continuous_subtype_val
  have := Subgroup.quotient_finite_of_isOpen _ o
  have := QuotientGroup.discreteTopology o
  have := (linearIndependent_monoidHom (U ⧸ O.subgroupOf U) ℂ_[p]).finite
  have k : ∀ ζ : Pt p U, ζ.comp (Subgroup.inclusion h.2.1) = 1 → ∃ f : U ⧸ O.subgroupOf U →* ℂ_[p], f.comp (QuotientGroup.mk' _) = ζ := fun ζ e =>
    ⟨QuotientGroup.lift _ ζ fun y m => (DFunLike.congr_fun e ⟨y, m⟩ :), rfl⟩
  exact ⟨(Set.finite_range _).subset k, fun ζ e => (k ζ e).elim fun f q => q ▸ ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk).comp f⟩
theorem Th_restriction_ne_one (h : IsOpenAbelianQuotient O U) (fv : HasFreeFiniteRankHomology p U) (n : HoldsOffThinSet fun ψ : Pt p U => ψ ≠ 1) : HoldsOffThinSet fun ψ : Pt p U => ψ.comp (Subgroup.inclusion h.2.1) ≠ 1 := by
  have := (boundedRingNoetherianFactorial_holds p U fv).2.1.1
  refine holdsOffThinSubset_mono (holdsOffThinSet_forall_finite (finite_characters_trivial_on_subgroup₂ h).1 fun ζ m => (holdsOffThinSet_and_generic_mul_finiteOrder fv ((finite_characters_trivial_on_subgroup₂ h).2 ζ m)).1 _ n) fun ψ _ _ o e => o (characterOfInverse ψ) (MonoidHom.ext fun y => DFunLike.congr_fun e y⁻¹) ?_
  rw [mul_comm, characterOfInverse_mul_self]
end ProPGrothendieck.VirtuallySolubleAction
