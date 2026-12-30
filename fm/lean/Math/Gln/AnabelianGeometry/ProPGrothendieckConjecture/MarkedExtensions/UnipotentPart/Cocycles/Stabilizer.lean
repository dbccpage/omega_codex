import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.CocycleDimension

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module Submodule Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W} {ψ : L.O →* PadicAlgCl p}
variable (ψ) in
def hsU : Subgroup E where
  carrier := {x | ψ ∘ L.κ x = ψ}
  one_mem' := by funext; simp
  mul_mem' := fun {a b} u v => funext fun y => by simpa using (congrFun u (L.κ b y)).trans (congrFun v y)
  inv_mem' := fun {a} u => funext fun y => by simpa using (congrFun u (L.κ a⁻¹ y)).symm
def hsR {F : Type} [Field F] [Algebra F (PadicAlgCl p)] {U : Subgroup E} (S : Submodule F (L.O → PadicAlgCl p)) (s : ∀ x ∈ U, ∀ z ∈ S, z ∘ L.κ x ∈ S) : U →* End F S where
  toFun x := (LinearMap.funLeft F _ (L.κ x⁻¹.1)).restrict (s _ x⁻¹.2)
  map_one' := by ext; simp [LinearMap.funLeft_apply]
  map_mul' _ _ := by ext; simp [LinearMap.funLeft_apply]
variable (c : Continuous fun z : E × L.O => L.κ z.1 z.2)
include c
omit [Pf E] in
theorem isContinuousCocycle_comp_of_stabilizes {x} (m : ψ ∘ L.κ x = ψ) {z} (h : IsContinuousCocycle₃ ψ z) : IsContinuousCocycle₃ ψ (z ∘ L.κ x) :=
  ⟨h.1.comp (c.comp (.prodMk_right x)), fun a b => by simp [h.2, show ψ (L.κ x a) = ψ a from congrFun m a]⟩
theorem continuous_comp_action_inv {U : Subgroup E} {z : L.O → PadicAlgCl p} (h : Continuous z) (y) : Continuous fun x : U => z (L.κ x⁻¹.1 y) :=
  h.comp (c.comp ((continuous_subtype_val.comp continuous_inv).prodMk continuous_const))
variable (h : IsLocallyConstant ψ)
include h
theorem hs_op : IsOpen (hsU ψ : Set E) := (hsU ψ).isOpen_of_mem_nhds (g := 1) ((isCompact_univ.eventually_forall_of_forall_eventually (P := fun x y => ψ (L.κ x y) = ψ y) fun y _ =>
  (((h.comp_continuous c).eventually_eq (1, y)).and ((h.comp_continuous continuous_snd).eventually_eq (1, y))).mono fun z e => e.1.trans (.trans (by simp) e.2.symm)).mono fun x e => funext fun y => e y trivial)
variable [Module.Finite (PadicAlgCl p) (continuousCocycleSubmodule ψ)]
theorem hs_ex : ∃ (U : Subgroup E) (V : Type) (_ : AddCommGroup V) (_ : Module (PadicAlgCl p) V) (ρ : U →* Module.End _ V) (π : _), L.IsCohomologyOfCharacter ψ U ρ π := by
  let r := hsR (U := hsU ψ) (continuousCocycleSubmodule ψ) fun x m z => isContinuousCocycle_comp_of_stabilizes c m
  let B := (CoboundarySpan ψ (RingHom.id _)).comap (continuousCocycleSubmodule ψ).subtype
  obtain ⟨q, e⟩ := (continuousCocycleSubmodule ψ).subtype.exists_leftInverse_of_injective (ker_subtype _)
  replace e : ∀ z (a : IsContinuousCocycle₃ ψ z), q z = ⟨z, a⟩ := fun z a => LinearMap.congr_fun e ⟨z, a⟩
  obtain ⟨O, o1, o2⟩ := (L.j.continuous.isClosedEmbedding L.inj).isInducing.isOpen_iff.1 (h {1})
  refine ⟨hsU ψ, _, _, _, Representation.quotient r B fun x z a => ?_, B.mkQ ∘ₗ q, fun _ => .rfl, ⟨hs_op c h, inferInstance, B.mkQ_surjective.forall.2 fun z => ⟨fun l => ?_, ?_⟩⟩,
    B.mkQ_surjective.forall.2 fun z => ⟨z, z.2, congrArg B.mkQ (e z z.2)⟩, fun z a => ⟨by simp [e z a, B], fun x => ?_⟩⟩
  · obtain ⟨t, u⟩ := mem_span_singleton.1 a
    exact mem_span_singleton.2 ⟨t, funext fun y => .trans (by simp [show ψ ((L.κ x).symm y) = ψ y by simpa using congrFun x⁻¹.2 y]) (congrFun u (L.κ x⁻¹.1 y))⟩
  · simp only [map_sub]
    exact (continuous_dual_apply_of_pointwise _ (fun x => r x z) (continuous_comp_action_inv c z.2.1) (l ∘ₗ B.mkQ)).sub continuous_const
  · filter_upwards [(continuous_subtype_val.tendsto' 1 1 rfl).eventually (L.fib.2.and (o1.mem_nhds (map_one L.j ▸ o2.ge (map_one ψ))))] with x u m
    obtain ⟨g, v⟩ := u.1 m
    have w : ψ g⁻¹ = 1 := ψ.ker.inv_mem (o2.le (show L.j g ∈ O from v ▸ u.2))
    refine sub_eq_zero.2 ((Submodule.Quotient.eq B).2 (mem_span_singleton.2 ⟨-z.1 g⁻¹, ?_⟩))
    rw [neg_smul, map_sub, eq_sub_iff_add_eq, neg_add_eq_sub]
    exact (cocycle_inv_and_conj_of_eq_one z.2 w).2.symm.trans (funext fun y => congrArg z.1 (L.inj (by rw [L.act]; simp [v])))
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, e z a, e _ (isContinuousCocycle_comp_of_stabilizes c x.2 a)]
    exact congrArg B.mkQ (Subtype.ext (congrArg (z ∘ L.κ ·) (inv_inv x.1)))
theorem exists_le_fixing_of_isLargeSubgroupClass {T} (b : IsLargeSubgroupClass W T) {N} (m : N ∈ T) : ∃ N' ∈ T, N' ≤ N ∧ L.FixesCocycles N' ψ := by
  let e := finBasis (PadicAlgCl p) (continuousCocycleSubmodule ψ)
  have f := (h.range_finite.union (Set.finite_range fun i : _ × _ => (e i.1).1 (L.z i.2))).to_subtype
  let F := IntermediateField.adjoin ℚ_[p] (Set.range ψ ∪ Set.range fun i : _ × _ => (e i.1).1 (L.z i.2))
  have : FiniteDimensional ℚ_[p] F.toSubmodule := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let S := (continuousCocycleSubmodule ψ).restrictScalars ℚ_[p] ⊓ Submodule.pi Set.univ fun _ => F.toSubmodule
  have : Module.Finite ℚ_[p] S := .of_injective (LinearMap.pi fun i => (LinearMap.proj (L.z i) ∘ₗ S.subtype).codRestrict F.toSubmodule fun z => z.2.2 _ trivial)
    ((injective_iff_map_eq_zero _).2 fun z o => Subtype.ext (hs_inj z.2.1 (funext fun i => congrArg Subtype.val (congrFun o i))))
  let r := hsR (U := hsU ψ) S fun x m z a => ⟨isContinuousCocycle_comp_of_stabilizes c m a.1, fun _ _ => a.2 _ trivial⟩
  let t := LinearMap.toMatrixAlgEquiv (finBasis ℚ_[p] S)
  refine ⟨_, (b.2 N m).2.2 ⟨_, hs_op c h⟩ _ (t.toMulEquiv.toMonoidHom.comp r) (continuous_matrix fun i j => ?_), inf_le_left, ?_⟩
  · exact (((finBasis ℚ_[p] S).coord i).continuous_of_finiteDimensional.comp (Continuous.subtype_mk (continuous_pi (continuous_comp_action_inv c (finBasis ℚ_[p] S j).2.1.1)) fun x => (r x _).2)).congr
      fun x => (LinearMap.toMatrixAlgEquiv_apply (finBasis ℚ_[p] S) (r x) i j).symm
  rintro _ ⟨-, x, u, rfl⟩ z a
  have v : r x⁻¹ = 1 := t.injective ((congrArg Units.val (inv_mem u)).trans (map_one t).symm)
  refine LinearMap.congr_fun (e.ext (f₁ := LinearMap.funLeft _ _ (L.κ x) ∘ₗ (continuousCocycleSubmodule ψ).subtype) (f₂ := (continuousCocycleSubmodule ψ).subtype) fun i => ?_) ⟨z, a⟩
  exact (congrArg ((e i).1 ∘ L.κ ·) (inv_inv x.1)).symm.trans (congrArg Subtype.val (LinearMap.congr_fun v ⟨e i, (e i).2, fun y _ => hs_ind F.toSubmodule.toAddSubgroup F.toSubmodule.closed_of_finiteDimensional
    (fun x _ => F.mul_mem (IntermediateField.subset_adjoin _ _ (.inl ⟨x, rfl⟩))) (e i).2 (fun k => IntermediateField.subset_adjoin _ _ (.inr ⟨(i, k), rfl⟩)) y⟩))
omit c h
theorem hs_of (r0 : ProPGrothendieck.MarkedExtensions₂.B.R0) (_ev : ProPGrothendieck.MarkedExtensions₂.B.SubstitutionsAndPoints) (fe : ProPGrothendieck.MarkedExtensions₂.B.UniversalCharacterExists) (zv : ProPGrothendieck.MarkedExtensions₂.B.CocyclesFromValues) : ProPGrothendieck.MarkedExtensions₂.B.HS := by
  intro p _ E _ _ _ W hp ax L ψ h
  have c := (fe p E W hp ax L).1
  obtain ⟨_, d1, d2⟩ := hs_dim r0 zv hp ax h
  refine ⟨hs_ex c h, fun T b N => exists_le_fixing_of_isLargeSubgroupClass c h b, fun U V _ _ ρ π H => ?_⟩
  obtain ⟨-, -, σ, s, -⟩ := exists_section_cocycle_eq_add_smul_coboundary H h.continuous
  obtain ⟨h1, -, h2, h3⟩ := H
  have k : ∀ {z z'}, IsContinuousCocycle₃ ψ z → IsContinuousCocycle₃ ψ z' → (z - z' ∈ CoboundarySpan ψ (RingHom.id _) ↔ π z = π z') := fun a b => by rw [← (h3 _ ((continuousCocycleSubmodule ψ).sub_mem a b)).1, map_sub, sub_eq_zero]
  have le : CoboundarySpan ψ (RingHom.id _) ≤ continuousCocycleSubmodule ψ := (span_singleton_le_iff_mem _ _).2 (cocycle_principal_of_continuous h.continuous)
  have d := (π ∘ₗ (continuousCocycleSubmodule ψ).subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 fun v => ⟨⟨_, (s v).1⟩, (s v).2⟩, finrank_top, show LinearMap.ker (π ∘ₗ (continuousCocycleSubmodule ψ).subtype) = (CoboundarySpan ψ (RingHom.id _)).comap (continuousCocycleSubmodule ψ).subtype from Submodule.ext fun z => (h3 z z.2).1,
    (comapSubtypeEquivOfLe le).finrank_eq] at d
  refine ⟨⟨fun P x q α m e => ⟨1, rfl, ?_⟩, fun P x q z α m u a n e => ?_⟩, fun n => ?_, fun n => ?_, fun N l => ?_⟩
  · obtain ⟨v, e⟩ := e.exists_hasEigenvector
    obtain ⟨z, a, rfl⟩ := h2 v
    have u := (h1 x).1 x.2
    rw [Real.rpow_one]
    exact P x q z α m u a (mt (h3 z a).1.2 e.2) ((k (isContinuousCocycle_comp_of_stabilizes c u a) ((continuousCocycleSubmodule ψ).smul_mem α a)).2 (by rw [← (h3 z a).2, e.apply_eq_smul, map_smul]))
  · obtain ⟨_, rfl, o⟩ := P ⟨x, (h1 x).2 u⟩ q α m (w_ev (mt (h3 z a).1.1 n) (by rw [(h3 z a).2, (k (isContinuousCocycle_comp_of_stabilizes c u a) ((continuousCocycleSubmodule ψ).smul_mem α a)).1 e, map_smul]))
    rwa [Real.rpow_one] at o
  · rw [d1 n, CoboundarySpan, finrank_span_singleton (by exact fun o => n (MonoidHom.ext fun x => sub_eq_zero.1 (congrFun o x)))] at d
    omega
  · rwa [d2 n, CoboundarySpan, span_singleton_eq_bot.2 (by funext; simp [n]), finrank_bot, add_zero] at d
  have e : ρ '' N.subgroupOf U = Set.range fun u : N => ρ (Subgroup.inclusion l u)⁻¹ := Set.ext fun f =>
    ⟨fun ⟨x, m, o⟩ => ⟨⟨x, m⟩⁻¹, (congrArg ρ (inv_inv x)).trans o⟩, fun ⟨u, o⟩ => ⟨_, u⁻¹.2, o⟩⟩
  have j : ∀ (t : N →₀ PadicAlgCl p) {z z'}, IsContinuousCocycle₃ ψ z → IsContinuousCocycle₃ ψ z' → (z' - t.sum (fun u a => a • z ∘ L.k N u) ∈ CoboundarySpan ψ (RingHom.id _) ↔ π z' = t.sum (fun u a => a • ρ (Subgroup.inclusion l u)⁻¹) (π z)) := fun t z z' a b => by
    rw [k b (by exact (continuousCocycleSubmodule ψ).sum_mem fun (u : N) _ => smul_mem _ _ (isContinuousCocycle_comp_of_stabilizes c ((h1 _).1 (l u.2)) a))]
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, (h3 z a).2]
    rfl
  rw [e, SpansCohomologyEndomorphisms, Zs_id_eq_cocycle_submodule, eq_top_iff]
  refine ⟨fun S g _ => ?_, fun S f f1 f2 => ?_⟩
  · obtain ⟨t, o⟩ := S (σ ∘ₗ g ∘ₗ π) (fun z _ => (s _).1) fun z m => by simp [(h3 z (le m)).1.2 m]
    exact Finsupp.mem_span_range_iff_exists_finsupp.2 ⟨t, LinearMap.ext fun v => by simpa [(s _).2] using ((j t (s v).1 (s _).1).1 (o _ (s v).1)).symm⟩
  · obtain ⟨t, o⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (S (mem_top (x := π ∘ₗ f ∘ₗ σ)))
    refine ⟨t, fun z a => (j t a (f1 z a)).2 ?_⟩
    rw [o]
    exact (k (f1 z a) (f1 _ (s _).1)).1 (map_sub f _ _ ▸ f2 _ ((k a (s _).1).2 (s _).2.symm))
end ProPGrothendieck.MarkedExtensions₂.B
