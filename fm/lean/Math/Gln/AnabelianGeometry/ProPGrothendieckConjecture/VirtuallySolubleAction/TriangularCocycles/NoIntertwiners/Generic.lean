import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Action

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule
section
variable {p : ℕ} [Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U] {N : Set (U → U)} {ψ χ : Pt p U} {Y : Submodule ℂ_[p] (U → ℂ_[p])}
omit [Group U] [TopologicalSpace U] in
theorem finsupp_sum_smul_mem_of_support_subset {E : Type} [AddCommGroup E] [Module ℂ_[p] E] {T : Submodule ℂ_[p] E} {b : (U → U) →₀ ℂ_[p]} (s : ↑b.support ⊆ N) {f : (U → U) → E} (h : ∀ k ∈ N, f k ∈ T) : (b.sum fun k a => a • f k) ∈ T :=
  sum_mem fun k m => smul_mem _ _ (h k (s m))
theorem no_intertwiners_of_yk_eq_of_dj [FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles χ)] (sB : IsStableCocycleSubmodule N χ (TwistedCoboundaries χ)) (sY : IsStableCocycleSubmodule N ψ Y) (t : yk N ψ Y = Y) (dj : OnlyTrivialCommonConstituent N ψ χ) : HasNoInvariantMap N ψ χ Y := by
  intro Γ tot h w₀ m₀
  by_contra n₀
  let im : Submodule ℂ_[p] (U → ℂ_[p]) → Submodule ℂ_[p] (U → ℂ_[p]) := fun X => (Γ ⊓ X.comap (LinearMap.fst _ _ _)).map (LinearMap.snd _ _ _)
  have st : ∀ X T, IsStableCocycleSubmodule N ψ X → IsStableCocycleSubmodule N χ T → IsStableCocycleSubmodule N χ (T ⊔ im X) := fun X T a b => ⟨b.1.trans le_sup_left, sup_le b.2.1 (by rintro _ ⟨w, o, rfl⟩; exact (h w o.1).2.1), fun k i =>
    (sup_le (fun c o => mem_sup_left (b.2.2 k i c o)) (by rintro _ ⟨w, o, rfl⟩; exact mem_sup_right ⟨_, ⟨(h w o.1).2.2.2 k i, a.2.2 k i _ o.2⟩, rfl⟩) : _ ≤ (T ⊔ im X).comap (LinearMap.funLeft _ _ k))⟩
  have sT := st Y _ sY sB
  have mT : ∀ w ∈ Γ, w.2 ∈ TwistedCoboundaries χ ⊔ im Y := fun w o => mem_sup_right ⟨w, ⟨o, (h w o).1⟩, rfl⟩
  obtain ⟨T', ⟨s', lt⟩, mx⟩ : ∃ T', Maximal (fun X => IsStableCocycleSubmodule N χ X ∧ X < TwistedCoboundaries χ ⊔ im Y) T' := by
    obtain ⟨T', a, b⟩ := Set.Finite.exists_maximalFor' (fun X : Submodule ℂ_[p] (U → ℂ_[p]) => finrank ℂ_[p] X) {X | IsStableCocycleSubmodule N χ X ∧ X < TwistedCoboundaries χ ⊔ im Y}
      ((Set.finite_Iic (finrank ℂ_[p] (ContinuousTwistedCocycles χ))).subset (by rintro _ ⟨X, o, rfl⟩; exact finrank_mono o.1.2.1)) ⟨_, sB, left_lt_sup.2 fun o => n₀ (sup_le le_rfl o (mT _ m₀))⟩
    refine ⟨T', a, fun X o l => ?_⟩
    have := finiteDimensional_of_le o.1.2.1
    exact (eq_of_le_of_finrank_le l (b o (finrank_mono l))).ge
  have cT : IsSimpleStep₃ N χ T' (TwistedCoboundaries χ ⊔ im Y) := ⟨s', sT, lt, fun X a b c => by_contra fun o => b.not_ge (mx ⟨a, c.lt_of_ne o⟩ b.le)⟩
  let S := (Γ ⊓ T'.comap (LinearMap.snd _ _ _)).map (LinearMap.fst _ _ _)
  have key : ∀ w ∈ Γ, w.1 ∈ S ↔ w.2 ∈ T' := fun w o => ⟨fun ⟨w', a, b⟩ => by
    simpa using add_mem (s'.1 ((h _ (sub_mem o a.1)).2.2.1 (by rw [Prod.fst_sub, show w'.1 = w.1 from b, sub_self]; exact zero_mem _))) a.2, fun a => ⟨w, ⟨o, a⟩, rfl⟩⟩
  have lS : S ≤ Y := by rintro _ ⟨w, o, rfl⟩; exact (h w o.1).1
  have ne : ¬ Y ≤ S := fun o => lt.not_ge (sup_le s'.1 (by rintro _ ⟨w, a, rfl⟩; exact (key w a.1).1 (o a.2)))
  have bs : ∀ b : (U → U) →₀ ℂ_[p], ↑b.support ⊆ N → ∀ w ∈ Γ, (b.sum fun k a => a • w.1 ∘ k) ∈ S ↔ (b.sum fun k a => a • w.2 ∘ k) ∈ T' := fun b s w o => by
    have := key _ (finsupp_sum_smul_mem_of_support_subset s (h w o).2.2.2)
    simpa only [Finsupp.sum, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk] using this
  refine ne (t.ge.trans (dj S Y T' _ ⟨⟨fun c o => ?_, lS.trans sY.2.1, ?_⟩, sY, lt_of_le_not_ge lS ne, fun X a b c => c.antisymm fun v o => ?_⟩ cT (Set.ext fun b => and_congr_right fun s => ⟨fun o z i => ?_, fun o c i => ?_⟩)))
  · obtain ⟨z, i⟩ := tot c (sY.1 o)
    exact (key _ i).2 (s'.1 ((h _ i).2.2.1 o))
  · rintro k i _ ⟨w, o, rfl⟩
    exact ⟨_, ⟨(h w o.1).2.2.2 k i, s'.2.2 k i _ o.2⟩, rfl⟩
  · obtain ⟨z, i⟩ := tot v o
    obtain ⟨t, j, _, ⟨w, l, rfl⟩, e⟩ := mem_sup.1 ((cT.2.2.2 _ (st X _ a s') (left_lt_sup.2 fun q => b.not_ge fun u r => (tot u (c r)).elim fun z i => (key _ i).2 (q ⟨_, ⟨i, r⟩, rfl⟩))
      (sup_le lt.le (by rintro _ ⟨w, o, rfl⟩; exact mT w o.1))).ge (mT _ i))
    simpa using add_mem (b.le ((key _ (sub_mem i l.1)).2 (Set.mem_of_eq_of_mem (sub_eq_of_eq_add e.symm) j))) l.2
  · obtain ⟨u, j, _, ⟨w, l, rfl⟩, rfl⟩ := mem_sup.1 i
    convert add_mem (finsupp_sum_smul_mem_of_support_subset s fun k q => s'.2.2 k q u (s'.1 j)) ((bs b s w l.1).1 (o _ l.2)) using 1
    rw [← Finsupp.sum_add]
    exact Finsupp.sum_congr fun k _ => smul_add _ _ _
  · obtain ⟨z, j⟩ := tot c i
    exact (bs b s _ j).2 (o _ (mT _ j))
end
theorem noMapsAtGeneralPairs_of (H : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist) : NoMapsAtGeneralPairs := by
  obtain ⟨kz, -, -, ke, -, -, -, pe'⟩ := H
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m pe ym _ _ _ _ _ U le oU
  classical
  obtain ⟨O₁, l, cr⟩ := exists_characteristic_le_of_isProPSurfaceGroup hQ h3 U oU
  obtain ⟨k0, ke⟩ := ke p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU
  obtain ⟨O, d, c₂, yz⟩ := k0 _ _ (ym U le oU).1 (pe.1.2 U le oU).1.2
  obtain ⟨⟨n, pe'⟩, -⟩ := (pe' p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 Y).2 m pe
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U oU
  obtain ⟨f1, f2, -⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U oU oU
  obtain ⟨-, z1, z2⟩ := kz p Q g a b G₀ p2 hQ h3 h4 h5 U h x χ U u f1 (uc p U) ⟨id, 1, continuous_id, IsLocallyConstant.const _, fun _ _ => (mul_one _).symm⟩
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f1
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f2
  refine ⟨O ⊓ O₁, d, ⟨c₂.1.inter cr.1, fun k c y o => ⟨c₂.2 k c y o.1, cr.2 k c y o.2⟩⟩, fun O' l' d' dl cr' => ?_⟩
  obtain ⟨k1, -, k2⟩ := ke O' (l'.trans (inf_le_right.trans l)) cr'
  obtain ⟨r, e, hr⟩ := k2 _ ((dr_le_self d').trans k1)
  obtain ⟨tm, st⟩ := yz O' (l'.trans inf_le_left) d' dl cr'
  rw [e] at tm st ⊢
  have rk := Th_and_of_isDomain (pe.2 U le oU) (pe'.2 U le oU)
  refine ⟨holdsOffThinSubset_mono (Th_and_of_isDomain (holdsOffThinSet_ne_one_of_universal u) (Th_and_of_isDomain tm rk)) fun ψ _ _ o => ⟨o.1, o.2.1, holdsOffThinSubset_mono rk fun χ _ _ q => ⟨o.2.2.1.trans q.1.symm, o.2.2.2.trans q.2.symm⟩⟩, ?_⟩
  have := f1.1
  have := f1.2.1
  choose α _ hα using z1
  obtain ⟨J, hJ⟩ : ∃ J : _ → Matrix _ _ (Br p U), ∀ Ψ : ContinuousCharacterPoint p U, ulH r x J (vl Ψ) Ψ.1 := ⟨fun k => .of fun i => α (r k (x i)), fun Ψ => ⟨Ψ.2, fun k => (hr k).2.2 _ Ψ.2, fun c m =>
    ⟨fun o => funext fun y => by simp [hα y Ψ c m, show ∀ i, c (x i) = 0 from congrFun o], fun k => ⟨mem_Zc_iff_continuous_cocycle.2 ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (hr k).1, fun s t => by
      simp only [Function.comp_apply, map_mul, (mem_Zc_iff_continuous_cocycle.1 m).2, (hr k).2.2 _ Ψ.2]⟩, funext fun i => (hα _ Ψ c m).symm⟩⟩⟩⟩
  obtain ⟨Φ, ⟨ψ₀, -, a1⟩, a2, a3⟩ := exists_kills_and_hasFixedVectorOnSteps_family J (map_trivial_point_eq_one hJ fun w => ((z2 ⟨1, continuous_const⟩ 1 rfl).2.2 w).1 (by simp [SurfaceGroupOuterActions.mu])) .univ ⟨⟨1, continuous_const⟩, trivial⟩
  have o3 : pointMapCondition fun Ψ : Pt p (U × U) => Ψ.comp (.inl U U) := ⟨fun y => (y, 1), 1, IsLocallyConstant.const _, by fun_prop, by simp⟩
  have o4 : pointMapCondition fun Ψ : Pt p (U × U) => Ψ.comp (.inr U U) := ⟨fun y => (1, y), 1, IsLocallyConstant.const _, by fun_prop, by simp⟩
  obtain ⟨φ, i, ⟨ψ₁, -, c₁, n₁⟩, tm⟩ := tm
  have t' : HoldsOffThinSet fun Ψ : Pt p (U × U) => φ (Ψ.comp (.inl U U)) ≠ 0 := ⟨_, (boundedRingNoetherianFactorial_holds p _ f2).2.2.2.2.2 U (·, 1) (·.comp (.inl U U)) 1 (IsLocallyConstant.const _) (by fun_prop) (by simp) φ i,
    ⟨ψ₁.coprod 1, trivial, (c₁.comp continuous_fst).mul continuous_const, by simpa using n₁⟩, fun _ _ _ o => o⟩
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (a2 _ _ _ (ψ₀.1.coprod 1) f2 o3 o4 ((ψ₀.2.comp continuous_fst).mul continuous_const) (by simpa using a1)) t') fun Ψ _ c o => ?_
  have c1 : Continuous (Ψ.comp (.inl U U)) := c.comp (Continuous.prodMk_left 1)
  have c2 : Continuous (Ψ.comp (.inr U U)) := c.comp (Continuous.prodMk_right 1)
  generalize Ψ.comp (.inl U U) = ψ, Ψ.comp (.inr U U) = ω at *
  have : FiniteDimensional ℂ_[p] (ContinuousTwistedCocycles ω) := .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles ω).subtype) ((injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (((hJ ⟨ω, c2⟩).2.2 c c.2).1 z))
  refine no_intertwiners_of_yk_eq_of_dj ⟨le_rfl, (st ω c2).1.trans (st ω c2).2.1, ?_⟩ (st ψ c1) (tm ψ trivial c1 o.2) (dj_range_of_exists_linearCombination (hJ ⟨ψ, c1⟩) (hJ ⟨ω, c2⟩) (a3 ⟨ψ, c1⟩ trivial ⟨ω, c2⟩ o.1))
  rintro _ ⟨k, rfl⟩ c i
  obtain ⟨t, rfl⟩ := mem_span_singleton.1 i
  exact mem_span_singleton.2 ⟨t, funext fun y => by simp [(hr k).2.2 ω c2]⟩
end ProPGrothendieck.VirtuallySolubleAction
