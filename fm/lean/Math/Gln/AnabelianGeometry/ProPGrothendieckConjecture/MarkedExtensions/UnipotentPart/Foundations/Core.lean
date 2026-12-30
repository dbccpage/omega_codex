import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter Module Submodule
theorem span_range_representations_eq_top {K M D : Type} [Field K] [Monoid M] [Finite D] {V : D → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] [∀ i, Module.Finite K (V i)]
    (ρ : ∀ i, M →* End K (V i)) (h1 : ∀ i, HasNoProperStableSubspace (ρ i) ∧ ∀ s, (∀ u, Commute s (ρ i u)) → ∃ c : K, s = c • 1)
    (h2 : ∀ i k, i ≠ k → ∀ s : V i →ₗ[K] V k, (∀ u, s ∘ₗ ρ i u = ρ k u ∘ₗ s) → s = 0) : span K (Set.range fun u i => ρ i u) = ⊤ := by
  classical
  have := Fintype.ofFinite D
  let R := MonoidAlgebra K M
  let _ (i : D) : Module R (V i) := Module.compHom _ (MonoidAlgebra.lift K _ M (ρ i)).toRingHom
  have sm : ∀ i (r : R) (v : V i), r • v = MonoidAlgebra.lift K _ M (ρ i) r v := fun _ _ _ => rfl
  have (i : D) : IsScalarTower K R (V i) := ⟨fun c r v => by simp [sm]⟩
  have of : ∀ i u (v : V i), ρ i u v = MonoidAlgebra.of K M u • v := fun i u v => by simp [sm]
  have (i : D) : IsSemisimpleModule R (V i) := (isSemisimpleModule_iff _ _).2 ⟨fun A => ((h1 i).1 (A.restrictScalars K) fun u v h => of i u v ▸ A.smul_mem _ h).elim
    (fun e => ⟨⊤, (restrictScalars_eq_bot_iff K R _).1 e ▸ isCompl_bot_top⟩) fun e => ⟨⊥, (restrictScalars_eq_top_iff K R _).1 e ▸ isCompl_top_bot⟩⟩
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨T, hT⟩ := Module.finite_def.1 (inferInstance : Module.Finite K (∀ i, V i))
  obtain ⟨r, hr⟩ := jacobson_density (R := R) (M := ∀ i, V i) ⟨(LinearMap.piMap f).toAddHom, fun s v => by
    let c (i k : D) : V i →ₗ[K] V k := (LinearMap.proj k ∘ₗ s ∘ₗ LinearMap.single R V i).restrictScalars K
    have e : ∀ i k u, c i k ∘ₗ ρ i u = ρ k u ∘ₗ c i k := fun i k u => LinearMap.ext fun v => by simp only [c, LinearMap.comp_apply, LinearMap.restrictScalars_apply, of, map_smul]
    have d : ∀ v k, s v k = c k k (v k) := fun v k => by
      conv_lhs => rw [← Finset.univ_sum_single v, map_sum, Finset.sum_apply]
      exact Fintype.sum_eq_single k fun i h => LinearMap.congr_fun (h2 i k h _ (e i k)) _
    funext k
    obtain ⟨a, h⟩ := (h1 k).2 _ (e k k)
    simp [d, h]⟩ T
  have : LinearMap.piMap f = LinearMap.piMap fun i => MonoidAlgebra.lift K _ M (ρ i) r := LinearMap.ext_on hT hr
  rw [show f = fun i => MonoidAlgebra.lift K _ M (ρ i) r from funext fun i => LinearMap.ext fun v => by simpa using congrFun (LinearMap.congr_fun this (Pi.single i v)) i]
  clear hr this
  induction r using MonoidAlgebra.induction_on with
  | of u => exact subset_span ⟨u, by simp⟩
  | add a b u v => simp only [map_add]; exact add_mem u v
  | smul c a u => simp only [map_smul]; exact smul_mem _ c u
theorem foundations_core_statement_holds : BU := by
  intro K M D _ _ _ V _ _ _ ρ
  have k : ∀ i, span K (Set.range (ρ i)) = ⊤ → HasNoProperStableSubspace (ρ i) ∧ ∀ s, (∀ u, Commute s (ρ i u)) → ∃ c : K, s = c • 1 := fun i h => ⟨fun A a => or_iff_not_imp_left.2 fun n => eq_top_iff.2 fun w _ => by
      obtain ⟨v, m, z⟩ := exists_mem_ne_zero_of_ne_bot n
      have := nontrivial_of_ne _ _ z
      obtain ⟨f, rfl⟩ := IsSimpleModule.toSpanSingleton_surjective (End K (V i)) (M := V i) (hm := z) w
      exact span_induction (p := fun f _ => f v ∈ A) (by rintro _ ⟨u, rfl⟩; exact a u v m) (zero_mem _) (fun _ _ _ _ => add_mem) (fun c _ _ => smul_mem _ c) (h.ge (mem_top (x := f))),
    fun s a => ((Algebra.IsCentral.mem_center_iff K).1 (Subalgebra.mem_center_iff.2 fun f => span_induction (p := fun f _ => f * s = s * f) (by rintro _ ⟨u, rfl⟩; exact (a u).symm)
      (by simp) (fun _ _ _ _ u v => by rw [add_mul, mul_add, u, v]) (fun c _ _ u => by simp [u]) (h.ge (mem_top (x := f))))).imp fun c e => e.trans (Algebra.algebraMap_eq_smul_one c)⟩
  refine ⟨fun i => ⟨k i, fun h => ?_⟩, fun h => span_range_representations_eq_top ρ fun i => k i (h i)⟩
  have := congrArg (Submodule.map (LinearMap.proj (R := K) ())) (span_range_representations_eq_top (D := Unit) (fun _ => ρ i) (fun _ => h) fun _ _ n => (n rfl).elim)
  rwa [map_span, ← Set.range_comp, Submodule.map_top, LinearMap.range_eq_top.2 (LinearMap.proj_surjective _)] at this
theorem lowOrderTerms_holds : LowOrderTerms := by
  intro K I _ V w₀ w _ hV _
  have k0 : ∀ (V : Submodule K (I → K)) (w₀ : I → I → K), 3 ≤ finrank K V → (∀ y ∈ V, ∀ i k l, w₀ i k * y l + w₀ k l * y i + w₀ l i * y k = 0) → w₀ = 0 := fun V w₀ h a => by
    funext i k
    by_contra n
    have := LinearMap.finrank_le_finrank_of_injective (f := ((LinearMap.proj i).prod (LinearMap.proj k) : (I → K) →ₗ[K] K × K) ∘ₗ V.subtype) ((injective_iff_map_eq_zero _).2 fun y e =>
      Subtype.ext (funext fun l => (mul_eq_zero.1 (by simpa [show y.1 i = 0 from congrArg Prod.fst e, show y.1 k = 0 from congrArg Prod.snd e] using a y y.2 i k l)).resolve_left n))
    simp at this; omega
  refine ⟨fun _ h => k0 V w₀ (by omega) fun y m => h ⟨y, m⟩, fun h1 h2 => ?_⟩
  have po : ∀ y z i k l, w y i k * z.1 l + w y k l * z.1 i + w y l i * z.1 k + (w z i k * y.1 l + w z k l * y.1 i + w z l i * y.1 k) = 0 := fun y z i k l => by
    have := h2 (y + z) i k l
    simp only [map_add, Pi.add_apply, coe_add] at this
    linear_combination this - h2 y i k l - h2 z i k l
  have dg : ∀ y i, w y i i = 0 := fun y i => by linear_combination h1 y i i / 2
  have ex : ∀ U : Submodule K (I → K), 0 < finrank K U → ∃ y ∈ U, ∃ a, y a = 1 := fun U h => by
    obtain ⟨y, m, z⟩ := exists_mem_ne_zero_of_ne_bot (p := U) fun e => by rw [e] at h; simp at h
    obtain ⟨a, z⟩ := Function.ne_iff.1 z
    exact ⟨_, smul_mem _ (y a)⁻¹ m, a, inv_mul_cancel₀ z⟩
  obtain ⟨x, xm, a, xa⟩ := ex V (by omega)
  let U := V ⊓ LinearMap.ker (LinearMap.proj a)
  have hU : 3 ≤ finrank K U := by
    have := finrank_sup_add_finrank_inf_eq V (LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ => K) a))
    have := finrank_le (V ⊔ LinearMap.ker (LinearMap.proj (R := K) (φ := fun _ => K) a))
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := LinearMap.proj (R := K) (φ := fun _ => K) a) fun e => by simpa [xa] using LinearMap.congr_fun e x
    simp only [U]; omega
  let x' : V := ⟨x, xm⟩
  let u : V → I → K := fun y i => w y i a - (w x' i a * y.1 a - w x' a a * y.1 i)
  have e1 : ∀ y i k, w y i k - (w x' i a * y.1 k - w x' k a * y.1 i) = u y i * x k - u y k * x i := fun y i k => by
    have p1 := po y x' i k a
    have p2 := h2 x' i k a
    simp only [u, x', xa, dg, h1 _ a i] at p1 p2 ⊢
    linear_combination p1 - y.1 a * p2
  have e2 : ∀ y z : V, y.1 a = 0 → z.1 a = 0 → ∀ i k, u y i * z.1 k - u y k * z.1 i + (u z i * y.1 k - u z k * y.1 i) = 0 := fun y z m n i k => by
    have p1 := po y z i k a
    simp only [u, m, n, dg, h1 _ a i] at p1 ⊢
    linear_combination -p1
  obtain ⟨z, ⟨zm, za⟩, b, zb⟩ := ex U (by omega)
  let z' : V := ⟨z, zm⟩
  have e3 : ∀ y : V, y.1 a = 0 → ∀ i, u y i = u z' b * y.1 i := fun y m i => by
    have p1 := e2 y z' m za
    have p2 := e2 z' z' za za
    have p3 := e2 y y m m
    have q1 : ∀ i, u z' i = u z' b * z i := fun i => by have := p2 i b; simp only [z', zb] at this; linear_combination this / 2
    have q2 : ∀ i, u y i = u z' b * y.1 i + (u y b - u z' b * y.1 b) * z i := fun i => by have := p1 i b; simp only [z', zb] at this; linear_combination this - y.1 b * q1 i
    by_cases c : ∀ i, y.1 i = y.1 b * z i
    · rw [show y = y.1 b • z' from Subtype.ext (funext c)]
      have := q1 i
      simp only [u, map_smul, Pi.smul_apply, smul_eq_mul, coe_smul, z'] at this ⊢
      linear_combination y.1 b * this
    obtain ⟨l, c⟩ := not_forall.1 c
    have := p3 l b
    rw [q2 l] at this
    rw [q2 i, (mul_eq_zero.1 (show (u y b - u z' b * y.1 b) * (y.1 l - y.1 b * z l) = 0 by linear_combination -this / 2)).resolve_right (sub_ne_zero.2 c)]; ring
  refine ⟨fun i => w x' i a - u z' b * x i, fun y i k => ?_⟩
  have p : ∀ i, u y i = u z' b * (y.1 i - y.1 a * x i) := fun i => by
    have := e3 (y - y.1 a • x') (by simp [x', xa]) i
    simp only [u, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, AddSubgroupClass.coe_sub, coe_smul, x', xa, dg] at this ⊢
    linear_combination this
  linear_combination e1 y i k + x k * p i - x i * p k
end ProPGrothendieck.MarkedExtensions₂.B
