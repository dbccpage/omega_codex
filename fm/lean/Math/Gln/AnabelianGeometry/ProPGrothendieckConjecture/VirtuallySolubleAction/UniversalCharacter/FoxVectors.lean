import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.GeneratedRelation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniDescent.Blocks.RankAndTraces

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions MvPowerSeries ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {F K : Type} [Group F] [Field K] {ψ χ : F →* K} {v c B : F → K}
theorem cochain_commutator_mul (e : ∀ y, ψ y * χ y = 1) (hv : ∀ s t, v (s * t) = v s + ψ s * v t) (hc : ∀ s t, c (s * t) = c s + χ s * c t) (h : ∀ s t, B (s * t) = B s + B t + v s * χ s * c t) (a b r : F) :
    B (a * b * a⁻¹ * b⁻¹ * r) = B r + (v a * χ a * c b - v b * χ b * c a) + ((ψ a - 1) * v b - (ψ b - 1) * v a) * (c r - (c b + χ b * c a)) := by
  have i := h (a * b * a⁻¹ * b⁻¹) (b * a)
  have j := hv (a * b * a⁻¹ * b⁻¹) (b * a)
  have k : ∀ φ : F →* K, φ (a * b * a⁻¹ * b⁻¹) = 1 := fun φ => by rw [map_mul, map_mul, map_mul, mul_right_comm (φ a), mul_assoc, ← map_mul, ← map_mul]; simp
  rw [show a * b * a⁻¹ * b⁻¹ * (b * a) = a * b by group, k] at i j
  rw [h a b, h b a, hc b a] at i
  rw [hv a b, hv b a] at j
  rw [h _ r, k]
  linear_combination -i - (c r - (c b + χ b * c a)) * j
theorem rel_succ₂ {g : ℕ} (a b : Fin (g + 1) → F) : rel a b = a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹ * rel (a ∘ .succ) (b ∘ .succ) := by simp [rel, List.ofFn_succ]
theorem cocycle_generators_eq_zero_of_rel (e : ∀ y, ψ y * χ y = 1) (hc : ∀ s t, c (s * t) = c s + χ s * c t) {g : ℕ} (a b : Fin g → F) : ((∀ i, c (a i) = 0 ∧ c (b i) = 0) → ∀ v B : F → K, (∀ s t, v (s * t) = v s + ψ s * v t) →
    (∀ s t, B (s * t) = B s + B t + v s * χ s * c t) → B (rel a b) = 0) ∧ ((∀ α β : Fin g → K, ∃ v B : F → K, (∀ s t, v (s * t) = v s + ψ s * v t) ∧ (∀ s t, B (s * t) = B s + B t + v s * χ s * c t) ∧
      (∀ i, v (a i) = α i ∧ v (b i) = β i) ∧ B (rel a b) = 0) → ∀ i, c (a i) = 0 ∧ c (b i) = 0) := by
  induction g with
  | zero => exact ⟨fun _ v B hv h => by simpa [rel, twistedCocycle_one hv] using h 1 1, fun _ => (·.elim0)⟩
  | succ g ih =>
    obtain ⟨i1, i2⟩ := ih (a ∘ .succ) (b ∘ .succ)
    refine ⟨fun z v B hv h => by rw [rel_succ₂, cochain_commutator_mul e hv hc h, i1 (fun _ => z _) v B hv h, twistedCocycle_rel hc]; simp [z], fun H => ?_⟩
    have z := i2 fun α β => by
      obtain ⟨v, B, hv, h, k, l⟩ := H (Fin.cons 0 α) (Fin.cons 0 β)
      exact ⟨v, B, hv, h, fun i => k i.succ, by simpa [rel_succ₂, cochain_commutator_mul e hv hc h, k] using l⟩
    have q : ∀ s t : K, s * χ (a 0) * c (b 0) - t * χ (b 0) * c (a 0) - ((ψ (a 0) - 1) * t - (ψ (b 0) - 1) * s) * (c (b 0) + χ (b 0) * c (a 0)) = 0 := fun s t => by
      obtain ⟨v, B, hv, h, k, l⟩ := H (fun _ => s) fun _ => t
      rw [rel_succ₂, cochain_commutator_mul e hv hc h, i1 z v B hv h, twistedCocycle_rel hc, (k 0).1, (k 0).2] at l
      simp only [(z _).1, (z _).2, mul_zero, sub_zero, Finset.sum_const_zero] at l
      linear_combination l
    have s : c (b 0) + χ (b 0) * c (a 0) = 0 := by
      linear_combination χ (b 0) * q 1 0 - χ (b 0) * χ (a 0) * q 0 1 - (c (b 0) + χ (b 0) * c (a 0)) * (e (b 0) + χ (b 0) * e (a 0))
    have t : c (b 0) = 0 := by linear_combination q 0 1 + ψ (a 0) * s
    exact Fin.cases ⟨by linear_combination ψ (b 0) * (s - t) - c (a 0) * e (b 0), t⟩ z
end
variable {p : ℕ} [Fact p.Prime] {V U : Type} [Group V] [TopologicalSpace V] [Group U] [TopologicalSpace U]
instance auxiliary_structure_property : IsTopologicalRing (Br p V) := inferInstanceAs (IsTopologicalRing (Br p V).toSubring)
theorem zs_eq_cocycles {θ : U →* Br p V} : CocycleSectionsAlongFamily θ = ContinuousTwistedCocycles θ := congrArg _ (Set.ext fun s => by
  simp only [Set.mem_ofPred_eq, mem_Zc_iff_continuous_cocycle]
  exact ⟨fun h => ⟨continuous_induced_rng.2 (continuous_pi fun Ψ => (h Ψ).1), fun a b => boundedFunctionRing_ext fun Ψ => by simpa using (h Ψ).2 a b⟩, fun h Ψ => ⟨(continuous_boundedFunctionRing_value Ψ).comp h.1, fun a b => by simp [h.2]⟩⟩)
theorem comp_val_top_mem_cocycles_iff {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : U →* R} {c : U → R} : c ∘ Subtype.val ∈ ContinuousTwistedCocycles (ψ.comp (⊤ : Subgroup U).subtype) ↔ c ∈ ContinuousTwistedCocycles ψ := by
  simp only [mem_Zc_iff_continuous_cocycle]
  exact ⟨fun h => ⟨h.1.comp (continuous_id.subtype_mk fun _ => trivial), fun a b => h.2 ⟨a, trivial⟩ ⟨b, trivial⟩⟩, fun h => ⟨h.1.comp continuous_subtype_val, fun a b => h.2 _ _⟩⟩
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
  (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ)
include p2 hQ u
theorem exists_foxVector (y) : ∃ α, IsSurfaceFoxVector x χ y α ∧ ∑ i, α i * X i = χ y - 1 :=
  ((t_conj_range_of_uv foxVectorStatement_holds p2 hQ u).1 ⟨y, trivial⟩).imp fun _ a => ⟨fun R _ _ _ _ e k c m => a.1 R e k (c ∘ Subtype.val) ((comp_val_top_mem_cocycles_iff (ψ := e.toMonoidHom.comp χ)).2 m), a.2⟩
theorem mu_eq_zero_iff_exists_cocycle {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] {e : SurfacePowerSeriesRing p h →+* R} (k : Continuous e) (w) : mu (e.toMonoidHom.comp χ ∘ x - 1) w = 0 ↔ ∃ c ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ), c ∘ x = w := by
  rw [show e.toMonoidHom.comp χ ∘ x - 1 = e ∘ X from funext fun i => by simp [u.2.2.2]]
  exact ((t_conj_range_of_uv foxVectorStatement_holds p2 hQ u).2.1 R e k w).trans ⟨fun ⟨c, m, a⟩ => ⟨fun y => c ⟨y, trivial⟩, (comp_val_top_mem_cocycles_iff (ψ := e.toMonoidHom.comp χ)).1 m, a⟩, fun ⟨c, m, a⟩ => ⟨c ∘ Subtype.val, (comp_val_top_mem_cocycles_iff (ψ := e.toMonoidHom.comp χ)).2 m, a⟩⟩
theorem cocycles_eq_g3Z_and_finrank {e : SurfacePowerSeriesRing p h →+* ℂ_[p]} (k : Continuous e) (n : e.toMonoidHom.comp χ ≠ 1) : ContinuousTwistedCocycles (e.toMonoidHom.comp χ) = cocycleImageSpan e χ ∧ Module.finrank ℂ_[p] (ContinuousTwistedCocycles (e.toMonoidHom.comp χ)) = 2 * h - 1 := by
  choose α f1 f2 using exists_foxVector p2 hQ u
  have v := mu_eq_zero_iff_exists_cocycle p2 hQ u k
  obtain ⟨i, n⟩ : ∃ i, e (X i) ≠ 0 := not_forall.1 fun o => n (MonoidHom.ext fun y => sub_eq_zero.1 (show e (χ y) - 1 = 0 by simpa [o] using congrArg e (f2 y).symm))
  have inj : ∀ c ∈ ContinuousTwistedCocycles (e.toMonoidHom.comp χ), c ∘ x = 0 → c = 0 := fun c m o => funext fun y => by rw [f1 y _ e k c m]; simp [show ∀ i, c (x i) = 0 from congrFun o]
  have X' : ∀ {R : Type} [CommRing R] (e : SurfacePowerSeriesRing p h →+* R), e.toMonoidHom.comp χ ∘ x - 1 = e ∘ X := fun e => funext fun i => by simp [u.2.2.2]
  have le : cocycleImageSpan e χ ≤ ContinuousTwistedCocycles (e.toMonoidHom.comp χ) := Submodule.span_le.2 (by
    rintro _ ⟨d, o, rfl⟩
    exact mem_Zc_iff_continuous_cocycle.2 ⟨k.comp (mem_Zc_iff_continuous_cocycle.1 o).1, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2]⟩)
  rw [X'] at v
  refine ⟨le_antisymm (fun c m => ?_) le, ?_⟩
  · have w := mu_eq_zero_iff_exists_cocycle p2 hQ u (e := .id _) continuous_id
    rw [X'] at w
    obtain ⟨f, k, l⟩ := exists_mem_cocycleImageSpan_comp_eq₂ (fun t o => (w t).1 o) n.isUnit (c ∘ x) ((v _).2 ⟨c, m, rfl⟩)
    rwa [← sub_eq_zero.1 (inj _ (sub_mem (le k) m) (sub_eq_zero.2 l))]
  · have := Module.Dual.finrank_ker_add_one_of_ne_zero (f := kaPhi (e ∘ X)) fun o => n (by have := LinearMap.congr_fun o (Pi.single i.swap 1); cases i <;> simpa [koszulMap_eq_mu, mu, Pi.single_apply] using this)
    rw [← LinearMap.finrank_range_of_inj (f := LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ Submodule.subtype _) ((injective_iff_map_eq_zero _).2 fun c o => Subtype.ext (inj _ c.2 o)),
      show LinearMap.range _ = LinearMap.ker (kaPhi (e ∘ X)) from Submodule.ext fun w => by
        rw [LinearMap.mem_ker, koszulMap_eq_mu, v]; exact ⟨fun ⟨c, o⟩ => ⟨c, c.2, o⟩, fun ⟨c, m, o⟩ => ⟨⟨c, m⟩, o⟩⟩]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin] at this
    omega
omit p2 hQ u
theorem vl_comp_mem_cocycles {θ : U →* Br p V} (Ψ : ContinuousCharacterPoint p V) {s : U → Br p V} (m : s ∈ CocycleSectionsAlongFamily θ) : vl Ψ ∘ s ∈ ContinuousTwistedCocycles ((vl Ψ).toMonoidHom.comp θ) := by
  rw [zs_eq_cocycles, mem_Zc_iff_continuous_cocycle] at m
  exact mem_Zc_iff_continuous_cocycle.2 ⟨(continuous_boundedFunctionRing_value Ψ).comp m.1, fun a b => by simp [m.2]⟩
theorem sectionsFoxVectorsFibres_holds : SectionsFoxVectorsFibres := by
  rintro p _ Q _ _ _ _ _ _ g a b G p2 hQ - - - U h x χ V _ _ _ u fv θ ⟨j, ζ, cj, z, hθ⟩
  obtain ⟨e, ce, he⟩ := exists_continuous_ringHom_comp_eq (ub_of_uv hQ u) fv cj z hθ
  choose α f1 f2 using exists_foxVector p2 hQ u
  have cv : ∀ Ψ, Continuous ((vl Ψ).comp e) := fun Ψ => (continuous_boundedFunctionRing_value Ψ).comp ce
  have ev : ∀ Ψ, (vl Ψ).toMonoidHom.comp θ = ((vl Ψ).comp e).toMonoidHom.comp χ := fun Ψ => MonoidHom.ext fun y => congrArg (vl Ψ) (DFunLike.congr_fun he y).symm
  refine ⟨by rw [zs_eq_cocycles, ← he]; exact mu_eq_zero_iff_exists_cocycle p2 hQ u ce, fun y => ⟨e ∘ α y, by simpa [u.2.2.2, ← he] using congrArg e (f2 y), fun Ψ c m => f1 y _ _ (cv Ψ) c (ev Ψ ▸ m)⟩, fun Ψ ψ k => ⟨fun s m => k ▸ vl_comp_mem_cocycles Ψ m, fun n => ?_, ?_⟩⟩
  · have := cocycles_eq_g3Z_and_finrank p2 hQ u (cv Ψ) (by rwa [← ev, ← k])
    rw [← ev, ← k] at this
    refine ⟨le_antisymm (this.1.trans_le (Submodule.span_mono ?_)) (Submodule.span_le.2 ?_), this.2⟩
    · rintro _ ⟨d, o, rfl⟩
      exact ⟨e ∘ d, by rw [SetLike.mem_coe, zs_eq_cocycles, mem_Zc_iff_continuous_cocycle]; exact ⟨ce.comp (mem_Zc_iff_continuous_cocycle.1 o).1, fun a b => by simp [(mem_Zc_iff_continuous_cocycle.1 o).2, ← he]⟩, rfl⟩
    · rintro _ ⟨d, o, rfl⟩
      exact k ▸ vl_comp_mem_cocycles Ψ o
  · rw [k, ev]; exact mu_eq_zero_iff_exists_cocycle p2 hQ u (cv Ψ)
end ProPGrothendieck.VirtuallySolubleAction
