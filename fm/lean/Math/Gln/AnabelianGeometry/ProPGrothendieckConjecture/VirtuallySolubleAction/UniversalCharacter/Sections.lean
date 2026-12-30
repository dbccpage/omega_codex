import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Module Submodule
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {M M' : Fa p V}
theorem vl_comp_uc (Ψ : ContinuousCharacterPoint p V) : (vl Ψ).toMonoidHom.comp (uc p V) = Ψ.1 := rfl
theorem mem_zs_uc_iff {s : V → Br p V} : s ∈ CocycleSectionsAlongFamily (uc p V) ↔ ∀ Ψ : ContinuousCharacterPoint p V, vl Ψ ∘ s ∈ ContinuousTwistedCocycles Ψ.1 :=
  ⟨fun m Ψ => by rw [← vl_comp_uc]; exact vl_comp_mem_cocycles Ψ m, fun h => subset_span fun Ψ => by rw [vl_comp_uc]; exact h Ψ⟩
theorem vl_uc_apply (Ψ : ContinuousCharacterPoint p V) (y) : vl Ψ (uc p V y) = Ψ.1 y := rfl
theorem vl_bq_apply (Ψ : ContinuousCharacterPoint p V) {φ} (h : φ ∈ BoundedCharacterFunctions p V) : vl Ψ (bq h) = φ Ψ.1 := rfl
theorem vl_comp_uc_sub_one (Ψ : ContinuousCharacterPoint p V) : vl Ψ ∘ (⇑(uc p V) - 1) = fun u => Ψ.1 u - 1 := rfl
theorem th_vl_ne_zero {a : Br p V} (n : a ≠ 0) : HoldsOffThinSet fun ψ => ∀ c, vl ⟨ψ, c⟩ a ≠ 0 := Th_iff_exists_ne_zero_function.2 ⟨a, n, fun _ o _ => o⟩
theorem vs_mono₂ {A C J : Type} [CommRing A] [Field C] (e : A →+* C) {W W' : Submodule A (J → A)} (h : W ≤ W') : vs e W ≤ vs e W' := span_mono (Set.image_mono h)
theorem finite_of_le_of_isNoetherianRing {A N : Type} [CommRing A] [IsNoetherianRing A] [AddCommGroup N] [Module A N] {S T : Submodule A N} [Module.Finite A T] (h : S ≤ T) : Module.Finite A S := .of_injective _ (inclusion_injective h)
theorem finite_of_comp_eq_zero_imp {A I J : Type} [CommRing A] [IsNoetherianRing A] [Finite I] (x : I → J) {S : Submodule A (J → A)} (h : ∀ s ∈ S, s ∘ x = 0 → s = 0) : Module.Finite A S :=
  .of_injective (LinearMap.funLeft A A x ∘ₗ S.subtype) ((injective_iff_map_eq_zero _).2 fun s e => Subtype.ext (h _ s.2 e))
theorem sat_eq_top_of_not_continuous {ψ : Pt p V} (h : ¬ Continuous ψ) : sat M ψ = ⊤ := eq_top_iff.2 fun c _ => mem_sup_right (subset_span ⟨fun χ => if χ = ψ then c else 0,
  fun y => mem_boundedFunctions_congr (zero_mem _) fun χ k => by simp [show χ ≠ ψ by rintro rfl; exact h k], fun χ k => by simp [show χ ≠ ψ by rintro rfl; exact h k], Th_of_forall_continuous fun χ k => by simp [show χ ≠ ψ by rintro rfl; exact h k], by simp⟩)
theorem mem_pq_iff₂ {ψ : Pt p V} {W c} : c ∈ pq ψ W ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∀ v ∈ W, ∀ χ : Pt p V, χ * ψ = 1 → ∃ b, IsCupProductPrimitive₂ χ ψ v c b := by
  refine ⟨fun m => ?_, fun m => subset_span m⟩
  induction m using span_induction with
  | mem _ m => exact m
  | zero => exact ⟨zero_mem _, fun _ _ _ _ => ⟨0, continuous_const, by simp⟩⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, fun v m χ e => let ⟨s, k⟩ := a.2 v m χ e; let ⟨t, l⟩ := b.2 v m χ e; ⟨s + t, k.1.add l.1, fun x y => by simp only [Pi.add_apply, k.2, l.2]; ring⟩⟩
  | smul r _ _ a => exact ⟨smul_mem _ _ a.1, fun v m χ e => let ⟨s, k⟩ := a.2 v m χ e; ⟨r • s, k.1.const_smul _, fun x y => by simp only [Pi.smul_apply, k.2, smul_eq_mul]; ring⟩⟩
theorem pr_swap₃ {ψ χ : Pt p V} {v c b} (hv : v ∈ ContinuousTwistedCocycles ψ) (hc : c ∈ ContinuousTwistedCocycles χ) (h : IsCupProductPrimitive₂ ψ χ v c b) : IsCupProductPrimitive₂ χ ψ c v (v * c - b) :=
  ⟨((mem_Zc_iff_continuous_cocycle.1 hv).1.mul (mem_Zc_iff_continuous_cocycle.1 hc).1).sub h.1, fun x y => by simp only [Pi.sub_apply, Pi.mul_apply, h.2, (mem_Zc_iff_continuous_cocycle.1 hv).2, (mem_Zc_iff_continuous_cocycle.1 hc).2]; ring⟩
variable [IsDomain (Br p V)]
variable (M) in
def sc : Submodule (Br p V) (V → Br p V) := CocycleSectionsAlongFamily (uc p V) ⊓
  { carrier := {s | HoldsOffThinSet fun ψ => ∀ c, vl ⟨ψ, c⟩ ∘ s ∈ M ψ}
    add_mem' := fun a b => holdsOffThinSubset_mono (Th_and_of_isDomain a b) fun ψ _ _ h c => by convert add_mem (h.1 c) (h.2 c) using 1; ext; simp
    zero_mem' := Th_of_forall_continuous fun ψ _ c => by convert zero_mem (M ψ) using 1; ext; simp
    smul_mem' := fun a _ b => holdsOffThinSubset_mono b fun ψ _ _ h c => by convert smul_mem _ (vl ⟨ψ, c⟩ a) (h c) using 1; ext; simp }
theorem mem_sc_iff {s} : s ∈ sc M ↔ s ∈ CocycleSectionsAlongFamily (uc p V) ∧ HoldsOffThinSet fun ψ => ∀ c, vl ⟨ψ, c⟩ ∘ s ∈ M ψ := .rfl
theorem sc_le_zs : sc M ≤ CocycleSectionsAlongFamily (uc p V) := inf_le_left
theorem sat_eq_coboundaries_sup_vs (Ψ : ContinuousCharacterPoint p V) : sat M Ψ.1 = TwistedCoboundaries Ψ.1 ⊔ vs (vl Ψ) (sc M) := by
  rw [sat, vs]
  congr 2
  refine Set.ext fun c => ⟨fun ⟨s, a, b, d, e⟩ => ?_, ?_⟩
  · have k : ∀ Ψ : ContinuousCharacterPoint p V, (vl Ψ ∘ fun y => bq (a y)) = s Ψ.1 := fun _ => rfl
    exact ⟨fun y => bq (a y), mem_sc_iff.2 ⟨mem_zs_uc_iff.2 fun Ψ => by rw [k]; exact b _ Ψ.2, holdsOffThinSubset_mono d fun _ _ _ h _ => by rw [k]; exact h⟩, (k Ψ).trans e.symm⟩
  rintro ⟨s, a, rfl⟩
  obtain ⟨a, b⟩ := mem_sc_iff.1 a
  choose φ m k using fun y => exists_boundedFunction_eq_value (s y)
  have e : ∀ ψ c, (φ · ψ) = vl ⟨ψ, c⟩ ∘ s := fun ψ c => funext (k · ⟨ψ, c⟩)
  exact ⟨fun ψ y => φ y ψ, m, fun ψ c => by beta_reduce; rw [e ψ c]; exact mem_zs_uc_iff.1 a ⟨ψ, c⟩, holdsOffThinSubset_mono b fun ψ _ c h => by beta_reduce; rw [e ψ c]; exact h c, (e _ Ψ.2).symm⟩
theorem mem_sc_of_smul_mem {a : Br p V} {s} (m : s ∈ CocycleSectionsAlongFamily (uc p V)) (n : a ≠ 0) (h : a • s ∈ sc M) : s ∈ sc M :=
  mem_sc_iff.2 ⟨m, holdsOffThinSubset_mono (Th_and_of_isDomain (mem_sc_iff.1 h).2 (th_vl_ne_zero n)) fun ψ _ _ k c => (smul_mem_iff _ (k.2 c)).1 (by convert k.1 c using 1; ext; simp)⟩
theorem sat_le_sat_of_sc_le (h : sc M ≤ sc M') : sat M ≤ sat M' := fun ψ => by
  by_cases c : Continuous ψ
  · exact (sat_eq_coboundaries_sup_vs ⟨ψ, c⟩).trans_le ((sup_le_sup_left (vs_mono₂ _ h) _).trans_eq (sat_eq_coboundaries_sup_vs ⟨ψ, c⟩).symm)
  · exact le_top.trans_eq (sat_eq_top_of_not_continuous c).symm
theorem sat_le_sat_of_th_le (h : HoldsOffThinSet fun ψ => M ψ ≤ M' ψ) : sat M ≤ sat M' := sat_le_sat_of_sc_le fun _ m => mem_sc_iff.2 ⟨(mem_sc_iff.1 m).1, holdsOffThinSubset_mono (Th_and_of_isDomain (mem_sc_iff.1 m).2 h) fun _ _ _ k c => k.2 (k.1 c)⟩
variable (b : ∀ ψ : Pt p V, Continuous ψ → TwistedCoboundaries ψ ≤ M ψ)
include b
theorem uc_sub_one_mem_sc : ⇑(uc p V) - 1 ∈ sc M := mem_sc_iff.2 ⟨mem_zs_uc_iff.2 fun Ψ => by rw [vl_comp_uc_sub_one]; exact character_sub_one_mem_Zc Ψ.2, Th_of_forall_continuous fun ψ c _ => by rw [vl_comp_uc_sub_one]; exact b ψ c (subset_span rfl)⟩
theorem sat_eq_vs_sc (Ψ : ContinuousCharacterPoint p V) : sat M Ψ.1 = vs (vl Ψ) (sc M) := (sat_eq_coboundaries_sup_vs Ψ).trans (sup_eq_right.2 (span_le.2 (by rintro _ rfl; rw [← vl_comp_uc_sub_one]; exact comp_mem_valueSpan _ (uc_sub_one_mem_sc b))))
variable [IsNoetherianRing (Br p V)] [Module.Finite (Br p V) (CocycleSectionsAlongFamily (uc p V))]
omit b in
instance finiteness_statement : Module.Finite (Br p V) (sc M) := finite_of_le_of_isNoetherianRing (T := CocycleSectionsAlongFamily (uc p V)) inf_le_left
theorem holdsOffThinSet_saturation_le : HoldsOffThinSet fun ψ => sat M ψ ≤ M ψ := by
  obtain ⟨T, e⟩ := Module.Finite.iff_fg.1 (finiteness_statement (M := M))
  exact holdsOffThinSubset_mono (holdsOffThinSet_forall_finite T.finite_toSet fun s m => (mem_sc_iff.1 (e.le (subset_span m))).2) fun ψ _ c h => (sat_eq_vs_sc b ⟨ψ, c⟩).trans_le (by rw [← e, valueSpan_span]; exact span_le.2 (by rintro _ ⟨s, m, rfl⟩; exact h s m c))
theorem holdsOffThinSet_saturation_eq {W : Submodule (Br p V) (V → Br p V)} (w : W ≤ CocycleSectionsAlongFamily (uc p V)) (h : HoldsOffThinSet fun ψ => ∀ c, M ψ = TwistedCoboundaries ψ ⊔ vs (vl ⟨ψ, c⟩) W) : HoldsOffThinSet fun ψ => sat M ψ = M ψ := by
  have : W ≤ sc M := fun _ m => mem_sc_iff.2 ⟨w m, holdsOffThinSubset_mono h fun _ _ _ k c => by rw [k c]; exact mem_sup_right (comp_mem_valueSpan _ m)⟩
  refine holdsOffThinSubset_mono (Th_and_of_isDomain (holdsOffThinSet_saturation_le b) h) fun ψ _ c k => k.1.antisymm ?_
  rw [k.2 c, sat_eq_coboundaries_sup_vs ⟨ψ, c⟩]
  exact sup_le_sup_left (vs_mono₂ _ this) _
theorem sat_sat₂ : sat (sat M) = sat M := (sat_le_sat_of_th_le (holdsOffThinSet_saturation_le b)).antisymm (sat_le_sat_of_sc_le fun _ m => mem_sc_iff.2 ⟨(mem_sc_iff.1 m).1, Th_of_forall_continuous fun χ _ d => (sat_eq_vs_sc b ⟨χ, d⟩).ge (comp_mem_valueSpan _ m)⟩)
end ProPGrothendieck.VirtuallySolubleAction
