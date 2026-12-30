import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.Values
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.ValueProjection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.ValueSpan
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FoxVectors

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule TensorProduct Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
def symplecticRotation₂ {R : Type} [CommRing R] {h : ℕ} (ξ : Fin h ⊕ Fin h → R) : Fin h ⊕ Fin h → R := Sum.elim (fun i => -ξ (.inr i)) fun i => ξ (.inl i)
theorem rotation_dotProduct_eq_mu {R S : Type} [CommRing R] [CommRing S] {h : ℕ} (e : R →+* S) (ξ : Fin h ⊕ Fin h → R) (w) : e ∘ symplecticRotation₂ ξ ⬝ᵥ w = mu (e ∘ ξ) w := by
  simp [symplecticRotation₂, mu, dotProduct, neg_add_eq_sub]
variable {p : ℕ} [Fact p.Prime] {U R X : Type} [Group U] [TopologicalSpace U] [CommRing R] {h : ℕ} (ev : X → R →+* ℂ_[p]) (x : Fin h ⊕ Fin h → U) (ω : X → ContinuousCharacterPoint p U) (θ : U →* R) (Ψ₀ : X) (T : Submodule ℂ_[p] (U → ℂ_[p]))
theorem ringHom_comp_smul {C Y : Type} [CommRing C] (e : R →+* C) (f : R) (s : Y → R) : e ∘ (f • s) = e f • e ∘ s := funext fun _ => map_mul _ _ _
theorem ringHom_comp_add {C Y : Type} [CommRing C] (e : R →+* C) (s t : Y → R) : e ∘ (s + t) = e ∘ s + e ∘ t := funext fun _ => map_add _ _ _
theorem comp_dotProduct_comp_eq_map {C Y J : Type} [CommRing C] [Fintype J] (e : R →+* C) (l) (s : Y → R) {x : J → Y} : e ∘ l ⬝ᵥ (e ∘ s) ∘ x = e (l ⬝ᵥ s ∘ x) := (RingHom.map_dotProduct _ _ _).symm
def isCocycleFamily (s : U → R) : Prop := ∀ Ψ, ev Ψ ∘ s ∈ ContinuousTwistedCocycles (ω Ψ).1
def isCharacterFamily : Prop := (∀ Ψ y, ev Ψ (θ y) = (ω Ψ).1 y) ∧ (∀ f, ∃ g, ∀ Ψ, ev Ψ g = vl (ω Ψ) f) ∧ (∀ w, mu (θ ∘ x - 1) w = 0 ↔ ∃ s, isCocycleFamily ev ω s ∧ s ∘ x = w) ∧ ∀ Φ : ContinuousCharacterPoint p U, ∀ c ∈ ContinuousTwistedCocycles Φ.1, c ∘ x = 0 → c = 0
def cocycleFamiliesOver : Submodule R (U → R) where
  carrier := {s | isCocycleFamily ev ω s ∧ ev Ψ₀ ∘ s ∈ T}
  add_mem' := fun a b => ⟨fun Ψ => by rw [ringHom_comp_add]; exact add_mem (a.1 Ψ) (b.1 Ψ), by rw [ringHom_comp_add]; exact add_mem a.2 b.2⟩
  zero_mem' := ⟨fun Ψ => by simp, by simp⟩
  smul_mem' := fun _ _ a => ⟨fun Ψ => by rw [ringHom_comp_smul]; exact smul_mem _ _ (a.1 Ψ), by rw [ringHom_comp_smul]; exact smul_mem _ _ a.2⟩
def annihilatingForms : Submodule R (Fin h ⊕ Fin h → R) where
  carrier := {l | ∀ c ∈ T, ev Ψ₀ ∘ l ⬝ᵥ c ∘ x = 0}
  add_mem' := fun a b c m => by rw [ringHom_comp_add, add_dotProduct, a c m, b c m, add_zero]
  zero_mem' := fun c _ => by simp [dotProduct]
  smul_mem' := fun r l a c m => by rw [ringHom_comp_smul, smul_dotProduct, a c m, smul_zero]
variable {ev x ω θ Ψ₀ T} {M : Fa p U}
omit [Group U] [TopologicalSpace U] in
theorem annihilatingForms_saturated (i₀ : Function.Injective (ev Ψ₀)) {f : R} (n : f ≠ 0) (s : annihilatingForms ev x Ψ₀ T) (w) (o : (annihilatingForms ev x Ψ₀ T).subtype s = f • w) : ∃ t, s = f • t :=
  ⟨⟨w, fun c m => by simpa [show s.1 = f • w from o, ringHom_comp_smul, (map_ne_zero_iff _ i₀).2 n] using s.2 c m⟩, Subtype.ext o⟩
theorem coboundaries_le_cocycles_val (Φ : ContinuousCharacterPoint p U) : TwistedCoboundaries Φ.1 ≤ ContinuousTwistedCocycles Φ.1 := span_le.2 (by rintro _ rfl; exact mem_continuousTwistedCocycles_iff₂.2 ⟨Φ.2.sub continuous_const, fun a b => by simp [mul_sub]⟩)
theorem le_span_cocycleFamily_values_of_sat (e : ∀ Ψ y, ev Ψ (θ y) = (ω Ψ).1 y) (pb : ∀ f, ∃ g, ∀ Ψ, ev Ψ g = vl (ω Ψ) f) (sM : sat M = M) (Ψ) :
    M (ω Ψ).1 ≤ span _ ((ev Ψ ∘ ·) '' {s | isCocycleFamily ev ω s ∧ ∀ Ψ', ev Ψ' ∘ s ∈ M (ω Ψ').1}) := by
  have b : ∀ Ψ, ev Ψ ∘ (⇑θ - 1) = ⇑(ω Ψ).1 - 1 := fun Ψ => funext fun y => by simp [e]
  refine (congrFun sM _).ge.trans (sup_le (span_le.2 ?_) (span_mono ?_))
  · rintro _ rfl
    exact subset_span ⟨⇑θ - 1, ⟨fun Ψ => b Ψ ▸ coboundaries_le_cocycles_val _ (sub_one_mem_coboundaries _), fun Ψ => b Ψ ▸ (congrFun sM _).le (mem_sup_left (sub_one_mem_coboundaries _))⟩, b Ψ⟩
  rintro _ ⟨s, s1, s2, s3, rfl⟩
  choose t ht using fun y => pb (bq (s1 y))
  replace ht : ∀ Ψ, ev Ψ ∘ t = s (ω Ψ).1 := fun Ψ => funext fun y => ht y Ψ
  exact ⟨t, ⟨fun Ψ => ht Ψ ▸ s2 _ (ω Ψ).2, fun Ψ => ht Ψ ▸ (congrFun sM _).le (mem_sup_right (subset_span ⟨s, s1, s2, s3, rfl⟩))⟩, ht Ψ⟩
omit [Group U] [TopologicalSpace U] in
theorem dotProduct_comp_eq_zero_of_mem_span {l : Fin h ⊕ Fin h → ℂ_[p]} {S : Set (U → ℂ_[p])} (a : ∀ c ∈ S, l ⬝ᵥ c ∘ x = 0) : ∀ c ∈ span ℂ_[p] S, l ⬝ᵥ c ∘ x = 0 := fun _ m =>
  (span_le (p := LinearMap.ker (dotProductBilin ℂ_[p] ℂ_[p] l ∘ₗ LinearMap.funLeft _ _ x))).2 a m
variable (F : isCharacterFamily ev x ω θ) (i₀ : Function.Injective (ev Ψ₀))
include F i₀
theorem funLeft_comp_subtype_injective : Function.Injective (LinearMap.funLeft R R x ∘ₗ (cocycleFamiliesOver ev ω Ψ₀ T).subtype) := (injective_iff_map_eq_zero _).2 fun s o => Subtype.ext (funext fun y => i₀
  ((congrFun (F.2.2.2 _ _ (s.2.1 Ψ₀) (funext fun j => (congrArg (ev Ψ₀) (congrFun o j)).trans (map_zero _))) y).trans (map_zero _).symm))
theorem cocycleFamiliesOver_saturated [IsDomain R] {f : R} (n : f ≠ 0) (s : cocycleFamiliesOver ev ω Ψ₀ T) (w) (o : (LinearMap.funLeft R R x ∘ₗ (cocycleFamiliesOver ev ω Ψ₀ T).subtype) s = f • w) : ∃ t, s = f • t := by
  have := (F.2.2.1 _).2 ⟨s, s.2.1, o⟩
  rw [← koszulMap_eq_mu, map_smul] at this
  obtain ⟨t, m, rfl⟩ := (F.2.2.1 w).1 ((mul_eq_zero.1 this).resolve_left n)
  have q : s.1 = f • t := congrArg Subtype.val (funLeft_comp_subtype_injective (T := ⊤) F i₀ (a₁ := ⟨s, ⟨s.2.1, trivial⟩⟩) (a₂ := ⟨f • t, smul_mem _ f ⟨m, trivial⟩⟩) (by exact o))
  refine ⟨⟨t, ⟨m, (smul_mem_iff _ ((map_ne_zero_iff _ i₀).2 n)).1 ?_⟩⟩, Subtype.ext q⟩
  rw [← ringHom_comp_smul, ← q]; exact s.2.2
variable (sM : sat M = M) {Ψ : X} (i : Function.Injective (vl (ω Ψ)))
include sM i
theorem mem_iff_forall_annihilatingForms {c} (m : c ∈ ContinuousTwistedCocycles (ω Ψ).1) : c ∈ M (ω Ψ).1 ↔ ∀ l ∈ annihilatingForms ev x Ψ₀ (M (ω Ψ₀).1), ev Ψ ∘ l ⬝ᵥ c ∘ x = 0 := by
  refine ⟨fun a l b => dotProduct_comp_eq_zero_of_mem_span ?_ c (le_span_cocycleFamily_values_of_sat F.1 F.2.1 sM Ψ a), fun a => ?_⟩
  · rintro _ ⟨s, o, rfl⟩
    rw [comp_dotProduct_comp_eq_map, (map_eq_zero_iff _ i₀).1 ((comp_dotProduct_comp_eq_map _ _ _).symm.trans (b _ (o.2 Ψ₀))), map_zero]
  have e : ∀ (Φ : ContinuousCharacterPoint p U) y, vl Φ (uc p U y) = (id Φ).1 y := fun _ _ => rfl
  obtain ⟨n, m', L, d, d0, b, t⟩ := exists_generators_up_to_denominator (vl (ω Ψ)) ((· ∘ x) '' {s | isCocycleFamily vl id s ∧ ∀ Φ, vl Φ ∘ s ∈ M (id Φ).1})
  choose s s1 s2 using b
  have q : ∀ j (Φ : ContinuousCharacterPoint p U) w, vl Φ ∘ (Pi.single j d - ∑ k, m' k j • L k) ⬝ᵥ w = vl Φ d * w j - ∑ k, (vl Φ ∘ L k ⬝ᵥ w) * vl Φ (m' k j) := fun j Φ w => by
    rw [show vl Φ ∘ (Pi.single j d - ∑ k, m' k j • L k) = Pi.single j (vl Φ d) - ∑ k, vl Φ (m' k j) • vl Φ ∘ L k from funext fun z => by simp [Pi.single_apply, apply_ite (vl Φ)]]
    simp [sum_dotProduct, mul_comm]
  have z : (vl (ω Ψ) d • c - ∑ k, (vl (ω Ψ) ∘ L k ⬝ᵥ c ∘ x) • vl (ω Ψ) ∘ s k) ∘ x = 0 := funext fun j => by
    choose l hl using fun z => F.2.1 ((Pi.single j d - ∑ k, m' k j • L k :) z)
    replace hl : ∀ Ψ, ev Ψ ∘ l = vl (ω Ψ) ∘ (Pi.single j d - ∑ k, m' k j • L k) := fun Ψ => funext fun z => hl z Ψ
    have := a l fun c o => dotProduct_comp_eq_zero_of_mem_span (by
      rintro _ ⟨u, o, rfl⟩
      have := congrArg (vl (ω Ψ₀)) ((map_eq_zero_iff _ i).1 (t _ ⟨u, o, rfl⟩ j))
      rw [hl, q]
      simpa only [map_sub, map_mul, map_sum, map_zero, comp_dotProduct_comp_eq_map, Function.comp_apply] using this) c (le_span_cocycleFamily_values_of_sat e (fun f => ⟨f, fun _ => rfl⟩) sM (ω Ψ₀) o)
    rw [hl, q] at this
    simpa [← s2] using this
  rw [← smul_mem_iff _ d0, sub_eq_zero.1 (F.2.2.2 _ _ (sub_mem (smul_mem _ _ m) (sum_mem fun k _ => smul_mem _ _ ((s1 k).1 _))) z)]
  exact sum_mem fun k _ => smul_mem _ _ ((s1 k).2 _)
theorem eq_span_range_cocycleFamiliesOver : M (ω Ψ).1 = span _ (Set.range fun s : cocycleFamiliesOver ev ω Ψ₀ (M (ω Ψ₀).1) => ev Ψ ∘ s.1) := le_antisymm ((le_span_cocycleFamily_values_of_sat F.1 F.2.1 sM Ψ).trans (span_mono (by
    rintro _ ⟨s, o, rfl⟩; exact ⟨⟨s, ⟨o.1, o.2 _⟩⟩, rfl⟩))) (span_le.2 (by
  rintro _ ⟨s, rfl⟩
  exact (mem_iff_forall_annihilatingForms F i₀ sM i (s.2.1 Ψ)).2 fun l b => by rw [comp_dotProduct_comp_eq_map, (map_eq_zero_iff _ i₀).1 ((comp_dotProduct_comp_eq_map _ _ _).symm.trans (b _ s.2.2)), map_zero]))
end ProPGrothendieck.VirtuallySolubleAction
