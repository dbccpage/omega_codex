import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.RestrictionKernel.BorderedSystem

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Module Submodule Matrix
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
theorem k0_id {C J : Type} [CommRing C] [Fintype J] (K : Matrix J J C) (w m' a r : J → C) (t u : C) (o : J) (E : ∀ i, ∑ j, K i j * w j + t * m' i + u * (if i = o then 1 else 0) = r i) (hm : ∑ i, m' i * a i = 0) :
    ∑ i, ∑ j, K i j * a i * w j = ∑ i, r i * a i - u * a o := by
  have : ∀ i, ∑ j, K i j * a i * w j = r i * a i - t * (m' i * a i) - u * (if i = o then a i else 0) := fun i => by
    rw [← E i, add_mul, add_mul, Finset.sum_mul]
    split_ifs <;> simp only [mul_one, mul_zero, zero_mul, add_zero, sub_zero] <;> rw [Finset.sum_congr rfl fun j _ => show K i j * a i * w j = K i j * w j * a i by ring] <;> ring
  simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, hm, mul_zero, sub_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
variable {p : ℕ} [Fact p.Prime] {V : Type} [Group V] [TopologicalSpace V] {D : Set V}
variable (D) in
def cocyclesBoundaryOn : Fa p V := fun ψ => .span _ {c | c ∈ ContinuousTwistedCocycles ψ ∧ ∃ s, ∀ y, y ∈ D → c y = s * (ψ y - 1)}
theorem k0_m {ψ : Pt p V} {c} : c ∈ cocyclesBoundaryOn D ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∃ s, ∀ y, y ∈ D → c y = s * (ψ y - 1) := by
  refine ⟨fun h => ?_, fun h => subset_span h⟩
  induction h using span_induction with
  | mem _ h => exact h
  | zero => exact ⟨zero_mem _, 0, by simp⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, a.2.choose + b.2.choose, fun y m => by simp [a.2.choose_spec y m, b.2.choose_spec y m, add_mul]⟩
  | smul r _ _ a => exact ⟨smul_mem _ r a.1, r * a.2.choose, fun y m => by simp [a.2.choose_spec y m, mul_assoc]⟩
theorem k0_b (ψ : Pt p V) (c : Continuous ψ) : TwistedCoboundaries ψ ≤ cocyclesBoundaryOn D ψ := span_le.2 (by rintro _ rfl; exact k0_m.2 ⟨character_sub_one_mem_Zc c, 1, by simp⟩)
theorem k0_z {ψ : Pt p V} {g : ℂ_[p]} {z : V} (g0 : g ≠ 0) (h : (z ∈ D ∧ g = ψ z - 1) ∨ (g = 1 ∧ ∀ a ∈ D, ψ a = 1)) {c} : c ∈ cocyclesBoundaryOn D ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∀ a ∈ D, g * c a - (ψ a - 1) * c z = 0 := by
  refine k0_m.trans (and_congr_right fun _ => ⟨fun ⟨s, k⟩ a m => ?_, fun k => ?_⟩)
  · obtain ⟨hz, rfl⟩ | ⟨rfl, t⟩ := h
    · rw [k a m, k z hz]; ring
    · rw [k a m, t a m]; simp
  · obtain ⟨hz, rfl⟩ | ⟨rfl, t⟩ := h
    · exact ⟨c z / (ψ z - 1), fun a m => by have := k a m; field_simp; linear_combination this⟩
    · exact ⟨0, fun a m => by have := k a m; rw [t a m] at this; simpa using this⟩
variable [IsDomain (Br p V)]
theorem k0_v0 {g : Br p V} (t : HoldsOffThinSet fun ψ => ∀ c, vl ⟨ψ, c⟩ g = 0) : g = 0 := by
  obtain ⟨f, f0, h⟩ := Th_iff_exists_ne_zero_function.1 t
  exact (mul_eq_zero.1 (show f * g = 0 from boundedFunctionRing_ext fun Ψ => by by_cases o : vl Ψ f = 0 <;> simp [o, h Ψ _ Ψ.2])).resolve_left f0
theorem k0_sc {s} (m : s ∈ sc (cocyclesBoundaryOn (p := p) D)) {a b} (ha : a ∈ D) (hb : b ∈ D) : (uc p V b - 1) * s a - (uc p V a - 1) * s b = 0 :=
  k0_v0 (holdsOffThinSubset_mono (mem_sc_iff.1 m).2 fun ψ _ _ k c => by
    obtain ⟨-, r, e⟩ := k0_m.1 (k c)
    rw [map_sub, map_mul, map_mul, map_sub, map_sub, map_one, vl_uc_apply, vl_uc_apply, show vl _ (s a) = _ from e a ha, show vl _ (s b) = _ from e b hb]; ring)
theorem k0_le {Ψ : ContinuousCharacterPoint p V} {z} (hz : z ∈ D) (n : Ψ.1 z ≠ 1) : sat (cocyclesBoundaryOn D) Ψ.1 ≤ cocyclesBoundaryOn D Ψ.1 := by
  rw [sat_eq_vs_sc k0_b Ψ]
  refine span_le.2 ?_
  rintro _ ⟨s, m, rfl⟩
  exact (k0_z (sub_ne_zero.2 n) (.inl ⟨hz, rfl⟩)).2 ⟨mem_zs_uc_iff.1 (mem_sc_iff.1 m).1 Ψ, fun a ha => by simpa [vl_uc_apply] using congrArg (vl Ψ) (k0_sc m ha hz)⟩
variable [IsNoetherianRing (Br p V)] [Module.Finite (Br p V) (CocycleSectionsAlongFamily (uc p V))] (n1 : HoldsOffThinSet fun ψ : Pt p V => ∀ c, ContinuousTwistedCocycles ψ = vs (vl ⟨ψ, c⟩) (CocycleSectionsAlongFamily (uc p V)))
include n1
theorem k0_t1 {g : Br p V} {z : V} (g0 : g ≠ 0) (h : ∀ Ψ : ContinuousCharacterPoint p V, vl Ψ g ≠ 0 → (z ∈ D ∧ vl Ψ g = Ψ.1 z - 1) ∨ (vl Ψ g = 1 ∧ ∀ a ∈ D, Ψ.1 a = 1)) : HoldsOffThinSet fun ψ => sat (cocyclesBoundaryOn (p := p) D) ψ = cocyclesBoundaryOn D ψ := by
  let T : (V → Br p V) →ₗ[Br p V] (D → Br p V) := LinearMap.pi fun a => g • LinearMap.proj a.1 - (uc p V a.1 - 1) • LinearMap.proj z
  obtain ⟨d, d0, k⟩ := valueSpan_inf_ker_off_hypersurface (C := ℂ_[p]) (CocycleSectionsAlongFamily (uc p V)) T
  refine holdsOffThinSet_saturation_eq k0_b (W := CocycleSectionsAlongFamily (uc p V) ⊓ LinearMap.ker T) inf_le_left (holdsOffThinSubset_mono (Th_and_of_isDomain n1 (Th_and_of_isDomain (th_vl_ne_zero d0) (th_vl_ne_zero g0))) fun ψ _ _ o c => ?_)
  rw [k _ (o.2.1 c) (LinearMap.pi fun a => vl ⟨ψ, c⟩ g • LinearMap.proj a.1 - (ψ a.1 - 1) • LinearMap.proj z) (fun s _ => funext fun a => by simp [T, vl_uc_apply]), ← o.1 c]
  refine (sup_eq_right.2 (k0_b ψ c)).symm.trans (congrArg _ (Submodule.ext fun t => ?_))
  rw [k0_z (o.2.2 c) (h ⟨ψ, c⟩ (o.2.2 c))]
  exact and_congr_right fun _ => ⟨fun l => funext fun a => by simpa using l a.1 a.2, fun l a m => by simpa using congrFun l ⟨a, m⟩⟩
theorem k0_th : HoldsOffThinSet fun ψ => sat (cocyclesBoundaryOn (p := p) D) ψ = cocyclesBoundaryOn D ψ := by
  by_cases e : ∃ z ∈ D, uc p V z ≠ 1
  · obtain ⟨z, hz, n⟩ := e
    exact k0_t1 n1 (g := uc p V z - 1) (sub_ne_zero.2 n) fun Ψ _ => .inl ⟨hz, rfl⟩
  · push Not at e
    exact k0_t1 n1 (g := 1) (z := 1) one_ne_zero fun Ψ _ => .inr ⟨map_one _, fun a m => (vl_uc_apply Ψ a).symm.trans (by rw [e a m, map_one])⟩
end ProPGrothendieck.SO.U
