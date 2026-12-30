import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.HilbertNinetyDescent
import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.Part02
noncomputable section
open Classical
namespace PadicSections.G.Commutators₂
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences PadicSections.G.FiniteDifferences PadicSections.G.AugmentationDecomposition PadicSections.G.IntegralLogarithm PadicSections.G.AugmentationPowerNakayama PadicSections.G.VanishingOnGroup PadicSections.G.HilbertNinetyDescent PadicSections.G.GroupRingLogarithmPart02
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] {si : O ≃+* O} {Γ T : Type} [Group Γ] [Ring T] [Algebra O T] {m : Γ →* Tˣ} {n : ℕ} {σ : T →+ T}
  {γ : T → T ⧸ CommutatorSubmodule O T}
theorem mulL (hT : IsTruncatedGroupRing O m n) {k : ℕ} (t : T) {x : T} (hx : x ∈ AugmentationPower O m (k + 1)) : t * x ∈ AugmentationPower O m (k + 1) := by
  rw [← J_succ] at *; simpa using mul_mem_filtration_add (all_J hT t) hx
theorem mulR (hT : IsTruncatedGroupRing O m n) {k : ℕ} (t : T) {x : T} (hx : x ∈ AugmentationPower O m (k + 1)) : x * t ∈ AugmentationPower O m (k + 1) := by
  rw [← J_succ] at *; simpa using mul_mem_filtration_add hx (all_J hT t)
theorem inv1 (hT : IsTruncatedGroupRing O m n) {k : ℕ} {u : Tˣ} (hu : u.1 - 1 ∈ AugmentationPower O m (k + 1)) : (u⁻¹).1 - 1 ∈ AugmentationPower O m (k + 1) := by
  simpa [mul_sub] using neg_mem (mulL hT (u⁻¹).1 hu)
theorem cm_le (hT : IsTruncatedGroupRing O m n) : CommutatorSubmodule O T ≤ AugmentationPower O m 2 := by
  rw [CommutatorSubmodule, Submodule.span_le]
  rintro _ ⟨a, b, rfl⟩
  obtain ⟨a, rfl⟩ := surj hT a
  obtain ⟨b, rfl⟩ := surj hT b
  rw [SetLike.mem_coe]
  convert sub_mem (mulI (aug_mem m a) (aug_mem m b)) (mulI (aug_mem m b) (aug_mem m a)) using 1
  simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
theorem map_mul_sub_one_mem_augmentation_sq (g h : Γ) : (m (g * h) : T) - 1 - ((m g : T) - 1) - ((m h : T) - 1) ∈ AugmentationPower O m 2 := by
  convert mulI (gen O m g) (gen O m h) using 1
  simp only [map_mul, Units.val_mul]; noncomm_ring
variable [Algebra ℤ_[l] O]
theorem one_step (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hσ : IsSemilinearPowerMap m si 1 σ) {x z : T} (hx : x ∈ AugmentationPower O m 1) (h : x - σ x - (l : O) • z ∈ AugmentationPower O m 2) :
    ∃ (g : Γ) (t : T), x - ((m g : T) - 1) - (l : O) • t ∈ AugmentationPower O m 2 := by
  let W : AddSubgroup T :=
    { carrier := {x | ∃ (g : Γ) (t : T), x - ((m g : T) - 1) - (l : O) • t ∈ AugmentationPower O m 2}
      zero_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro a b ⟨g, t, e⟩ ⟨g', t', e'⟩
        exact ⟨g * g', t + t', by convert sub_mem (add_mem e e') (map_mul_sub_one_mem_augmentation_sq g g') using 1; module⟩
      neg_mem' := by
        rintro a ⟨g, t, e⟩
        exact ⟨g⁻¹, -t, by convert sub_mem (map_mul_sub_one_mem_augmentation_sq g g⁻¹) e using 1; rw [mul_inv_cancel, map_one, Units.val_one]; module⟩ }
  let B := AugmentationPower O m 2 ⊔ LinearMap.range (LinearMap.lsmul O T (l : O))
  have hl : ∀ x : T, (l : O) • x ∈ B := fun x => Submodule.mem_sup_right ⟨x, rfl⟩
  rw [AugmentationPower, pow_one, Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨a, rfl⟩ := hx
  refine desc hU σ _ (fix hσ) B ?_ hl W (fun g => ⟨g, 0, by simp⟩) ?_ a.support a ?_
  · intro x hx
    obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, LinearMap.lsmul_apply, hσ.smul hT, map_natCast]
    exact add_mem (Submodule.mem_sup_left (hσ.mem (by omega) ha)) (hl _)
  · intro x hx
    obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hx
    exact ⟨1, b, by simpa using ha⟩
  · have := add_mem (Submodule.mem_sup_left h : _ ∈ B) (hl z)
    rwa [sub_add_cancel] at this
theorem all_step (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hσ : IsSemilinearPowerMap m si 1 σ) (z : T) (c : ℕ) : ∀ x ∈ AugmentationPower O m 1, x - σ x - (l : O) ^ c • z ∈ AugmentationPower O m 2 →
    ∃ g : Γ, ∃ t ∈ AugmentationPower O m 1, x - ((m g : T) - 1) - (l : O) ^ c • t ∈ AugmentationPower O m 2 := by
  induction c with
  | zero => exact fun x hx _ => ⟨1, x, hx, by simp⟩
  | succ c ih =>
    intro x hx h
    obtain ⟨g, t, e⟩ := one_step hU hT hσ hx (z := (l : O) ^ c • z) (by rwa [smul_smul, ← pow_succ'])
    have ht : t ∈ AugmentationPower O m 1 := hT.2.2.2.2.2.1 _ _ _ (natCast_ne_zero_of_unramified hU) (by simpa using sub_mem (sub_mem hx (gen O m g)) (succ_le 0 e))
    have hg : σ ((m g : T) - 1) = (m g : T) - 1 := by simpa only [one_smul, map_one] using fix hσ 1 g
    obtain ⟨g', t', ht', e'⟩ := ih t ht (hT.2.2.2.2.2.1 _ _ _ (natCast_ne_zero_of_unramified hU) (by
      convert add_mem (sub_mem h e) (hσ.mem (by omega) e) using 1
      rw [map_sub, map_sub, hg, hσ.smul hT, map_natCast]; module))
    have h1 : ∀ N : ℕ, (m (g' ^ N) : T) - 1 - (N : O) • ((m g' : T) - 1) ∈ AugmentationPower O m 2 := fun N => by
      have := sup_le le_rfl (cm_le hT) (main (O := O) m g' [] N)
      rw [Nat.cast_smul_eq_nsmul]; simpa [w, D] using this
    refine ⟨g * g' ^ l, t', ht', ?_⟩
    convert sub_mem (sub_mem (add_mem e (Submodule.smul_mem _ (l : O) e')) (map_mul_sub_one_mem_augmentation_sq g (g' ^ l))) (h1 l) using 1
    module
theorem comm (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hγ : Gam O si l m γ) {k : ℕ} {s : T} (hs : s ∈ Submodule.span O {z | ∃ g, ∃ y ∈ AugmentationPower O m (k + 1), z = m g * y - y * m g}) :
    ∀ a : O, ∃ w ∈ commutator Tˣ, w.1 - 1 ∈ AugmentationPower O m (k + 2) ∧ γ w.1 = 0 ∧ w.1 - 1 - a • s ∈ AugmentationPower O m (k + 3) := by
  have h1 : ∀ {x}, x ∈ AugmentationPower O m (k + 2) → x ∈ AugmentationPower O m 1 := fun h => anti le_rfl (by omega) h
  induction hs using Submodule.span_induction with
  | zero => exact fun a => ⟨1, one_mem _, by simp, by simpa using g_gen hU hT hγ 1, by simp⟩
  | smul b s _ ih => intro a; rw [smul_smul]; exact ih _
  | add s s' _ _ ih ih' =>
    intro a
    obtain ⟨w, hw, e1, e2, e3⟩ := ih a
    obtain ⟨w', hw', e1', e2', e3'⟩ := ih' a
    refine ⟨w * w', mul_mem hw hw', ?_, ?_, ?_⟩
    · convert add_mem (mulL hT w.1 e1') e1 using 1; simp [mul_sub]
    · rw [Units.val_mul, g_mul hU hT hγ (h1 e1) (h1 e1'), e2, e2', add_zero]
    · convert add_mem (add_mem e3 e3') (mulI (j := 1) e1 (h1 e1')) using 1
      rw [Units.val_mul, smul_add]; noncomm_ring
  | mem s hs =>
    intro a
    obtain ⟨g, y, hy, rfl⟩ := hs
    replace hy := Submodule.smul_mem _ a hy
    rw [smul_sub, ← mul_smul_comm, ← smul_mul_assoc]
    generalize a • y = y at hy
    have hv : 1 + y - 1 ∈ AugmentationPower O m 1 := by simpa using anti le_rfl (by omega) hy
    obtain ⟨v, hv', -⟩ := unit_of hT hv
    obtain rfl : y = v.1 - 1 := by simp [hv']
    rw [← hv'] at hv
    have hc : (m g : T) * (v.1 - 1) - (v.1 - 1) * m g ∈ AugmentationPower O m (k + 2) := by
      convert sub_mem (anti (by omega) (by omega) (mulI (gen O m g) hy)) (mulI hy (gen O m g)) using 1; noncomm_ring
    have hvg := one_mul_mem hT hv (gen O m g)
    have e : (m g * v * (m g)⁻¹ * v⁻¹).1 - 1 = ((m g : T) * (v.1 - 1) - (v.1 - 1) * m g) * ((v * m g)⁻¹).1 := by
      simp [mul_sub, sub_mul, mul_assoc]
    have e1 := e ▸ mulR hT _ hc
    refine ⟨m g * v * (m g)⁻¹ * v⁻¹, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), e1, ?_, ?_⟩
    · have := g_mul hU hT hγ (h1 e1) hvg
      rw [show (m g * v * (m g)⁻¹ * v⁻¹).1 * (v.1 * m g) = m g * v.1 by simp [mul_assoc], g_mul hU hT hγ (gen O m g) hv, g_mul hU hT hγ hv (gen O m g), add_comm] at this
      simpa using this
    · rw [e, ← mul_sub_one]; exact mulI (j := 1) hc (inv1 hT (k := 0) (u := v * m g) hvg)
end PadicSections.G.Commutators₂
