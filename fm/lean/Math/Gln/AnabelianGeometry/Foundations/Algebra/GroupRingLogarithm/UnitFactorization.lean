import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingLogarithm.Commutators
noncomputable section
open Classical
namespace PadicSections.G.UnitFactorization
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences PadicSections.G.AugmentationDecomposition PadicSections.G.AugmentationPowerNakayama PadicSections.G.VanishingOnGroup PadicSections.G.Commutators₂
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O] {si : O ≃+* O} {Γ T : Type} [Group Γ] [Ring T] [Algebra O T] {m : Γ →* Tˣ} {n : ℕ}
  {γ : T → T ⧸ CommutatorSubmodule O T}
theorem peel (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hγ : Gam O si l m γ) (c : ℕ) : ∃ e, ∀ (k : ℕ) (u w : Tˣ) (x : T), w.1 - 1 ∈ AugmentationPower O m (k + 1) → x ∈ AugmentationPower O m 1 → γ w.1 = 0 →
    u.1 - 1 - (w.1 - 1) - (l : O) ^ (e + c) • x ∈ AugmentationPower O m (k + 2) → (∃ z, γ u.1 = (l : O) ^ (e + c) • z) →
    ∃ u' : Tˣ, u'.1 - 1 ∈ AugmentationPower O m (k + 2) ∧ (∃ z, γ u'.1 = (l : O) ^ c • z) ∧ u.1 = w.1 * u'.1 * (1 + (l : O) ^ (e + c) • x) := by
  obtain ⟨e, he⟩ := g_dvd hU hT hγ
  refine ⟨e, fun k u w x hw hx h0 h ⟨z, hz⟩ => ?_⟩
  obtain ⟨z', hz'⟩ := he c x hx
  have hv : 1 + (l : O) ^ (e + c) • x - 1 ∈ AugmentationPower O m 1 := by simpa using Submodule.smul_mem _ _ hx
  obtain ⟨v, hv', -⟩ := unit_of hT hv
  rw [show (l : O) ^ (e + c) • x = v.1 - 1 by simp [hv']] at h
  rw [← hv'] at hv hz' ⊢
  have h1 : (w⁻¹ * u * v⁻¹).1 - 1 ∈ AugmentationPower O m (k + 2) := by
    have : u.1 - w.1 * v.1 ∈ AugmentationPower O m (k + 2) := by convert sub_mem h (mulI (j := 1) hw hv) using 1; noncomm_ring
    simpa [mul_sub, sub_mul] using mulR hT (v⁻¹).1 (mulL hT (w⁻¹).1 this)
  have h2 : u.1 = w.1 * (w⁻¹ * u * v⁻¹).1 * v.1 := by simp [mul_assoc]
  have hw1 := anti le_rfl (by omega) hw
  have h3 := anti le_rfl (by omega) h1
  refine ⟨_, h1, ⟨(l : O) ^ e • z - z', ?_⟩, h2⟩
  rw [h2, g_mul hU hT hγ (one_mul_mem hT hw1 h3) hv, g_mul hU hT hγ hw1 h3, h0, hz'] at hz
  linear_combination (norm := module) hz
theorem merge (a : O) (c d : ℕ) (x y : T) : ∃ z, (1 + a ^ c • x) * (1 + a ^ (d + c) • y) = 1 + a ^ c • z :=
  ⟨x + a ^ d • y + a ^ (d + c) • (x * y), by simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module⟩
theorem down (hU : IsUnramifiedWithFrobenius l O si) (hT : IsTruncatedGroupRing O m n) (hγ : Gam O si l m γ) (c j : ℕ) : ∀ k, n ≤ k + j → ∃ d, ∀ u : Tˣ, u.1 - 1 ∈ AugmentationPower O m (k + 2) → (∃ z, γ u.1 = (l : O) ^ (d + c) • z) →
    ∃ (w : Tˣ) (x : T), w ∈ commutator Tˣ ∧ w.1 - 1 ∈ AugmentationPower O m 2 ∧ u.1 = w * (1 + (l : O) ^ c • x) := by
  induction j with
  | zero =>
    refine fun k hk => ⟨0, fun u hu _ => ⟨1, 0, one_mem _, by simp, ?_⟩⟩
    rw [ik_eq_bot_of_le (ik_eq_bot_of_tg hT) (by omega)] at hu
    simpa [sub_eq_zero] using hu
  | succ j ih =>
    intro k hk
    obtain ⟨d, hd⟩ := ih (k + 1) (by omega)
    obtain ⟨e, he⟩ := peel hU hT hγ (d + c)
    refine ⟨e + d, fun u hu ⟨z, hz⟩ => ?_⟩
    rw [add_assoc] at hz
    obtain ⟨x, hx, h1⟩ := ((g2_holds₂ l O si hU Γ T m n hT γ hγ).2 (k + 2) (by omega)).2 (e + (d + c)) _ hu ⟨z, by simp [hz]⟩
    obtain ⟨a, ha, s, hs, h2⟩ := Submodule.mem_sup.1 (hT.2.2.2.2.2.2.1 (k + 1) ⟨sub_mem hu (Submodule.smul_mem _ _ hx), h1⟩)
    obtain ⟨w, hw, e1, e2, e3⟩ := comm hU hT hγ hs 1
    obtain ⟨u', f1, f2, f3⟩ := he (k + 1) u w x e1 (anti le_rfl (by omega) hx) e2 (by
      convert sub_mem ha e3 using 1; rw [sub_right_comm, ← h2, one_smul]; abel) ⟨z, hz⟩
    obtain ⟨w', x', hw', g1, g2⟩ := hd u' f1 f2
    obtain ⟨y, hy⟩ := merge (l : O) c (e + d) x' x
    refine ⟨w * w', y, mul_mem hw hw', ?_, ?_⟩
    · convert add_mem (mulL hT w.1 g1) (anti (by omega) (by omega) e1) using 1; simp [mul_sub]
    · rw [f3, g2, ← hy, add_assoc e]; simp only [Units.val_mul, mul_assoc]
end PadicSections.G.UnitFactorization
namespace PadicSections.G
open PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.IteratedDifferences PadicSections.G.AugmentationDecomposition PadicSections.G.AugmentationPowerNakayama PadicSections.G.VanishingOnGroup PadicSections.G.HilbertNinetyDescent PadicSections.G.Commutators₂ PadicSections.G.GroupRingLogarithmPart02 PadicSections.G.UnitFactorization
theorem g3_holds₂ : PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius.G3 := by
  intro l _ O _ _ si hU Γ T _ _ _ m n hT γ hγ
  obtain ⟨σ, hσ⟩ := exists_semilinearPowerMap hT si 1
  refine ⟨fun a y ha hy => ?_, fun c => ?_⟩
  · have : ∀ k, ∃ v, v - 1 ∈ AugmentationPower O m 1 ∧ γ v - (CommutatorSubmodule O T).mkQ y ∈ (AugmentationPower O m (k + 2)).map (CommutatorSubmodule O T).mkQ := by
      intro k
      induction k with
      | zero =>
        choose b hb using fun g => h90 hU (ha g)
        have hx : ∑ g ∈ a.support, b g • ((m g : T) - 1) ∈ AugmentationPower O m 1 := sum_mem fun g _ => Submodule.smul_mem _ _ (gen O m g)
        have h1 := first hU hT hσ hγ hx
        refine ⟨1 + ∑ g ∈ a.support, b g • ((m g : T) - 1), by simpa using hx, ?_⟩
        simp only [map_sum σ, fix hσ, ← Finset.sum_sub_distrib, ← sub_smul, hb] at h1
        convert sub_mem h1 (Submodule.mem_map_of_mem hy) using 1
        rw [map_sub, Finsupp.sum, sub_sub, add_sub_cancel]
      | succ k ih =>
        obtain ⟨v, hv, t, ht, e⟩ := ih
        obtain ⟨x, hx, e'⟩ := ((g2_holds₂ l O si hU Γ T m n hT γ hγ).2 (k + 2) (by omega)).1 _ (neg_mem ht)
        have h1 : 1 + x - 1 ∈ AugmentationPower O m 1 := by simpa using anti le_rfl (by omega) hx
        refine ⟨_, one_mul_mem hT hv h1, ?_⟩
        convert e' using 1
        rw [g_mul hU hT hγ hv h1, map_neg, e]; abel
    obtain ⟨v, hv, e⟩ := this n
    rw [ik_eq_bot_of_le (ik_eq_bot_of_tg hT) (by omega), Submodule.map_bot, Submodule.mem_bot, sub_eq_zero] at e
    exact ⟨v, hv, e⟩
  · obtain ⟨d, hd⟩ := down hU hT hγ c n 0 (by omega)
    obtain ⟨e, he⟩ := peel hU hT hγ (d + c)
    refine ⟨e + (d + c), fun u hu ⟨z, hz⟩ => ?_⟩
    have h1 := neg_mem (first hU hT hσ hγ hu)
    obtain ⟨z, rfl⟩ := (CommutatorSubmodule O T).mkQ_surjective z
    rw [add_sub_cancel, hz, neg_sub, ← map_smul, ← map_sub, mem_map] at h1
    obtain ⟨g, t, ht, h2⟩ := all_step hU hT hσ z _ _ hu (sup_le le_rfl (cm_le hT) h1)
    obtain ⟨u', f1, f2, f3⟩ := he 0 u (m g) t (gen O m g) ht (g_gen hU hT hγ g) h2 ⟨_, hz⟩
    obtain ⟨w, x, hw, g1, g2⟩ := hd u' f1 f2
    obtain ⟨y, hy⟩ := merge (l : O) c (e + d) x t
    exact ⟨g, w, y, hw, g1, by rw [f3, g2, ← hy, add_assoc e]; simp only [mul_assoc]⟩
end PadicSections.G
