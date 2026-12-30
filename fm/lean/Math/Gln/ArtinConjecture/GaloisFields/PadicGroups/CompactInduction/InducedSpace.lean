import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.MackeyVanishing
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a5_e1b
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem mem_levelSubgroup_of_inKm {ϖ : x.Kˣ} {m : ℕ} {X : IntegralLocalMatrix x n} {g : x.G n} (hg : InCongruenceSubgroup₂ ϖ m X g) :
    g ∈ (LevelCongruenceSet₂ ϖ m : Set (x.G n)) := ⟨X, hg⟩

theorem centreCompact_mul_mem {g k : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) (hk : k ∈ CenterMulIntegralPoints x n) : g * k ∈ CenterMulIntegralPoints x n :=
  mul_mem (s := ZKs x n) hg hk

theorem centreCompact_inv_mem {g : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) : g⁻¹ ∈ CenterMulIntegralPoints x n := inv_mem (s := ZKs x n) hg

def CompactInducedSubmodule (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : Submodule ℂ (x.G n → L.V) where
  carrier := cIndSet L
  zero_mem' := ⟨fun k _ g => (map_zero _).symm, ⟨∅, fun g hg => absurd rfl hg⟩, ⟨ϖ, 0, h, fun _ _ _ _ => rfl⟩⟩
  add_mem' := by
    rintro f₁ f₂ ⟨e₁, ⟨C₁, s₁⟩, ϖ₁, m₁, h₁, r₁⟩ ⟨e₂, ⟨C₂, s₂⟩, ϖ₂, m₂, h₂, r₂⟩
    refine ⟨fun k hk g => by simp [e₁ k hk, e₂ k hk], ⟨C₁ ∪ C₂, fun g hg => ?_⟩, ϖ₁, max m₁ m₂, h₁, fun X h' g hX => ?_⟩
    · by_cases h1 : f₁ g = 0
      · have h2 : f₂ g ≠ 0 := by intro h2; apply hg; simp [h1, h2]
        obtain ⟨c, hc, k, hk, rfl⟩ := s₂ g h2
        exact ⟨c, Finset.mem_union_right _ hc, k, hk, rfl⟩
      · obtain ⟨c, hc, k, hk, rfl⟩ := s₁ g h1
        exact ⟨c, Finset.mem_union_left _ hc, k, hk, rfl⟩
    · obtain ⟨Y₁, hY₁⟩ := levelCongruenceSet_subset h₁ h₁ (le_max_left m₁ m₂) (mem_levelSubgroup_of_inKm hX)
      obtain ⟨Y₂, hY₂⟩ := levelCongruenceSet_subset h₁ h₂ (le_max_right m₁ m₂) (mem_levelSubgroup_of_inKm hX)
      simp only [Pi.add_apply, r₁ Y₁ h' g hY₁, r₂ Y₂ h' g hY₂]
  smul_mem' := by
    rintro r f ⟨e₁, ⟨C₁, s₁⟩, ϖ₁, m₁, h₁, r₁⟩
    refine ⟨fun k hk g => by simp [e₁ k hk], ⟨C₁, fun g hg => s₁ g fun h0 => hg (by simp [h0])⟩, ϖ₁, m₁, h₁,
      fun X h' g hX => by simp [r₁ X h' g hX]⟩

theorem mem_CI (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {f : x.G n → L.V} : f ∈ CompactInducedSubmodule L h ↔ f ∈ cIndSet L := Iff.rfl

theorem translate_mem (L : Lam x n) (f : x.G n → L.V) (hf : f ∈ cIndSet L) (g : x.G n) :
    (fun y => f (y * g)) ∈ cIndSet L := by
  obtain ⟨e₁, ⟨C, s₁⟩, ϖ₁, m₁, h₁, r₁⟩ := hf
  obtain ⟨M, -, hM⟩ := conj_level h₁ g m₁
  refine ⟨fun k hk y => by simp only [mul_assoc, e₁ k hk], ⟨C.image (· * g⁻¹), fun y hy => ?_⟩, ϖ₁, M, h₁,
    fun X h' y hX => ?_⟩
  · obtain ⟨c, hc, k, hk, hyc⟩ := s₁ (y * g) hy
    refine ⟨c * g⁻¹, Finset.mem_image_of_mem _ hc, k, hk, ?_⟩
    rw [← mul_assoc, ← hyc]; group
  · obtain ⟨Y, hY⟩ := hM X h' hX
    dsimp only
    rw [show y * h' * g = (y * g) * (g⁻¹ * h' * g) by group, r₁ Y _ _ hY]

def pi (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : Representation ℂ (x.G n) (CompactInducedSubmodule L h) where
  toFun g :=
    { toFun := fun f => ⟨fun y => f.1 (y * g), translate_mem L f.1 f.2 g⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun y => ?_)
    simp
  map_mul' g g' := by
    refine LinearMap.ext fun f => Subtype.ext (funext fun y => ?_)
    simp [mul_assoc]

theorem pi_apply (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (g : x.G n) (f : CompactInducedSubmodule L h) (y : x.G n) :
    (pi L h g f).1 y = f.1 (y * g) := rfl

def CosetSupportedFunction (L : Lam x n) (a : L.V) : x.G n → L.V := fun g => if g ∈ CenterMulIntegralPoints x n then L.ρ g a else 0

theorem Fa_mem_cIndSet (L : Lam x n) (a : L.V) : CosetSupportedFunction L a ∈ cIndSet L := by
  obtain ⟨ϖL, mL, hL, rL⟩ := L.smooth
  refine ⟨fun k hk g => ?_, ⟨{1}, fun g hg => ?_⟩, ϖL, mL + 1, hL, fun X h' g hX => ?_⟩
  · unfold CosetSupportedFunction
    by_cases hg : g ∈ CenterMulIntegralPoints x n
    · rw [if_pos (centreCompact_mul_mem hk hg), if_pos hg, rho_mul L hk hg]
    · have : k * g ∉ CenterMulIntegralPoints x n := fun h2 => hg (by
        have := mul_mem (inv_mem (mem_centreCompactSubgroup_iff.2 hk)) (mem_centreCompactSubgroup_iff.2 h2 : k * g ∈ ZKs x n)
        rwa [← mul_assoc, inv_mul_cancel, one_mul] at this)
      rw [if_neg this, if_neg hg, map_zero]
  · unfold CosetSupportedFunction at hg
    by_cases hg' : g ∈ CenterMulIntegralPoints x n
    · exact ⟨1, Finset.mem_singleton_self _, g, hg', by rw [mul_one]⟩
    · exact absurd (if_neg hg') hg
  · have hz : h' ∈ CenterMulIntegralPoints x n := mem_ZK_of_inKm hL (by omega) hX
    have hid : L.ρ h' = LinearMap.id := rL _ h' (inKm_pow_smul_of_le hL (by omega : mL ≤ mL + 1) hX)
    unfold CosetSupportedFunction
    by_cases hg : g ∈ CenterMulIntegralPoints x n
    · rw [if_pos (centreCompact_mul_mem hg hz), if_pos hg, rho_mul L hg hz, hid,
        LinearMap.id_apply]
    · have : g * h' ∉ CenterMulIntegralPoints x n := fun h2 => hg (by
        have := mul_mem (mem_centreCompactSubgroup_iff.2 h2 : g * h' ∈ ZKs x n) (inv_mem (mem_centreCompactSubgroup_iff.2 hz))
        rwa [mul_assoc, mul_inv_cancel, mul_one] at this)
      rw [if_neg this, if_neg hg]

def CosetSupportedVector (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (a : L.V) : CompactInducedSubmodule L h := ⟨CosetSupportedFunction L a, Fa_mem_cIndSet L a⟩

theorem cosetSupportedVector_add (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (a b : L.V) : CosetSupportedVector L h (a + b) = CosetSupportedVector L h a + CosetSupportedVector L h b := by
  refine Subtype.ext (funext fun g => ?_)
  show CosetSupportedFunction L (a + b) g = CosetSupportedFunction L a g + CosetSupportedFunction L b g
  unfold CosetSupportedFunction; split_ifs <;> simp

theorem FI_map_smul (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) (r : ℂ) (a : L.V) : CosetSupportedVector L h (r • a) = r • CosetSupportedVector L h a := by
  refine Subtype.ext (funext fun g => ?_)
  show CosetSupportedFunction L (r • a) g = r • CosetSupportedFunction L a g
  unfold CosetSupportedFunction; split_ifs <;> simp

theorem FI_map_zero (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) : CosetSupportedVector L h 0 = 0 := by
  have := FI_map_smul L h 0 0; simpa using this

theorem FI_rho_eq_pi_FI (L : Lam x n) {ϖ : x.Kˣ} (h : RamanujanSelberg.Unif x.v ϖ) {k : x.G n} (hk : k ∈ CenterMulIntegralPoints x n) (a : L.V) :
    CosetSupportedVector L h (L.ρ k a) = pi L h k (CosetSupportedVector L h a) := by
  refine Subtype.ext (funext fun g => ?_)
  show CosetSupportedFunction L (L.ρ k a) g = CosetSupportedFunction L a (g * k)
  unfold CosetSupportedFunction
  by_cases hg : g ∈ CenterMulIntegralPoints x n
  · rw [if_pos hg, if_pos (centreCompact_mul_mem hg hk), rho_mul L hg hk]
  · have : g * k ∉ CenterMulIntegralPoints x n := fun h2 => hg (by
      have := mul_mem (mem_centreCompactSubgroup_iff.2 h2 : g * k ∈ ZKs x n) (inv_mem (mem_centreCompactSubgroup_iff.2 hk))
      rwa [mul_assoc, mul_inv_cancel, mul_one] at this)
    rw [if_neg hg, if_neg this]

end ArtinGaloisProofs.a5_e1b
