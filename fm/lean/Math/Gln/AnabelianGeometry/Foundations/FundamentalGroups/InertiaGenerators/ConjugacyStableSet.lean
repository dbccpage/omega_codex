import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.CyclicClosure

noncomputable section

namespace PadicSections
namespace G
namespace ConjugacyStableCyclicCoset

open CyclicSubgroupClosure

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def conjugateCosetSet (c : G) (N : ℕ) (v : ℤ) : Set G := {g | ∃ f : G, ∃ z ∈ zc (c ^ N), g = f * (c ^ v * z) * f⁻¹}

theorem conj_mem_kset (c : G) (N : ℕ) (v : ℤ) (h : G) {g : G} (hg : g ∈ conjugateCosetSet c N v) :
    h * g * h⁻¹ ∈ conjugateCosetSet c N v := by
  obtain ⟨f, z, hz, rfl⟩ := hg
  exact ⟨h * f, z, hz, by group⟩

theorem conjugateCosetSet_subset {c : G} {N : ℕ} {u v : ℤ} (h : c ^ (u - v) ∈ zc (c ^ N)) : conjugateCosetSet c N u ⊆ conjugateCosetSet c N v := by
  rintro _ ⟨f, z, hz, rfl⟩
  refine ⟨f, c ^ (u - v) * z, (zc (c ^ N)).mul_mem h hz, ?_⟩
  congr 2
  rw [← mul_assoc, ← zpow_add]; congr 2; ring

theorem kset_eq_of_zpow_sub_mem_zc {c : G} {N : ℕ} {u v : ℤ} (h : c ^ (u - v) ∈ zc (c ^ N)) : conjugateCosetSet c N u = conjugateCosetSet c N v := by
  refine le_antisymm (conjugateCosetSet_subset h) (conjugateCosetSet_subset ?_)
  rw [show v - u = -(u - v) by ring, zpow_neg]; exact (zc (c ^ N)).inv_mem h

theorem zpow_N_mem (c : G) (N : ℕ) (k : ℤ) : c ^ ((N : ℤ) * k) ∈ zc (c ^ N) := by
  rw [zpow_mul, zpow_natCast]; exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ _)

theorem conjugateCosetSet_eq_of_dvd {c : G} {N : ℕ} {u v : ℤ} (h : (N : ℤ) ∣ u - v) : conjugateCosetSet c N u = conjugateCosetSet c N v := by
  obtain ⟨k, hk⟩ := h
  exact kset_eq_of_zpow_sub_mem_zc (by rw [hk]; exact zpow_N_mem c N k)

theorem character_apply_of_mem_kset {N : ℕ} (ch : G →* Multiplicative (ZMod N)) (hch : IsClosed (ch.ker : Set G))
    {c : G} {v : ℤ} {g : G} (hg : g ∈ conjugateCosetSet c N v) :
    Multiplicative.toAdd (ch g) = (v : ZMod N) * Multiplicative.toAdd (ch c) := by
  obtain ⟨f, z, hz, rfl⟩ := hg
  have hz1 : z ∈ ch.ker := by
    refine zc_le_of_isClosed_of_mem hch ?_ hz
    rw [MonoidHom.mem_ker, map_pow]
    obtain ⟨a, ha⟩ : ∃ a : ZMod N, ch c = Multiplicative.ofAdd a := ⟨_, (ofAdd_toAdd _).symm⟩
    rw [ha, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
  rw [MonoidHom.mem_ker] at hz1
  simp only [map_mul, map_inv, map_zpow, hz1, mul_one, toAdd_mul, toAdd_inv, toAdd_zpow, zsmul_eq_mul]
  ring

theorem orbit_eq {N : ℕ} (hN : 0 < N) {c g f₀ : G} (hg : g ∈ zc c) (hc : c ∈ zc g) :
    ∃ v : ℕ, v < N ∧ {x | ∃ f : G, ∃ z ∈ zc ((f₀ * g * f₀⁻¹) ^ N), x = f * ((f₀ * g * f₀⁻¹) * z) * f⁻¹} =
      conjugateCosetSet c N v := by
  obtain ⟨v, hv, z₀, hz₀, e⟩ := cover hN c hg
  refine ⟨v, hv, ?_⟩
  have hZ : zc (g ^ N) = zc (c ^ N) := cyclicClosure_pow_eq_of_mem N hg hc
  have hZ' : (zc ((f₀ * g * f₀⁻¹) ^ N) : Set G) = (fun x => f₀ * x * f₀⁻¹) '' (zc (g ^ N) : Set G) := by
    rw [conj_image_cyclicClosure, conj_pow]
  ext x
  constructor
  · rintro ⟨f, z, hz, rfl⟩
    have hz' : z ∈ (zc ((f₀ * g * f₀⁻¹) ^ N) : Set G) := hz
    rw [hZ'] at hz'
    obtain ⟨w, hw, rfl⟩ := hz'
    rw [hZ] at hw
    refine ⟨f * f₀, z₀ * w, (zc (c ^ N)).mul_mem hz₀ hw, ?_⟩
    rw [e, zpow_natCast]; group
  · rintro ⟨f, z, hz, rfl⟩
    have hw : z₀⁻¹ * z ∈ zc (g ^ N) := by rw [hZ]; exact (zc (c ^ N)).mul_mem ((zc _).inv_mem hz₀) hz
    refine ⟨f * f₀⁻¹, f₀ * (z₀⁻¹ * z) * f₀⁻¹, ?_, ?_⟩
    · show _ ∈ (zc ((f₀ * g * f₀⁻¹) ^ N) : Set G)
      rw [hZ']; exact ⟨_, hw, rfl⟩
    · rw [e, zpow_natCast]; group

end ConjugacyStableCyclicCoset
end G
end PadicSections

end
