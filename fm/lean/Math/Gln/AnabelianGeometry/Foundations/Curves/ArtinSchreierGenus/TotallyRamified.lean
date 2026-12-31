import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.RamificationIndex
noncomputable section
open Classical
namespace PadicSections.G.TotallyRamified
open PadicSections.B

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]

theorem uniq {p : ℕ} (hp : p.Prime) (V : HPlace k F) (f : F) (n : ℕ) (hn : 0 < n) (hpn : ¬ p ∣ n)
    (hpole : ∀ π : F, IsUnif V π → V.1.valuation (f * π ^ n) = 1)
    (hunifF : ∃ t : F, IsUnif V t) (hunifL : ∀ W : HPlace k L, ∃ t' : L, IsUnif W t')
    (hdivL : ∀ x : L, x ≠ 0 → ∃ D : HDiv k L, IsDivOf k L x D)
    (hext : ∃ W : HPlace k L, W.1.comap (algebraMap F L) = V.1)
    (hS : ∃ (S : Finset (HPlace k L)) (e : HPlace k L → ℕ),
      (∀ W, W ∈ S ↔ W.1.comap (algebraMap F L) = V.1) ∧
      (∀ W ∈ S, 0 < e W ∧ ∀ (t : F) (t' : L), IsUnif V t → IsUnif W t' →
        W.1.valuation (algebraMap F L t) = W.1.valuation t' ^ e W) ∧
      ∑ W ∈ S, e W = Module.finrank F L)
    (hdeg : Module.finrank F L ≤ p) (z : L) (hz : z ^ p - z = algebraMap F L f) :
    Module.finrank F L = p ∧ ∃ W : HPlace k L, W.1.comap (algebraMap F L) = V.1 ∧
      (∀ W' : HPlace k L, W'.1.comap (algebraMap F L) = V.1 → W' = W) ∧
      ∀ (t : F) (t' : L), IsUnif V t → IsUnif W t' →
        W.1.valuation (algebraMap F L t) = W.1.valuation t' ^ p ∧
        W.1.valuation z = W.1.valuation t' ^ (-(n : ℤ)) := by
  obtain ⟨S, e, hmem, hram, hsum⟩ := hS
  obtain ⟨t, ht⟩ := hunifF
  have hz0 : z ≠ 0 := by
    intro h0
    have h1 := hpole t ht
    rw [h0] at hz
    have hf0 : f = 0 := by
      have : algebraMap F L f = 0 := by rw [← hz]; simp [hp.ne_zero]
      exact (map_eq_zero _).1 this
    rw [hf0, zero_mul, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨D, hD⟩ := hdivL z hz0
  have key : ∀ W ∈ S, p ∣ e W ∧ ∀ t' : L, IsUnif W t' →
      (p : ℤ) * D W = -((e W : ℤ) * n) := by
    intro W hW
    obtain ⟨t', ht'⟩ := hunifL W
    have hWc := (hmem W).1 hW
    have he := (hram W hW).2 t t' ht ht'
    have r := PadicSections.G.RamificationDivides.ram_dvd hp V W hWc f n hn hpn t (hpole t ht) t' ht' (e W) he
      (hram W hW).1 z (D W) (hD W t' ht') hz
    refine ⟨r.2, fun s hs => ?_⟩
    have r2 := PadicSections.G.RamificationDivides.ram_dvd hp V W hWc f n hn hpn t (hpole t ht) s hs (e W)
      ((hram W hW).2 t s ht hs) (hram W hW).1 z (D W) (hD W s hs) hz
    exact r2.1
  obtain ⟨W₀, hW₀⟩ := hext
  have hW₀S : W₀ ∈ S := (hmem W₀).2 hW₀
  have hpe : ∀ W ∈ S, p ≤ e W := fun W hW => Nat.le_of_dvd (hram W hW).1 (key W hW).1
  have hle0 : e W₀ ≤ Module.finrank F L := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hW₀S
  have heW₀ : e W₀ = p := le_antisymm (hle0.trans hdeg) (hpe W₀ hW₀S)
  have hun : ∀ W' : HPlace k L, W'.1.comap (algebraMap F L) = V.1 → W' = W₀ := by
    intro W' hW'
    by_contra hne
    have hW'S : W' ∈ S := (hmem W').2 hW'
    have hsub : ({W', W₀} : Finset (HPlace k L)) ⊆ S := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl; exacts [hW'S, hW₀S]
    have h2 := Finset.sum_le_sum_of_subset (f := e) hsub
    rw [Finset.sum_pair hne, hsum] at h2
    have := hpe W' hW'S
    have := hp.pos
    omega
  refine ⟨le_antisymm hdeg (heW₀ ▸ hle0), W₀, hW₀, hun, fun s s' hs hs' => ?_⟩
  have he := (hram W₀ hW₀S).2 s s' hs hs'
  rw [heW₀] at he
  refine ⟨he, ?_⟩
  have h3 := (key W₀ hW₀S).2 s' hs'
  rw [heW₀] at h3
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hDW : D W₀ = -(n : ℤ) := by
    have : (p : ℤ) * (D W₀ + n) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hpz
    · linarith
  rw [hD W₀ s' hs', hDW]

end PadicSections.G.TotallyRamified
