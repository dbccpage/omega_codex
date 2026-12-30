import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.RegularOffPlace
noncomputable section
open Classical
namespace PadicSections.G.LinearPoleOrder
open PadicSections.B PadicSections.G.ValuationTransferRegular

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]

theorem no_lin (V : HPlace k F) (W : HPlace k L) (hW : W.1.comap (algebraMap F L) = V.1)
    {p : ℕ} (hp : p.Prime) {t : F} (ht : IsUnif V t) {t' : L} (ht' : IsUnif W t')
    (hram : W.1.valuation (algebraMap F L t) = W.1.valuation t' ^ p)
    (hdivF : ∀ a : F, a ≠ 0 → ∃ D : HDiv k F, IsDivOf k F a D)
    (hconst : ∀ a : F, (∀ Q : HPlace k F, a ∈ Q.1) → ∃ c : k, algebraMap k F c = a)
    (hext : ∀ Q : HPlace k F, ∃ Q' : HPlace k L, Q'.1.comap (algebraMap F L) = Q.1)
    {n : ℕ} (hn : 3 < n) (hpn : ¬ p ∣ n) {z : L}
    (hz : W.1.valuation z = W.1.valuation t' ^ (-(n : ℤ))) {a b : F} (ha0 : a ≠ 0)
    (hareg : ∀ Q' : HPlace k L, Q' ≠ W → algebraMap F L a ∈ Q'.1)
    (hle : W.1.valuation (algebraMap F L a * z + algebraMap F L b) ≤ W.1.valuation t' ^ (-(3 : ℤ))) :
    False := by
  obtain ⟨Da, hDa⟩ := hdivF a ha0
  have hva := hDa V t ht
  have hr := ord_nonpos V hconst ht ha0 (reg_off V W hW hext hareg) hva
  have hwa := val_transfer V W hW ht hram hva
  have ht'0 : W.1.valuation t' ≠ 0 := Voc_unif_ne_zero W ht'
  have hanti := zpow_right_strictAnti₀ (zero_lt_iff.2 ht'0) ht'.1
  have hwaz : W.1.valuation (algebraMap F L a * z) = W.1.valuation t' ^ ((p : ℤ) * Da V + -(n : ℤ)) := by
    rw [map_mul, hwa, hz, zpow_add₀ ht'0]
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have norms_le_uniformBound : W.1.valuation t' ^ (-(3 : ℤ)) < W.1.valuation (algebraMap F L a * z) := by
    rw [hwaz]; apply hanti
    have : (p : ℤ) * Da V ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp0 hr
    have : (3 : ℤ) < n := by exact_mod_cast hn
    linarith
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [map_zero, add_zero] at hle
    exact absurd hle (not_le.2 norms_le_uniformBound)
  obtain ⟨Db, hDb⟩ := hdivF b hb0
  have hwb := val_transfer V W hW ht hram (hDb V t ht)
  have hne : W.1.valuation (algebraMap F L a * z) ≠ W.1.valuation (algebraMap F L b) := by
    rw [hwaz, hwb]
    intro heq
    have h1 := hanti.injective heq
    have hd : (p : ℤ) ∣ (n : ℤ) := ⟨Da V - Db V, by linarith⟩
    exact hpn (Int.natCast_dvd_natCast.1 hd)
  rw [Valuation.map_add_of_distinct_val _ hne] at hle
  exact absurd ((le_max_left _ _).trans hle) (not_le.2 norms_le_uniformBound)

end PadicSections.G.LinearPoleOrder
