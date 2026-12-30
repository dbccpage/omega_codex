import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.TriplePoleDescent
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.DegreeOnePlace
import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
noncomputable section
open Classical
namespace PadicSections.G.GenusLowerBound
open PadicSections.B PadicSections.G.UniformizerUnderAutomorphism PadicSections.G.ValuationTransferRegular

variable {k F L : Type} [Field k] [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
  [IsScalarTower k F L]

theorem genus_ge (V : HPlace k F) (W : HPlace k L) (hW : W.1.comap (algebraMap F L) = V.1)
    (huniq : ∀ W' : HPlace k L, W'.1.comap (algebraMap F L) = V.1 → W' = W)
    (hunif : ∀ Q : HPlace k L, ∃ s : L, IsUnif Q s)
    {p : ℕ} (hp : p.Prime) {t : F} (ht : IsUnif V t) {t' : L} (ht' : IsUnif W t')
    (hram : W.1.valuation (algebraMap F L t) = W.1.valuation t' ^ p)
    (hdivF : ∀ a : F, a ≠ 0 → ∃ D : HDiv k F, IsDivOf k F a D)
    (hconst : ∀ a : F, (∀ Q : HPlace k F, a ∈ Q.1) → ∃ c : k, algebraMap k F c = a)
    (hext : ∀ Q : HPlace k F, ∃ Q' : HPlace k L, Q'.1.comap (algebraMap F L) = Q.1)
    {n : ℕ} (hn : 3 < n) (hpn : ¬ p ∣ n) {z : L}
    (hz : W.1.valuation z = W.1.valuation t' ^ (-(n : ℤ)))
    (γ : L ≃ₐ[F] L) (hγz : γ z = z + 1) (hfix : ∀ y : L, γ y = y → ∃ a : F, algebraMap F L a = y)
    (hnil : ∀ y : L, ((γ.toLinearMap - 1) ^ p) y = 0)
    (hdV : V.deg = 1) (hdW : W.deg = 1) {g : ℕ} (hg : IsGenus k L g) : 2 ≤ g := by
  obtain ⟨u, hu⟩ := PadicSections.G.ResidueSpanTwo.span_two V hdV ht hdivF hconst
  have ht'0 : W.1.valuation t' ≠ 0 := Voc_unif_ne_zero W ht'
  have hanti' := zpow_right_strictAnti₀ (zero_lt_iff.2 ht'0) ht'.1
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hanti := zpow_right_strictAnti₀ (zero_lt_iff.2 ht0) ht.1
  let s : Finset L := {1, algebraMap F L u}
  have hsub : LSp (Finsupp.single W (3 : ℤ)) ≤ Submodule.span k (s : Set L) := by
    intro h hh
    have hin := PadicSections.G.DivisorDegreeElementary.inRiemannRoch_of_mem hh
    obtain ⟨a, rfl⟩ := PadicSections.G.BaseFieldMembership.mem_base V W hW huniq hunif hp ht ht' hram hdivF hconst
      hext hn hpn hz γ hγz hfix hnil _ hin
    rw [inL_single_iff W 3 hunif ht'] at hin
    have hreg := reg_off V W hW hext hin.1
    have hle : V.1.valuation a ≤ V.1.valuation t ^ (-(1 : ℤ)) := by
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [map_zero]; exact zero_le
      obtain ⟨D, hD⟩ := hdivF a ha0
      have hva := hD V t ht
      have hwa := val_transfer V W hW ht hram hva
      have h2 := hin.2
      rw [hwa] at h2
      have h3 : -(3 : ℤ) ≤ (p : ℤ) * D V := by
        by_contra hc; push Not at hc
        exact absurd (hanti' hc) (not_lt.2 h2)
      have h4 : -1 ≤ D V := by
        have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
        by_contra hc; push Not at hc
        nlinarith
      rw [hva]; exact hanti.antitone h4
    obtain ⟨c, d, hcd⟩ := hu a hreg hle
    rw [hcd, map_add, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← mul_one (algebraMap k L d), ← Algebra.smul_def, ← Algebra.smul_def]
    apply Submodule.add_mem
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s]))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp [s]))
  have hfr : Module.finrank k (LSp (Finsupp.single W (3 : ℤ))) ≤ 2 := by
    have h1 := Submodule.finrank_mono hsub
    have h2 : Module.finrank k (Submodule.span k (s : Set L)) ≤ s.card := finrank_span_finset_le_card s
    have h3 : s.card ≤ 2 := Finset.card_le_two
    omega
  have hdeg : HDiv.deg (Finsupp.single W (3 : ℤ)) = 3 := by
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), hdW]; norm_num
  have := (hg.1 (Finsupp.single W 3)).2
  rw [hdeg] at this
  omega

end PadicSections.G.GenusLowerBound
