import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Measures
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Integration
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Polynomial
namespace ThetaMeasures.MeasureCoefficientBound.WeakSum
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology ArtinAllFields.Cx.Lc

section Pint
variable {X R B : Type} [TopologicalSpace X] [CommRing R] [Ring B] (j : R →+* B) (p : ℕ)

omit [TopologicalSpace X] in
theorem sum_eq_integ (μ : Set X → R) (g : X → B) :
    (∑ᶠ r, j (μ (g ⁻¹' {r})) * r) = @ArtinAllFields.Cx.integ X R B _ _ (Module.compHom B j) μ g := rfl

variable {p}

theorem integ_dvd (μ : Set X → R) (d : ArtinAllFields.Kron.IsDist .univ μ) (free : ∀ (e : ℕ) (b : B), (p : B) ^ e * b = 0 → b = 0)
    {g g' : X → B} (hg : IsCc g) (hg' : IsCc g') {e : ℕ} (h : ∀ x, (p : B) ^ e ∣ g x - g' x) :
    (p : B) ^ e ∣ (∑ᶠ r, j (μ (g ⁻¹' {r})) * r) - ∑ᶠ r, j (μ (g' ⁻¹' {r})) * r := by
  let _ : Module R B := Module.compHom B j
  rw [sum_eq_integ, sum_eq_integ]
  have sg : IsSch (Set.univ : Set X) g := ⟨hg.smooth, hg.compact, Set.subset_univ _⟩
  have sg' : IsSch (Set.univ : Set X) g' := ⟨hg'.smooth, hg'.compact, Set.subset_univ _⟩
  have sh := sg.minus sg'
  rw [← integ_sub d sg sg']
  classical
  let ψ : B → B := fun b => if hb : (p : B) ^ e ∣ b then Classical.choose hb else 0
  have hψ : ∀ x, g x - g' x = (p : B) ^ e * ψ (g x - g' x) := fun x => by
    simp only [ψ, dif_pos (h x)]; exact Classical.choose_spec (h x)
  have sw : IsSch (Set.univ : Set X) fun x => ψ (g x - g' x) :=
    sh.of_le (sh.smooth.comp ψ) fun y hy => free e _ (by rw [← hψ y, hy])
  have key : (fun x => g x - g' x) = fun x => ((p : R) ^ e) • ψ (g x - g' x) := by
    funext x
    change _ = j ((p : R) ^ e) * _
    rw [map_pow, map_natCast]
    exact hψ x
  rw [key, integ_smul d sw]
  change _ ∣ j ((p : R) ^ e) * _
  rw [map_pow, map_natCast]
  exact dvd_mul_right _ _

theorem pow_dvd_padicIntegral_sub_finsum (μ : Set X → R) (d : ArtinAllFields.Kron.IsDist .univ μ) (free : ∀ (e : ℕ) (b : B), (p : B) ^ e * b = 0 → b = 0)
    (complete : ∀ s : ℕ → B, (∀ m n, m ≤ n → (p : B) ^ m ∣ s m - s n) → ∃ L, ∀ n, (p : B) ^ n ∣ s n - L)
    {f : X → B} (approx : ∀ e : ℕ, ∃ g : X → B, IsCc g ∧ ∀ x, (p : B) ^ e ∣ f x - g x) (e : ℕ) {g : X → B} (hg : IsCc g)
    (hfg : ∀ x, (p : B) ^ e ∣ f x - g x) :
    (p : B) ^ e ∣ padicIntegral p (fun U => j (μ U)) f - ∑ᶠ r, j (μ (g ⁻¹' {r})) * r := by
  choose gs hgs hgd using approx
  let I : (X → B) → B := fun g => ∑ᶠ r, j (μ (g ⁻¹' {r})) * r
  have two {m : ℕ} {a b : X → B} (ha : ∀ x, (p : B) ^ m ∣ f x - a x) (hb : ∀ x, (p : B) ^ m ∣ f x - b x) :
      ∀ x, (p : B) ^ m ∣ a x - b x := fun x => by
    have := dvd_sub (hb x) (ha x)
    rwa [sub_sub_sub_cancel_left] at this
  have cau : ∀ m n, m ≤ n → (p : B) ^ m ∣ I (gs m) - I (gs n) := fun m n le =>
    integ_dvd j μ d free (hgs m) (hgs n) (two (hgd m) fun x => (pow_dvd_pow _ le).trans (hgd n x))
  obtain ⟨L, hL⟩ := complete (fun n => I (gs n)) cau
  have good : ∀ (e : ℕ) (g : X → B), IsCc g → (∀ x, (p : B) ^ e ∣ f x - g x) → (p : B) ^ e ∣ L - I g := fun e g hg hfg => by
    have a := hL e
    have b := integ_dvd j μ d free (hgs e) hg (two (hgd e) hfg)
    have := dvd_sub b a
    rwa [sub_sub_sub_cancel_left] at this
  exact Classical.epsilon_spec (p := fun y => ∀ (e : ℕ) g, IsCc g → (∀ x, (p : B) ^ e ∣ f x - g x) →
    (p : B) ^ e ∣ y - ∑ᶠ r, (fun U => j (μ U)) (g ⁻¹' {r}) * r) ⟨L, good⟩ e g hg hfg

end Pint

end ThetaMeasures.MeasureCoefficientBound.WeakSum
