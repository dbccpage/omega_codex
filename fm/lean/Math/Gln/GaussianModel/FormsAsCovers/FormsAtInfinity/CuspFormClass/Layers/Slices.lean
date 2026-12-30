import Gln.GaussianModel.FormsAsCovers.NearClass.Thick.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Band.TateHerbrandQuotient
import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.ConeSlices

namespace FormsAsCovers.Infinity.True.Layers

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real MeasureTheory
open Thickness (Kept ext_of)
open Near (IsImage imageCostMassFactor imageCostMassFactor_pos)
open Stability (arch)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {v : Form 𝒜} {X Y : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {a a' c c' s θ ε w C : ℝ}
  {F : ℝ → ℝ → 𝔸.Mod R → Prop} {Q : 𝔸.Mod R → Prop}

structure IsSum (F : ℝ → ℝ → 𝔸.Mod R → Prop) : Prop where
  zero {m c : ℝ} {X : 𝔸.Mod R} : IsZero X → 0 ≤ m → 0 ≤ c → F m c X
  ext {a a' c c' m d : ℝ} {X Y Z : 𝔸.Mod R} : IsExt X Y Z → F a c X → F a' c' Z → a + a' ≤ m → c + c' ≤ d → F m d Y

theorem IsSum.mono (h : IsSum F) (x : F a c X) (l : a ≤ a') (k : c ≤ c') : F a' c' X :=
  h.ext (.id_zero X (isZero_zero _)) x (h.zero (isZero_zero _) le_rfl le_rfl) (by simpa) (by simpa)

variable (σ v s) in
structure Tiny : Prop where
  nonneg : 0 ≤ s
  raises : σ.Raises σ.toSlicing (tw v.g).obj (π / 8)
  lowers : σ.Lowers σ.toSlicing (tw v.g).obj (π / 8)
  proj (φ : ℝ) (N : 𝔸.Mod R) : σ.proj φ (res v N) ≤ s * σ.mass N

theorem rk_le_window {φ} (X : 𝔸.Mod R) (l : a + π / 2 ≤ φ) (k : φ + π / 2 ≤ c) : σ.rk φ X ≤ σ.mass (σ.lo c X) - σ.mass (σ.lo a X) := by
  rw [← σ.mass_slice (by linarith [pi_pos]), ← σ.rk_lo X k, ← σ.rk_hi _ l]; exact σ.rk_le_mass ..

theorem Tiny.slice (h : Tiny v σ s) (θ : ℝ) (X : 𝔸.Mod R) : σ.mass (res v (σ.slice θ (θ + π / 4) X)) ≤
    16 * (σ.mass (σ.lo (θ + π / 4) (res v X)) - σ.mass (σ.lo (θ - π) (res v X))) + 8 * (s * σ.mass (σ.slice θ (θ + π / 4) X)) := by
  have := pi_pos
  have lo {θ} {N : 𝔸.Mod R} (b : σ.below θ N) : σ.below (θ + π / 8) (res v N) := (ext_res v N).rot.below₂ (h.raises b) (b.shift 1)
  have hi {θ} {N : 𝔸.Mod R} (b : σ.above θ N) : σ.above (θ - π) (res v N) := (ext_res v N).rot.above₂ (h.lowers b).mono (b.shift 1)
  have b := σ.between_slice θ (θ + π / 4) X
  have t := σ.cuts_lo (a := θ) (b := θ + π / 4) (by linarith) X
  generalize σ.slice θ (θ + π / 4) X = N at *
  have rk (φ) (l : θ - 3 * π / 8 ≤ φ) (m : φ ≤ θ - π / 4) : ∫ x, (2 * arch (x - φ) - cos (x - φ)) ∂σ.meas (res v N) ≤
      2 * (σ.mass (σ.lo (θ + π / 4) (res v X)) - σ.mass (σ.lo (θ - π) (res v X))) + s * σ.mass N := by
    rw [integral_sub (σ.integrable (by fun_prop) _) (σ.integrable (by fun_prop) _), ← σ.proj_eq_integral, integral_const_mul]
    have x := σ.rk_le₃ (ext_of v t.1) φ
    have y := σ.rk_le₁ (ext_of v (σ.isExt (θ + π / 4) X)) φ
    have z := h.proj (φ + π) N
    rw [σ.rk_of_below (θ := φ + π) (lo t.below)] at x
    rw [σ.rk_of_above (θ := φ - π) (hi (σ.above_hi ..))] at y
    rw [σ.proj_add_pi] at z
    change 2 * σ.rk φ (res v N) - _ ≤ _
    linarith [rk_le_window (σ := σ) (a := θ - π) (c := θ + π / 4) (φ := φ) (res v X) (by linarith) (by linarith)]
  have sum := add_le_add (rk _ le_rfl (by linarith)) (rk _ (by linarith) le_rfl)
  rw [← integral_add (σ.integrable (by fun_prop) _) (σ.integrable (by fun_prop) _)] at sum
  refine (ExcessMassBand.le_of_cos (σ.mass_nonneg _) (le_trans ?_ sum)).trans (by linarith)
  refine σ.mass_mul_le_integral (σ.integrable (by fun_prop) _) ((σ.ae_of_between ⟨hi b.above, lo b.below⟩).mono fun x ⟨_, _⟩ => ?_)
  rw [← Boundary.Flat.abs_cos_eq (abs_le.2 ⟨by linarith, by linarith⟩), ← Boundary.Flat.abs_cos_eq (abs_le.2 ⟨by linarith, by linarith⟩),
    ← sin_pi_div_two_sub (3 * π / 8), show π / 2 - 3 * π / 8 = x - (θ - 3 * π / 8) - (x - (θ - π / 4)) by ring, sin_sub]
  refine (le_abs_self _).trans ((abs_sub ..).trans ?_)
  grw [abs_mul, abs_mul, abs_sin_le_one, abs_sin_le_one]; linarith

variable (σ v s F Q ε w C) in
def OnSlices : Prop := ∀ ⦃θ : ℝ⦄ ⦃X : 𝔸.Mod R⦄, σ.Between θ (θ + w) X → Q X → F (4 * σ.mass X) (ε * σ.mass X + C * (σ.mass (res v X) + s * σ.mass X)) X

theorem OnSlices.all (k : OnSlices v σ s ε (π / 4) C F Q) (f : IsSum F) (h : Tiny v σ s) (kept : Kept σ Q) (p : 0 ≤ C) (x : Q X) :
    F (4 * σ.mass X) (ε * σ.mass X + C * (80 * (σ.mass (res v X) + s * σ.mass X))) X := by
  have := pi_pos
  let g (θ : ℝ) := σ.mass (σ.lo θ (res v X))
  let Ψ (θ : ℝ) := g θ + g (θ - π / 4) + g (θ - π / 4 - π / 4) + g (θ - π / 4 - π / 4 - π / 4) + g (θ - π)
  obtain ⟨⟨u, hu⟩, t, ht⟩ := And.intro (σ.exists_above X) (σ.exists_below X)
  have key (j : ℕ) : ∀ θ ≤ u + j * (π / 4), F (4 * σ.mass (σ.lo θ X)) (ε * σ.mass (σ.lo θ X) + C * (16 * Ψ θ + 9 * (s * σ.mass (σ.lo θ X)))) (σ.lo θ X) := by
    induction j with
    | zero =>
      intro θ l
      have z : IsZero (σ.lo θ X) := Slicing.isZero_lo.2 (hu.mono (by simpa using l))
      refine f.zero z (by simp) ?_
      simp only [σ.mass_zero z, mul_zero, add_zero, zero_add]
      refine mul_nonneg p (mul_nonneg (by simp) ?_)
      repeat' first | exact σ.mass_nonneg _ | apply add_nonneg
    | succ j ih =>
      intro θ l
      obtain ⟨θ, rfl⟩ : ∃ x, x + π / 4 = θ := ⟨θ - π / 4, by ring⟩
      push_cast at l
      have c := σ.cuts_lo (a := θ) (b := θ + π / 4) (by linarith) X
      have e : Ψ (θ + π / 4) = Ψ θ + (g (θ + π / 4) - g (θ - π)) := by
        simp only [Ψ, add_sub_cancel_right, show θ + π / 4 - π = θ - π / 4 - π / 4 - π / 4 by ring]; ring
      refine f.ext c.1 (ih θ (by linarith)) (k (σ.between_slice ..) (kept.ext₃ c.1 (kept.cuts (σ.cuts ..) x) (kept.cuts (σ.cuts ..) x)))
        (by linarith [σ.mass_cuts c]) ?_
      grw [h.slice, σ.mass_cuts c, e]; apply le_of_eq; ring
  obtain ⟨j, l⟩ := exists_nat_ge ((t - u) / (π / 4))
  rw [div_le_iff₀ (by positivity)] at l
  refine f.ext (σ.isExt t X) (key j t (by linarith)) (f.zero (Slicing.isZero_hi.2 ht) le_rfl le_rfl) ?_ ?_ <;> rw [add_zero, σ.mass_iso ht.loIso]
  have : Ψ t ≤ 5 * σ.mass (res v X) := by
    have le (θ) : g θ ≤ σ.mass (res v X) := σ.mass_lo_le ..
    exact (add_le_add (add_le_add (add_le_add (add_le_add (le _) (le _)) (le _)) (le _)) (le _)).trans (by linarith)
  gcongr _ + C * ?_
  linarith [mul_nonneg h.nonneg (σ.mass_nonneg X)]

variable [Module ℝ G] (A : Ample 𝔸)

theorem OnSlices.double (n : ℕ) (k : OnSlices v σ s ε (w / 2 ^ n) C F Q) (f : IsSum F) (h : Tiny v σ s) (kept : Kept σ Q) (m : IsMild σ)
    (small : 𝔸.h - v.g ∈ A.nef ∧ 𝔸.h - -v.g ∈ A.nef) (p : 0 ≤ C) (w₀ : 0 ≤ w) (w₁ : w ≤ π / 4) : OnSlices v σ s ε w (C * (2 * imageCostMassFactor + 1) ^ n) F Q := by
  have := imageCostMassFactor_pos
  induction n generalizing w with
  | zero => simpa using k
  | succ n ih =>
    replace ih := ih (w := w / 2) (by rwa [div_div, ← pow_succ']) (by linarith) (by linarith)
    intro θ X b x
    have c := σ.cuts (θ + w / 2) X
    have b₁ := b.above.between_lo (θ + w / 2)
    have b₂ := b.below.between_hi (θ + w / 2)
    obtain ⟨l₁, l₂⟩ := IsImage.res_le (θ := θ) ⟨c.1, b₁.mono, b₂.mono⟩ A m small h.nonneg h.proj
    refine f.ext c.1 (ih b₁ (kept.cuts c x)) (ih (θ := θ + w / 2) b₂.mono (kept.ext₃ c.1 (kept.cuts c x) x)) (by linarith [σ.mass_cuts c]) ?_
    rw [add_add_add_comm, ← mul_add, ← σ.mass_cuts c, ← mul_add, pow_succ, ← mul_assoc C, mul_assoc _ (_ + 1)]
    gcongr _ + _ * ?_
    linarith [mul_le_mul_of_nonneg_left (σ.mass_lo_le (θ + w / 2) X) h.nonneg, σ.mass_nonneg (res v X)]

end FormsAsCovers.Infinity.True.Layers
