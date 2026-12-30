import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.TameSheaves
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.NarrowWideBands

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open Filter NumberField
open Real (exp exp_pos)
open Grand (HasField Fld Chain)
open Grand.Limit (Divisors IsConvex units)

variable {P : Type} [Divisors P] {n d r k : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {X : Summit.Model P d} {f a U u v V W : P → ℝ} {s : Fin r → P → ℝ} {i : Fin r}
  {C C' x : ℝ}

variable (X f a) in
def IsRim (C x : ℝ) (u : P → ℝ) : Prop := ∃ G, Grand.Limit.Dominates G (exp (-x) • u) ∧ exp (-x) • u ≤ G ∧ X.Pseudo (C • (exp (-x / 2) • f + a) - G) ∧
  ∃ c ∈ Set.Icc 0 C, X.IsWall (C • (exp (-(3 * x) / 8) • f + exp (-x / 8) • a)) (c • a) G

theorem IsRim.pull {Q : Type} [Divisors Q] {e} {Y : Summit.Model Q e} {σ : Q → P} (hom : X.Hom Y (· ∘ σ)) : IsRim X f a C x u → IsRim Y (f ∘ σ) (a ∘ σ) C x (u ∘ σ)
  | ⟨G, dom, l, p, c, m, w⟩ => ⟨G ∘ σ, ⟨hom.isPull.convex dom.1, hom.isPull.convex dom.2⟩, (l <| σ ·), p.pull hom, c, m, w.pull hom⟩

theorem Fits.nonneg {G} : Fits G u → 0 ≤ G := fun ⟨_, _, h⟩ p => (abs_nonneg _).trans (h p).1

theorem Fits.more {G} (h : Fits G u) (l : 1 ≤ C) : Fits (C • G) u := h.mono (le_smul_of_one_le_left h.nonneg l)

theorem Fits.sub {G H} (h : Fits G u) (k : Fits H v) : Fits (G + H) (u - v) := by simpa [sub_eq_add_neg] using h.add (k.smul (-1))

theorem Fits.sup {G} (h : Fits G u) (k : Fits G v) : Fits ((7 : ℝ) • G) (u ⊔ v) := by
  simpa [sup_add] using ((h.sub k).posPart.add k).mono (G' := (7 : ℝ) • G) (le_of_eq (by module))

theorem Fits.inf {G} (h : Fits G u) (k : Fits G v) : Fits ((7 : ℝ) • G) (u ⊓ v) := by
  simpa [sub_sup, inf_comm] using (h.sub (h.sub k).posPart).mono (G' := (7 : ℝ) • G) (le_of_eq (by module))

theorem exists_wall_domination_constant : ∃ C ≥ (1 : ℝ), ∀ {G V' V Z W u : P → ℝ}, Fits G V' → Fits G V → Fits G Z → Fits G W → Fits G u →
    letI B := (V' ⊓ (2⁻¹ : ℝ) • V - Z) ⊔ 0; Fits (C • G) B ∧ Fits (C • G) (blend B (W ⊔ B) u) := by
  refine ⟨84 * 7 * 24, by norm_num, fun {G V' V Z W u} a b z w x => ?_⟩
  have B := ((a.inf ((b.smul 2⁻¹).mono (smul_le_of_le_one_left a.nonneg (by norm_num)))).sub z).posPart.mono (G' := (24 : ℝ) • G) (le_of_eq (by module))
  rw [mul_smul]
  exact ⟨B.more (by norm_num), by rw [mul_smul]; exact (B.more (by simp)).blend ((w.more (by simp)).sup B) ((x.more (by simp)).more (by simp)) le_sup_right le_sup_right⟩

namespace NestedBandPair
variable {c : P → Chain n} {S : Finset (GaussianFoundations.Ideles.Place (Fld n))} (R : NestedBandPair c S) {t : ℝ → (P → ℝ) → PolarisedTester P}

variable (X f U s i k t) in
def IsDeep : Prop := ∀ (y : ℚ) (C : ℝ) (m : ℕ) (D : ℕ → P → ℝ), (∀ᶠ j : ℕ in atTop, D j ∈ Set.Icc 0 (R.V (y + j)) ∧ IsRim X f (s i) C (y + j) (D j)) →
  (fun L : ℕ => letI j : ℕ := (m + 2) * L; exp (-(y + j)) • t (y + j) (D j)) ∈ wallBoundedTests k X f U s i

variable (X f a) in
def AreFar : Prop := ∀ y : ℝ, ∀ M > 0, ∃ C, ∀ᶠ j : ℕ in atTop, IsRim X f a C (y + j) (R.V (y + j)) ∧
  ∀ ⦃u⦄, Cover.IsSized c (M * exp (-j)) M u → IsRim X f a C (y + j) (blend (R.V (y + j)) (R.W (y + j)) (exp (y + j) • u))

theorem filtered_deep {t : ℕ → PolarisedTester P} (h : ∀ m : ℕ, (fun L => t ((m + 2) * L)) ∈ wallBoundedTests k X f U s i) (w : Close.Weights) :
    (fun L => filtered w t (2 * L)) ∈ wallBoundedTests k X f U s i := by
  obtain ⟨C, le⟩ := w.bounded
  rw [show (fun L => filtered w t (2 * L)) = ∑ j, fun L => w.c (2 * L : ℕ) j • t ((j * 2 + 2) * L) from funext fun L => by
    simp only [filtered, Finset.sum_apply (a := L), ← mul_assoc, add_one_mul]]
  refine Submodule.sum_mem _ fun j _ => ?_
  obtain ⟨e, _, b⟩ := h (j * 2)
  exact ⟨e, _, b.smul (c := fun L => w.c (2 * L : ℕ) j) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop C).mono fun _ => (le ..).trans)⟩

variable {R} {Q : Type} [Divisors Q] {e : ℕ} {Y : Summit.Model Q e} {σ : Q → P} {pulls : Exact.Pulls σ} {U : Q → ℝ} {s : Fin r → Q → ℝ} {t : ℝ → (Q → ℝ) → PolarisedTester Q}
  (h : (R.pull pulls).IsDeep k Y (f ∘ σ) U s i t) (far : R.AreFar X f a) (hom : X.Hom Y (· ∘ σ)) (slow : s i = a ∘ σ) (y : ℚ)
include h far hom slow

theorem IsDeep.plain (m : ℕ) : (fun L : ℕ => (R.pull pulls).plain t (y + ((m + 2) * L : ℕ))) ∈ wallBoundedTests k Y (f ∘ σ) U s i :=
  let ⟨A, k⟩ := far y 1 one_pos; h y A m (fun j => R.V (y + j) ∘ σ) (k.mono fun _ k => ⟨⟨((R.pull pulls).le _).1, le_rfl⟩, slow ▸ k.1.pull hom⟩)

theorem IsDeep.signed {Z : GaussianFoundations.Flow} {Fr : _ → Z} {G : Cover.Graphs Fr c} {x} (mem : x ∈ thetas G) (ε : ℝ) (m : ℕ) :
    (fun L => (R.pull pulls).signed y (x.2 · ∘ σ) t ε ((m + 2) * L)) ∈ wallBoundedTests k Y (f ∘ σ) U s i := by
  obtain ⟨-, M, pos, sized⟩ := of_thetas (Submodule.smul_mem _ ε mem)
  obtain ⟨A, b⟩ := far y M pos
  have w (x) := (R.le x).1.trans (R.le x).2
  have := h y A m (R.part y (ε • x.2) · ∘ σ) <| b.mono fun j b => ⟨⟨(blend_nonneg (R.le _).1 (w _) <| σ ·), (blend_le (R.le _).1 (w _) <| σ ·)⟩,
    slow ▸ (b.2 (sized j).1).pull hom⟩
  simp only [NestedBandPair.signed, mul_smul]
  exact Submodule.smul_mem _ ε⁻¹ (sub_mem (Submodule.smul_mem _ (2 : ℝ) this) (h.plain far hom slow y m))

end NestedBandPair
end FormsAsCovers.Summit.Fibres
