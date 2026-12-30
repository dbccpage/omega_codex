import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.ProductOfLines.Main

noncomputable section

namespace GaussianCohomology.Angles

open CategoryTheory Limits RamanujanBound RamanujanBound.Lines RamanujanBound.Axes RamanujanBound.Axes.Large Real Finset FormsAsCovers.Hall.Angles.OnLines
open FormsAsCovers.Hall.Angles (dim_rankFn)
open FormsAsCovers.Hall
open scoped UpperHalfPlane

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {θ : ℝ}

def Low (X : (lines r).Mod R) : Prop := ∀ b ≥ 0, ∀ n > 0, X.obj.hl b n = 0

inductive Generic : Angles.RankFn ((lines r).Mod R) → Prop
  | base {F : Angles.RankFn ((lines r).Mod R)} (c : ℝ) (b : Fin r → ℤ) : Angles.Free.Fits F → 0 ≤ c → 0 ≤ b →
    (∀ X, Low X → F.dim X = c * (X.obj.hl b 0).toReal) → Generic F
  | step {F F₀ F₁ : Angles.RankFn ((lines r).Mod R)} (a₀ a₁ C : ℝ) : Angles.Free.Fits F → 0 ≤ a₀ → 0 ≤ a₁ → 0 ≤ C → Generic F₀ → Generic F₁ →
    (∀ X, Low X → (∀ Y (f : X ⟶ Y), a₁ * F₁.r f - a₀ * F₀.r f ≤ F.dim X) ∧
      ∃ (Y : _) (f : X ⟶ Y), ‖Y‖ ≤ C * ‖X‖ ∧ a₁ * F₁.r f - a₀ * F₀.r f = F.dim X) → Generic F

variable {F F' : Angles.RankFn ((lines r).Mod R)}

theorem Generic.fits (h : Generic F) : Angles.Free.Fits F := by cases h <;> assumption

theorem Generic.congr (h : Generic F) (e : F.dim = F'.dim) : Generic F' := by
  have f := h.fits.congr e
  cases h with
  | base c b _ p q w => exact .base c b f p q (e ▸ w)
  | step a b c _ p q s u v w => exact .step a b c f p q s u v (e ▸ w)

variable (R) in
def Added (I : Finset (Fin r)) : Prop := ∃ σ : (Fin r → ℍ) → Stability (Lines.Part R I), IsFamily I (·.obj) σ ∧ Positive σ ∧
  ∀ (z : Fin r → ℍ) θ t (c : Component R I t), (∀ i, (if i ∈ I then 0 else -1) ≤ t i ∧ t i ≤ 0) → ∑ i ∈ I, (low (z i) + π) < θ + π / 2 → θ < π / 2 →
    Generic (((σ z).rankFn θ).comap c.C)

theorem added_empty : Added R (∅ : Finset (Fin r)) := by
  have h : IsFamily ∅ (·.obj) fun _ => base r R :=
    ⟨fun _ _ => rfl, fun z E => by simpa [massBound] using base_mass E, fun _ _ _ b => Slicing.below.mono b (by simp),
      fun _ _ _ b => Slicing.above.mono b (by simp), fun _ _ p => .of_forall fun _ => (Slicing.Turns.refl _).mono, fun _ => rfl⟩
  refine ⟨_, h, positive_base, fun z θ t c m l u => ?_⟩
  have l' : 0 < θ + π / 2 := by simpa using l
  have f := c.fits h positive_base m l u
  refine Generic.base (cos θ) (1 + t) f (cos_nonneg_of_mem_Icc ⟨by linarith, u.le⟩) (fun i => by have := m i; simp at this ⊢; omega) fun X low => ?_
  rw [Angles.RankFn.comap_dim, dim_rankFn, rk_base _ l' u, c.cohomologyLength_forward _ _ (by simp)]
  simpa using c.isBelow h (m · |>.1) z (k := 0) low

theorem Added.insert {I : Finset (Fin r)} {k} (mem : k ∈ I) (ih : Added R (I.erase k)) : Added R I := by
  obtain ⟨τ, fam, pos, ih⟩ := ih
  obtain ⟨U, _, _, L, S⟩ := Part.exists_line (R := R) mem
  obtain ⟨σ, h, add⟩ := exists_adds fam mem L S Part.complete
  have p := pos.add mem fam L S add
  refine ⟨σ, h, p, fun z θ t c m l u => ?_⟩
  have sum := add_sum_erase I (fun i => low (z i) + π) mem
  have := top_lt (z k); have := low_neg (z k); have := top_nonneg (z k)
  have m₀ (i) : (if i ∈ I.erase k then 0 else -1) ≤ (t - Pi.single k 1 : Fin r → ℤ) i ∧ (t - Pi.single k 1 : Fin r → ℤ) i ≤ 0 := by
    have := m i; clear * - this mem; simp [Pi.single_apply]; grind
  have m₁ (i) : (if i ∈ I.erase k then 0 else -1) ≤ t i ∧ t i ≤ 0 := by have := m i; clear * - this; grind
  obtain ⟨C, C0, cut⟩ := exists_lift_cut I t z
  have f := c.fits h p m l u
  refine Generic.step _ _ C f (norm_nonneg (1 - (z k : ℂ))) (norm_nonneg (z k : ℂ)) C0
    (ih z (θ - low (z k) - π) _ (c.zero L S) m₀ (by linarith) (by linarith))
    (ih z (θ - top (z k)) _ (c.one L S) m₁ (by linarith) (by linarith)) fun X low => ?_
  have b : (L.glue (τ z)).below (θ - Lines.low (z k) - π / 2) (c.C.obj X) :=
    have := sum_le_sum (s := I.erase k) fun i _ => (top_lt (z i)).le
    ⟨((c.zero L S).isBelow fam (m₀ · |>.1) z low).mono, ((c.one L S).isBelow fam (m₁ · |>.1) z low).mono⟩
  rw [Angles.RankFn.comap_dim, dim_rankFn]
  obtain ⟨Y, f, i, e, size⟩ := cut _ c _ h X (θ - π / 2)
  refine ⟨fun Y f => rank_pair_le (U₀ := Part.lower R mem ⋙ U) (add z) (top_lt _).le b.1 b.2 (L.turns₀ _) (L.turns₁ _) b (norm_nonneg _)
    (norm_nonneg _) ((low_neg _).le.trans (top_nonneg _)) (c.C.map f), Y, f, size, ?_⟩
  rw [← rank_pair_cut (U₀ := Part.lower R mem ⋙ U) (add z) (top_lt _).le b.1 b.2]
  simp only [Angles.RankFn.comap_r, Functor.comp_map, ← e, Functor.map_comp]
  rw [Angles.RankFn.comp_iso _ _ (U.map i.hom), Angles.RankFn.comp_iso _ _ (U.map ((Part.lower R mem).map i.hom))]

theorem added (I : Finset (Fin r)) : Added R I := by
  induction I using Finset.eraseInduction with | H I ih
  obtain rfl | ⟨k, mem⟩ := I.eq_empty_or_nonempty
  exacts [added_empty, (ih k mem).insert mem]

variable (R) in
theorem generic_stab {z : ℍ} (l : r * (low z + π) < θ + π / 2) (u : θ < π / 2) : Generic ((stab r R z).rankFn θ) := by
  obtain ⟨σ, h, -, e⟩ := added (R := R) (univ : Finset (Fin r))
  refine (e (fun _ => z) θ 0 (.all r R) (by simp) (by simpa [mul_add] using l) u).congr (funext fun E => ?_)
  rw [stab, isFamily.unique (h.comap (toPart r R)), Angles.RankFn.comap_dim, dim_rankFn, dim_rankFn, rk_comap]

end GaussianCohomology.Angles
