import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.CoveringSmoothing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.BoundedCore

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Whole.SquareSetting

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Covers
open Grand.Variety (late)
open Summit.Transport (cost cost_twist_constant_pos AreSmall)
open scoped Grand.Volume NNReal

variable {P : Type} [Divisors P] {d n N : ℕ} [NeZero d] {X : Summit.Model P d} {L : Lin} [World L] [Arith L] [HasField n] [NeZero n] [NeZero (2 * frank n - 2)]
  {c : Polytopes.Ready L n} {D : Data X c} {H : (convex P).Convex} {slack : ℝ} {p : PolarisationChoice D H}

def Covering.HasRank {S b T k} (W : Covering p S b T k) (B : Heights N D b) (U : Set (X.self.all.Alg H)) (V : Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))
    (l R K : ℕ) (C : ℝ) (𝒵 : Level → Set (P → ℝ)) (test : Level → Summit.Transport.Test H)
    (Φ : ℚ → Tolerance n L → Prop) (cell : Set c.𝔾) (u : ℚ) (ε δ v : ℝ) : Prop := letI := D.hosts.consts; letI A := W.setting B U V
  ∃ σ, Join.IsCapped levels (H := fun _ => H) W.values l (R + 1) C (p.plain <| S.N ·) 𝒵 test σ ∧ ∀ a t, Φ a t →
    (∀ x ∈ t.𝓛, ∀ y ∈ t.𝓛, D.other ≠ 0 ∨ x = y → ((x : ℝ), (y : ℝ)) ∈ B.𝓑) → Inner.IsInner K δ a levels (A.cover (W.isRun B U V).window true) →
    ∀ (F : (A.input freeCoverPerm).Sheet) (M), ∀ e ≥ ε, ∀ r > 0, Spreads F M true cell u a ε e r t → letI G q := (Join.slower H D.same).res (read F (A.scene.terms.lift M) q)
      |σ G - r * v| ≤ r * (C * e) ∧ ∀ j ∈ Finset.Icc 1 (2 * (R + 1)), Ranks.irr (L := W.stage) levels j G ≤ r * (C * e)

variable (p) in
structure PolarisationChoice.Obeys (N : ℝ) (l : ℕ) (𝒵 𝒵' : Set (P → ℝ)) (t : Summit.Transport.Test H) (v : Deg H) (δ a : ℝ) : Prop where
  small : AreSmall D.slow.self 𝒵' ((l : ℝ)⁻¹ • p.plain N)
  sub : 𝒵 ⊆ 𝒵'
  slight : Far.Fine.IsSlight D.slow (p.plain N) v
  caps : Far.Long.Caps D.slow t 𝒵' (p.plain N) v ((δ ^ 2 / 2)⁻¹ * √·) a

variable {S : Scales} {k l R K : ℕ} {C δ a e Λ v : ℝ} {𝒵 : Level → Set (P → ℝ)} {test : Level → Summit.Transport.Test H}

set_option maxHeartbeats 400000 in
theorem IsNearlyKilled.value_le {𝕋 G σ} {z : Fin k → Level → Deg H} {g : Level → Deg H} {r : ℝ} (h : IsNearlyKilled (p := p) (S := S) 𝕋 N l R z G)
    (capped : Join.IsCapped levels (H := fun _ => H) (fun q => Values.slowCopier (𝕋 q) D.slower) l (R + 1) C (p.plain <| S.N ·) 𝒵 test σ) (wide : R + 1 ≤ N) (r0 : 0 < r) (e0 : 0 < e)
    (near : |σ G - r * v| ≤ r * e ∧ ∀ j ∈ Finset.Icc 1 (2 * (R + 1)), Ranks.irr (L := p.slowStage S 𝕋) levels j G ≤ r * e) (mem : δ ∈ Ioc 0 (l : ℝ)⁻¹) (a0 : 0 ≤ a)
    (le : Join.torsionSplittingConstantCost d (R + 1) * 2 * e ≤ Λ) (good : ∀ q, p.Obeys (S.N q) l (𝒵 q) (range fun o => (z o q).1) (test q) (g q) δ a)
    (fills : ∀ i ∈ Finset.Icc 1 l, ∀ᶠ q : Level in levels, Far.Fine.FillsRow (𝕋 := Values.slowCopier (𝕋 q) D.slower) ((Summit.Transport.Frame.rowModuleFunctor _ _).obj (G q)) (g q)
      (i • p.plain (S.N q) - g q) (i • p.plain (S.N q)) (.ofReal (Join.torsionSplittingConstantCost d (R + 1) * (2 * (r * e)))))
    (short : ∀ i ∈ Finset.Icc 1 l, ∀ᶠ q : Level in levels, RamanujanBound.len ((G q).obj (i • p.plain (S.N q))) ≤ r * Λ) :
    |v| ≤ C * ((a + δ) * Λ + Join.torsionSplittingConstantCost d (R + 1) * 2 * e) + e := by
  obtain ⟨_, killed⟩ := h.2 (2 * (r * e)) (by positivity) fun j m => (near.2 j m).trans_lt (lt_two_mul_self (mul_pos r0 e0))
  have key := capped (p.plain_ample S) (v := g) (s := r * Λ) (h.1.anti wide) (by unfold Join.torsionSplittingConstantCost Ranks.weight; positivity) (.of_forall (good · |>.small)) killed mem a0
    (by linarith only [mul_le_mul_of_nonneg_left le r0.le]) (((Finset.Icc 1 l).eventually_all.2 fun i m => (fills i m).and (short i m)).mono fun q k =>
      ⟨(good q).sub, (good q).slight, (good q).caps, k⟩)
  replace near := (abs_sub_abs_le_abs_sub ..).trans ((abs_sub_comm ..).trans_le near.1)
  rw [abs_mul, abs_of_pos r0, sub_le_iff_le_add] at near
  exact le_of_mul_le_mul_left ((near.trans (add_le_add le_rfl key)).trans_eq (by ring)) r0

theorem len_slower {𝕋 : Summit.Near.EvenSiteBaseChange X.self} (M : RamanujanBound.GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)) (q : Level) (i : ℕ) :
    RamanujanBound.len (((Join.slower H D.same).res M).obj (i • p.plain (S.N q))) = RamanujanBound.len (M.obj (i • ((p.net S).h q.1 + (p.net S).ray q))) :=
  (((p.plain_linked S q).nsmul i).same (CategoryTheory.CategoryStruct.id M)).1

set_option maxHeartbeats 600000 in
theorem Covering.HasRank.value_le {b T U V Φ cell u ε δ₀ 𝓛} {W : Covering p S b T k} {B : Heights N D b} (h : W.HasRank B U V l R K C 𝒵 test Φ cell u ε δ₀ v) (s : p.StepScaleParameters)
    (thin : ∀ q, (W.covers q).IsThin) {z y s₀ κ : ℝ≥0} (wide : l ≤ R ∧ 2 * (R + 1) + d + 1 ≤ N) (more : ε ≤ e) (e0 : 0 < C * e) (mem : δ ∈ Ioc 0 (l : ℝ)⁻¹) (a0 : 0 ≤ a)
    (le : Join.torsionSplittingConstantCost d (R + 1) * 2 * (C * e) ≤ Λ) (has : ∀ x ∈ (𝓛 : Finset ℚ), ∀ y ∈ 𝓛, D.other ≠ 0 ∨ x = y → ((x : ℝ), (y : ℝ)) ∈ B.𝓑) (backs : ∀ i ∈ Finset.Icc 1 N, s.back i ∈ B.𝓑)
    (blur : letI := D.hosts.consts; (W.isRun B U V).HasBlur K freeCoverPerm (fun a t => Φ a t ∧ t.𝓛 ⊆ 𝓛) cell u ε e δ₀ Λ κ z)
    (cone : ∀ o q, ((p.net S).ray q - W.z o q).1 ∈ D.half.cone) (good : ∀ q, p.Obeys (S.N q) l (𝒵 q) (range fun o => (W.z o q).1) (test q) (s.degree (S.N q)) δ a)
    (bears : ∀ q, s.Bears (S.N q) (b.K + 3) ((p.geometry S W.half W.two).degrees q) (W.M q true) y s₀)
    (lt : ∀ i ∈ Finset.Icc 1 N, κ * (((i : ℝ) ^ (2 * frank n - 2) - (i - 3 * s.θ : ℝ) ^ (2 * frank n - 2)) * s₀ + (i : ℝ) ^ (2 * frank n - 2) * (z + 2 * y + 5 * b.η + z)) <
      Join.torsionSplittingConstantCost d (R + 1) * (2 * (C * e))) : |v| ≤ C * ((a + δ) * Λ + Join.torsionSplittingConstantCost d (R + 1) * 2 * (C * e)) + C * e := by
  let := D.hosts.consts
  obtain ⟨σ, capped, weighs⟩ := h
  obtain ⟨α, t, F, M, r, r0, ⟨ok, sub⟩, interior, spreads, lengths, τ, _, _, _, _, α0, mτ, close, flat, core, prod, rests⟩ := blur
  have rows : Finset.Icc 1 l ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc_right (by linarith only [wide.1, wide.2, d.zero_le, R.zero_le])
  have near := weighs α t ok (fun x m y k => has x (sub m) y (sub k)) interior F M e more r r0 spreads
  refine (W.killed B U V wide cone spreads.built spreads.fits spreads.src).value_le (σ := σ) (g := (s.degree <| S.N ·)) ?_ (by linarith only [wide.2, d.zero_le, R.zero_le]) r0 e0 ?_
    mem a0 le good (fun i m => ?_) fun i m => (lengths i (rows m)).mono fun q k => ?_
  · exact capped
  · exact near
  · exact W.fills B U V s thin (z := z) (δ := z) (κ := NNReal.mk r r0.le * κ) (rows m) (backs i (rows m)) α0 mτ bears
      ((mul_assoc r κ _).trans_lt ((mul_lt_mul_of_pos_left (lt i (rows m)) r0).trans_eq (by ring))) close flat spreads.built spreads.fits core prod rests
  exact (len_slower (p := p) (S := S) (𝕋 := Diagonal.flatGroundFieldEmbedding (W.Y q).flat.flat) (read F ((W.setting B U V).scene.terms.lift M) q) q i).trans_le k

end FormsAsCovers.Summit.Robustness.Whole.SquareSetting
