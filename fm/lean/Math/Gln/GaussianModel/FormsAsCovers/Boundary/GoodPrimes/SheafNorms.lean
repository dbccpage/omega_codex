import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Main

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Limit FormsAsCovers.Tests Set Filter
variable {n : ℕ} {P₀ P : Type} (T : Sheaves P) (Q : T.Ob → Prop)

def norms : Norms P (T.Ob → ℝ) where
  le D t a := T.Additive Q t ∧ ∀ M, Q M → T.Kills D M → |t M| ≤ a * T.mass M
  mono h l k := ⟨h.1, fun M q d => (h.2 M q (T.kills_mono d fun p _ => l p)).trans (mul_le_mul_of_nonneg_right k (T.mass_nonneg M))⟩
  pos h := ⟨h.1, fun M q d => h.2 M q (T.kills_mono d fun p => by simp +contextual [le_of_lt])⟩
  add h k := ⟨h.1.add k.1, fun M q d => by grw [Pi.add_apply, abs_add_le, h.2 M q d, k.2 M q d, add_mul]⟩
  smul r h := ⟨h.1.smul r, fun M q d => by grw [Pi.smul_apply, smul_eq_mul, abs_mul, h.2 M q d, mul_assoc]⟩

variable {T Q} in
theorem cuts_norms {C : ℕ} (thick : T.IsThick Q) (cut : ∀ {ι : Type} [Fintype ι] {D : ι → P → ℝ} {R M}, 1 ≤ R → (∀ i, 0 ≤ D i) →
    (∀ s : Finset ι, T.Dom R (∑ i ∈ s, D i)) → Q M → T.Kills (∑ i, D i) M → T.Built (fun N => Q N ∧ ∃ i, T.Kills (D i) N) ((2 * R) ^ C * T.mass M) M) :
    (norms T Q).Cuts T C := fun _ _ ⟨i⟩ _ _ _ _ one ha pos dom le =>
  ⟨(le i).1, fun _ q k => ((cut one pos dom q k).abs_le thick (fun _ => And.left) (le i).1 ha fun N ⟨q, i, k⟩ => (le i).2 N q k).trans_eq (by ring)⟩

theorem cuts_top : (norms T fun _ => True).Cuts T T.C :=
  cuts_norms T.thick_top fun l p d _ k => (Sheaves.cut_sum l p d k).mono fun _ h => ⟨trivial, h⟩

variable [Divisors P₀] {c : P₀ → Chain n} {f : P → P₀} {𝒱 : PointedCone ℝ (P → ℝ)} {h : P₀ → ℝ} {Y : Space P}

theorem vanishes (hY : ∀ u, IsConvex u → u ∘ f ∈ Y.Convex) (U : HasUnits c) (v : IsBase 𝒱 fun p => c (f p)) (d : ∃ H, Dominates H h)
    (on : OnBoundary 𝒱 (fun p => c (f p)) (h ∘ f)) {b : ℝ} (hb : 1 < b) :
    ∃ S : Set (P → ℝ), S.Countable ∧ S ⊆ Y.Div ∧ ∀ᶠ T in Y.rich, ∀ t, (norms T fun _ => True).IsFar 𝒱 (fun p => c (f p)) S b t →
      ∀ ε > (0 : ℝ), ∀ M, T.Kills (h ∘ f - ε • majorant ∘ f) M → ∀ j, t j M = 0 := by
  refine (rapid.{1} hY U v d on hb).imp fun S h => ⟨h.1, h.2.1, h.2.2.mono fun T h t far ε hε M k j => ?_⟩
  have := T.mass_nonneg M
  refine abs_nonpos_iff.1 (le_of_forall_gt_imp_ge_of_dense fun δ hδ => ?_)
  grw [((h _ _ t (cuts_top T) far j).null hb hε (δ / (T.mass M + 1)) (by positivity)).2 M trivial k, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end FormsAsCovers.Boundary.Good
