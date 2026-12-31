import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.LeibnizRule.Basic

namespace AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra Filter Topology

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def leib_cat (R n : ℕ) : W0 R n → W0 R n → W0 R n → ℤ :=
  fun w u v => if u.1 ++ v.1 = w.1 then 1 else 0

theorem leib_cat_bil {R n : ℕ} (x y : W0 R n → ℂ_[p]) :
    leib_bil p (leib_cat R n) x y = truncMul x y := by
  funext w
  simp only [leib_bil, leib_cat, truncMul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split_ifs <;> simp

theorem leib_act {V : Type} {R n : ℕ} (μ : V → List (Fin R) → ℤ_[p])
    (B : Matrix (W0 R n) (W0 R n) ℤ_[p]) (v v' : V)
    (h : ∀ w : W0 R n, μ v' w.1 = ∑ w', B w w' * μ v w'.1) :
    infiniteMatrixMulVec p (fun i j => padicIntToComplexPadic p (B i j)) (mu0 p μ n v) = mu0 p μ n v' := by
  funext w
  simp only [app_eq, mu0, h w, map_sum, map_mul]

theorem leib_mult {X : Type} {R n : ℕ} (m : X → W0 R n → ℂ_[p])
    (hs : Submodule.span ℂ_[p] (Set.range m) = ⊤) (A1 A2 A3 : W0 R n → W0 R n → ℂ_[p])
    (h : ∀ v v', infiniteMatrixMulVec p A3 (truncMul (m v) (m v')) =
      truncMul (infiniteMatrixMulVec p A1 (m v)) (infiniteMatrixMulVec p A2 (m v'))) (x y : W0 R n → ℂ_[p]) :
    infiniteMatrixMulVec p A3 (truncMul x y) = truncMul (infiniteMatrixMulVec p A1 x) (infiniteMatrixMulVec p A2 y) := by
  have hx : ∀ x ∈ Submodule.span ℂ_[p] (Set.range m), ∀ v',
      infiniteMatrixMulVec p A3 (truncMul x (m v')) = truncMul (infiniteMatrixMulVec p A1 x) (infiniteMatrixMulVec p A2 (m v')) := by
    intro x hx v'
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨v, rfl⟩ := hx; exact h v v'
    | zero => rw [zero_truncMul, app_zero, app_zero, zero_truncMul]
    | add a b _ _ ha hb => rw [add_truncMul, app_add, app_add, add_truncMul, ha, hb]
    | smul t a _ ha => rw [smul_truncMul, app_smul, app_smul, smul_truncMul, ha]
  have hy : ∀ y ∈ Submodule.span ℂ_[p] (Set.range m),
      infiniteMatrixMulVec p A3 (truncMul x y) = truncMul (infiniteMatrixMulVec p A1 x) (infiniteMatrixMulVec p A2 y) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨v, rfl⟩ := hy; exact hx x (hs ▸ Submodule.mem_top) v
    | zero => rw [truncMul_zero, app_zero, app_zero, truncMul_zero]
    | add a b _ _ ha hb => rw [truncMul_add, app_add, app_add, truncMul_add, ha, hb]
    | smul t a _ ha => rw [truncMul_smul, app_smul, app_smul, truncMul_smul, ha]
  exact hy y (hs ▸ Submodule.mem_top)

theorem leib_leib_of (hS : SpanningStatement p) : DerivativeLeibnizRule p := by
  intro H V _ _ ρ R b μ hμ n f f' f'' Θ1 Θ2 Θ3 hD1 hD2 hD3 x y
  obtain ⟨H1, B1, h1o, h1H, hB1, -, hBD1⟩ := hD1
  obtain ⟨H2, B2, h2o, h2H, hB2, -, hBD2⟩ := hD2
  obtain ⟨H3, B3, h3o, h3H, hB3, -, hBD3⟩ := hD3
  have hHo : IsOpen ((H1 ⊓ H2 ⊓ H3 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (h1o.inter h2o).inter h3o
  have hM : ∀ σ ∈ H1 ⊓ H2 ⊓ H3, ∀ x y,
      infiniteMatrixMulVec p (repMatrixComplexPadic p B3 σ) (leib_bil p (leib_cat R n) x y) =
      leib_bil p (leib_cat R n) (infiniteMatrixMulVec p (repMatrixComplexPadic p B1 σ) x)
        (infiniteMatrixMulVec p (repMatrixComplexPadic p B2 σ) y) := by
    intro σ hσ x y
    obtain ⟨hσ12, hσ3⟩ := Subgroup.mem_inf.1 hσ
    obtain ⟨hσ1, hσ2⟩ := Subgroup.mem_inf.1 hσ12
    rw [leib_cat_bil, leib_cat_bil]
    refine leib_mult p (mu0 p μ n) (hS V R b μ hμ n) _ _ _ (fun v v' => ?_) x y
    rw [← magnusTruncation_mul p hμ]
    have e1 := leib_act p μ (B1 σ) v _ (hB1 ⟨σ, h1H hσ1⟩ hσ1 v)
    have e2 := leib_act p μ (B2 σ) v' _ (hB2 ⟨σ, h1H hσ1⟩ hσ2 v')
    have e3 := leib_act p μ (B3 σ) (v * v') _ (hB3 ⟨σ, h1H hσ1⟩ hσ3 (v * v'))
    show infiniteMatrixMulVec p (fun i j => padicIntToComplexPadic p (B3 σ i j)) _ =
      truncMul (infiniteMatrixMulVec p (fun i j => padicIntToComplexPadic p (B1 σ i j)) _)
        (infiniteMatrixMulVec p (fun i j => padicIntToComplexPadic p (B2 σ i j)) _)
    rw [e1, e2, e3, ← magnusTruncation_mul p hμ]
    congr 1
    rw [map_mul]
    group
  have := leib_rule p (H1 ⊓ H2 ⊓ H3) H1 H2 H3 (repMatrixComplexPadic p B1) (repMatrixComplexPadic p B2) (repMatrixComplexPadic p B3)
    (leib_cat R n) Θ1 Θ2 Θ3 hHo inf_le_right hM hBD1 hBD2 hBD3 x y
  simpa only [leib_cat_bil] using this

end

end AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule
