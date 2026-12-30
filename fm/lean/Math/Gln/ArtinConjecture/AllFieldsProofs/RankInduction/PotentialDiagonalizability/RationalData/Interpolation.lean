import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Functoriality
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Perturbation.Main
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.FamilyStep
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.EqualData
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Symmetry
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.RationalInterpolation.LineNearness
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem ratInterp (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {E' : PadicCoeffField p}
    [FiniteDimensional ℚ_[p] E'] (h : E ≤ E') (lam : SgK B.𝒦 E → Fin n → ℕ) (δ : Dat (liftLam lam) (inc h))
    (H : Subgroup (Γ p)) (hR : Rational B.𝒦 B.M ϖ δ H) :
    ∃ κ m : ℕ, ∀ (δ₁ δ₂ : Dat (liftLam lam) (inc h)) (H₁ H₂ : Subgroup (Γ p)) (ρ₁ ρ₂ : Γ p → GL (Fin n) (OE E')),
      δ₁.A0 = δ.A0 → δ₂.A0 = δ.A0 → (∀ i j, IsSmallInDeRham p _ κ m ((δ₁.γ.val - δ.γ.val) i j)) →
      (∀ i j, IsSmallInDeRham p _ κ m ((δ₂.γ.val - δ.γ.val) i j)) → GalOnK B.𝒦 ϖ δ₁ H₁ ρ₁ → GalOnK B.𝒦 ϖ δ₂ H₂ ρ₂ →
      IsFiniteSubextensionGroup B.M H₁ → IsFiniteSubextensionGroup B.M H₂ → ConnectsWithin B.M (toL ρ₁) (toL ρ₂) := by
  obtain ⟨A, _, _, S, -⟩ := (PadicHodge.bas p).U E' 1 inferInstance (by simp) (by simp)
  have hA := ((PadicHodge.bas p).N.fin E' inferInstance).1
  obtain ⟨δA, o1, -⟩ := ((PadicHodge.bas p).L _ E n (liftLam lam) _ δ hA).map A S.o (S.res h).o S.coef rfl
  have hRA : Rational B.𝒦 B.M ϖ δA H := ((ratMap B ϖ δ).2.2 S.o δA rfl o1).1 H hR
  obtain ⟨κ₀, m₀, hn⟩ := ((PadicHodge.bas p).L _ E n (liftLam lam) _ δA S.coef).near
  obtain ⟨κ₁, m₁, hu⟩ := lemma6Coef B ϖ hE lam S.coef δA
  have hD := (PadicHodge.bas p).D A S.coef
  refine ⟨max κ₀ κ₁, max m₀ m₁, fun δ₁ δ₂ H₁ H₂ ρ₁ ρ₂ a1 a2 n1 n2 g1 g2 om1 om2 => ?_⟩
  have nl := ArtinAllFieldsProofs.LinearInterpolationNearness.line_near h S o1 n1 n2
  obtain ⟨δs, -, s2⟩ := hn _ fun i j => (nl i j).mono hD (le_max_left _ _) (le_max_left _ _)
  have fixL : ∀ g ∈ H₁ ⊓ H₂, δs.γ.val.map (gD A g) = δs.γ.val := fun g hg => by
    ext i j
    have b1 := congrFun (congrFun (g1.fixγ g hg.1) i) j
    have b2 := congrFun (congrFun (g2.fixγ g hg.2) i) j
    have b3 : gD A g S.sD = S.sD := by rw [Dom.sD, gD_rD_eq_rD_galois, Mor.morphism_map_coeff]; rfl
    simp only [Matrix.map_apply] at b1 b2
    simp [s2, b3, ← xD_gD_comm, b1, b2]
  let H' : Subgroup (Γ p) := H ⊓ (H₁ ⊓ H₂)
  have hR' : Rational B.𝒦 B.M ϖ δA H' :=
    ⟨le_inf hRA.geM (le_inf om1.2 om2.2), inf_le_left.trans hRA.le, hRA.fixA0,
      fun g hg => hRA.fixγ g hg.1, fun g hg => hRA.res g hg.1⟩
  obtain ⟨δ', ρ, H₀, e1, e2, oH₀, hg⟩ := hu H' hR' δs.γ
    (fun i j => ⟨H₁ ⊓ H₂, g1.op.inter g2.op, fun g hg => by
      simpa using congrFun (congrFun (fixL g hg) i) j⟩)
    (fun g hg => fixL g hg.2)
    (fun i j => by rw [s2]; exact (nl i j).mono hD (le_max_right _ _) (le_max_right _ _))
  have key : ∀ (x : S.X) (δ'' : Dat (liftLam lam) (inc h)) (H'' : Subgroup (Γ p))
      (ρ'' : Γ p → GL (Fin n) (OE E')), δ''.A0 = δ.A0 → GalOnK B.𝒦 ϖ δ'' H'' ρ'' → IsFiniteSubextensionGroup B.M H'' →
      δ'.γ.val.map (xD (S.pt x)) = δ''.γ.val.map (xD (inc (S.le x))) →
      ConnectsWithin B.M (toL ρ'') (toL (ptR (S.res h) x ρ)) := fun x δ'' H'' ρ'' a g om e => by
    have := S.fin x
    have hx := ((PadicHodge.bas p).N.fin _ (S.fin x)).1
    obtain ⟨d1, b1, -⟩ := ((PadicHodge.bas p).L _ E n (liftLam lam) _ δ'' hA).map _ (inc (S.le x))
      (inc (h.trans (S.le x))) hx rfl
    obtain ⟨d2, b2, -⟩ := ((PadicHodge.bas p).L _ E n (liftLam lam) _ δ' S.coef).map _ (S.pt x)
      (inc (h.trans (S.le x))) hx ((S.res h).pt_o x)
    have c1 := ((ratMap B ϖ δ'').2.2 (inc (S.le x)) d1 rfl b1).2 H'' ρ'' g
    have c2 := ((ratMap B ϖ δ').2.2 (S.pt x) d2 ((S.res h).pt_o x) b2).2 H₀ ρ hg
    refine ratEq B ϖ hE (h.trans (S.le x)) lam (Units.ext ?_) (Units.ext ?_) c1 c2 om oH₀
    · rw [b1.2.1, b2.2.1, e1, o1.2.1, a, Matrix.map_map]
      congr 1; funext y; rw [Function.comp_apply, mx_B_mx_B_eq_comp, S.pt_o x]
    · rw [b1.2.2, b2.2.2, e]
  refine ((key S.x0 δ₁ H₁ ρ₁ a1 g1 om1 ?_).trans
    (.single (.inr (famStep B ϖ hE lam (S.res h) δ' H₀ ρ hg oH₀ S.x0 S.x1)))).trans
    (connectsWithin_symm B.M (key S.x1 δ₂ H₂ ρ₂ a2 g2 om2 ?_))
  · ext i j; simp [e2, s2, S.sD_pt, S.s0, xD_xD_eq_comp, S.pt_o]
  · ext i j; simp [e2, s2, S.sD_pt, S.s1, xD_xD_eq_comp, S.pt_o]
end ArtinAllFieldsProofs.PotentialDiagonalisability
