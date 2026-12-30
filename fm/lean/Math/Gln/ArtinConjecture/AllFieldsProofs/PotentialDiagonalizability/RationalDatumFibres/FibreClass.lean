import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Interpolation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Approximation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Functoriality
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Symmetry
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.FamilyStep
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RationalDatumFibres
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem fib51Chain (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) (lam : SgK B.𝒦 E → Fin n → ℕ) {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : PadicHodge.Dom E A)
    (δ : Dat (liftLam lam) S.o) (H : Subgroup (Γ p)) (hR : Rational B.𝒦 B.M ϖ δ H) (x y : S.X)
    (δx : Dat (liftLam lam) (inc (S.le x))) (δy : Dat (liftLam lam) (inc (S.le y)))
    (hx : Over (S.pt x) δ δx) (hy : Over (S.pt y) δ δy) (ρ ρ' : LRep p n) :
    IsAttachedWithin B.𝒦 B.M ϖ δx ρ → IsAttachedWithin B.𝒦 B.M ϖ δy ρ' → ConnectsWithin B.M ρ ρ' := by
  intro hρ hρ'
  have : FiniteDimensional ℚ_[p] (S.fld x) := S.fin x
  have : FiniteDimensional ℚ_[p] (S.fld y) := S.fin y
  have hB := PadicHodge.bas p
  have hD := hB.D _ S.coef
  have mx := (ratMap B ϖ δ).2.2 (S.pt x) δx (S.pt_o x) hx
  have my := (ratMap B ϖ δ).2.2 (S.pt y) δy (S.pt_o y) hy
  obtain ⟨κ₀, m₀, hi⟩ := ratInterp B ϖ hE (S.le x) lam δx H (mx.1 H hR)
  obtain ⟨κ₁, m₁, hj⟩ := ratInterp B ϖ hE (S.le y) lam δy H (my.1 H hR)
  obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, o1⟩ :=
    ratApprox B ϖ hE lam S.coef δ H hR (max κ₀ κ₁) (max m₀ m₁)
  obtain ⟨dx, bx, -⟩ := (hB.L _ E n (liftLam lam) _ δ₁ S.coef).map _ (S.pt x) _
    (hB.N.fin _ (S.fin x)).1 (S.pt_o x)
  obtain ⟨dy, by', -⟩ := (hB.L _ E n (liftLam lam) _ δ₁ S.coef).map _ (S.pt y) _
    (hB.N.fin _ (S.fin y)).1 (S.pt_o y)
  have gx := ((ratMap B ϖ δ₁).2.2 (S.pt x) dx (S.pt_o x) bx).2 H₁ ρ₁ g1
  have gy := ((ratMap B ϖ δ₁).2.2 (S.pt y) dy (S.pt_o y) by').2 H₁ ρ₁ g1
  obtain ⟨δ₂, H₂, ρ₂, a2, n2, g2, o2, r2⟩ := hρ κ₀ m₀
  obtain ⟨δ₃, H₃, ρ₃, a3, n3, g3, o3, r3⟩ := hρ' κ₁ m₁
  have ex := hi δ₂ dx H₂ H₁ ρ₂ _ a2 (bx.eq hx a1) n2
    (bx.near hx fun i j => (n1 i j).mono hD (le_max_left _ _) (le_max_left _ _)) g2 gx o2 o1
  have ey := hj δ₃ dy H₃ H₁ ρ₃ _ a3 (by'.eq hy a1) n3
    (by'.near hy fun i j => (n1 i j).mono hD (le_max_right _ _) (le_max_right _ _)) g3 gy o3 o1
  have ef : ConnectsWithin B.M _ _ := .single (.inr (famStep B ϖ hE lam S δ₁ H₁ ρ₁ g1 o1 x y))
  exact ((r2.trans ex).trans ef).trans ((connectsWithin_symm B.M ey).trans (connectsWithin_symm B.M r3))

end ArtinAllFieldsProofs.RationalDatumFibres
