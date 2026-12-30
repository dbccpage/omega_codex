import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.BlockDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.TwistWeights
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.LocalCohomology
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.FarTwists
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Rigidity
open Filter Topology
namespace ArtinSoluble.L.Crys.Site.Frames
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] (F : S.Frames) {χ χ₀ : S.X} {b : S.β}

theorem exists_equiv (h : χ ∈ S.gen) (b) : ∃ e : S.Z b χ ≃ₗ[A] S.Block b χ, ∀ w, (F.F b.1).shift (S.shift b χ) (e w) = S.cls b χ w :=
  let e := LinearEquiv.ofBijective _ (CrystallineBlocks.shift_bijective F (b := b) (h.2 _).flat)
  ⟨.trans (.ofBijective _ (CrystallineBlocks.bijective h.1 b)) e.symm, fun _ => e.apply_symm_apply _⟩

theorem exists_isSec (h : χ₀ ∈ S.gen ∨ ∃ i, S.Special i χ₀) {P : BallNeighbourhood χ₀} {w} (k : P.Sec (F.blocks.hi b) w) :
    ∃ (f : S.X → C) (s : ∀ χ, S.Block b χ), Chars.Approx P.U f ∧ f χ₀ ≠ 0 ∧ Blk.IsSec (Chars.monomials S.G C) P.U s ∧
      ∀ᶠ χ in P.ballZariskiNhds, (F.F b.1).shift (S.shift b χ) (s χ) = S.cls b χ (f χ • w χ) := by
  rcases h with h | ⟨i, h⟩
  · exact CrystallineBlocks.exists_isSec F h.1 (.inl (h.2 _).flat) k
  refine CrystallineBlocks.exists_isSec F h.clean ((em _).imp h.flat fun n _ _ => ?_) k
  obtain ⟨u, j⟩ := b
  obtain rfl : u = S.v := (not_not.1 (not_or.1 n).2).1
  exact CrystallineBlocks.off_special h fun e => n (.inl (congrArg _ e))

theorem density (h : χ₀ ∈ S.gen) (s : Bool) (x : ∀ b, S.Basis b χ₀)
    (Q : MvPolynomial (Σ b : S.β, Fin (S.a b.1) × Fin (2 * S.a b.1)) (S.X → A)) (reg : ∀ (P : BallNeighbourhood χ₀) m, P.RegOn S.gen (Q.coeff m))
    (z : S.Mostly fun χ => ∀ w : ∀ b : S.β, Fin (S.a b.1) → S.H b.1 → A, (∀ b k, w b k ∈ F.blocks.half s b χ) →
      (∀ b k, w b k = ∑ l, w b k ((x b).g l) • (x b).κ l χ) → (∀ b l, (x b).κ l χ ∈ S.Z b χ) →
      Q.eval₂ (Pi.evalRingHom _ χ) (fun j => w j.1 j.2.1 ((x j.1).g j.2.2)) = 0) (m) : Q.coeff m χ₀ = 0 :=
  CrystallineBlocks.density F h s x Q reg z m

theorem laws : F.blocks.Laws where
  flat _ _ := CrystallineBlocks.flat F
  rank _ _ h _ := CrystallineBlocks.rank F h
  far _ _ h _ := CrystallineBlocks.far F h
  rigid _ h _ _ _ x y _ := CrystallineBlocks.rigid F h x y

end ArtinSoluble.L.Crys.Site.Frames
