import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.InductiveData
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.GeneralParallelPoint
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.ParallelPointPuritySeparation
open ArtinAllFields.EF ArtinAllFields.EF.ParallelLoci ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP Filter
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [ArtinAllFields.EF.IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : ArtinAllFields.EF.Setting p} {A : D.Cls}

theorem purity_and_separation_conditions (X : ParallelLociChoices W A) {V : ℕ → Ideal (𝔹 (OO W) D)} (loc : RankInduction₂.IsLocal V (genericBlockIdeal (OO W) D))
    (into : ∀ {a n b}, IsSeg D a n b → ∀ᶠ S in high A, ∀ m, X.𝔱.families X.𝔜 a n b S m ≤ RankInduction₂.hecke (galois V (X.𝔜.pt a n) b S m)) :
    ∀ {n b}, IsSeg D 0 n b → ∀ᶠ S in high A, (X.ctx V).IsRegularParallelLift n b S ((X.ctx V).B.P 0 n b S) ∧ ∀ b' ∈ [b, n + 1 + b], (X.ctx V).IsRegularParallelLift _ b' S ((X.ctx V).B.Z 0 n b S) := by
  intro n b s
  have len : D.N ∣ n + n + 1 + 1 := (show n + 1 + (n + 1) = n + n + 1 + 1 by omega) ▸ s.len.add s.len
  have s₁ : IsSeg D 0 (n + n + 1) b := ⟨s.start, len, s.block, by have := s.le; omega⟩
  have s₂ : IsSeg D 0 (n + n + 1) (n + 1 + b) := ⟨s.start, len, s.len.add s.block, by have := s.le; omega⟩
  have c₁ : (Cut.half n true).c + b = b := zero_add b
  have s₁' : IsSeg D 0 (n + n + 1) ((Cut.half n true).c + b) := by rw [c₁]; exact s₁
  have s₁'' : IsSeg D (0 + (Cut.half n true).c) (Cut.half n true).k b := ⟨by simp [Cut.c], s.len, s.block, s.le⟩
  have s₂' : IsSeg D 0 (n + n + 1) ((Cut.half n false).c + b) := s₂
  have s₂'' : IsSeg D (0 + (Cut.half n false).c) (Cut.half n false).k b := ⟨by simpa [Cut.c] using s.len, s.len, s.block, s.le⟩
  have e₁ : ∀ᶠ S in high A, ∀ j : Fin (n + n + 1), (LocalAtP.uP (OO W) D Empty (n + n + 1)).t j ∈ X.B.Z 0 n b S →
      ∃ θ, (X.𝔷.zetaAlphabet true S).Cuts ((X.𝔱.fr (n + n + 1) S).ord _) ((gen ((edgeDivisor D b j).locus (X.𝔜.pt 0 (n + n + 1)) S)).comp (data (OO W) D.K (n + n + 1)).toRingHom) θ ∧
        (X.𝔷.zetaAlphabet true S).IsTheta (X.𝔜.pt 0 (n + n + 1)) (gen ((edgeDivisor D b j).locus (X.𝔜.pt 0 (n + n + 1)) S)) θ := by
    filter_upwards [ThetaMeasures.ParallelSeparationAtLift.z_t X s, ThetaMeasures.ParallelSeparationAtLift.atEdge X (Cut.half n true) s₁' s₁''] with S Z E j hj
    have line := E.line
    rw [c₁] at line
    rw [Z j hj]
    exact line
  have e₂ : ∀ᶠ S in high A, ∀ j : Fin (n + n + 1), (LocalAtP.uP (OO W) D Empty (n + n + 1)).t j ∈ X.B.Z 0 n b S →
      ∃ θ, (X.𝔷.zetaAlphabet true S).Cuts ((X.𝔱.fr (n + n + 1) S).ord _) ((gen ((edgeDivisor D (n + 1 + b) j).locus (X.𝔜.pt 0 (n + n + 1)) S)).comp (data (OO W) D.K (n + n + 1)).toRingHom) θ ∧
        (X.𝔷.zetaAlphabet true S).IsTheta (X.𝔜.pt 0 (n + n + 1)) (gen ((edgeDivisor D (n + 1 + b) j).locus (X.𝔜.pt 0 (n + n + 1)) S)) θ := by
    filter_upwards [ThetaMeasures.ParallelSeparationAtLift.z_t X s, ThetaMeasures.ParallelSeparationAtLift.atEdge X (Cut.half n false) s₂' s₂''] with S Z E j hj
    rw [Z j hj]
    exact E.line
  have hP := ThetaMeasures.ParallelSeparationAtLift.eventually_calm_of_isTheta X loc s (footed_P X.under s) (into s) ((ThetaMeasures.ParallelSeparationAtLift.p_t X (n := n) (b := b)).mono fun _ h j hj => absurd hj (h j))
  have h₁ := ThetaMeasures.ParallelSeparationAtLift.eventually_calm_of_isTheta X loc s₁ (footed_Z X.under s b (by simp)) (into s₁) e₁
  have h₂ := ThetaMeasures.ParallelSeparationAtLift.eventually_calm_of_isTheta X loc s₂ (footed_Z X.under s (n + 1 + b) (by simp)) (into s₂) e₂
  filter_upwards [hP, h₁, h₂] with S a b₁ b₂
  refine ⟨a, fun b' hb => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl
  · exact b₁
  · exact b₂

end ThetaMeasures.ParallelPointPuritySeparation
