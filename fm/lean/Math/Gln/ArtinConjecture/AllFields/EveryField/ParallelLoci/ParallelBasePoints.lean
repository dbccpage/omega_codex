import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelFoot.Main
namespace ArtinAllFields.EF.ParallelLoci
open RankInduction₂ LocalAtP Filter
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {A : D.Cls} {n b : ℕ}
variable {O : Type} [CommRing O] [IsScal p O] (B : Bases O A) (𝔜 : Chain O A)

def HasParallelBasePoint (a b : ℕ) (𝔭 : D.K.Lev → Ideal (PlainUniversalRingEmpty O D n)) : Prop := ∃ S₀ 𝔣, D.IsLevel A.set S₀ ∧ Purity₃.Foot b (𝔜.pt a n) S₀ 𝔣 ∧ (p : 𝒰 O D.K n) ∉ 𝔣 ∧
  ∀ᶠ S in high A, ∃ 𝔮 𝔷, RankInduction₂.Nice ((RankInduction₂.blk D b).locus (𝔜.pt a n) S) 𝔮 (𝔜.pt a n) ∧ LocalAtP.Lifts 𝔮 (𝔭 S) ∧ 𝔮 ≤ 𝔷 ∧
    Purity₃.Btw ((Purity₃.zer D b (Purity₃.outside D b)).all O n S) 𝔷 𝔣 ∧ LocalAtP.Lifts (RankInduction₂.summand 𝔷 b (2 * D.b)) (B.P (a + b) _ 0 S)

variable {B 𝔜} (h : B.Under 𝔜) {a : ℕ} (s : IsSeg D a n b)

theorem HasParallelBasePoint.of {𝔭 : _ → Ideal (PlainUniversalRingEmpty O D n)} (f : LocalAtP.ParallelFoot.HasUniversalFoot B 𝔜 a b 𝔭) : HasParallelBasePoint B 𝔜 a b 𝔭 := by
  obtain ⟨S, 𝔣, l, f, c, H⟩ := f
  exact ⟨S, 𝔣, l, f, c, high_le (H.mono fun _ ⟨𝔷, N, li, le, w, _, _, k⟩ => ⟨_, 𝔷, N, li, le, w, k⟩)⟩

include h s
theorem footed_P : HasParallelBasePoint B 𝔜 a b (B.P a n b) := .of (LocalAtP.ParallelFoot.footed_P h s.le)
theorem footed_Z : ∀ b' ∈ [b, n + 1 + b], HasParallelBasePoint B 𝔜 a b' (B.Z a n b) := fun _ m => .of (LocalAtP.ParallelFoot.footed_Z h s.le m)

end ArtinAllFields.EF.ParallelLoci
