import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Periods.ParallelJet
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.Periods.Criterion
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}

set_option maxHeartbeats 800000 in
open FarTwistPeriods in
variable (C 𝔈 B) in
theorem exists_site (ok : Ok C k) (side : up u.1.1 = k.dual) : ∃ σ : Site k u, ∀ (S) (N : Num O C) (P : Pt S N B) (R) (x : Tay N.E _ R) (i b), x.pt = P.a →
    plainSolutionIdeal O 0 D.F S ≤ x.ker → (∀ η, IsJet σ P i x η → ∀ c : Test σ P i b, c.PosGood 𝔈 (σ.rep x η)) →
    ∀ π : LocalGroupEmbedding u, HasPeriod C fun s => π.δ (x.sol.block D 0) s i • (π.U (x.sol.block D 0) s⁻¹)ᵀ := by
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩
  obtain ⟨v, e, cj⟩ := exists_place u
  obtain ⟨𝒯⟩ : Nonempty (Companions₂.Torus v.K) := inferInstance
  obtain ⟨ε, hε⟩ := exists_eps C 𝒯
  obtain ⟨dirs, H⟩ := exists_directions_hasPeriod (ν := Fin (2 * D.b + 1)) 𝒯 k.t C 𝔈 (six_le v) ε hε
  let σ : Site k u := ⟨v, e, cj, side, 𝒯, dirs⟩
  refine ⟨σ, fun S N P R x i b pt sol good π => ?_⟩
  obtain ⟨η, E, E', ξ, J, jet, r, r', rep, conj, tri, hξ, dg, pin⟩ := exists_data σ pt sol i
  have anti {i j} (h : i < j) : D.h j + 2 ≤ D.h i := by have := D.h_gap h; have := D.two_le_κ; omega
  refine pin π (H E E' (-D.h ·) i b ξ J (r'.trans r.symm) conj (fun i j ne => ?_) (fun g i j lt => tri g i j ?_) (fun j => L.Blk.recip_surjective.forall.2 fun s h => ?_) dg
    fun m γ first dir rigid moving j hj c => ?_)
  · have := ne.lt_or_gt.imp anti anti; beta_reduce; rw [le_abs]; omega
  · exact (StrictAnti.lt_iff_gt (f := D.h) fun _ _ h => by have := anti h; omega).1 (neg_lt_neg_iff.1 lt)
  · rw [← chr_wt σ P ok j ((L.Blk.Sen.norm_recip_eq_one s).1 h), ← hξ, ← σ.𝒯.π_recip]; rfl
  rw [r', rep]
  exact good η jet ⟨m, γ, first, dir, rigid, moving, j, hj, fun w => by rw [← hξ, ← σ.𝒯.π_recip]; exact c _⟩

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
