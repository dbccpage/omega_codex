import Gln.ArtinConjecture.AllFieldsProofs.Selmer.LiftingObstruction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.DualHypothesis
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.DefectAnnihilation
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.DecompositionGroupBounds
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.Smoothness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SquareZeroLiftDefects
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E : PField p}

theorem cone_killed {D : Setting p} {A : D.Cls} (S₀ : A.Level) {S : D.K.Lev} (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S)
    (hN : ¬ p ∣ n + 1) {R : Type} [CommRing R] [IsLocalRing R] [Finite R] (hp : (p : R) = 0)
    (P : Sol D.K n R) (hP : IsSol S P) (hη : ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → P.η v = 0)
    (f : D.K.G → D.K.G → Mat n R) (w : WildPrime D.K → D.K.G → Mat n R) (e : TamePrime D.K → Mat n R) (ho : IsLiftObstruction S (Base.of P) f w e)
    (hf0 : ∀ g h, (f g h * P.x (g * h)⁻¹).trace = 0) (hw0 : ∀ v (g : Dec v.1), (w v ↑g * (P.x ↑g * P.j v)⁻¹).trace = 0)
    (he0 : ∀ v, (e v * P.x (tau v.1)⁻¹).trace = 0)
    (u : R) (hu : DualSelmerCondition S (Base.of P) S₀.1 u) :
    Killed S (Base.of P) u f w e := by
  have hNu := ArtinAllFieldsProofs.TraceZeroAdjointModule.unit_of (R := R) hp hN
  obtain ⟨U, hU, hUn, hc, hL⟩ := smul_obstruction_end (K := D.K.K) (S := S.set) (σ := ArtinAllFieldsProofs.TraceZeroAdjointModule.LevelPrime S)
    (v := ArtinAllFieldsProofs.TraceZeroAdjointModule.pl) (ρ := ArtinAllFieldsProofs.TraceZeroAdjointModule.traceZeroAdjointRep hP.rep) (ρ' := ArtinAllFieldsProofs.TraceZeroAdjointModule.dualTraceZeroAdjointRep p hP.rep) (B := ArtinAllFieldsProofs.TraceZeroAdjointModule.evB p n R)
    (ArtinAllFieldsProofs.TraceZeroAdjointModule.totallyComplex D.K) (ArtinAllFieldsProofs.TraceZeroAdjointModule.isLevel S) (ArtinAllFieldsProofs.TraceZeroAdjointModule.isReps S) (ArtinAllFieldsProofs.TraceZeroAdjointModule.isDual hp hP.rep)
    (ArtinAllFieldsProofs.TraceZeroAdjointModule.trivialOn_inertia_traceZeroAdjointRep hP) (fun i => ArtinAllFieldsProofs.TraceZeroAdjointModule.SelmerLocalCondition₂ P hP.rep i) (ArtinAllFieldsProofs.TraceZeroAdjointModule.coboundaries_le_selmerLocalCondition_le_cocycles hP)
    (ArtinAllFieldsProofs.TraceZeroAdjointModule.smulHom u) (ArtinAllFieldsProofs.TraceZeroAdjointModule.smulHomD p u) (ArtinAllFieldsProofs.TraceZeroAdjointModule.smul_comm_rho hP.rep u)
    (ArtinAllFieldsProofs.TraceZeroAdjointModule.smulHomD_comm_dualTraceZeroAdjointRep hP.rep u) (ArtinAllFieldsProofs.TraceZeroAdjointModule.smul_adj u) (ArtinAllFieldsProofs.TraceZeroAdjointModule.lc_smul hP u)
    (ArtinAllFieldsProofs.TraceZeroAdjointModule.hk S₀ hS hSA hN hp P hP hη u hu) (ArtinAllFieldsProofs.TraceZeroAdjointModule.obstruction_cochain_mem_Z2 hP hNu ho hf0) (ArtinAllFieldsProofs.TraceZeroAdjointModule.cc_unram hP hNu ho)
    (ArtinAllFieldsProofs.TraceZeroAdjointModule.tt P hNu ho) (ArtinAllFieldsProofs.TraceZeroAdjointModule.tt_smooth hP hNu ho)
    (fun i a b ha hb => ArtinAllFieldsProofs.TraceZeroAdjointModule.tt_triv hP hNu ho hf0 hw0 i a b ha hb)
  exact ArtinAllFieldsProofs.TraceZeroAdjointModule.killed_of hP hNu ho hf0 hw0 u U hU hUn hc hL

end ArtinAllFieldsProofs.SquareZeroLiftDefects
