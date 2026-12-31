import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Classification.ChangeOfParameters
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Classification.DatumExistence

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ+ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}

theorem exists_kummerCocycle_parameter_ratio₃ (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) (h1 : E1 G = ⊤) {v : Fin (G.r + 1)} {b : FlagAtVertex G v}
    {s s' : (C v).M} (hs : (C v).Par b s) (hs' : (C v).Par b s') : ∃ (u : Qb p) (κ : Γ → ProfiniteInt₂),
      IsProfiniteKummerCocycle ε u κ ∧ ((C v).b b).1.valuation (s' / s - algebraMap (Qb p) (C v).M u) < 1 := by
  refine (ClassGroupPTorsion.C.exists_value_thm ((C v).b b) (g := s' / s)
    ((((C v).b b).1.valuation_le_one_iff _).1 (valuation_uniformizer_div_eq_one hs.1 hs'.1).le)).elim fun u hu => ?_
  refine (exists_compatible_roots u).elim fun ρ hρ => ?_
  have K := kummer_cocycle_continuousOn_and_mul hK hS hp hH hG hε hC b
  refine K.2.1.exists.elim fun O o => ?_
  have K1 := (K.2.2 O o).1
  have K2 := (K.2.2 O o).2
  refine (K2 s hs).1.elim fun κ c => (K2 s' hs').1.elim fun κ' c' => ?_
  refine (((K2 s hs).2 κ c).2.2.2 s' κ' ρ hs' c' (by rw [hρ.1]; exact hu) hρ.2).elim fun a ha => ?_
  have m := flagStabiliser_le_vertexStabiliser₂ hS hp hH hG b
  refine (Classical.axiomOfChoice (exists_mem_flagStabiliser_proj_eq hS hp hH hG h1 b.1)).elim fun t ht => ?_
  refine ⟨u, fun σ => κ' ⟨_, m (ht σ).1⟩ - κ ⟨_, m (ht σ).1⟩ - (chF π (t σ) - 1) * a,
    ⟨ρ, hρ.1, hρ.2, fun σ l => ?_⟩, hu⟩
  exact (congrArg (fun z : Γ => (z : padicAbsGaloisGroup p) (ρ l)) (ht σ).2.symm).trans
    (ha ⟨_, m (ht σ).1⟩ ((K1 _).2 (ht σ).1) l)

theorem kummerCocycle_sub_eq_coboundary_of_parameter_change (hK : NodalCurveGraphOfGroups.KummerCocycleProperties p) (hS : Stab_Cut p) (hp : p ≠ 2) (hH : IsClosedSurfaceGroupExtension p π α β x) (hG : Nod p π x g G)
    (hε : IsCompatiblePrimitiveRootSystem₃ ε) (hC : IsCurveStabilizerProfinite C ε h) {v : Fin (G.r + 1)} {b : FlagAtVertex G v}
    {s s' : (C v).M} (hs : (C v).Par b s) (hs' : (C v).Par b s') {O O' : ValuationSubring (Fx (C v).π)}
    (o : (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O) (o' : (C v).IsPlaceWithCyclicStabiliser (inc G v) b (yAt G v b) O') {κ κ' : VertexStabiliser₂ G v → ProfiniteInt₂}
    (c : IsKummerCocycleAt (C v) ε O s κ) (c' : IsKummerCocycleAt (C v) ε O' s' κ') {u : Qb p} {l : Γ → ProfiniteInt₂} (hl : IsProfiniteKummerCocycle ε u l)
    (hu : ((C v).b b).1.valuation (s' / s - algebraMap (Qb p) (C v).M u) < 1) :
    ∃ a : ProfiniteInt₂, ∀ e : VertexStabiliser₂ G v, (e : E) ∈ St G b.1 → κ' e - κ e - (chF π e - 1) * a = l (π e) := by
  have h0 : u ≠ 0 := uniformizer_ratio_residue_ne_zero hs.1 hs'.1 hu
  refine hl.elim fun ρ hρ => ?_
  have hu' : ((C v).b b).1.valuation (s' / s - algebraMap (Qb p) (C v).M (ρ 1)) < 1 := by
    rw [hρ.1]
    exact hu
  have K := kummer_cocycle_continuousOn_and_mul hK hS hp hH hG hε hC b
  have e1 : O' = O := K.2.1.unique o' o
  subst e1
  have K1 := (((K.2.2 O' o).2 s hs).2 κ c).2.2.2 s' κ' ρ hs' c' hu' hρ.2.1
  refine K1.imp fun a ha e he => profiniteInt_eq_of_rootSystem_pow_mul_eq hε (hρ.1.trans_ne h0) hρ.2.1 fun m => ?_
  exact (ha e (((K.2.2 O' o).1 e).2 he) m).symm.trans (hρ.2.2 (π e) m)

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
