import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Galois.UniformBoundaryCondition
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.RankOne
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [IsIso D.B] {V : Values D.B .one}

theorem exists_isXi (hV : V.Laws) (std : V.IsStd) (C : Coef p) (b t : Bool) (S : Set (Place p)) [Fact (IsLevel D.K.toSubgroup S)] :
    ∃ n c, IsXi (n := n) D b S (fun T _ => V.Θ₁ D.K C (br D b) T t) c := by
  have G := RankOneConditions.ground D.K1_le_K le_rfl
  obtain ⟨Y⟩ := RankOneConditions.nonempty D.B C G.mu
  have one {g : D.K.toSubgroup} (h : g.1 ∈ D.K1) : sgn D b g = 1 := by cases b; exacts [rfl, (D.mem_Kω.1 (D.K1_le_Kω h)).2]
  have triv (w) (m : w ∈ pPlaces p) (g : D.K.toSubgroup) (h : g.1 ∈ w.D) := one (D.K1_split w m ⟨h, D.K_le_F g.2⟩)
  refine ⟨_, Y.cond (toCl _ S) t, rfl, fun κ _ _ f hf => Y.indep f hf _ (fun w m g h => by simp [triv w m g h]) t, fun T _ le z hz => ?_⟩
  obtain ⟨Δ, h, X, e⟩ := Y.exists_xi (ν := br D b) (s := sgn D b) (fun g => by cases b; exacts [Int.cast_one.symm, rfl]) (fun g e => one (D.K1_fixed g e)) triv
    (fun w _ g h => one (D.K1_unram w ⟨h, D.K_le_F g.2⟩)) hz
  refine ⟨_, Δ, Y.down_cond le t, h, .trans ?_ (.of_eq (congrFun e t))⟩
  exact (std.rankOne G (isPadicAvatar_triv D.B D.K C) (hV.hasΘ_lim (isLim_triv D.B D.K C) (isFix_branchCharacter D b) fun g => X.ν_eq g ▸ intCast_mem _ _) X).1 t

end ArtinSoluble.L.Fam
