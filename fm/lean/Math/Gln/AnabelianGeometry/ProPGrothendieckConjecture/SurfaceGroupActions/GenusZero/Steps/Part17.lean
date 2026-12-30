import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.MovedGeneratorStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
theorem TZ_of_RP_OP_KX_KZ_GZ : FamiliesFromGenerators₂ → FamilyOperatorExists → KX → OperatorDifferentialVanishes → GoodThickeningExists → OperatorKillsTraces := by
  intro rp op kx kz gz p _ X σ n _ _ _ _ ρ f M ν T0 nt cm o0 fi y
  obtain ⟨T, o, -, de⟩ := op p X 0 ν nt
  obtain ⟨O, pl⟩ := (rp.2 p X σ n ρ f).2.2.2.1 fi
  have eq (k I) : T0 (fun q => ρ q k k I) = T fun q => ρ q k k I := by
    obtain ⟨m, r, φ, c, -, e, -⟩ := ((unipotent_an_holds p X).2 _ (I.degree + 1) O.isOpen).2.2
    obtain ⟨x, w⟩ := e _ (pl k k I)
    rw [w, o _ r φ c, o0 _ r φ c]
  let R : X.Q →* Matrix (n ⊕ n) (n ⊕ n) (PS p σ) := ⟨⟨fun q => fromBlocks (ρ q) 0 0 (ρ q), by rw [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩
  have z0 : ‖(0 : ℂ_[p])‖ ≤ 1 ∧ ‖(0 : ℂ_[p]) - 0‖ < 1 := by simp
  have fR : IsIntegralFamily₂ R := fun k l I => by
    rw [← fromBlocks_one]
    rcases k with k | k <;> rcases l with l | l
    exacts [f k l I, ⟨continuous_const, fun _ => z0⟩, ⟨continuous_const, fun _ => z0⟩, f k l I]
  obtain ⟨⟨S, s1, s2, s3⟩, g⟩ := gz p X σ _ R fR
  have fS : HasFiniteImageAtOrigin₂ S := fun k l => by
    have : (fun q => S q k l 0) = fun q => R q k l 0 := funext fun q => by rw [s2, Finsupp.mapDomain_zero]
    rw [this]
    rcases k with k | k <;> rcases l with l | l
    exacts [fi k l, .const 0, .const 0, fi k l]
  obtain ⟨N, pS⟩ := (rp.2 p X _ _ S s1).2.2.2.1 fS
  obtain ⟨s, Z, s0, h⟩ := ((g M S 0 ⟨.inl (Classical.arbitrary n), .inr (Classical.arbitrary n), Sum.inl_ne_inr⟩ ⟨s1, s2, s3⟩).2.2 _ (de _ _ S s1 fS) fun c => Matrix.ext fun k l => funext fun I =>
    kx p X ν T _ _ _ _ _ (M.con.1 c).1 (fun e => (M.lop e c).1) nt o N.isOpen (pS k l I)).1 (kz p X _ _ S s1 M ν T nt cm o fS)
  have t := congrArg trace (h y)
  rw [trace_smul, trace_sub, trace_mul_comm, sub_self, smul_eq_mul, mul_eq_zero, or_iff_right s0] at t
  funext I
  have := congrArg (MvPowerSeries.coeff (I.mapDomain .inl)) t
  rw [trace, map_sum, map_zero, Fintype.sum_sum_type] at this
  have k (k) : (fun q => S q k k (I.mapDomain .inl)) = fun q => R q k k I := funext fun q => (s2 q k k I).symm
  have u : ∑ k, T (fun q => ρ q k k I) (M.f y) + ∑ k, T (fun q => ρ q k k I) (M.f y) = 0 :=
    .trans (congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => congrArg (T · (M.f y)) (k (.inl j)).symm) (Finset.sum_congr rfl fun j _ => congrArg (T · (M.f y)) (k (.inr j)).symm)) this
  refine (map_sum (MvPowerSeries.coeff I) _ _).trans (.trans (Finset.sum_congr rfl fun j _ => congrFun (eq j I) _) (add_self_eq_zero.1 u))
end ProPGrothendieck.SurfaceGroupOuterActions.K
