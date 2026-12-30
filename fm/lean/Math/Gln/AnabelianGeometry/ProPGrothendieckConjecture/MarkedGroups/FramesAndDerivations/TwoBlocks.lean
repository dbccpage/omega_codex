import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ThickFamily

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
theorem exists_two_block_family {p : ℕ} [Fact p.Prime] {X : Fr p} {σ n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) (fi : HasFiniteImageAtOrigin₂ ρ) :
    ∃ R : X.Q →* Matrix (n ⊕ n) (n ⊕ n) (PS p σ), IsIntegralFamily₂ R ∧ HasFiniteImageAtOrigin₂ R ∧ ∀ T y, (cw T R y).trace = 0 → (cw T ρ y).trace = 0 := by
  have z0 : ‖(0 : ℂ_[p])‖ ≤ 1 ∧ ‖(0 : ℂ_[p]) - 0‖ < 1 := by simp
  let R : X.Q →* Matrix (n ⊕ n) (n ⊕ n) (PS p σ) := ⟨⟨fun q => fromBlocks (ρ q) 0 0 (ρ q), by rw [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩
  refine ⟨R, fun k l I => ?_, fun k l => ?_, fun T y h => ?_⟩
  · rw [← fromBlocks_one]
    rcases k with k | k <;> rcases l with l | l
    exacts [f k l I, ⟨continuous_const, fun _ => z0⟩, ⟨continuous_const, fun _ => z0⟩, f k l I]
  · rcases k with k | k <;> rcases l with l | l
    exacts [fi k l, .const 0, .const 0, fi k l]
  · rw [trace, Fintype.sum_sum_type] at h
    funext I
    exact add_self_eq_zero.1 (congrFun h I)
theorem commutingOperatorTraceZero_of (gd : GoodForCommutatorWords) (hm : CommutatorWordsPairToZero) (ol : PairingLinearKillsScalars) (du : DerivationPairingDuality) (z0 : Z0) : CommutingOperatorTraceZero := by
  intro p _ X σ n _ _ _ _ ρ f M ν T0 nt cm o0 fi y
  rcases M.N.g.eq_zero_or_pos with g0 | g1
  · obtain ⟨Z, e⟩ := z0 p X M g0
    have : Set.range Z.f = Set.range M.f := congrArg (fun a : Σ B : Fr _, (B.Q →* X.Q) × (B.Q →* B.J) × Set B.Q => Set.range a.2.1) e
    obtain ⟨x, h⟩ : M.f y ∈ Set.range Z.f := this ▸ ⟨y, rfl⟩
    exact h ▸ genusZero_TZ_holds p X σ n ρ f Z ν T0 nt cm o0 fi x
  obtain ⟨R', f', fi', h'⟩ := exists_two_block_family f fi
  obtain ⟨R, fR, iR, h⟩ := exists_two_block_family f' fi'
  refine h' _ _ (h _ _ ?_)
  obtain ⟨T, o, -, de⟩ := unipotent_op_holds p X 0 ν nt
  obtain ⟨O, pl⟩ := (unipotent_rp_holds.2 p X σ _ R fR).2.2.2.1 iR
  have eq (k I) : T0 (fun q => R q k k I) = T fun q => R q k k I := by
    obtain ⟨m, r, φ, c, -, e, -⟩ := ((unipotent_an_holds p X).2 _ (I.degree + 1) O.isOpen).2.2
    obtain ⟨x, w⟩ := e _ (pl k k I)
    rw [w, o _ r φ c, o0 _ r φ c]
  obtain ⟨S, s1, s2, s3⟩ := exists_thickening_of_isIntegralFamily unipotent_rp_holds fR
  have fS : HasFiniteImageAtOrigin₂ S := fun k l => by
    have : (fun q => S q k l 0) = fun q => R q k l 0 := funext fun q => by rw [s2, Finsupp.mapDomain_zero]
    exact this ▸ iR k l
  obtain ⟨N, pS⟩ := (unipotent_rp_holds.2 p X _ _ S s1).2.2.2.1 fS
  have dT := de _ _ S s1 fS
  obtain ⟨⟨W, hW⟩, sc⟩ := ol p X _ _ S s1 M _ dT
  replace sc := sc fun c => Matrix.ext fun k l => funext fun I => unipotent_kx_holds p X ν T _ _ _ _ _ (M.con.1 c) (fun e => (M.lop e c).1) nt o N.isOpen (pS k l I)
  have g := (gd p X σ _ R fR M S g1 (by have := Fintype.card_pos (α := n); simp only [Fintype.card_sum]; omega) ⟨s1, s2, s3⟩).1
  obtain ⟨s, Z, s0, h⟩ := du p X _ _ S s1 M _ dT fun D dD zD => by
    obtain ⟨s, s0, m⟩ := g D dD zD
    refine ((hW D).1.1 ((hW D).2 s s0 dD (Submodule.span_le.2 ?_ m))).2
    rintro _ (⟨w, hw, rfl⟩ | ⟨l, hl, e, rfl⟩)
    · exact (hW _).1.2 ⟨(unipotent_rp_holds.2 p X _ _ S s1).2.1 w, hm p X _ _ S s1 M ν T nt cm o fS w hw⟩
    · exact (hW _).1.2 (sc l hl (e.resolve_left id) _ rfl)
  have t := congrArg trace (h y)
  rw [trace_smul, trace_sub, trace_mul_comm, sub_self, smul_eq_mul, mul_eq_zero, or_iff_right s0] at t
  funext I
  have := congrArg (MvPowerSeries.coeff (I.mapDomain .inl)) t
  rw [trace, map_sum, map_zero] at this
  have k (k) : (fun q => S q k k (I.mapDomain .inl)) = fun q => R q k k I := funext fun q => (s2 q k k I).symm
  exact (map_sum (MvPowerSeries.coeff I) _ _).trans (.trans (Finset.sum_congr rfl fun j _ => (congrFun (eq j I) _).trans (congrArg (T · (M.f y)) (k j).symm)) this)
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
