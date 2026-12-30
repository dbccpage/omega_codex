import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.CuspidalComponents
import Gln.Functoriality.SmallRank.RealGroups.SmoothVectors.OneVariableEstimates
import Gln.Functoriality.SmallRank.LFunctions.LandauLemma.AbsoluteConvergence
open NumberField Matrix
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ex WeilDeligneTheory SymmetricPowerDeduction.Loc MirabolicRankinSelberg Ms
open AutomorphicComparison (Rp GLv)
theorem Ms.small (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (x : Pt) {n : ℕ} (hn : 0 < n) {ρ : Rp (GLv (Fin n) x.v)} (g : ρ.Good)
    (u : Un ρ.π) {ψ} (gp : GoodPsi x ψ) (gn : Generic ρ ψ) : Small (rec' x _ ρ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have R := Lc.isRec P.ht x
  have g' := (isComplexConjugateRep_conj ρ).good g
  obtain ⟨Λ, S⟩ := exists_whittakerFunctionalData_of_generic gp.1 gp.2 g gn
  have S' : WhittakerFunctionalData (cj ρ).π ψ⁻¹ ((starRingEnd ℂ).toSemilinearMap.comp (Λ.comp (ofC ρ.Y) : _ →ₛₗ[starRingEnd ℂ] _)) :=
    ⟨cont_inv gp.1, inv_ne_one.2 gp.2, g'.1, g'.2, fun a ha y => by
      show starRingEnd ℂ (Λ (ρ.π a y)) = _ * starRingEnd ℂ (Λ y)
      rw [S.w a ha, map_mul, AddChar.inv_apply', Circle.coe_inv_eq_conj], fun z => S.ne (LinearMap.ext fun y =>
        (map_eq_zero (starRingEnd ℂ)).1 (LinearMap.congr_fun z y))⟩
  obtain ⟨B, p, pd, inv⟩ := id u
  have u' : Un (cj ρ).π := ⟨LinearMap.mk₂'ₛₗ _ _ (fun a b => B (ofC _ b) (ofC _ a)) (by simp) (by simp) (by simp) (by simp),
    ⟨fun a b => p.symm _ _, fun a => p.pos _⟩, pd, fun h a b => inv h b a⟩
  have du : IsDual ρ (cj ρ) := ⟨(B.comp (ofC _)).flip, fun z => by
    obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    exact hy (pd y (LinearMap.congr_fun (LinearMap.congr_fun z y) y)), fun h a b => inv h b a⟩
  have gn' : Generic (cj ρ) ψ := by
    have := S'.flip
    rw [inv_inv] at this
    exact Red.gen_iff.2 ⟨_, this.ne, this.w⟩
  obtain ⟨Q, Qd, ε, h⟩ := P.jacquetPiatetskiShapiroShalika x _ _ ρ (cj ρ) ψ hn hn g g' gp gn gn'
  have k := R.pair _ _ _ _ _ _ _ _ hn hn g g' gp gn gn' h
  have d := R.dual _ _ _ g g' du
  have sy := flip_of (W.laws x) (d.symm.trans (langlandsParam_complexConjugate W P.ht P.z1 P.z93 g (isComplexConjugateRep_conj _)))
  rcases h with h | h | ⟨_, h, -⟩
  · exact absurd h.1 (lt_irrefl _)
  · exact absurd h.1 (lt_irrefl _)
  intro a ha
  by_contra! c
  refine no_pole h ?_ (s := ((|a.2| - -|a.2| : ℝ) : ℂ)) (by rw [Complex.ofReal_re]; linarith) ?_
  · rintro _ ⟨_, a, _, b, Φ, c, rfl⟩
    obtain ⟨y, rfl⟩ := S.wh.1 a
    obtain ⟨y', rfl⟩ := S'.wh.1 b
    exact psi_hol S S' u u' y y' ⟨Φ, c⟩
  · rw [(k _).1, d]
    refine zero (W.laws x) ?_ (neg_mem sy ha).2 (neg_mem sy ha).1
    have e : (trivialIrreducibleWeilCharacter x.k x.P).1 (Phi x.k x.P) = 1 := trivialIrreducibleWeilCharacter_apply (W.weil.phi x).1
    exact (if_pos fun _ hg => trivialIrreducibleWeilCharacter_apply ((W.weil.le x).1 hg)).trans (by simp [locOf, e])
theorem cuspidal_exponents_small (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems) (B : T.LocalComponentsAdmissible) : CuspidalExponentsSmall := fun x n π hn u =>
  have h := (B _ n π x.v).1
  Ms.small W P x hn h.1 (un_of_unitary_of_isLoc u h) ⟨StrongMultiplicityOne₂.psi_cont _, StrongMultiplicityOne₂.psi_ne _⟩ (loc_gen hn h)
end LocalHarmonicAnalysis
