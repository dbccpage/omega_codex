import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ArchimedeanFactors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.FunctionalEquation
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.UnitaryQuotient
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.EigenvalueStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.SphericalVector
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.ChebotarevDegreeOne
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.EllipticCurves.OverCMFields.ConductorStatements
import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.Discriminant
section
open Complex
noncomputable section
namespace ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
theorem pair_cases {x y u v : ℂ} (h : x ::ₘ {y} = u ::ₘ {v}) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons] at h
  have hx : x ∈ ({u, v} : Multiset ℂ) := h ▸ by simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · left; refine ⟨rfl, ?_⟩
    simpa [Multiset.insert_eq_cons] using h
  · right; refine ⟨rfl, ?_⟩
    rw [Multiset.pair_comm u x] at h
    simpa [Multiset.insert_eq_cons] using h
theorem gam_shift (s : ℂ) (hs : s ≠ 1 / 2) :
    (Gammaℂ (s - 1 / 2))⁻¹ = (s - 1 / 2) / (2 * Real.pi) * (Gammaℂ (s + 1 / 2))⁻¹ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e := Gammaℂ_add_one (s := s - 1 / 2) (sub_ne_zero.2 hs)
  rw [show s - 1 / 2 + 1 = s + 1 / 2 by ring] at e
  rw [e, show Gammaℂ (s - 1 / 2) * (s - 1 / 2) / 2 / Real.pi = Gammaℂ (s - 1 / 2) * ((s - 1 / 2) / (2 * Real.pi)) by ring,
    mul_inv, ← mul_assoc, mul_comm _ (Gammaℂ (s - 1 / 2))⁻¹, mul_assoc,
    mul_inv_cancel₀ (div_ne_zero (sub_ne_zero.2 hs) (mul_ne_zero two_ne_zero hpi)), mul_one]
theorem gam_cplx (a : Fin 2 → ℤ × ℂ)
    (hp : ((Finset.univ.val.map a).map fun b => b.2 + (b.1 : ℂ) / 2) = {1 / 2, -1 / 2})
    (hq : ((Finset.univ.val.map a).map fun b => b.2 - (b.1 : ℂ) / 2) = {1 / 2, -1 / 2}) :
    ∃ (h : ℂ → ℂ) (σ : ℂ), σ ^ 2 = 1 ∧ (∀ s, h (1 - s) = σ * h s) ∧
      ∀ s, s ≠ 1 / 2 → h s ≠ 0 ∧ ∏ i, RankinSelbergTheory.iC (a i).1 (s + (a i).2) = h s * (Gammaℂ (s + 1 / 2))⁻¹ ^ 2 ∧
        ∏ i, RankinSelbergTheory.iC (a i).1 (s - (a i).2) = h s * (Gammaℂ (s + 1 / 2))⁻¹ ^ 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have e : Finset.univ.val.map a = {a 0, a 1} := by
    rw [Fin.univ_val_map]; simp [List.ofFn_succ, Multiset.insert_eq_cons]; rfl
  rw [e] at hp hq
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at hp hq
  simp only [Fin.prod_univ_two]
  generalize (a 0).1 = l0 at hp hq ⊢
  generalize (a 1).1 = l1 at hp hq ⊢
  generalize (a 0).2 = z0 at hp hq ⊢
  generalize (a 1).2 = z1 at hp hq ⊢
  have key : ∀ x0 x1 y0 y1 : ℂ, x0 = z0 + l0 / 2 → x1 = z1 + l1 / 2 → y0 = z0 - l0 / 2 → y1 = z1 - l1 / 2 →
      (l0 : ℂ) = x0 - y0 ∧ z0 = (x0 + y0) / 2 ∧ (l1 : ℂ) = x1 - y1 ∧ z1 = (x1 + y1) / 2 := by
    intro x0 x1 y0 y1 h1 h2 h3 h4; subst h1 h2 h3 h4; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have c0 : ∀ l : ℤ, (l : ℂ) = 0 → l = 0 := fun l h => by exact_mod_cast h
  have c1 : ∀ l : ℤ, (l : ℂ) = 1 → l = 1 := fun l h => by exact_mod_cast h
  have cm : ∀ l : ℤ, (l : ℂ) = -1 → l = -1 := fun l h => by exact_mod_cast h
  have S1 : ∃ (h : ℂ → ℂ) (σ : ℂ), σ ^ 2 = 1 ∧ (∀ s, h (1 - s) = σ * h s) ∧ ∀ s, s ≠ 1 / 2 → h s ≠ 0 ∧
      RankinSelbergTheory.iC 1 (s + 0) * RankinSelbergTheory.iC (-1) (s + 0) = h s * (Gammaℂ (s + 1 / 2))⁻¹ ^ 2 :=
    ⟨fun _ => 1, 1, by norm_num, fun s => by ring, fun s _ => ⟨one_ne_zero, by simp [RankinSelbergTheory.iC]; ring⟩⟩
  have S2 : ∃ (h : ℂ → ℂ) (σ : ℂ), σ ^ 2 = 1 ∧ (∀ s, h (1 - s) = σ * h s) ∧ ∀ s, s ≠ 1 / 2 → h s ≠ 0 ∧
      RankinSelbergTheory.iC 0 (s + 1 / 2) * RankinSelbergTheory.iC 0 (s + -1 / 2) = h s * (Gammaℂ (s + 1 / 2))⁻¹ ^ 2 :=
    ⟨fun s => (s - 1 / 2) / (2 * Real.pi), -1, by norm_num, fun s => by ring, fun s hs =>
      ⟨div_ne_zero (sub_ne_zero.2 hs) (mul_ne_zero two_ne_zero hpi), by
        simp only [RankinSelbergTheory.iC, Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero]
        rw [show s + -1 / 2 = s - 1 / 2 by ring, gam_shift s hs]; ring⟩⟩
  rcases pair_cases hp with ⟨p0, p1⟩ | ⟨p0, p1⟩ <;> rcases pair_cases hq with ⟨q0, q1⟩ | ⟨q0, q1⟩
  · obtain ⟨a0, b0, a1, b1⟩ := key _ _ _ _ p0.symm p1.symm q0.symm q1.symm
    rw [c0 l0 (by rw [a0]; ring), c0 l1 (by rw [a1]; ring), b0, b1]
    obtain ⟨h, σ, h1, h2, h3⟩ := S2
    exact ⟨h, σ, h1, h2, fun s hs => ⟨(h3 s hs).1, by rw [← (h3 s hs).2]; norm_num, by rw [← (h3 s hs).2]; first | (congr 1 <;> congr 1 <;> ring1) | (rw [mul_comm]; congr 1 <;> congr 1 <;> ring1)⟩⟩
  · obtain ⟨a0, b0, a1, b1⟩ := key _ _ _ _ p0.symm p1.symm q0.symm q1.symm
    rw [c1 l0 (by rw [a0]; ring), cm l1 (by rw [a1]; ring), b0, b1]
    obtain ⟨h, σ, h1, h2, h3⟩ := S1
    exact ⟨h, σ, h1, h2, fun s hs => ⟨(h3 s hs).1, by rw [← (h3 s hs).2]; norm_num, by rw [← (h3 s hs).2]; first | (congr 1 <;> congr 1 <;> ring1) | (rw [mul_comm]; congr 1 <;> congr 1 <;> ring1)⟩⟩
  · obtain ⟨a0, b0, a1, b1⟩ := key _ _ _ _ p0.symm p1.symm q0.symm q1.symm
    rw [cm l0 (by rw [a0]; ring), c1 l1 (by rw [a1]; ring), b0, b1]
    obtain ⟨h, σ, h1, h2, h3⟩ := S1
    exact ⟨h, σ, h1, h2, fun s hs => ⟨(h3 s hs).1, by rw [← (h3 s hs).2]; norm_num; ring, by rw [← (h3 s hs).2]; first | (congr 1 <;> congr 1 <;> ring1) | (rw [mul_comm]; congr 1 <;> congr 1 <;> ring1)⟩⟩
  · obtain ⟨a0, b0, a1, b1⟩ := key _ _ _ _ p0.symm p1.symm q0.symm q1.symm
    rw [c0 l0 (by rw [a0]; ring), c0 l1 (by rw [a1]; ring), b0, b1]
    obtain ⟨h, σ, h1, h2, h3⟩ := S2
    exact ⟨h, σ, h1, h2, fun s hs => ⟨(h3 s hs).1, by rw [← (h3 s hs).2]; norm_num; ring, by rw [← (h3 s hs).2]; first | (congr 1 <;> congr 1 <;> ring1) | (rw [mul_comm]; congr 1 <;> congr 1 <;> ring1)⟩⟩
end ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
variable {k : Fld} [NumberField k] [IsCMField k]
theorem empty_case : IsEmpty (RP k) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem two_mul_card_complexPlaces₃ : 2 * Fintype.card (CP k) = Module.finrank ℚ k :=
  by
  rw [IsTotallyComplex.finrank (K := k)]; congr 1
  simp only [InfinitePlace.nrComplexPlaces, Fintype.card_eq_nat_card]
theorem ind_ex (π : Cusp k (Fin 2)) (w : CP k) : ∃ a : Fin 2 → ℤ × ℂ, π.parC w = Finset.univ.val.map a ∧
    ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2), IsGK P ∧ Maps (jC w) P π.1 := by
  obtain ⟨a, -, ea, ma⟩ := RankinSelbergTheory.UnitaryExponents.par_mem π w
  exact ⟨a, ea, _, le_rfl, AutomorphicRepresentationsGL.Loc.isGK_span_prin, ma⟩
set_option maxHeartbeats 800000 in
theorem cuspidal_functional_equation (π : Cusp k (Fin 2)) (hu : π.Unitary) (hcc : π.IsCC (Hecke.one k))
    (hinf : ∀ w : CP k, pz (π.parC w) = {1 / 2, -1 / 2} ∧ antiholomorphicExponents (π.parC w) = {1 / 2, -1 / 2}) :
    ∃ (L Λ : ℂ → ℂ) (A : ℝ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ 0 < A ∧ (w = 1 ∨ w = -1) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (L s)) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = (A : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧
      ∀ s, Λ (1 - s) = w * Λ s := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have := empty_case (k := k)
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.exists_localFactors_eq_parameter π
  have sd : ∀ v : TotallyRealModularity.Pl k, dualP (Cusp.par (ptV k v) π) = Cusp.par (ptV k v) π := fun v =>
    ((congrArg (fun c => Cusp.par (ptV k v) c) (TotallyRealModularity.ArchimedeanFactorCancellation.dual_self π hcc)).symm.trans
      (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 2 (ptV k v) π).1).symm
  have hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v s => by
    rw [hPd, hP, sd]
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J).1
    (fun t ⟨h, _⟩ => by omega)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 2 1 π (Hecke.one k).cusp two_pos one_pos hu u'
  have G := hab π (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, A, hA, hE⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.eps_prod π ε hε
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := TotallyRealModularity.ArchimedeanFactorCancellation.functional_equation_identity G J hd dF lF cE
  choose pa hpa hI using ind_ex π
  obtain ⟨c, c0, hg⟩ := RankinSelbergTheory.Main.gj0 k 2 π (Hecke.one k).cusp (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w i => (pa w i).1) (fun w i => (pa w i).2) _ _ _ _ a b two_pos hu u' ⟨fun w => isEmptyElim w, hI⟩
    UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one G
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply, add_zero] at hg
  choose h σ hσ hh hY using fun w => gam_cplx (pa w) (by rw [← hpa w]; exact (hinf w).1) (by rw [← hpa w]; exact (hinf w).2)
  have eY : ∀ t : ℂ, t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (t + (pa w i).2)) =
      (∏ w, h w t) * (Gammaℂ (t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w t ht).2.1
  have eY' : ∀ t : ℂ, 1 - t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (1 - t - (pa w i).2)) =
      (∏ w, h w (1 - t)) * (Gammaℂ (1 - t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w (1 - t) ht).2.2
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.core (F := F) (a := a) (b := b) (E := fun s => ∏ᶠ v, ε v s)
    (H := fun t => ∏ w, h w t) (c := c) (σ := ∏ w, σ w) (C := C) (d := 2 * Fintype.card (CP k)) hA dF G.2.1 G.2.2.2.1
    hE (by rw [← Finset.prod_pow]; simp [hσ]) (fun s => by simp [hh, Finset.prod_mul_distrib])
    (fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => (hY w s hs).1) hFE (fun s hs => by
      have h1 : 1 - s ≠ 1 / 2 := fun e => hs (by linear_combination -e)
      have := hg s
      rw [eY s hs, eY' s h1] at this
      exact this)
  refine ⟨F, Λ, A, w, dF, dΛ, hA, hw, fun s hs => TotallyRealModularity.ArchimedeanFactorCancellation.conv π hu P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J v s hs) dF lF s hs,
    fun s hs => by rw [hpos s hs, two_mul_card_complexPlaces₃], hfe⟩
end ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.GodementJacquetRankOne
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity TotallyRealModularity.ArchimedeanFactorCancellation
open AutomorphicComparison (Rp GLv)
variable {k : Fld} [NumberField k]
theorem jf1 [Fact CharCusp] (π : Cusp k (Fin 1)) : ∃ (P Pd : Pl k → Polynomial ℂ) (ε : Pl k → ℂ → ℂ),
    RankinSelbergTheory.AreFiniteLocalFactors π (Hecke.one k).cusp P Pd ε ∧
    (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) π) s) ∧
    (∀ v s, (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (Cusp.par (ptV k v) π)) s) ∧
    ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s := by
  let c' : Cusp k (Fin 1) := (Hecke.one k).cusp
  have gp : ∀ v, GoodPsi (ptV k v) (psi (ptV k v)) := fun v => (WeilDeligneTheory.psi'.std _).2
  have sh := fun v => RankinSelbergTheory.Main.sha k 1 π v (psi (ptV k v)) one_pos (gp v).1 (gp v).2
  have sh' := fun v => RankinSelbergTheory.Main.sha k 1 c' v (psi (ptV k v)) one_pos (gp v).1 (gp v).2
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) 1 1 (π.loc v) (c'.loc v) (psi (ptV k v)) one_pos one_pos
    (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2
  have o : ∀ v, rec' (ptV k v) (Fin 1) (c'.loc v) = {((locOf (ptV k v)).one, 0)} := fun v => ArtinSatoTate.GodementJacquetFromRankinSelberg.one_par (ptV k v)
  have R := fun v s => ((LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 (ptV k v)).pair 1 1 (π.loc v) (c'.loc v) (psi (ptV k v)) (P v)
    (Pd v) (ε v) one_pos one_pos (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (h v) s
  refine ⟨P, Pd, ε, h, fun v s => ?_, fun v s => ?_, fun v s => ?_⟩
  · refine (R v s).1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.2.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
theorem finite_non_spherical_places_rank_one (π : Cusp k (Fin 1)) : {v : Pl k | ¬ (nPsi (ptV k v) (psi (ptV k v)) = 0 ∧ (π.loc v).Sph)}.Finite := by
  have := Filter.eventually_cofinite.1 ((LocalCoefficients.wlf.psi.ae k).and (LocalHarmonicAnalysis.NumberFieldFlath.flath π).unr)
  refine this.subset fun v hv h' => hv ⟨h'.1, h'.2 _ (LocalCoefficients.locF_holds _ 1 π v).1⟩
theorem unramified_parameter_of_spherical₂ (π : Cusp k (Fin 1)) {v : Pl k} (h : (π.loc v).Sph) : Unr (Cusp.par (ptV k v) π) :=
  ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 1 (ptV k v) π).2.2.2.2.2.1).1 h
theorem finprod_epsilon_eq_const_mul_cpow₂ (π : Cusp k (Fin 1)) (ε : Pl k → ℂ → ℂ)
    (hε : ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s) :
    ∃ (C : ℂ) (A : ℝ), 0 < A ∧ ∀ s, ∏ᶠ v, ε v s = C * (A : ℂ) ^ (-s) := by
  set T := (finite_non_spherical_places_rank_one π).toFinset
  have e1 : ∀ s, ∏ᶠ v, ε v s = ∏ v ∈ T, ε v s := fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      rw [Set.Finite.coe_toFinset]
      intro hc
      exact hv ((hε v s).trans (LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 hc.1 (unramified_parameter_of_spherical₂ π hc.2)))
  obtain ⟨C, A, hA, e⟩ := exists_multiset_prod_eq_mul_cpow T.val (fun v s => ε v s) fun v _ => by
    obtain ⟨c, A, hA, e⟩ := eps_shape (ptV k v) (Cusp.par (ptV k v) π)
    exact ⟨c, A, hA, fun s => (hε v s).trans (e s)⟩
  exact ⟨C, A⁻¹, inv_pos.2 hA, fun s => by rw [e1, ← flip_pow hA]; exact e s⟩
set_option maxHeartbeats 800000 in
theorem hasProd_local_factors_rank_one [Fact CharCusp] (π : Cusp k (Fin 1)) (hu : π.Unitary) (hD : ∀ t, ¬ RankinSelbergTheory.Du π (Hecke.one k).cusp t) (P : Pl k → Polynomial ℂ)
    (hP : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) π) s)
    (hN : ∀ v (s : ℂ), 1 ≤ s.re → (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0)
    {f : ℂ → ℂ} (df : Differentiable ℂ f) (hf : RankinSelbergTheory.HasEulerProductFarRight P 1 f) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (f s) := by
  set S := (Filter.eventually_cofinite.1 (LocalHarmonicAnalysis.NumberFieldFlath.flath π).unr).toFinset
  have sph : ∀ v ∉ S, (π.loc v).Sph := fun v hv => by
    rw [Set.Finite.mem_toFinset] at hv
    exact (not_not.1 hv) _ (LocalCoefficients.locF_holds _ 1 π v).1
  have ex : ∀ v ∉ S, ∃ α : Fin 1 → ℂ, HeckeM (π.loc v) α ∧ sat (Cusp.par (ptV k v) π) = ms α := fun v hv => by
    obtain ⟨z, h1, -, h3⟩ := Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (x := ptV k v)
      (LocalCoefficients.locF_holds _ 1 π v).1.1 (sph v hv)
    exact ⟨_, h1, h3⟩
  choose! α hα using ex
  obtain ⟨L, dL, -, hL, -⟩ := (RankinSelbergTheory.Main.part k 1 1 π (Hecke.one k).cusp S α (fun _ _ => 1) one_pos one_pos hu
    BaseChangeAndInduction.Ar.one_unitary (fun v hv => (hα v hv).1) (fun v _ => AutomorphicTensorProduct.one_hecke (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) v)).1
    hD
  have fac : ∀ v ∉ S, ∀ t, RankinSelbergTheory.eul (α v) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v : ℂ) ^ (-t)) = ParameterLFactorInv (Cusp.par (ptV k v) π) t :=
    fun v hv t => by
      rw [parameterLFactorInv_eq_prod_sat_of_unr _ (unramified_parameter_of_spherical₂ π (sph v hv)), (hα v hv).2, residueCard_cast_eq₄ v]
      simp only [RankinSelbergTheory.eul, ms, mul_one, Multiset.map_map, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_one, Function.comp_def]
      rfl
  obtain ⟨M, hMdef⟩ : ∃ M : ℂ → ℂ, M = fun t => L t * ∏ v ∈ S, ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-t)))⁻¹ :=
    ⟨_, rfl⟩
  have hM : ∀ t : ℂ, 1 < t.re → HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-t)))⁻¹) (M t) := fun t ht => by
    have e : (fun v : {v // v ∉ S} => ((P v.1).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-t)))⁻¹) =
        fun v => (RankinSelbergTheory.eul (α v.1) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-t)))⁻¹ :=
      funext fun v => by rw [fac v.1 v.2 t, hP]
    have h2 : HasProd (fun v : {v // v ∉ S} => ((P v.1).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-t)))⁻¹) (L t) := by
      rw [e]; exact hL t ht
    rw [hMdef]
    show HasProd _ (L t * _)
    rw [mul_comm]
    exact (Finset.hasProd S (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-t)))⁻¹)).mul_compl h2
  have q0' : ∀ v : Pl k, (SymplecticTransfer.qv v : ℂ) ≠ 0 := fun v => by rw [← residueCard_cast_eq₄]; exact q0 _
  have dM : DifferentiableOn ℂ M {t | 1 < t.re} := by
    rw [hMdef]
    exact fun t ht => (dL t).mul (DifferentiableAt.fun_finsetProd fun v _ => ((P v).differentiable.differentiableAt.comp t
      ((differentiableAt_id.neg).const_cpow (Or.inl (q0' v)))).inv (hN v t (le_of_lt ht))) |>.differentiableWithinAt
  obtain ⟨x₀, hx⟩ := hf
  have U : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have ev : (f - M) =ᶠ[𝓝 (((max x₀ 1 + 1 : ℝ)) : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show max x₀ 1 < (((max x₀ 1 + 1 : ℝ)) : ℂ).re by simp)] with t ht
    obtain ⟨a, ha, e⟩ := hx t (lt_of_le_of_lt (le_max_left _ _) ht)
    have := ha.unique (hM t (lt_of_le_of_lt (le_max_right _ _) ht))
    simp [e, this]
  have eq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((df.differentiableOn.sub dM).analyticOnNhd U) (convex_halfSpace_re_gt 1).isPreconnected
    (show (((max x₀ 1 + 1 : ℝ)) : ℂ) ∈ {t : ℂ | 1 < t.re} by simp) ev
  have e1 : f s = M s := sub_eq_zero.1 (eq hs)
  rw [e1]
  convert hM s hs using 2 with v
  rw [hP]
theorem fe1 [Fact CharCusp] {π : Cusp k (Fin 1)} {P Pd : Pl k → Polynomial ℂ} {ε : Pl k → ℂ → ℂ} {a b : ℂ → ℂ}
    (G : RankinSelbergTheory.Gam π (Hecke.one k).cusp a b) (J : RankinSelbergTheory.AreFiniteLocalFactors π (Hecke.one k).cusp P Pd ε)
    {F F' : ℂ → ℂ} (dF : Differentiable ℂ F) (dF' : Differentiable ℂ F') (hF : RankinSelbergTheory.HasEulerProductFarRight P 1 F) (hF' : RankinSelbergTheory.HasEulerProductFarRight Pd 1 F')
    (cE : Continuous fun s => ∏ᶠ v, ε v s) :
    ∀ s, F s * b s = a s * (∏ᶠ v, ε v s) * F' (1 - s) := by
  obtain ⟨da, db, -, -, h⟩ := G
  obtain ⟨f, g, Q, df, dg, dQ, Q0, lf, lg, e⟩ := h P Pd ε J
  obtain ⟨x0, h0⟩ := hF
  obtain ⟨x3, h3⟩ := hF'
  obtain ⟨x1, h1⟩ := lf
  obtain ⟨x2, h2⟩ := lg
  have ef : f = fun s => Q s * F s := eq_far df (dQ.mul dF) (max x0 x1) fun s hs => by
    obtain ⟨a0, p0, e0⟩ := h0 s (lt_of_le_of_lt (le_max_left _ _) hs)
    obtain ⟨a1, p1, e1⟩ := h1 s (lt_of_le_of_lt (le_max_right _ _) hs)
    rw [e1, e0, p1.unique p0]; simp
  have eg : g = fun s => Q (1 - s) * F' s :=
    eq_far dg ((dQ.comp ((differentiable_const 1).sub differentiable_id)).mul dF') (max x3 x2) fun s hs => by
      obtain ⟨a0, p0, e0⟩ := h3 s (lt_of_le_of_lt (le_max_left _ _) hs)
      obtain ⟨a2, p2, e2⟩ := h2 s (lt_of_le_of_lt (le_max_right _ _) hs)
      rw [e2, e0, p2.unique p0]; simp
  have key : ∀ s, Q s * (F s * b s - a s * (∏ᶠ v, ε v s) * F' (1 - s)) = 0 := fun s => by
    have := e s
    simp only [ef, eg, sub_sub_cancel] at this
    linear_combination this
  intro z
  have := eq_of_ev (Φ := fun s => F s * b s - a s * (∏ᶠ v, ε v s) * F' (1 - s))
    ((dF.continuous.mul db.continuous).sub ((da.continuous.mul cE).mul
      (dF'.continuous.comp (continuous_const.sub continuous_id)))).continuousAt
    (by filter_upwards [ev_ne dQ Q0 z] with s hs; exact (mul_eq_zero.1 (key s)).resolve_left hs)
  exact sub_eq_zero.1 this
end ModularityOverCMFields.GodementJacquetRankOne
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (Isob cf satI)
def FunctionalEquationHeckePair : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (χ₁ χ₂ : Cusp k (Fin 1)),
  AutomorphicTensorProduct.Unit ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) →
  (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) φ = {1 / 2, -1 / 2}) →
  (∀ᶠ v in Filter.cofinite, (satI ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v).prod = 1) →
  ∃ (L Λ : ℂ → ℂ) (A' : ℝ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ 0 < A' ∧ (w = 1 ∨ w = -1) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k =>
      (ParameterLFactorInv (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k)) s)⁻¹) (L s)) ∧
    (∀ s : ℂ, 0 < s.re → Λ s = (A' : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧
    ∀ s, Λ (1 - s) = w * Λ s
theorem exists_cusp_eq_cf_of_rank {k : Fld} [NumberField k] {n : ℕ} (p : AutomorphicTensorProduct.CF k) (h : p.rk = n) (hn : 0 < n) :
    ∃ φ : Cusp k (Fin n), p = cf φ hn := by
  subst h
  exact ⟨p.f, rfl⟩
theorem shape {k : Fld} [NumberField k] (A : Isob k) (r : AutomorphicTensorProduct.rank A = 2) :
    (∃ π : Cusp k (Fin 2), A = {cf π two_pos}) ∨
      ∃ χ₁ χ₂ : Cusp k (Fin 1), A = {cf χ₁ one_pos, cf χ₂ one_pos} := by
  induction A using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.rank] at r
  | cons a B _ =>
    have ha : 0 < a.rk := a.2
    rcases Multiset.empty_or_exists_mem B with rfl | ⟨b, hb⟩
    · simp only [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons, Multiset.sum_zero, add_zero] at r
      obtain ⟨φ, rfl⟩ := exists_cusp_eq_cf_of_rank a r two_pos
      exact Or.inl ⟨φ, rfl⟩
    · obtain ⟨C, rfl⟩ := Multiset.exists_cons_of_mem hb
      simp only [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons] at r
      have hb' : 0 < b.rk := b.2
      have C0 : C = 0 := by
        by_contra hne
        obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hne
        have := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem AutomorphicTensorProduct.CF.rk hc)
        have hc' : 0 < c.rk := c.2
        omega
      subst C0
      obtain ⟨φ, rfl⟩ := exists_cusp_eq_cf_of_rank a (by simp at r; omega) one_pos
      obtain ⟨ψ, rfl⟩ := exists_cusp_eq_cf_of_rank b (by simp at r; omega) one_pos
      exact Or.inr ⟨φ, ψ, rfl⟩
end ModularityOverCMFields.RankTwoIsobaricFunctionalEquation
namespace ModularityOverCMFields.Zz
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicTensorProduct (Isob cf satI)
theorem feC (hab : ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.FunctionalEquationHeckePair) : FEc := by
  intro k _ _ A hU hr hinf hp
  rcases ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.shape A hr with ⟨π, rfl⟩ | ⟨χ₁, χ₂, rfl⟩
  · have hu : π.Unitary := hU _ (Multiset.mem_singleton_self _)
    have hcc : π.IsCC (Hecke.one k) := TotallyRealModularity.cc k 2 π two_pos hu (hp.mono fun v h => by
      show (AutomorphicTensorProduct.sat (π.loc v)).prod = 1
      simpa [AutomorphicTensorProduct.satI] using h)
    have hi : ∀ w : CP k, pz (π.parC w) = {1 / 2, -1 / 2} ∧ antiholomorphicExponents (π.parC w) = {1 / 2, -1 / 2} := fun w => by
      have e1 := hinf w.1.embedding
      have e2 := hinf (ComplexEmbedding.conjugate w.1.embedding)
      simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at e1 e2
      rw [RankinSelbergTheory.UnitaryExponents.inf_emb] at e1
      rw [RankinSelbergTheory.UnitaryExponents.inf_conj] at e2
      exact ⟨e1, e2⟩
    obtain ⟨L, Λ, A', w, h1, h2, h3, h4, h5, h6, h7⟩ := ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.cuspidal_functional_equation π hu hcc hi
    have e : ∀ v : TotallyRealModularity.Pl k, LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) {cf π two_pos} = Cusp.par (ptV k v) π := fun v => by
      simp [LocalLanglandsCorrespondence.parI]
    exact ⟨L, Λ, A', w, h1, h2, h3, h4, fun s hs => by simpa only [e] using h5 s hs, h6, h7⟩
  · exact hab k χ₁ χ₂ hU hinf hp
end ModularityOverCMFields.Zz
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.GodementJacquetRankOne
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity
open AutomorphicTensorProduct (Isob cf satI)
variable {k : Fld} [NumberField k]
theorem sph_ae (χ : Cusp k (Fin 1)) : ∀ᶠ v in cofinite, (χ.loc v).Sph :=
  (Filter.eventually_cofinite.2 (finite_non_spherical_places_rank_one χ)).mono fun _ h => h.2
theorem sat_one {χ : Cusp k (Fin 1)} {v : AutomorphicTensorProduct.Pl k} (h : (χ.loc v).Sph) : ∃ α, AutomorphicTensorProduct.sat (χ.loc v) = {α} := by
  obtain ⟨z, h1, -, -⟩ := Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (x := ptV k v) (LocalCoefficients.locF_holds _ 1 χ v).1.1 h
  exact ⟨_, (AutomorphicTensorProduct.sat_of_hecke h1).trans (by simp [ms]; rfl)⟩
theorem dual_eq (hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne) (χ₁ χ₂ : Cusp k (Fin 1)) (u₁ : χ₁.Unitary) (u₂ : χ₂.Unitary)
    (h : ∀ᶠ v in cofinite, (satI ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v).prod = 1) : χ₂ = χ₁.dual := by
  have e := hS k {cf χ₂ one_pos} {cf χ₁.dual one_pos} (by simpa [AutomorphicTensorProduct.Unit] using u₂)
    (by simpa [AutomorphicTensorProduct.Unit] using AutomorphicRepresentationsGL.Cusp.Unitary.dual u₁) (by
      filter_upwards [h, sph_ae χ₁, sph_ae χ₂, sph_ae χ₁.dual] with v hv a b c
      obtain ⟨α, hα⟩ := sat_one a
      obtain ⟨β, hβ⟩ := sat_one b
      have hd := BaseChangeAndInduction.sat_dual (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) χ₁ one_pos a c
      simp only [satI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, Multiset.prod_add, hα, hβ,
        Multiset.prod_singleton] at hv
      simp only [satI, Multiset.singleton_bind, hβ, hd, hα, Multiset.map_singleton]
      rw [eq_inv_of_mul_eq_one_right hv])
  have e' := congrArg Subtype.val (Multiset.singleton_inj.1 e)
  exact eq_of_heq (Sigma.mk.inj_iff.1 e').2
theorem shape1 {l : ℤ} {z : ℂ} (hz : |z.re| < 1 / 2) (p : z + l / 2 = 1 / 2 ∨ z + l / 2 = -1 / 2)
    (q : z - l / 2 = 1 / 2 ∨ z - l / 2 = -1 / 2) : l.natAbs = 1 ∧ z = 0 := by
  have bad : ∀ c : ℂ, (c = 1 / 2 ∨ c = -1 / 2) → z = c → False := by
    rintro c (rfl | rfl) rfl <;> norm_num [abs_lt] at hz
  rcases p with p | p <;> rcases q with q | q
  · exact (bad _ (Or.inl rfl) (by linear_combination (p + q) / 2)).elim
  · have hl : (l : ℂ) = 1 := by linear_combination p - q
    have : l = 1 := by exact_mod_cast hl
    subst this
    exact ⟨rfl, by simp at p q; linear_combination (p + q) / 2⟩
  · have hl : (l : ℂ) = -1 := by linear_combination p - q
    have : l = -1 := by exact_mod_cast hl
    subst this
    exact ⟨rfl, by simp at p q; linear_combination (p + q) / 2⟩
  · exact (bad _ (Or.inr rfl) (by linear_combination (p + q) / 2)).elim
theorem exists_principal_series_complex_rank_one (π : Cusp k (Fin 1)) (w : CP k) : ∃ a : Fin 1 → ℤ × ℂ, π.parC w = {a 0} ∧
    ∃ P ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC (a i).1 (a i).2), IsGK P ∧ Maps (jC w) P π.1 := by
  obtain ⟨a, -, ea, ma⟩ := RankinSelbergTheory.UnitaryExponents.par_mem π w
  exact ⟨a, by rw [ea]; simp, _, le_rfl, AutomorphicRepresentationsGL.Loc.isGK_span_prin, ma⟩
theorem eq_half_or_neg_half_of_add_eq {x y : ℂ} (h : ({x} : Multiset ℂ) + {y} = {1 / 2, -1 / 2}) :
    (x = 1 / 2 ∨ x = -1 / 2) ∧ (y = 1 / 2 ∨ y = -1 / 2) := by
  rw [Multiset.singleton_add, Multiset.insert_eq_cons] at h
  rcases ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.pair_cases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨.inl a, .inr b⟩
  · exact ⟨.inr a, .inl b⟩
theorem inf_sh (χ₁ χ₂ : Cusp k (Fin 1)) (u₁ : χ₁.Unitary) (u₂ : χ₂.Unitary)
    (hinf : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) φ = {1 / 2, -1 / 2}) (w : CP k)
    {a b : ℤ × ℂ} (ha : χ₁.parC w = {a}) (hb : χ₂.parC w = {b}) :
    (a.1.natAbs = 1 ∧ a.2 = 0) ∧ (b.1.natAbs = 1 ∧ b.2 = 0) := by
  have e1 := hinf w.1.embedding
  have e2 := hinf (ComplexEmbedding.conjugate w.1.embedding)
  simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind] at e1 e2
  rw [RankinSelbergTheory.UnitaryExponents.inf_emb, RankinSelbergTheory.UnitaryExponents.inf_emb, ha, hb] at e1
  rw [RankinSelbergTheory.UnitaryExponents.inf_conj, RankinSelbergTheory.UnitaryExponents.inf_conj, ha, hb] at e2
  simp only [pz, antiholomorphicExponents, Multiset.map_singleton] at e1 e2
  have p := eq_half_or_neg_half_of_add_eq (by rw [e1, Multiset.insert_eq_cons])
  have q := eq_half_or_neg_half_of_add_eq (by rw [e2, Multiset.insert_eq_cons])
  have ma := (RankinSelbergTheory.Main.ms k 1 χ₁ one_pos u₁).2 w _ (RankinSelbergTheory.UnitaryExponents.par_mem χ₁ w) a (by simp [ha])
  have mb := (RankinSelbergTheory.Main.ms k 1 χ₂ one_pos u₂).2 w _ (RankinSelbergTheory.UnitaryExponents.par_mem χ₂ w) b (by simp [hb])
  exact ⟨shape1 ma p.1 q.1, shape1 mb p.2 q.2⟩
theorem not_dual_trivial_character (χ : Cusp k (Fin 1)) (w : CP k) {a : ℤ × ℂ} (ha : χ.parC w = {a}) (h1 : a.1.natAbs = 1) (t : ℝ) :
    ¬ RankinSelbergTheory.Du χ (Hecke.one k).cusp t := by
  rintro ⟨h, e⟩
  change _ = χ.dual at e
  have e1 := congrArg (fun c => Cusp.parC c w) e
  rw [TotallyRealModularity.ChebotarevDegreeOne₃.parC_twAbs₂, ((LocalCoefficients.locInf k 1 χ).2 w).2.1, ha,
    Hecke.complexParam_cusp_eq LocalCoefficients.locInf (Hecke.one k) w 0 0 (fun z => by simp [Hecke.co, Hecke.one, chC])] at e1
  simp only [Multiset.map_singleton, Multiset.singleton_inj, Prod.mk.injEq] at e1
  have : a.1 = 0 := by omega
  simp [this] at h1
end ModularityOverCMFields.GodementJacquetRankOne
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.GodementJacquetRankOne
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity
open AutomorphicTensorProduct (Isob cf satI)
variable {k : Fld} [NumberField k]
theorem exists_lFunction_character [Fact CharCusp] (χ : Cusp k (Fin 1)) (hu : χ.Unitary) (hD : ∀ t, ¬ RankinSelbergTheory.Du χ (Hecke.one k).cusp t) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) χ) s)⁻¹) (F s)) ∧
      ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ) s) →
        RankinSelbergTheory.HasEulerProductFarRight P 1 F := by
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, -, -⟩ := jf1 χ
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 1 1 χ (Hecke.one k).cusp P Pd ε one_pos one_pos hu u' J).1 hD
  refine ⟨F, dF, fun s hs => hasProd_local_factors_rank_one χ hu hD P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 1 1 χ (Hecke.one k).cusp P Pd ε one_pos one_pos hu u' J v s hs) dF lF s hs, fun P' hP' => ?_⟩
  obtain ⟨x, h⟩ := lF
  exact ⟨x, fun s hs => by simpa only [hP, hP'] using h s hs⟩
theorem gj1 [Fact CharCusp] [IsCMField k] (χ : Cusp k (Fin 1)) (hu : χ.Unitary) {a b : ℂ → ℂ}
    (G : RankinSelbergTheory.Gam χ (Hecke.one k).cusp a b)
    (hs : ∀ w (x : ℤ × ℂ), χ.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0) : ∃ c : ℂ, ∀ s,
      a s * (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ Fintype.card (CP k) =
        c * b s * (Gammaℂ (s + 1 / 2))⁻¹ ^ Fintype.card (CP k) := by
  have := ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.empty_case (k := k)
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  choose pa hpa hI using exists_principal_series_complex_rank_one χ
  obtain ⟨c, c0, hg⟩ := RankinSelbergTheory.Main.gj0 k 1 χ (Hecke.one k).cusp (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w i => (pa w i).1) (fun w i => (pa w i).2) _ _ _ _ a b one_pos hu u' ⟨fun w => isEmptyElim w, hI⟩
    UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one G
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply, add_zero, Fin.prod_univ_one] at hg
  have h0 := fun w => hs w _ (hpa w)
  refine ⟨c, fun s => ?_⟩
  have e1 : ∀ t : ℂ, ∏ w, RankinSelbergTheory.iC (pa w 0).1 (t + (pa w 0).2) = (Gammaℂ (t + 1 / 2))⁻¹ ^ Fintype.card (CP k) := fun t => by
    rw [← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp [RankinSelbergTheory.iC, (h0 w).1, (h0 w).2]
  have e2 : ∏ w, RankinSelbergTheory.iC (pa w 0).1 (1 - s - (pa w 0).2) =
      (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ Fintype.card (CP k) := by
    rw [← e1]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp [(h0 w).2]
  have := hg s
  rwa [e1, e2] at this
theorem character_functional_equation [Fact CharCusp] [IsCMField k] (χ χ' : Cusp k (Fin 1)) (hu : χ.Unitary) (hd : χ' = χ.dual) {F F' : ℂ → ℂ}
    (dF : Differentiable ℂ F) (dF' : Differentiable ℂ F')
    (lF : ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ) s) →
      RankinSelbergTheory.HasEulerProductFarRight P 1 F)
    (lF' : ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ') s) →
      RankinSelbergTheory.HasEulerProductFarRight P 1 F')
    (hs : ∀ w (x : ℤ × ℂ), χ.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0) :
    ∃ (a b E : ℂ → ℂ) (c C : ℂ) (A : ℝ), 0 < A ∧ Differentiable ℂ b ∧ b ≠ 0 ∧ (∀ s, E s = C * (A : ℂ) ^ (-s)) ∧
      (∀ s, F s * b s = a s * E s * F' (1 - s)) ∧ ∀ s,
        a s * (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ Fintype.card (CP k) =
          c * b s * (Gammaℂ (s + 1 / 2))⁻¹ ^ Fintype.card (CP k) := by
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := jf1 χ
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 1 1 χ (Hecke.one k).cusp one_pos one_pos hu u'
  have G := hab χ (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, A, hA, hE⟩ := finprod_epsilon_eq_const_mul_cpow₂ χ ε hε
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := fe1 G J dF dF' (lF P hP) (lF' Pd fun v s => by
    rw [hPd, hd, (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 1 (ptV k v) χ).1])  cE
  obtain ⟨c, hc⟩ := gj1 χ hu G hs
  exact ⟨a, b, fun s => ∏ᶠ v, ε v s, c, C, A, hA, G.2.1, G.2.2.2.1, hE, hFE, hc⟩
end ModularityOverCMFields.GodementJacquetRankOne
namespace ModularityOverCMFields.Zz
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity ModularityOverCMFields.GodementJacquetRankOne
open AutomorphicTensorProduct (Isob cf satI)
theorem functionalEquation_abelian : ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.FunctionalEquationHeckePair := by
  intro k _ _ χ₁ χ₂ hU hinf hp
  have hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne := BaseChangeAndInduction.isobaricStrongMultiplicityOne_of_partialL_global RankinSelbergTheory.Main.part (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha)
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have u₁ : χ₁.Unitary := hU (cf χ₁ one_pos) (by simp)
  have u₂ : χ₂.Unitary := hU (cf χ₂ one_pos) (by simp)
  have d12 : χ₂ = χ₁.dual := dual_eq hS χ₁ χ₂ u₁ u₂ hp
  have d21 : χ₁ = χ₂.dual := by rw [d12, Cusp.dual_dual]
  have s1 : ∀ w (x : ℤ × ℂ), χ₁.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0 := fun w x hx => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₂ w
    exact (inf_sh χ₁ χ₂ u₁ u₂ hinf w hx e).1
  have s2 : ∀ w (x : ℤ × ℂ), χ₂.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0 := fun w x hx => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₁ w
    exact (inf_sh χ₁ χ₂ u₁ u₂ hinf w e hx).2
  let w₀ : CP k := ⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩
  have D1 : ∀ t, ¬ RankinSelbergTheory.Du χ₁ (Hecke.one k).cusp t := fun t => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₁ w₀
    exact not_dual_trivial_character χ₁ w₀ e (s1 _ _ e).1 t
  have D2 : ∀ t, ¬ RankinSelbergTheory.Du χ₂ (Hecke.one k).cusp t := fun t => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₂ w₀
    exact not_dual_trivial_character χ₂ w₀ e (s2 _ _ e).1 t
  obtain ⟨F₁, dF₁, p₁, l₁⟩ := exists_lFunction_character χ₁ u₁ D1
  obtain ⟨F₂, dF₂, p₂, l₂⟩ := exists_lFunction_character χ₂ u₂ D2
  obtain ⟨a₁, b₁, E₁, c₁, C₁, A₁, hA₁, db₁, hb₁, hE₁, f₁, g₁⟩ := character_functional_equation χ₁ χ₂ u₁ d12 dF₁ dF₂ l₁ l₂ s1
  obtain ⟨a₂, b₂, E₂, c₂, C₂, A₂, hA₂, db₂, hb₂, hE₂, f₂, g₂⟩ := character_functional_equation χ₂ χ₁ u₂ d21 dF₂ dF₁ l₂ l₁ s2
  have hb : (fun s => b₁ s * b₂ s) ≠ 0 := fun h => by
    obtain ⟨s, e1, e2⟩ := ((TotallyRealModularity.ArchimedeanFactorCancellation.ev_ne db₁ hb₁ 0).and (TotallyRealModularity.ArchimedeanFactorCancellation.ev_ne db₂ hb₂ 0)).exists
    exact mul_ne_zero e1 e2 (congrFun h s)
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.core (F := fun s => F₁ s * F₂ s) (a := fun s => a₁ s * a₂ s)
    (b := fun s => b₁ s * b₂ s) (E := fun s => E₁ s * E₂ s) (H := fun _ => 1) (c := c₁ * c₂) (σ := 1) (C := C₁ * C₂)
    (A := A₁ * A₂) (d := 2 * Fintype.card (CP k)) (mul_pos hA₁ hA₂) (dF₁.mul dF₂) (db₁.mul db₂) hb
    (fun s => by
      rw [hE₁, hE₂, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hA₁.le hA₂.le]; ring)
    (by norm_num) (fun s => by ring) (fun _ _ => one_ne_zero)
    (fun s => by linear_combination (F₂ s * b₂ s) * f₁ s + (a₁ s * E₁ s * F₂ (1 - s)) * f₂ s)
    (fun s _ => by
      have h1 := g₁ s
      have h2 := g₂ s
      generalize Fintype.card (CP k) = n at h1 h2 ⊢
      linear_combination (a₂ s * (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ n) * h1 +
        (c₁ * b₁ s * (Gammaℂ (s + 1 / 2))⁻¹ ^ n) * h2)
  refine ⟨fun s => F₁ s * F₂ s, Λ, A₁ * A₂, w, dF₁.mul dF₂, dΛ, mul_pos hA₁ hA₂, hw, fun s hs => ?_,
    fun s hs => by rw [hpos s hs, ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.two_mul_card_complexPlaces₃], hfe⟩
  convert (p₁ s hs).mul (p₂ s hs) using 2 with v
  simp only [LocalLanglandsCorrespondence.parI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, parameterLFactorInv_add, mul_inv]
end ModularityOverCMFields.Zz
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.PairFunctionalEquation₂
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity
open ModularityOverCMFields.RankTwoIsobaricFunctionalEquation ModularityOverCMFields.GodementJacquetRankOne
open AutomorphicTensorProduct (Isob cf satI)
variable {k : Fld} [NumberField k]

theorem m_zero {v : Pl k} {φ : Par (ptV k v)} {t : ℝ}
    (h : ∃ c : ℂ, ∀ s, epsPsi (ptV k v) (psi (ptV k v)) φ s = c * ((ptV k v).q : ℂ) ^ (-((t : ℂ) * s)))
    (h1 : ∀ s, epsPsi (ptV k v) (psi (ptV k v)) φ s = 1) : t = 0 := by
  obtain ⟨c, hc⟩ := h
  have a := (h1 0).symm.trans (hc 0)
  have b := (h1 1).symm.trans (hc 1)
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at a
  rw [← a, one_mul, ConductorDiscriminantProduct.cpow_q v t 1, Complex.cpow_neg_one] at b
  have hq := ConductorDiscriminantProduct.q1 v
  have : ((ptV k v).q : ℝ) ^ t = 1 := by
    have e : ((((ptV k v).q : ℝ) ^ t : ℝ) : ℂ) = 1 := by
      exact inv_eq_one.1 b.symm
    exact_mod_cast e
  rcases lt_trichotomy t 0 with h | h | h
  · have := Real.rpow_lt_rpow_of_exponent_lt hq h; rw [Real.rpow_zero] at this; linarith
  · exact h
  · have := Real.rpow_lt_rpow_of_exponent_lt hq h; rw [Real.rpow_zero] at this; linarith

theorem eps_g (φ : ∀ v : Pl k, Par (ptV k v)) (T : Finset (Pl k))
    (one : ∀ v ∉ T, ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (φ v) s = 1) (m : Pl k → ℝ)
    (hm : ∀ v, ∃ c : ℂ, ∀ s, epsPsi (ptV k v) (psi (ptV k v)) (φ v) s = c * ((ptV k v).q : ℂ) ^ (-((m v : ℂ) * s))) :
    (Function.support m).Finite ∧ ∃ C : ℂ, ∀ s, ∏ᶠ v, epsPsi (ptV k v) (psi (ptV k v)) (φ v) s =
      C * (((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ)) : ℂ) ^ (-s) := by
  have sT : Function.support m ⊆ T := fun v hv => by
    by_contra h
    exact hv (m_zero (hm v) (one v h))
  refine ⟨T.finite_toSet.subset sT, ?_⟩
  choose c hc using hm
  refine ⟨∏ v ∈ T, c v, fun s => ?_⟩
  have e1 : ∏ᶠ v, epsPsi (ptV k v) (psi (ptV k v)) (φ v) s = ∏ v ∈ T, epsPsi (ptV k v) (psi (ptV k v)) (φ v) s :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra hc'
      exact hv (one v hc' s)
  have e2 : ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v = ∏ v ∈ T, ((ptV k v).q : ℝ) ^ m v :=
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra hc'
      apply hv
      show ((ptV k v).q : ℝ) ^ m v = 1
      rw [show m v = 0 by by_contra h; exact hc' (sT h), Real.rpow_zero]
  rw [e1, e2]
  simp_rw [hc, ConductorDiscriminantProduct.cpow_q]
  have key : ∀ T' : Finset (Pl k), ∏ v ∈ T', ((((ptV k v).q : ℝ) ^ m v : ℝ) : ℂ) ^ (-s) =
      (((∏ v ∈ T', ((ptV k v).q : ℝ) ^ m v : ℝ)) : ℂ) ^ (-s) := fun T' => by
    induction T' using Finset.induction_on with
    | empty => simp
    | insert a T' ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (Real.rpow_nonneg (by positivity) _)
          (Finset.prod_nonneg fun v _ => Real.rpow_nonneg (by positivity) _)]
  rw [Finset.prod_mul_distrib, key T]

set_option maxHeartbeats 800000 in
theorem cuspidal_functional_equation_conductor [IsCMField k] (π : Cusp k (Fin 2)) (hu : π.Unitary) (hcc : π.IsCC (Hecke.one k))
    (hinf : ∀ w : CP k, pz (π.parC w) = {1 / 2, -1 / 2} ∧ antiholomorphicExponents (π.parC w) = {1 / 2, -1 / 2}) (m : Pl k → ℝ)
    (hm : ∀ v, HasEpsilonExponent₂ π v (m v)) : (Function.support m).Finite ∧
    ∃ (L Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
      (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (L s)) ∧
      (∀ s : ℂ, 0 < s.re → Λ s = ((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ) : ℂ) ^ (s / 2) * Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧
      ∀ s, Λ (1 - s) = w * Λ s := by
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have := empty_case (k := k)
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.exists_localFactors_eq_parameter π
  have sd : ∀ v : TotallyRealModularity.Pl k, dualP (Cusp.par (ptV k v) π) = Cusp.par (ptV k v) π := fun v =>
    ((congrArg (fun c => Cusp.par (ptV k v) c) (TotallyRealModularity.ArchimedeanFactorCancellation.dual_self π hcc)).symm.trans
      (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 2 (ptV k v) π).1).symm
  have hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v s => by
    rw [hPd, hP, sd]
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J).1
    (fun t ⟨h, _⟩ => by omega)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 2 1 π (Hecke.one k).cusp two_pos one_pos hu u'
  have G := hab π (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨hsupp, C, hE⟩ := ConductorDiscriminantProduct.eps_m π ε hε m hm
  have hA : 0 < ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v := ConductorDiscriminantProduct.finprod_residueCard_rpow_pos₂ m
  set A : ℝ := ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v with hAdef
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := TotallyRealModularity.ArchimedeanFactorCancellation.functional_equation_identity G J hd dF lF cE
  choose pa hpa hI using ind_ex π
  obtain ⟨c, c0, hg⟩ := RankinSelbergTheory.Main.gj0 k 2 π (Hecke.one k).cusp (fun w => isEmptyElim w) (fun w => isEmptyElim w)
    (fun w i => (pa w i).1) (fun w i => (pa w i).2) _ _ _ _ a b two_pos hu u' ⟨fun w => isEmptyElim w, hI⟩
    UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one G
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply, add_zero] at hg
  choose h σ hσ hh hY using fun w => gam_cplx (pa w) (by rw [← hpa w]; exact (hinf w).1) (by rw [← hpa w]; exact (hinf w).2)
  have eY : ∀ t : ℂ, t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (t + (pa w i).2)) =
      (∏ w, h w t) * (Gammaℂ (t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w t ht).2.1
  have eY' : ∀ t : ℂ, 1 - t ≠ 1 / 2 → (∏ w, ∏ i, RankinSelbergTheory.iC (pa w i).1 (1 - t - (pa w i).2)) =
      (∏ w, h w (1 - t)) * (Gammaℂ (1 - t + 1 / 2))⁻¹ ^ (2 * Fintype.card (CP k)) := fun t ht => by
    rw [pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ => (hY w (1 - t) ht).2.2
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.core (F := F) (a := a) (b := b) (E := fun s => ∏ᶠ v, ε v s)
    (H := fun t => ∏ w, h w t) (c := c) (σ := ∏ w, σ w) (C := C) (d := 2 * Fintype.card (CP k)) hA dF G.2.1 G.2.2.2.1
    hE (by rw [← Finset.prod_pow]; simp [hσ]) (fun s => by simp [hh, Finset.prod_mul_distrib])
    (fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => (hY w s hs).1) hFE (fun s hs => by
      have h1 : 1 - s ≠ 1 / 2 := fun e => hs (by linear_combination -e)
      have := hg s
      rw [eY s hs, eY' s h1] at this
      exact this)
  refine ⟨hsupp, F, Λ, w, dF, dΛ, hw, fun s hs => TotallyRealModularity.ArchimedeanFactorCancellation.conv π hu P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J v s hs) dF lF s hs,
    fun s hs => by rw [hpos s hs, two_mul_card_complexPlaces₃], hfe⟩

theorem character_functional_equation_epsilon₂ [Fact CharCusp] [IsCMField k] (χ χ' : Cusp k (Fin 1)) (hu : χ.Unitary) (hd : χ' = χ.dual) {F F' : ℂ → ℂ}
    (dF : Differentiable ℂ F) (dF' : Differentiable ℂ F')
    (lF : ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ) s) →
      RankinSelbergTheory.HasEulerProductFarRight P 1 F)
    (lF' : ∀ P : Pl k → Polynomial ℂ, (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) χ') s) →
      RankinSelbergTheory.HasEulerProductFarRight P 1 F')
    (hs : ∀ w (x : ℤ × ℂ), χ.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0) :
    ∃ (a b E : ℂ → ℂ) (c : ℂ), Differentiable ℂ b ∧ b ≠ 0 ∧
      (∀ s, E s = ∏ᶠ v, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ) s) ∧
      (∀ s, F s * b s = a s * E s * F' (1 - s)) ∧ ∀ s,
        a s * (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ Fintype.card (CP k) =
          c * b s * (Gammaℂ (s + 1 / 2))⁻¹ ^ Fintype.card (CP k) := by
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := jf1 χ
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 1 1 χ (Hecke.one k).cusp one_pos one_pos hu u'
  have G := hab χ (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, A, hA, hE⟩ := finprod_epsilon_eq_const_mul_cpow₂ χ ε hε
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := fe1 G J dF dF' (lF P hP) (lF' Pd fun v s => by
    rw [hPd, hd, (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 1 (ptV k v) χ).1])  cE
  obtain ⟨c, hc⟩ := gj1 χ hu G hs
  exact ⟨a, b, fun s => ∏ᶠ v, ε v s, c, G.2.1, G.2.2.2.1, fun s => finprod_congr fun v => hε v s, hFE, hc⟩

theorem epsilon_eq_one_of_spherical (χ : Cusp k (Fin 1)) {v : Pl k} (h : v ∉ (finite_non_spherical_places_rank_one χ).toFinset) (s : ℂ) :
    epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ) s = 1 := by
  rw [Set.Finite.mem_toFinset] at h
  have hc := not_not.1 h
  exact LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 hc.1 (unramified_parameter_of_spherical₂ χ hc.2)
theorem par_pair (χ₁ χ₂ : Cusp k (Fin 1)) (v : Pl k) :
    LocalLanglandsCorrespondence.parI (ptV k v) ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) = Cusp.par (ptV k v) χ₁ + Cusp.par (ptV k v) χ₂ := by
  simp only [LocalLanglandsCorrespondence.parI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind]
theorem eps_pair (χ₁ χ₂ : Cusp k (Fin 1)) (m : Pl k → ℝ)
    (hm : ∀ v, HasIsobaricEpsilonExponent ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v (m v)) : (Function.support m).Finite ∧
    ∃ C : ℂ, ∀ s, (∏ᶠ v, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ₁) s) *
      (∏ᶠ v, epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ₂) s) =
      C * (((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ)) : ℂ) ^ (-s) := by
  have sp : ∀ (v : Pl k) s, epsPsi (ptV k v) (psi (ptV k v)) (LocalLanglandsCorrespondence.parI (ptV k v) ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k)) s =
      epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ₁) s * epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) χ₂) s :=
    fun v s => by rw [par_pair]; simp [epsPsi]
  obtain ⟨h1, C, h2⟩ := eps_g (fun v => LocalLanglandsCorrespondence.parI (ptV k v) ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k))
    ((finite_non_spherical_places_rank_one χ₁).toFinset ∪ (finite_non_spherical_places_rank_one χ₂).toFinset) (fun v hv s => by
      rw [Finset.mem_union, not_or] at hv
      rw [sp, epsilon_eq_one_of_spherical χ₁ hv.1, epsilon_eq_one_of_spherical χ₂ hv.2, one_mul]) m hm
  refine ⟨h1, C, fun s => ?_⟩
  rw [← h2 s, ← finprod_mul_distrib]
  · exact finprod_congr fun v => (sp v s).symm
  · exact (finite_non_spherical_places_rank_one χ₁).subset fun v hv h => hv (epsilon_eq_one_of_spherical χ₁ (by rw [Set.Finite.mem_toFinset]; exact fun c => c h) s)
  · exact (finite_non_spherical_places_rank_one χ₂).subset fun v hv h => hv (epsilon_eq_one_of_spherical χ₂ (by rw [Set.Finite.mem_toFinset]; exact fun c => c h) s)
theorem pair_functional_equation_conductor₂ [IsCMField k] (χ₁ χ₂ : Cusp k (Fin 1)) (hU : AutomorphicTensorProduct.Unit ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k))
    (hinf : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) φ = {1 / 2, -1 / 2})
    (hp : ∀ᶠ v in Filter.cofinite, (satI ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v).prod = 1) (m : Pl k → ℝ)
    (hm : ∀ v, HasIsobaricEpsilonExponent ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k) v (m v)) : (Function.support m).Finite ∧
    ∃ (L Λ : ℂ → ℂ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧
    (∀ s : ℂ, 1 < s.re → HasProd (fun v : TotallyRealModularity.Pl k =>
      (ParameterLFactorInv (LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) ({cf χ₁ one_pos, cf χ₂ one_pos} : Isob k)) s)⁻¹) (L s)) ∧
    (∀ s : ℂ, 0 < s.re → Λ s = ((∏ᶠ v, ((ptV k v).q : ℝ) ^ m v : ℝ) : ℂ) ^ (s / 2) *
      Gammaℂ (s + 1 / 2) ^ Module.finrank ℚ k * L s) ∧ ∀ s, Λ (1 - s) = w * Λ s := by
  have hS : BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne := BaseChangeAndInduction.isobaricStrongMultiplicityOne_of_partialL_global RankinSelbergTheory.Main.part (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha)
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have u₁ : χ₁.Unitary := hU (cf χ₁ one_pos) (by simp)
  have u₂ : χ₂.Unitary := hU (cf χ₂ one_pos) (by simp)
  have d12 : χ₂ = χ₁.dual := dual_eq hS χ₁ χ₂ u₁ u₂ hp
  have d21 : χ₁ = χ₂.dual := by rw [d12, Cusp.dual_dual]
  have s1 : ∀ w (x : ℤ × ℂ), χ₁.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0 := fun w x hx => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₂ w
    exact (inf_sh χ₁ χ₂ u₁ u₂ hinf w hx e).1
  have s2 : ∀ w (x : ℤ × ℂ), χ₂.parC w = {x} → x.1.natAbs = 1 ∧ x.2 = 0 := fun w x hx => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₁ w
    exact (inf_sh χ₁ χ₂ u₁ u₂ hinf w e hx).2
  let w₀ : CP k := ⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩
  have D1 : ∀ t, ¬ RankinSelbergTheory.Du χ₁ (Hecke.one k).cusp t := fun t => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₁ w₀
    exact not_dual_trivial_character χ₁ w₀ e (s1 _ _ e).1 t
  have D2 : ∀ t, ¬ RankinSelbergTheory.Du χ₂ (Hecke.one k).cusp t := fun t => by
    obtain ⟨a, e, -⟩ := exists_principal_series_complex_rank_one χ₂ w₀
    exact not_dual_trivial_character χ₂ w₀ e (s2 _ _ e).1 t
  obtain ⟨F₁, dF₁, p₁, l₁⟩ := exists_lFunction_character χ₁ u₁ D1
  obtain ⟨F₂, dF₂, p₂, l₂⟩ := exists_lFunction_character χ₂ u₂ D2
  obtain ⟨a₁, b₁, E₁, c₁, db₁, hb₁, hE₁, f₁, g₁⟩ := character_functional_equation_epsilon₂ χ₁ χ₂ u₁ d12 dF₁ dF₂ l₁ l₂ s1
  obtain ⟨a₂, b₂, E₂, c₂, db₂, hb₂, hE₂, f₂, g₂⟩ := character_functional_equation_epsilon₂ χ₂ χ₁ u₂ d21 dF₂ dF₁ l₂ l₁ s2
  obtain ⟨hsupp, C, hC⟩ := eps_pair χ₁ χ₂ m hm
  have hA : 0 < ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v := ConductorDiscriminantProduct.finprod_residueCard_rpow_pos₂ m
  set A : ℝ := ∏ᶠ v, ((ptV k v).q : ℝ) ^ m v with hAdef
  have hb : (fun s => b₁ s * b₂ s) ≠ 0 := fun h => by
    obtain ⟨s, e1, e2⟩ := ((TotallyRealModularity.ArchimedeanFactorCancellation.ev_ne db₁ hb₁ 0).and (TotallyRealModularity.ArchimedeanFactorCancellation.ev_ne db₂ hb₂ 0)).exists
    exact mul_ne_zero e1 e2 (congrFun h s)
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := TotallyRealModularity.ArchimedeanFactorCancellation.core (F := fun s => F₁ s * F₂ s) (a := fun s => a₁ s * a₂ s)
    (b := fun s => b₁ s * b₂ s) (E := fun s => E₁ s * E₂ s) (H := fun _ => 1) (c := c₁ * c₂) (σ := 1) (C := C)
    (A := A) (d := 2 * Fintype.card (CP k)) hA (dF₁.mul dF₂) (db₁.mul db₂) hb
    (fun s => by rw [hE₁, hE₂]; exact hC s)
    (by norm_num) (fun s => by ring) (fun _ _ => one_ne_zero)
    (fun s => by linear_combination (F₂ s * b₂ s) * f₁ s + (a₁ s * E₁ s * F₂ (1 - s)) * f₂ s)
    (fun s _ => by
      have h1 := g₁ s
      have h2 := g₂ s
      generalize Fintype.card (CP k) = n at h1 h2 ⊢
      linear_combination (a₂ s * (Gammaℂ (1 - s + 1 / 2))⁻¹ ^ n) * h1 +
        (c₁ * b₁ s * (Gammaℂ (s + 1 / 2))⁻¹ ^ n) * h2)
  refine ⟨hsupp, fun s => F₁ s * F₂ s, Λ, w, dF₁.mul dF₂, dΛ, hw, fun s hs => ?_,
    fun s hs => by rw [hpos s hs, ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.two_mul_card_complexPlaces₃], hfe⟩
  convert (p₁ s hs).mul (p₂ s hs) using 2 with v
  simp only [LocalLanglandsCorrespondence.parI, Multiset.insert_eq_cons, Multiset.cons_bind, Multiset.singleton_bind, parameterLFactorInv_add, mul_inv]

end ModularityOverCMFields.PairFunctionalEquation₂
namespace ModularityOverCMFields
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc TotallyRealModularity PairFunctionalEquation₂
open AutomorphicTensorProduct (Isob cf satI)
theorem functional_equation_conductor_holds : IsobaricFunctionalEquationConductor := by
  intro k _ _ A m hU hr hinf hp hm
  rcases ModularityOverCMFields.RankTwoIsobaricFunctionalEquation.shape A hr with ⟨π, rfl⟩ | ⟨χ₁, χ₂, rfl⟩
  · have hu : π.Unitary := hU _ (Multiset.mem_singleton_self _)
    have hcc : π.IsCC (Hecke.one k) := TotallyRealModularity.cc k 2 π two_pos hu (hp.mono fun v h => by
      show (AutomorphicTensorProduct.sat (π.loc v)).prod = 1
      simpa [AutomorphicTensorProduct.satI] using h)
    have hi : ∀ w : CP k, pz (π.parC w) = {1 / 2, -1 / 2} ∧ antiholomorphicExponents (π.parC w) = {1 / 2, -1 / 2} := fun w => by
      have e1 := hinf w.1.embedding
      have e2 := hinf (ComplexEmbedding.conjugate w.1.embedding)
      simp only [BaseChangeAndInduction.isobaricInfinitesimalCharacter, Multiset.singleton_bind] at e1 e2
      rw [RankinSelbergTheory.UnitaryExponents.inf_emb] at e1
      rw [RankinSelbergTheory.UnitaryExponents.inf_conj] at e2
      exact ⟨e1, e2⟩
    have e : ∀ v : TotallyRealModularity.Pl k, LocalLanglandsCorrespondence.parI (WeilDeligneTheory.ptV k v) {cf π two_pos} = Cusp.par (ptV k v) π := fun v => by
      simp [LocalLanglandsCorrespondence.parI]
    obtain ⟨h0, L, Λ, w, h1, h2, h4, h5, h6, h7⟩ := cuspidal_functional_equation_conductor π hu hcc hi m (fun v => by
      obtain ⟨c, hc⟩ := hm v
      exact ⟨c, fun s => by rw [← e]; exact hc s⟩)
    exact ⟨h0, L, Λ, w, h1, h2, h4, fun s hs => by simpa only [e] using h5 s hs, h6, h7⟩
  · exact pair_functional_equation_conductor₂ χ₁ χ₂ hU hinf hp m hm
end ModularityOverCMFields
end
end
