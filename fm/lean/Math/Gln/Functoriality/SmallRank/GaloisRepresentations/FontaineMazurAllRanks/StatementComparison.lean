import Gln.Functoriality.SmallRank.Statements.FontaineMazur.AllRanks
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurRegularWeights.TotallyRealStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.OddRank
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.TraceCongruence
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurAllRanks.InvariantForm
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.CurveStepStatement

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField IsDedekindDomain Polynomial Filter
open scoped Matrix

noncomputable section
namespace DworkFamily.FontaineMazurStatementComparison

theorem cpow_half (q m : ℕ) : (q : ℂ) ^ (((m : ℤ) : ℂ) / 2) = (Real.sqrt (q : ℝ) : ℂ) ^ m := by
  have e : ((m : ℤ) : ℂ) / 2 = (m : ℂ) * (1 / 2 : ℂ) := by push_cast; ring
  rw [e, Complex.cpow_nat_mul]
  congr 1
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg q)]
  push_cast
  rfl

theorem hecke_half {F : Fld} [NumberField F] {n : ℕ} (π : AutomorphicRepresentationsGL.Cusp F (Fin n)) {P : Ideal Zb} (hP : P.IsMaximal)
    {v : HeightOneSpectrum (𝓞 F)} (hv : v.asIdeal = P.under (𝓞 F)) :
    AutomorphyLifting.E.hp π (AutomorphyLifting.E.hf n) P hP = AutomorphyLifting.LiftingStatements.normalisedHeckePolynomial n v (AutomorphicTensorProduct.sat (π.loc (PolarisedDeformation.pt F P hP).v)) := by
  unfold AutomorphyLifting.E.hp AutomorphyLifting.LiftingStatements.normalisedHeckePolynomial
  rw [DworkFamily.SatakeParameterLemmas.q_eq hv]
  simp only [AutomorphyLifting.E.hf, cpow_half]

theorem conj_invol {c : G} (h : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := h
  refine AlgEquiv.ext fun x => φ.injective ?_
  change φ (c (c x)) = φ x
  rw [hφ, hφ, Complex.conj_conj]

variable {l : ℕ} [Fact l.Prime] {F : Fld} [NumberField F] [IsCMField F]

omit [NumberField F] in
theorem conj_notin {c : G} (h : PolarisedDeformation.GreenbergWilesCohomology.Conj c) : c ∉ Gal F := by
  intro hc
  obtain ⟨φ, hφ⟩ := h
  let ψ : F →+* ℂ := φ.comp (algebraMap F Qb)
  have hr : ComplexEmbedding.IsReal ψ := by
    rw [ComplexEmbedding.isReal_iff]
    refine RingHom.ext fun x => ?_
    have e : c (x : Qb) = x := DworkFamily.SatakeParameterLemmas.gal_iff.1 hc x
    have e2 := hφ (x : Qb)
    rw [e] at e2
    exact e2.symm
  exact (InfinitePlace.isComplex_mk_iff.1 (IsTotallyComplex.isComplex (InfinitePlace.mk ψ))) hr

theorem form_half {n : ℕ} (hn : 0 < n) {ι : Ql l ≃+* ℂ} {μ : HodgeTateWeightFamily l} {π : AutomorphicRepresentationsGL.Cusp F (Fin n)}
    {r : Rep n (Ol l)} (c : PolarisedDeformation.IsUnitaryConjSelfDual π) (hI : InfMu ι μ π) (ha : AutomorphyLifting.E.IsAttachedHalfExponent π ι (AutomorphyLifting.E.hf n) r) :
    DworkFamily.St.IsAutomorphicOfWeight₂ F ι μ (AutomorphyLifting.LiftingStatements.gen r) := by
  obtain ⟨hu, _, hc⟩ := c
  obtain ⟨⟨m, hm, φ, hφ⟩, e, fs, fi⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn, hu⟩
  obtain rfl : m = n := e
  have fs' : ∀ v : AutomorphicTensorProduct.Pl F, (π.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (π.loc v)) := fs
  refine ⟨hm, φ, hφ, ?_, fun τ j hj => ?_, ?_⟩
  · have inj : Function.Injective (AutomorphicTensorProduct.cv (k := F)) :=
      Function.Involutive.injective (DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF)
    filter_upwards [BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π, inj.tendsto_cofinite.eventually (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)] with v s1 s2
    refine ⟨_, fs' v s1, fun v' h => ?_⟩
    obtain rfl := AutomorphyLifting.AdequacyTraceCongruence.conj_eq h
    have d1 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn hu v s1).2
    have d2 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below BaseChangeAndInduction.Main.glob BaseChangeAndInduction.Main.exponentBounds_holds π hn hu (IsCMField.complexConj F).toRingEquiv _ s2).2
    have e0 : AutomorphicTensorProduct.below (IsCMField.complexConj F).toRingEquiv.toRingHom (AutomorphicTensorProduct.cv v) = v := DworkFamily.BrauerFrobeniusData.conjPlace_conjPlace_of_isCMField AutomorphicTensorProduct.splitF v
    rw [e0, hc, d1] at d2
    rw [d2]
    exact fs' _ s2
  · have h := fi τ
    have e : τ = PolarisedDeformation.rsC F (ι.toRingHom.comp j) := RingHom.ext fun x => (hj x).symm
    have e2 : π.inf τ = (μ j).map fun a : ℤ => ((m : ℂ) - 1) / 2 - (a : ℂ) := by
      rw [e]
      exact hI j
    rw [← e2]
    exact h
  · obtain ⟨-, B, hB⟩ := ha
    refine ⟨B, fun P v hP ho hv => ?_⟩
    obtain ⟨⟨_, s⟩, -, hf⟩ := hB P hP ho
    have e : (PolarisedDeformation.pt F P hP).v = v := HeightOneSpectrum.ext hv.symm
    have e3 := hecke_half π hP hv
    subst e
    refine ⟨_, fs' _ s, fun g hg => ?_⟩
    have g1 := (hf g hg).trans e3
    have e2 : ι.symm.toRingHom.comp ι.toRingHom = RingHom.id _ := by ext x; simp
    have g2 := congrArg (Polynomial.map ι.symm.toRingHom) g1
    rw [Polynomial.map_map, e2, Polynomial.map_id] at g2
    exact g2

theorem sym_of_hyp {p n : ℕ} [Fact p.Prime] {μ : HodgeTateWeightFamily p} {r : Rep n (Ol p)} (hn : 0 < n)
    (H : DworkFamily.St.PolarisedRegularWeightHypotheses F μ r) (hI : Irr (Gal F) (gen r)) (ev : Even n) : SymPol F r := by
  intro c hc hC A hA
  obtain ⟨X, hs, hX⟩ := H.pol c (DworkFamily.SatakeParameterLemmas.cm_res hc (conj_notin hC))
  have hsX := hs ev (conj_invol hC)
  have xi : X⁻¹.val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have S : DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur.Sol (Gal F) (fun g => eps p g ^ (n - 1)) (fun g => gen r (c * g * c⁻¹)) (gen r) X.val := by
    intro g hg
    have e' : (gen r (c * g * c⁻¹)).val =
        (eps p g)⁻¹ ^ (n - 1) • (X.val * ((gen r g)⁻¹.val)ᵀ * X⁻¹.val) := hX g hg
    change eps p g ^ (n - 1) • ((gen r (c * g * c⁻¹)).val * X.val * (gen r g).valᵀ) = X.val
    rw [e', smul_mul_assoc, smul_mul_assoc, smul_smul, ← mul_pow, mul_inv_cancel₀ (DworkFamily.SatakeParameterLemmas.eps_ne g), one_pow,
      one_smul, Matrix.mul_assoc (X.val * _) X⁻¹.val X.val, xi, Matrix.mul_one, Matrix.mul_assoc,
      DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur.inv_tr, Matrix.mul_one]
  have S' : DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur.Sol (Gal F) (fun g => eps p g ^ (n - 1)) (fun g => gen r (c * g * c⁻¹)) (gen r) A.val := hA
  obtain ⟨a, ha⟩ := DworkFamily.FontaineMazurAllRanks.IntertwiningFormSchur.sol_uniq hn (fun g _ => pow_ne_zero _ (DworkFamily.SatakeParameterLemmas.eps_ne g)) hI S S'
    ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit)
  rw [ha, Matrix.transpose_smul, hsX]

theorem fontaineMazur_odd_rank_comparison (h : DworkFamily.FontaineMazurOddRankAtLeastThree) : DworkFamily.St.FontaineMazurOddRankAtLeastThree := by
  intro n hn od
  obtain ⟨C, hC⟩ := h n hn od
  refine ⟨max C 2, ?_⟩
  intro p _ F _ _ ι μ r hp hz H
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h2 : p ≠ 2 := by
    have := le_max_right C 2
    omega
  obtain ⟨π, c, -, hI, ha⟩ := hC p F ι r μ (lt_of_le_of_lt (le_max_left _ _) hp) hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    (AutomorphyLifting.AdequacyTraceCongruence.big_of hr H.adequate₂ fun h => absurd h h2)
  exact form_half (by omega) c hI ha

theorem fontaineMazur_all_ranks_resIrred_comparison (h : DworkFamily.FontaineMazurRankAtLeastThree) : DworkFamily.St.FontaineMazurRankGeThreeResIrred := by
  intro n hn
  obtain ⟨C, hC⟩ := h n hn
  refine ⟨max C 2, ?_⟩
  intro p _ F _ _ ι μ r hp hz H
  have hX : ∀ g ∈ Gal F, gen r g = 1 * AutomorphyLifting.LiftingStatements.gen r g * 1⁻¹ := fun g _ => by
    rw [one_mul, inv_one, mul_one]; rfl
  have hr : IsRep (Gal F) r := DworkFamily.SatakeParameterLemmas.lift_rep H.rep hX
  have h2 : p ≠ 2 := by
    have := le_max_right C 2
    omega
  have big : PolarisedDeformation.Big F (red r) := AutomorphyLifting.AdequacyTraceCongruence.big_of hr H.adequate₂ fun h => absurd h h2
  obtain ⟨π, c, -, hI, ha⟩ := hC p F ι r μ (lt_of_le_of_lt (le_max_left _ _) hp) hz hr
    (DworkFamily.SatakeParameterLemmas.pol_lift H.rep hX fun s hs => (H.pol s hs).imp fun X h => h.2)
    (sym_of_hyp (by omega) H (DworkFamily.F.irreducible_of_residually_irreducible p n F r hr big)) H.unr H.reg
    (fun P hP hlP => by
      obtain ⟨⟨F', le, fd, hc⟩, hd⟩ := H.pcr P hP hlP
      exact ⟨⟨F', le, fd, ⟨fd, hP, hlP, hr.mono (inf_le_right.trans (Gal_anti le))⟩, hc⟩,
        ⟨inferInstance, hP, hlP, hr.mono inf_le_right⟩, hd⟩)
    big
  exact form_half (by omega) c hI ha
end DworkFamily.FontaineMazurStatementComparison

theorem DworkFamily.St.fontaineMazur_odd_rank_of (h : DworkFamily.FontaineMazurOddRankAtLeastThree) : DworkFamily.St.FontaineMazurOddRankAtLeastThree := DworkFamily.FontaineMazurStatementComparison.fontaineMazur_odd_rank_comparison h

theorem DworkFamily.St.fontaineMazur_all_ranks_resIrred_of (h : DworkFamily.FontaineMazurRankAtLeastThree) : DworkFamily.St.FontaineMazurRankGeThreeResIrred := DworkFamily.FontaineMazurStatementComparison.fontaineMazur_all_ranks_resIrred_comparison h
