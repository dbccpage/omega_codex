import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZeroStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Statement
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.AuxiliaryFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.QuadraticStep
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.FromSplitPrimes
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RamifiedCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.ArbitraryWeightStatement
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightCombinatorics
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.DefiniteGroupCongruences
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.TraceLimits
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.TwistedDual
section
open scoped NumberField Pointwise Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
lemma exY {N : ℕ} {F : Fld} [NumberField F] {R : Rep N (Ol p)} (hR : IsRep (Gal F) R) :
    ∃ Y : Fld, FiniteDimensional ℚ Y ∧ GalOver F Y ∧ ∀ g ∈ Gal Y, red R g = 1 := by
  obtain ⟨N, hN, hNk⟩ := exists_ker' (inferInstance : FiniteDimensional ℚ F) hR
  obtain ⟨X, fX, le, nml, -⟩ := exists_normal' hN
  have sub : ∀ g ∈ Gal X, g ∈ Gal F ∧ red R g = 1 := fun g hg => (hNk g).1 (Gal_anti le hg)
  exact ⟨X, fX, ⟨TotallyRealModularity.PotentialModularityFields₂.le_of_gal fun g hg => (sub g hg).1, fun g _ h hh => nml g h hh⟩, fun g hg => (sub g hg).2⟩
lemma irr_up {N : ℕ} {F K' Y : Fld} {R : Rep N (Ol p)} (hR : IsRep (Gal F) R) (le : F ≤ K') (FY : F ≤ Y)
    (hi : Irr (Gal F) (red R)) (d : LinearlyDisjointFromGalois F K' Y) (hY : ∀ g ∈ Gal Y, red R g = 1) : Irr (Gal K') (red R) :=
  fun V hV => hi V fun g hg v hv => by
    obtain ⟨h, hh, hx⟩ := d g hg
    have e : red R g = red R h := by
      have := hR.1.red h (Gal_anti le hh) (h⁻¹ * g) (Gal_anti FY hx)
      rwa [mul_inv_cancel_left, hY _ hx, mul_one] at this
    rw [e]
    exact hV h hh v hv
lemma rep_mono {N : ℕ} {k k' : Fld} {R : Rep N (Ol p)} (hR : IsRep (Gal k) R) (h : k ≤ k') : IsRep (Gal k') R :=
  ⟨fun a ha b hb => hR.1 a (Gal_anti h ha) b (Gal_anti h hb), hR.2.mono (Gal_anti h)⟩
theorem qq_eq_absNorm_of_over {K : Fld} [NumberField K] {w : Pl K} (v : UnitarySimilitudeShimura.Over K w) : GaloisComparison.qq K v.P = Ideal.absNorm w.asIdeal := by
  have e : v.P.under (𝓞 K) = w.asIdeal := v.ov.symm
  unfold GaloisComparison.qq
  rw [e, Ideal.absNorm_apply, Submodule.cardQuot_apply]
theorem hp_pol {k : Fld} [NumberField k] [IsCMField k] (N : ℕ) (w : Pl k) (s : Multiset ℂ) :
    NormalizedHeckePolynomial N w s = AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (s.map fun α => (SymplecticTransfer.qv w : ℂ) ^ (((N : ℂ) - 1) / 2) * α) := by
  simp [NormalizedHeckePolynomial, AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol, Multiset.map_map]
theorem frob_up {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (h : k ≤ k')
    {ι : Ql p ≃+* ℂ} {N : ℕ} {r : Rep N (Ol p)} (hR : IsHom (Gal k) r) {w' : Pl k'} (v' : UnitarySimilitudeShimura.Over k' w')
    (u : UnitarySimilitudeShimura.Over k (AutomorphicTensorProduct.und h w')) (hu : u.P = v'.P) {s : Multiset ℂ}
    (hF : UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P r (NormalizedHeckePolynomial N (AutomorphicTensorProduct.und h w') s)) :
    UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k' v'.P r (NormalizedHeckePolynomial N w' (s.map (· ^ AutomorphicTensorProduct.fd h w'))) := by
  have := v'.max
  have a2 : GaloisComparison.qq k v'.P = Ideal.absNorm (AutomorphicTensorProduct.und h w').asIdeal := hu ▸ qq_eq_absNorm_of_over u
  have hq : GaloisComparison.qq k' v'.P = GaloisComparison.qq k v'.P ^ AutomorphicTensorProduct.fd h w' := by
    rw [qq_eq_absNorm_of_over v', a2]
    exact (AutomorphicTensorProduct.absNorm_eq_absNorm_placeUnder_pow h w').1
  refine ⟨fun g hg => hF.1 g ⟨hg.1, Gal_anti h hg.2⟩, fun φ hφ => ?_⟩
  have hF' : PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι k v'.P r (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol (s.map fun α => (SymplecticTransfer.qv (AutomorphicTensorProduct.und h w') : ℂ) ^ (((N : ℂ) - 1) / 2) * α)) := by
    rw [← hp_pol]
    exact hF
  have e := PolarisedDeformation.b6b.charpoly_frobenius_extension_eq_pow h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen hR) hF' hq hφ
  rw [e, hp_pol, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  have q0 : 0 < SymplecticTransfer.qv (AutomorphicTensorProduct.und h w') := by linarith [BaseChangeAndInduction.UnitarityOfLifts.one_lt_residueCard₁₁ (AutomorphicTensorProduct.und h w')]
  have e1 := BaseChangeAndInduction.UnitarityOfLifts.cpow_pow _ q0 (AutomorphicTensorProduct.fd h w') (-(((N : ℂ) - 1) / 2))
  rw [neg_neg] at e1
  simp only [Function.comp, mul_pow]
  rw [← e1, ← BaseChangeAndInduction.UnitarityOfLifts.residueCard_eq_pow_inertiaDeg₂ h w']
theorem third (hL : PlaceSplittingProperties) {k₀ K E₀ : Fld} [NumberField k₀] [NumberField K] [IsCMField K] (h : k₀ ≤ K) (hE : E₀ ≤ k₀)
    {Q : Ideal Zb} (hQ : Q.IsMaximal) (hS : SplitAt Q k₀ K) {σ : G} (hσ : σ ∈ Gal k₀) (hn : σ ∉ Gal K) {p : ℕ}
    (hp : (p : Zb) ∈ Q) {w : Pl K} (v : UnitarySimilitudeShimura.Over K w) (hv : v.P = Q) (hs : UnitarySimilitudeShimura.SplitE E₀ w) :
    ∃ w₀ ∈ ovP K p, w₀ ≠ w ∧ w₀ ≠ cP w := by
  have hm : (σ • Q).IsMaximal := EllipticTateModule.BigImagePersistence.max_smul hQ σ
  obtain ⟨w₀, v₀, h0⟩ := (hL.2.2.1 K).1 (σ • Q) hm
  have o0 : ∀ y : 𝓞 K, y ∈ w.asIdeal → algebraMap (𝓞 K) Zb y ∈ Q := fun y hy => by
    rw [v.ov] at hy
    exact hv ▸ hy
  refine ⟨w₀, ((hL.2.2.1 K).2.2.2.1 w₀ v₀ p).2 (h0 ▸ EllipticTateModule.BigImagePersistence.nat_smul hp σ), ?_, ?_⟩
  · rintro rfl
    have e : Q.under (𝓞 K) = (σ • Q).under (𝓞 K) := by
      have a := v.ov.symm
      have b := v₀.ov.symm
      rw [hv] at a
      rw [h0] at b
      exact a.trans b.symm
    obtain ⟨g, hg, e2⟩ := trans_primes K Q (σ • Q) e
    have hd : g⁻¹ * σ ∈ Dec Q ⊓ Gal k₀ := by
      refine ⟨?_, (Gal k₀).mul_mem ((Gal k₀).inv_mem (Gal_anti h hg)) hσ⟩
      show (g⁻¹ * σ) • Q = Q
      rw [mul_smul, e2, inv_smul_smul]
    have := (Gal K).mul_mem hg (hS hd)
    rw [mul_inv_cancel_left] at this
    exact hn this
  · intro e
    obtain ⟨x, hx, hxE, hxn⟩ := hs
    apply hxn
    have e' : w₀ = AutomorphyLiftingStatement.conjPlace K w := e
    rw [← e', v₀.ov, Ideal.mem_comap, h0, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    have f : σ⁻¹ • algebraMap (𝓞 K) Zb x = algebraMap (𝓞 K) Zb x := by
      apply Subtype.ext
      exact mem_Gal.1 ((Gal k₀).inv_mem hσ) _ (hE hxE)
    rw [f]
    exact o0 x hx
end ResidualFieldFrobenius
end Crystallinity
end
end
section
open NumberField Filter
open scoped Classical
open AdelicSymplecticBasics (Fv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResidualFieldFrobenius
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct UnitaryTraceFormula.RamifiedTwistIsobaric
theorem quadratic_base_change_weight_zero (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (s σ η)
    (C : CycExt k k' 2 s σ η) (N : ℕ) (P : Cusp k (Fin N)) (hN : 0 < N) (rc : P.IsRegularAlgebraicConjSelfDual)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ (P.Wt 0 → P'.Wt 0) ∧ ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
      (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  refine ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩,
    fun h0 => UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' h0, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2

open UnitaryTraceFormula in
theorem base_change_step_weight_zero {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {R T : Finset ℕ}
    {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R T X e k' m δ η) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hT : ∀ l ∈ T, l.Prime)
    (hcov : ∀ w : AdelicSymplecticBasics.Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin N)), Pi'.IsRegularAlgebraicConjSelfDual ∧ (Pi.Wt 0 → Pi'.Wt 0) ∧ ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph →
      (Pi'.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi'.loc w) = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w) := by
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have hv : (Pi.loc v).Sph := by
    by_contra hv
    obtain ⟨l, hl, hlv⟩ := hcov v hv
    have hlm : l ≠ m := fun h => q.pr.2 (h ▸ hl)
    have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) q.pr.1).2 hlm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
    have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
      have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
      rw [← h2]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨P', h1, h0, h2⟩ := quadratic_base_change_weight_zero k k' s σ η C N Pi hN hRA ⟨v, hv, x, hx, hne⟩
  exact ⟨C.le, P', h1, h0, h2⟩
end ResidualFieldFrobenius
end Crystallinity
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
theorem off_of (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] {T : Finset ℕ} {w : Pl k} (v : UnitarySimilitudeShimura.Over k w)
    (h : ∀ l ∈ T, (l : 𝓞 k) ∉ w.asIdeal) : Off T v.P :=
  fun l hl _ hv => h l hl (((hL.2.2.1 k).2.2.2.1 w v l).2 hv)
structure TowerStageData₂ {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (n : ℕ) (r : Rep (n + 1) (Ol p)) (T : Finset ℕ)
    (Q : Ideal Zb) (Pi : Cusp k (Fin (n + 1))) : Prop where
  rc : Pi.IsRegularAlgebraicConjSelfDual
  wt : Pi.Wt 0
  rep : IsRep (Gal k) r
  irr : Irr (Gal k) (red r)
  fr : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T v.P →
    (Pi.loc w).Sph ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Pi.loc w)))
  sq : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q → (Pi.loc w).Sph
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
theorem TowerStageData₂.cov (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} (S : TowerStageData₂ ι n r T Q Pi)
    (w : Pl k) (hw : ¬ (Pi.loc w).Sph) : ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal := by
  by_contra hc
  push Not at hc
  exact hw (S.fr w (Classical.choice ((hL.2.2.1 k).2.2.1 w)) (off_of hL _ hc)).1
theorem st_step (hL : PlaceSplittingProperties) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))}
    (S : TowerStageData₂ ι n r T Q Pi) (q : IsQuadraticStep k R T X e k' m δ η) (kX : k ≤ X) (hX : ∀ g ∈ Gal X, red r g = 1) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), TowerStageData₂ ι n r T Q Pi' ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := base_change_step_weight_zero q (Nat.succ_pos n) S.rc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 S.wt, rep_mono S.rep h, irr_up S.rep h kX S.irr q.dis hX, ?_, ?_⟩, fun w hw => (hbc w hw).1⟩
  · intro w v ho
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    obtain ⟨s1, f1⟩ := S.fr _ u (hu ▸ ho)
    obtain ⟨s2, e2⟩ := hbc w s1
    refine ⟨s2, ?_⟩
    rw [e2]
    exact frob_up h S.rep.1 v u hu (hu ▸ f1)
  · intro w v hv
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    exact (hbc w (S.sq _ u (hu.trans hv))).1
theorem exists_real_quadratic_step₂ (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} (S : TowerStageData₂ ι n r T Q Pi) (hG : Gd k E₀ n p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      TowerStageData₂ ι n r T Q Pi' ∧ Gd k' E₀ n p ∧ SphIn Pi' ∧ Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := st_step hL hT S q gX.1 hX
  have hsa : SplitAt Q k k' := q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa, ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
theorem exD (I : SpectralInputs) (K : Fld) [NumberField K] [IsCMField K] (n : ℕ) : ∃ (l : AlgebraicWeight₂ (A0 K n)) (D : DefiniteUnitaryForms₂ l), l.a = 0 := by
  have F : StandardFrameExistence := I.2.2.2.2.2.2.2.2.2.2.1
  have Gd' : DefiniteGroupStatement := I.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨-, q, qe, -⟩ := F.1 K n
  obtain ⟨l, hl⟩ := F.2 K (StandardMatrixAlgebra K (n + 1)) (n + 1) (A0 K n) (Nat.succ_pos n) 0 (fun i a b _ => le_refl _)
  obtain ⟨M, i, af, tr⟩ := Gd' I.1 K (n + 1) (StandardMatrixAlgebra K (n + 1)) (A0 K n) q (Nat.succ_pos n) (fun _ _ => rfl) l
  refine ⟨l, ⟨q, qe, M, i, af, tr⟩, ?_⟩
  have h0 : ∀ i : AutomorphicRepresentationsGL.CP K, l.a (AutomorphicRepresentationsGL.coE i) = 0 := fun i => congrFun hl i
  funext τ
  let i : AutomorphicRepresentationsGL.CP K := ⟨InfinitePlace.mk τ, IsTotallyComplex.isComplex _⟩
  have hc : AutomorphicRepresentationsGL.coE i = (InfinitePlace.mk τ).embedding := by simp [AutomorphicRepresentationsGL.coE, i]
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · have := h0 i
    rwa [hc, e] at this
  · funext j
    have e2 : τ = ComplexEmbedding.conjugate (AutomorphicRepresentationsGL.coE i) := by
      rw [hc, e]
      ext x
      simp [ComplexEmbedding.conjugate_coe_eq]
    rw [e2, l.cj, h0 i]
    simp
end
end ResidualFieldFrobenius
end Crystallinity
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity
namespace ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
theorem finite_places_over_primes {K : Fld} [NumberField K] {T : Finset ℕ} (hT : ∀ l ∈ T, l.Prime) :
    {w : Pl K | ∃ l ∈ T, (l : 𝓞 K) ∈ w.asIdeal}.Finite := by
  refine (T.finite_toSet.biUnion fun l hl => Ideal.finite_factors (I := Ideal.span {(l : 𝓞 K)}) ?_).subset ?_
  · have : (l : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.2 (hT l hl).ne_zero
    simpa using this
  · rintro w ⟨l, hl, hw⟩
    exact Set.mem_biUnion hl (Ideal.dvd_span_singleton.2 hw)
lemma semis {N : ℕ} {H : Subgroup G} {R : Rep N (Ql p)} (h : Irr H R) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ H R := by
  intro V hV
  rcases h V hV with e | e
  · exact ⟨⊤, fun g _ v _ => Submodule.mem_top, e ▸ isCompl_bot_top⟩
  · exact ⟨⊥, fun g _ v hv => by
      rw [(Submodule.mem_bot _).1 hv]; simp, e ▸ isCompl_top_bot⟩
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
theorem last (I : SpectralInputs) (hDn : Down) (hL : PlaceSplittingProperties) (hC : CrD) (hT : ∀ l ∈ T, l.Prime) {k₀ K E₀ : Fld} [NumberField k₀]
    [NumberField K] [IsCMField K] (h : k₀ ≤ K) (hE : E₀ ≤ k₀) {Pi : Cusp K (Fin (n + 1))} (S : TowerStageData₂ ι n r T Q Pi)
    (hG : Gd K E₀ n p) (hS : SphIn Pi) (rq : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m)
    (deg : 2 * n + 8 ≤ Module.finrank ℚ K) (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (sa : SplitAt Q k₀ K) {σ : G}
    (hσ : σ ∈ Gal k₀) (hn : σ ∉ Gal K) (ev : Even n) (pos : 0 < n) : UnitarySimilitudeShimura.CrisBox n K Q r := by
  obtain ⟨base, bs, -⟩ := hL.1 K E₀ n p Fact.out hG rq deg
  obtain ⟨l, D, a0⟩ := exD I K n
  have coh : Coh l.a Pi := by
    rw [a0]
    exact ⟨AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC S.rc, S.rc.2, S.wt⟩
  obtain ⟨Y, y1, y2, y3⟩ := hDn K n bs l D Pi coh hS
  obtain ⟨w, v, hv⟩ := (hL.2.2.1 K).1 Q hQ
  have fS' := finite_places_over_primes (K := K) hT
  have fS0 : {w : Pl K | ¬ (Pi.loc w).Sph}.Finite := fS'.subset fun w hw => S.cov hL w hw
  have off : D.Off Y {w : Pl K | ¬ (Pi.loc w).Sph} (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) :=
    fun w hw hc => ⟨Pi.loc w, y3.2.2 w hc, not_not.1 hw, rfl⟩
  have at' : AtS ι E₀ {w : Pl K | ∃ l ∈ T, (l : 𝓞 K) ∈ w.asIdeal} (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) r :=
    ⟨S.rep, semis (TensorProductLifting.irr_gen S.irr), fun w v hw hE => (S.fr w v (off_of hL v fun l hl hm => hw ⟨l, hl, hm⟩)).2⟩
  have wS : UnitarySimilitudeShimura.SplitE E₀ w := (hL.2.1 K E₀ w v hG.iq hG.le).1 (hG.spl p Fact.out (Or.inr rfl) v.P v.max (hv ▸ hp))
  have wo : w ∈ ovP K p := ((hL.2.2.1 K).2.2.2.1 w v p).2 (hv ▸ hp)
  have := hC K p ι E₀ n l D Y _ _ _ r base bs a0 ev pos y1 y2 fS0 fS' off at' S.irr w v wo (not_not.2 (S.sq w v hv)) wS
    (third hL h hE hQ sa hσ hn hp v hv wS)
  exact hv ▸ this
theorem cl (I : SpectralInputs) (hDn : Down) (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hC : CrD) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (ev : Even n) (pos : 0 < n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))), TowerStageData₂ ι n r T Q Pi → Gd k E₀ n p → SphIn Pi →
      2 * n + 8 ≤ 2 ^ (j + 1) * Module.finrank ℚ k → UnitarySimilitudeShimura.CrisBox n k Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := exists_real_quadratic_step₂ hL hQF hT S hG hS hQ hp
    have := last I hDn hL hC hT h hG.le S' G' s' rq (by rw [dg]; simpa using hd) hQ hp sa hσ hn ev pos
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
  | succ j ih =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := exists_real_quadratic_step₂ hL hQF hT S hG hS hQ hp
    have := ih k' Pi' S' G' s' (by
      rw [dg]
      rw [pow_succ] at hd
      linarith)
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
end
end ResidualFieldFrobenius
open ResidualFieldFrobenius in
theorem cRC : CrystallineCMReduction := by
  intro I hDn hQF _ hL hCS hC k _ _ p _ ι n Pi r ev pos rc wt rep irr fr w v hw hsph
  have hfin := (hCS k p ι (n + 1) Pi (fun _ => 1) (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have S : TowerStageData₂ ι n r T v.P Pi := by
    refine ⟨rc, wt, rep, irr, fun w' v' ho => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact hsph
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (n + 3)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := st_step hL hT1 S q gX.1 hX
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) n p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  have sa : SplitAt v.P k k' := q.at' _ (q.spl p (by simp) Fact.out v.P v.max hpv)
  have hf : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have hd : 2 * n + 8 ≤ 2 ^ (2 * n + 8 + 1) * Module.finrank ℚ k' := by
    have h1 : 2 * n + 8 < 2 ^ (2 * n + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * n + 8) ≤ 2 ^ (2 * n + 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * n + 8 ≤ 2 ^ (2 * n + 8 + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq hle sa)).2
    (cl I hDn hL hQF hC hT1 v.max hpv ev pos (2 * n + 8) k' Pi' S' gd sph hd)
end Crystallinity
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
namespace CrystallineTowerWeights
open ResidualFieldFrobenius
section bc
open AutomorphicRepresentationsGL hiding WBC
open BaseChangeAndInduction AutomorphicTensorProduct UnitaryTraceFormula.RamifiedTwistIsobaric
theorem bCW (k k' : Fld) [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] (s σ η)
    (C : CycExt k k' 2 s σ η) (N : ℕ) (P : Cusp k (Fin N)) (hN : 0 < N) (rc : P.IsRegularAlgebraicConjSelfDual)
    (hv : ∃ v, (P.loc v).Sph ∧ ∃ x : (Fv k v)ˣ, ‖x.val‖ = 1 ∧ η.loc v x ≠ 1) :
    ∃ P' : Cusp k' (Fin N), P'.IsRegularAlgebraicConjSelfDual ∧ (∀ a, P.Wt a → P'.Wt fun φ => a (φ.comp (incl C.le))) ∧
      ∀ w, (P.loc (AutomorphicTensorProduct.und C.le w)).Sph →
      (P'.loc w).Sph ∧ AutomorphicTensorProduct.sat (P'.loc w) = (AutomorphicTensorProduct.sat (P.loc (AutomorphicTensorProduct.und C.le w))).map (· ^ AutomorphicTensorProduct.fd C.le w) := by
  obtain ⟨v, hs, x, hx, hne⟩ := hv
  have I : AutomorphicTensorProduct.In := CyclicBaseChange.Top.inn
  have O : TotallyRealFunctoriality.Open := CyclicBaseChange.T.op
  have un : P.Unitary := AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  have uA : AutomorphicTensorProduct.Unit {AutomorphicTensorProduct.cf P hN} := UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un
  obtain ⟨A', uA', W⟩ := O.bcW k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} uA
  have hip := (((I.p1 k k' 2 s σ η C Nat.prime_two {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} A' A' uA uA uA' uA').1 W).2.2.1 W)
  rw [multiplicityPairing_orb (tw_ne I.glob hN hs (localCharacter_ne_unramified hx hne)) η (Multiset.map_singleton _ _)] at hip
  obtain ⟨a, rfl⟩ := exists_eq_singleton_of_innerProduct_eq_one hip
  have hr : a.rk = N := (rank_sing a).symm.trans
    ((((I.wops k k' C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf P hN} {a} {a}).2 W).2.1).trans (UnitarySimilitudeShimura.SupercuspidalBaseChange.rank_one P hN))
  obtain ⟨⟨m, τ⟩, p⟩ := a
  obtain rfl : m = N := hr
  have un' : τ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  have W' : AutomorphicTensorProduct.WBC C.le {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} := W
  obtain ⟨a, ha⟩ := rc.1
  refine ⟨τ, ⟨⟨_, UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' ha⟩, UnitarySimilitudeShimura.SupercuspidalBaseChange.conjugateSelfDual_of_weakBaseChange C I hN un' W' rc.2⟩,
    fun b hb => UnitarySimilitudeShimura.SupercuspidalBaseChange.wt_of C I Nat.prime_two hN un un' W' hb, fun w sw => ?_⟩
  have X := ((O.op4.op3.X2' k k' C.le (Or.inr inferInstance) (Or.inr inferInstance) {AutomorphicTensorProduct.cf P hN} {AutomorphicTensorProduct.cf τ hN} uA
    (UnitarySimilitudeShimura.SupercuspidalBaseChange.unit_one hN un')).1 W')
  have hy : LocalLanglandsCorrespondence.CharacterInduction.Hy := ⟨O.op4.op3.supercuspidalCorrespondenceExists_holds, I, LocalLanglandsCorrespondence.galA, CMBaseChange.galB_holds⟩
  have B := CMBaseChange.baseChange_spherical_satake_pow hy uA (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)
    (TotallyRealModularity.QuadraticExtensionCharacter.bcw O.op4.op3.supercuspidalCorrespondenceExists_holds O.op4.op3.recT X (AutomorphicTensorProduct.mem_placesOver₅.2 rfl)) (fun π m => by
      rw [Multiset.mem_singleton.1 m]; exact sw)
  refine ⟨B.1 _ (Multiset.mem_singleton_self _), ?_⟩
  simpa [AutomorphicTensorProduct.satI] using B.2
theorem bcw {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k] [IsCMField k'] {R T : Finset ℕ}
    {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} (q : IsQuadraticStep k R T X e k' m δ η) {N : ℕ} (hN : 0 < N)
    {Pi : Cusp k (Fin N)} (hRA : Pi.IsRegularAlgebraicConjSelfDual) (hT : ∀ l ∈ T, l.Prime)
    (hcov : ∀ w : AdelicSymplecticBasics.Pl k, ¬ (Pi.loc w).Sph → ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin N)), Pi'.IsRegularAlgebraicConjSelfDual ∧ (∀ a, Pi.Wt a → Pi'.Wt fun φ => a (φ.comp (incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph →
      (Pi'.loc w).Sph ∧ AutomorphicTensorProduct.sat (Pi'.loc w) = (AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.und h w))).map (· ^ AutomorphicTensorProduct.fd h w) := by
  obtain ⟨s, σ, C⟩ := q.cyc
  obtain ⟨v, hmv, x, hx, hne⟩ := q.ram
  have hv : (Pi.loc v).Sph := by
    by_contra hv
    obtain ⟨l, hl, hlv⟩ := hcov v hv
    have hlm : l ≠ m := fun h => q.pr.2 (h ▸ hl)
    have cop : Nat.Coprime l m := (Nat.coprime_primes (hT l hl) q.pr.1).2 hlm
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 cop
    have h1 : (1 : 𝓞 k) ∈ v.asIdeal := by
      have h2 : (a : 𝓞 k) * (l : 𝓞 k) + (b : 𝓞 k) * (m : 𝓞 k) = 1 := by
        exact_mod_cast congrArg (Int.cast : ℤ → 𝓞 k) hab
      rw [← h2]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hlv) (v.asIdeal.mul_mem_left _ hmv)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨P', h1, h0, h2⟩ := bCW k k' s σ η C N Pi hN hRA ⟨v, hv, x, hx, hne⟩
  exact ⟨C.le, P', h1, h0, h2⟩
end bc
variable {p : ℕ} [Fact p.Prime]
lemma isResiduallyMultiplicityFree_of_disjoint (hR : Rmf) {N : ℕ} {F K' Y : Fld} {R : Rep N (Ol p)} (hH : IsHom (Gal F) R) (le : F ≤ K') (FY : F ≤ Y)
    (hi : IsResiduallyMultiplicityFree (Gal F) R) (d : LinearlyDisjointFromGalois F K' Y) (hY : ∀ g ∈ Gal Y, red R g = 1) : IsResiduallyMultiplicityFree (Gal K') R := by
  refine (hR p N (Gal F) R hH).2.2.1 (Gal K') (Gal_anti le) (fun g hg => ?_) hi
  obtain ⟨h, hh, hx⟩ := d g hg
  refine ⟨h, hh, ?_⟩
  have := hH.red h (Gal_anti le hh) (h⁻¹ * g) (Gal_anti FY hx)
  rw [mul_inv_cancel_left, hY _ hx, mul_one] at this
  exact this.symm
structure Sw {k : Fld} [NumberField k] [IsCMField k] (ι : Ql p ≃+* ℂ) (n : ℕ) (r : Rep (n + 1) (Ol p)) (T : Finset ℕ)
    (Q : Ideal Zb) (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ) : Prop where
  rc : Pi.IsRegularAlgebraicConjSelfDual
  wt : Pi.Wt a
  rep : IsRep (Gal k) r
  ss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal k) (gen r)
  rm : IsResiduallyMultiplicityFree (Gal k) r
  fr : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), Off T v.P →
    (Pi.loc w).Sph ∧ UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P r (NormalizedHeckePolynomial (n + 1) w (AutomorphicTensorProduct.sat (Pi.loc w)))
  sq : ∀ (w : Pl k) (v : UnitarySimilitudeShimura.Over k w), v.P = Q → (Pi.loc w).Sph
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
theorem Sw.cov (hL : PlaceSplittingProperties) {k : Fld} [NumberField k] [IsCMField k] {Pi : Cusp k (Fin (n + 1))} {a} (S : Sw ι n r T Q Pi a)
    (w : Pl k) (hw : ¬ (Pi.loc w).Sph) : ∃ l ∈ T, (l : 𝓞 k) ∈ w.asIdeal := by
  by_contra hc
  push Not at hc
  exact hw (S.fr w (Classical.choice ((hL.2.2.1 k).2.2.1 w)) (off_of hL _ hc)).1
theorem exists_towerStageData_step (hL : PlaceSplittingProperties) (hR : Rmf) (hT : ∀ l ∈ T, l.Prime) {k k' : Fld} [NumberField k] [NumberField k'] [IsCMField k]
    [IsCMField k'] {R : Finset ℕ} {X : Fld} {e : ℤ} {m : ℕ} {δ : Qb} {η : AutomorphicRepresentationsGL.Hecke k} {Pi : Cusp k (Fin (n + 1))} {a}
    (S : Sw ι n r T Q Pi a) (q : IsQuadraticStep k R T X e k' m δ η) (kX : k ≤ X) (hX : ∀ g ∈ Gal X, red r g = 1) :
    ∃ (h : k ≤ k') (Pi' : Cusp k' (Fin (n + 1))), Sw ι n r T Q Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧
      ∀ w, (Pi.loc (AutomorphicTensorProduct.und h w)).Sph → (Pi'.loc w).Sph := by
  obtain ⟨h, Pi', h1, h0, hbc⟩ := bcw q (Nat.succ_pos n) S.rc hT (S.cov hL)
  refine ⟨h, Pi', ⟨h1, h0 a S.wt, rep_mono S.rep h,
    AutomorphicRepresentationsGL.GaloisRepresentationBasics.cliff (n + 1) p k k' (gen r) inferInstance h (UnitarySimilitudeShimura.FromSplitPrimes.hom_gen S.rep.1) S.ss,
    isResiduallyMultiplicityFree_of_disjoint hR S.rep.1 h kX S.rm q.dis hX, ?_, ?_⟩, fun w hw => (hbc w hw).1⟩
  · intro w v ho
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    obtain ⟨s1, f1⟩ := S.fr _ u (hu ▸ ho)
    obtain ⟨s2, e2⟩ := hbc w s1
    refine ⟨s2, ?_⟩
    rw [e2]
    exact frob_up h S.rep.1 v u hu (hu ▸ f1)
  · intro w v hv
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' h w v
    exact (hbc w (S.sq _ u (hu.trans hv))).1
theorem exists_real_quadratic_step_weight {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hR : Rmf) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} {a} (S : Sw ι n r T Q Pi a) (hG : Gd k E₀ N p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      Sw ι n r T Q Pi' (fun φ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) ∧ Gd k' E₀ N p ∧ SphIn Pi' ∧
      Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := exists_towerStageData_step hL hR hT S q gX.1 hX
  have hsa : SplitAt Q k k' := q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa, ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
end
end CrystallineTowerWeights
end Crystallinity
end
end
section
open scoped NumberField Pointwise Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
namespace CrystallineTowerWeights
open ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
theorem place_ne_of_smul_notMem_gal {k₀ K : Fld} [NumberField k₀] [NumberField K] (h : k₀ ≤ K) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (hS : SplitAt Q k₀ K) {σ : G} (hσ : σ ∈ Gal k₀) (hn : σ ∉ Gal K) {w w₀ : Pl K} (v : UnitarySimilitudeShimura.Over K w)
    (v₀ : UnitarySimilitudeShimura.Over K w₀) (hv : v.P = Q) (h0 : v₀.P = σ • Q) : w₀ ≠ w := by
  have hm : (σ • Q).IsMaximal := EllipticTateModule.BigImagePersistence.max_smul hQ σ
  rintro rfl
  have e : Q.under (𝓞 K) = (σ • Q).under (𝓞 K) := by
    have a := v.ov.symm
    have b := v₀.ov.symm
    rw [hv] at a
    rw [h0] at b
    exact a.trans b.symm
  obtain ⟨g, hg, e2⟩ := trans_primes K Q (σ • Q) e
  have hd : g⁻¹ * σ ∈ Dec Q ⊓ Gal k₀ := by
    refine ⟨?_, (Gal k₀).mul_mem ((Gal k₀).inv_mem (Gal_anti h hg)) hσ⟩
    show (g⁻¹ * σ) • Q = Q
    rw [mul_smul, e2, inv_smul_smul]
  have := (Gal K).mul_mem hg (hS hd)
  rw [mul_inv_cancel_left] at this
  exact hn this
theorem ne_c {k₀ K E₀ : Fld} [NumberField k₀] [NumberField K] [IsCMField K] (hE : E₀ ≤ k₀) {w w₀ : Pl K}
    (v : UnitarySimilitudeShimura.Over K w) (v₀ : UnitarySimilitudeShimura.Over K w₀) {σ : G} (hσ : σ ∈ Gal k₀) (h0 : v₀.P = σ • v.P) (hs : UnitarySimilitudeShimura.SplitE E₀ w) :
    w₀ ≠ cP w := by
  intro e
  obtain ⟨x, hx, hxE, hxn⟩ := hs
  apply hxn
  have e' : w₀ = AutomorphyLiftingStatement.conjPlace K w := e
  rw [← e', v₀.ov, Ideal.mem_comap, h0, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have f : σ⁻¹ • algebraMap (𝓞 K) Zb x = algebraMap (𝓞 K) Zb x := by
    apply Subtype.ext
    exact mem_Gal.1 ((Gal k₀).inv_mem hσ) _ (hE hxE)
  rw [f]
  rw [v.ov] at hx
  exact hx
theorem ne_two {k₀ k₁ K : Fld} [NumberField k₀] [NumberField K] (h0 : k₀ ≤ k₁) (h1 : k₁ ≤ K) {Q : Ideal Zb}
    (hQ : Q.IsMaximal) (hS : SplitAt Q k₀ K) {σ₁ σ₂ : G} (s1 : σ₁ ∈ Gal k₀) (n1 : σ₁ ∉ Gal k₁) (s2 : σ₂ ∈ Gal k₁)
    {w₀ w₁ : Pl K} (v₀ : UnitarySimilitudeShimura.Over K w₀) (v₁ : UnitarySimilitudeShimura.Over K w₁) (e0 : v₀.P = σ₁ • Q) (e1 : v₁.P = σ₂ • Q) : w₀ ≠ w₁ := by
  have m1 : (σ₁ • Q).IsMaximal := EllipticTateModule.BigImagePersistence.max_smul hQ σ₁
  have m2 : (σ₂ • Q).IsMaximal := EllipticTateModule.BigImagePersistence.max_smul hQ σ₂
  rintro rfl
  have e : (σ₁ • Q).under (𝓞 K) = (σ₂ • Q).under (𝓞 K) := by
    have a := v₀.ov.symm
    have b := v₁.ov.symm
    rw [e0] at a
    rw [e1] at b
    exact a.trans b.symm
  obtain ⟨g, hg, e2⟩ := trans_primes K (σ₁ • Q) (σ₂ • Q) e
  have hd : σ₂⁻¹ * g * σ₁ ∈ Dec Q ⊓ Gal k₀ := by
    refine ⟨?_, (Gal k₀).mul_mem ((Gal k₀).mul_mem ((Gal k₀).inv_mem (Gal_anti h0 s2)) (Gal_anti (h0.trans h1) hg)) s1⟩
    show (σ₂⁻¹ * g * σ₁) • Q = Q
    rw [mul_smul, mul_smul, ← e2, inv_smul_smul]
  have m : σ₂⁻¹ * g ∈ Gal k₁ := (Gal k₁).mul_mem ((Gal k₁).inv_mem s2) (Gal_anti h1 hg)
  have := (Gal k₁).mul_mem ((Gal k₁).inv_mem m) (Gal_anti h1 (hS hd))
  rw [inv_mul_cancel_left] at this
  exact n1 this
theorem isPlaceOfEmbedding_unique {K : Fld} [NumberField K] {ι : Ql p ≃+* ℂ} {i : AutomorphicRepresentationsGL.CP K} {u u' : Pl K} (h : IsPlaceOfEmbedding ι i u)
    (h' : IsPlaceOfEmbedding ι i u') : u = u' :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (h x).trans (h' x).symm)
theorem free_of_two_real_steps (hL : PlaceSplittingProperties) (hP : PlaceOfEmbeddingExists) {k₀ k₁ K E₀ : Fld} [NumberField k₀] [NumberField K] [IsCMField K] (h0 : k₀ ≤ k₁)
    (h1 : k₁ ≤ K) (hE : E₀ ≤ k₀) {Q : Ideal Zb} (hQ : Q.IsMaximal) (hS : SplitAt Q k₀ K) {σ₁ σ₂ : G}
    (s1 : σ₁ ∈ Gal k₀) (n1 : σ₁ ∉ Gal k₁) (s2 : σ₂ ∈ Gal k₁) (n2 : σ₂ ∉ Gal K) (hp : (p : Zb) ∈ Q)
    (ι : Ql p ≃+* ℂ) {w : Pl K} (v : UnitarySimilitudeShimura.Over K w) (hv : v.P = Q)
    (hs : ∀ (u : Pl K) (v' : UnitarySimilitudeShimura.Over K u), (p : Zb) ∈ v'.P → UnitarySimilitudeShimura.SplitE E₀ u) : Free ι w := by
  obtain ⟨w₀, v₀, e0⟩ := (hL.2.2.1 K).1 (σ₁ • Q) (EllipticTateModule.BigImagePersistence.max_smul hQ σ₁)
  obtain ⟨w₁, v₁, e1⟩ := (hL.2.2.1 K).1 (σ₂ • Q) (EllipticTateModule.BigImagePersistence.max_smul hQ σ₂)
  have p0 : (p : Zb) ∈ v₀.P := e0 ▸ EllipticTateModule.BigImagePersistence.nat_smul hp σ₁
  have p1 : (p : Zb) ∈ v₁.P := e1 ▸ EllipticTateModule.BigImagePersistence.nat_smul hp σ₂
  have o0 : w₀ ∈ ovP K p := ((hL.2.2.1 K).2.2.2.1 w₀ v₀ p).2 p0
  have o1 : w₁ ∈ ovP K p := ((hL.2.2.1 K).2.2.2.1 w₁ v₁ p).2 p1
  have hs0 := hs w v (hv ▸ hp)
  have s2' := Gal_anti h0 s2
  have a1 := place_ne_of_smul_notMem_gal (h0.trans h1) hQ hS s1 (fun c => n1 (Gal_anti h1 c)) v v₀ hv e0
  have b1 := place_ne_of_smul_notMem_gal (h0.trans h1) hQ hS s2' n2 v v₁ hv e1
  have a2 := ne_c hE v v₀ s1 (by rw [hv]; exact e0) hs0
  have b2 := ne_c hE v v₁ s2' (by rw [hv]; exact e1) hs0
  have c1 := ne_two h0 h1 hQ hS s1 n1 s2 v₀ v₁ e0 e1
  have c2 : w₁ ≠ cP w₀ := ne_c hE v₀ v₁ ((Gal k₀).mul_mem s2' ((Gal k₀).inv_mem s1))
    (by rw [e0, e1, smul_smul, inv_mul_cancel_right]) (hs w₀ v₀ p0)
  obtain ⟨i₀, hi₀⟩ := hP K p ι w₀ o0
  obtain ⟨i₁, hi₁⟩ := hP K p ι w₁ o1
  have cc : ∀ u : Pl K, cP (cP u) = u := AutomorphyLiftingStatement.cPl_cPl
  have ci : ∀ x y : Pl K, x ≠ y → cP x ≠ cP y := fun x y h e => h (by rw [← cc x, e, cc])
  have d0 : ∀ w', IsPlaceOfEmbedding ι i₀ w' → w' = w₀ ∨ w' = cP w₀ := fun w' h => hi₀.imp (isPlaceOfEmbedding_unique h) (isPlaceOfEmbedding_unique h)
  have d1 : ∀ w', IsPlaceOfEmbedding ι i₁ w' → w' = w₁ ∨ w' = cP w₁ := fun w' h => hi₁.imp (isPlaceOfEmbedding_unique h) (isPlaceOfEmbedding_unique h)
  refine ⟨i₀, i₁, ?_, ?_⟩
  · rintro rfl
    rcases hi₀ with e | e <;> rcases hi₁ with f | f
    · exact c1 (isPlaceOfEmbedding_unique e f)
    · exact c2 (by rw [isPlaceOfEmbedding_unique e f, cc])
    · exact c2 (isPlaceOfEmbedding_unique e f).symm
    · exact ci _ _ c1 (isPlaceOfEmbedding_unique e f)
  · rintro w' (h | h)
    · rcases d0 w' h with rfl | rfl
      · exact ⟨a1, a2⟩
      · exact ⟨fun e => a2 (by rw [← e, cc]), ci _ _ a1⟩
    · rcases d1 w' h with rfl | rfl
      · exact ⟨b1, b2⟩
      · exact ⟨fun e => b2 (by rw [← e, cc]), ci _ _ b1⟩
theorem box_down {k k' : Fld} [NumberField k] [NumberField k'] {ι : Ql p ≃+* ℂ} {n : ℕ}
    {a : (k →+* ℂ) → Fin (n + 1) → ℤ} {P : Ideal Zb} {r : Rep (n + 1) (Ol p)} (h : k ≤ k') (e : loc k P = loc k' P)
    (b : IsCrystallineInWeightRange ι (fun φ : k' →+* ℂ => a (φ.comp (AutomorphicRepresentationsGL.incl h))) P r) : IsCrystallineInWeightRange ι a P r := by
  obtain ⟨c, M, d, hb⟩ := b
  have f1 : FiniteDimensional ℚ k := inferInstance
  have f2 : FiniteDimensional ℚ k' := inferInstance
  have X : PadicHodge.cris (n + 1) p k P r ↔ PadicHodge.cris (n + 1) p k' P r := by
    unfold PadicHodge.cris PadicHodge.Loc PadicHodge.localGaloisComap
    simp only [e, f1, f2, true_and]
  have Y : PadicHodge.deRhamWithHodgeTateWeights (n + 1) p k P r M ↔ PadicHodge.deRhamWithHodgeTateWeights (n + 1) p k' P r M := by
    unfold PadicHodge.deRhamWithHodgeTateWeights PadicHodge.Loc PadicHodge.localGaloisComap
    simp only [e, f1, f2, true_and]
  refine ⟨X.2 c, M, Y.2 d, fun j hj x hx => ?_⟩
  have t : (ι.toRingHom.comp (j.comp (algebraMap k' Qb))).comp (AutomorphicRepresentationsGL.incl h) =
      ι.toRingHom.comp (j.comp (algebraMap k Qb)) := by
    ext y
    rfl
  have := hb j hj x hx
  simp only [t] at this
  exact this
end CrystallineTowerWeights
end Crystallinity
end
end
section
open scoped NumberField Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
namespace CrystallineTowerWeights
open ResidualFieldFrobenius
variable {p : ℕ} [Fact p.Prime]
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
theorem last (hL : PlaceSplittingProperties) (hP : PlaceOfEmbeddingExists) (hC : CrystallineOverBaseField) (hT : ∀ l ∈ T, l.Prime) {k₀ k₁ K E₀ : Fld} [NumberField k₀]
    [NumberField K] [IsCMField K] (h0 : k₀ ≤ k₁) (h1 : k₁ ≤ K) (hE : E₀ ≤ k₀) {M : ℕ} {Pi : Cusp K (Fin (n + 1))}
    {a : (K →+* ℂ) → Fin (n + 1) → ℤ} (S : Sw ι n r T Q Pi a) (hG : Gd K E₀ (M + 1) p) (hS : SphIn Pi)
    (rq : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m) (deg : 2 * (M + 1) + 8 ≤ Module.finrank ℚ K)
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (sa : SplitAt Q k₀ K) {σ₁ σ₂ : G} (s1 : σ₁ ∈ Gal k₀) (n1 : σ₁ ∉ Gal k₁)
    (s2 : σ₂ ∈ Gal k₁) (n2 : σ₂ ∉ Gal K) (ev : Even M) (pos : 0 < n)
    (bd : ∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) : IsCrystallineInWeightRange ι a Q r := by
  have bl : IsLargeBaseField K E₀ (M + 1) p := hL.1 K E₀ (M + 1) p Fact.out hG rq deg
  have coh : Coh a Pi := ⟨AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC S.rc, S.rc.2, S.wt⟩
  obtain ⟨w, v, hv⟩ := (hL.2.2.1 K).1 Q hQ
  have fS' := finite_places_over_primes (K := K) hT
  have at' : AtS ι E₀ {w : Pl K | ∃ l ∈ T, (l : 𝓞 K) ∈ w.asIdeal} (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) r :=
    ⟨S.rep, S.ss, fun w v hw hE => (S.fr w v (off_of hL v fun l hl hm => hw ⟨l, hl, hm⟩)).2⟩
  have hs : ∀ (u : Pl K) (v' : UnitarySimilitudeShimura.Over K u), (p : Zb) ∈ v'.P → UnitarySimilitudeShimura.SplitE E₀ u := fun u v' h =>
    (hL.2.1 K E₀ u v' hG.iq hG.le).1 (hG.spl p Fact.out (Or.inr rfl) v'.P v'.max h)
  have wS := hs w v (hv ▸ hp)
  have wo : w ∈ ovP K p := ((hL.2.2.1 K).2.2.2.1 w v p).2 (hv ▸ hp)
  have := hC K p ι E₀ M n Pi a _ r ev pos bl coh bd hS fS' at' S.rm w v wo (S.sq w v hv) wS
    (free_of_two_real_steps hL hP h0 h1 hE hQ sa s1 n1 s2 n2 hp ι v hv hs)
  exact hv ▸ this
theorem cl (hL : PlaceSplittingProperties) (hP : PlaceOfEmbeddingExists) (hQF : QuadraticStepExistence) (hR : Rmf) (hC : CrystallineOverBaseField) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld} {M : ℕ}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (ev : Even M) (pos : 0 < n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))) (a : (k →+* ℂ) → Fin (n + 1) → ℤ),
      Sw ι n r T Q Pi a → Gd k E₀ (M + 1) p → SphIn Pi → (∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M) →
      2 * (M + 1) + 8 ≤ 2 ^ (j + 2) * Module.finrank ℚ k → IsCrystallineInWeightRange ι a Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k₁, i1, i2, P₁, h, S₁, G₁, t₁, d₁, -, sa₁, σ₁, s1, n1⟩ := exists_real_quadratic_step_weight hL hQF hR hT S hG hS hQ hp
    obtain ⟨k₂, j1, j2, P₂, h', S₂, G₂, t₂, d₂, rq, sa₂, σ₂, s2, n2⟩ := exists_real_quadratic_step_weight hL hQF hR hT S₁ G₁ t₁ hQ hp
    have sa : SplitAt Q k k₂ := fun g hg => sa₂ ⟨hg.1, sa₁ hg⟩
    have e4 : (2 : ℕ) ^ (0 + 2) = 4 := by norm_num
    rw [e4] at hd
    have := last hL hP hC hT h h' hG.le S₂ G₂ t₂ rq (by rw [d₂, d₁]; omega) hQ hp sa s1 n1 s2 n2 ev pos (fun τ => bd _)
    exact box_down h (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa₁) (box_down h' (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h' sa₂) this)
  | succ j ih =>
    intro k _ _ Pi a S hG hS bd hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, -, sa, -⟩ := exists_real_quadratic_step_weight hL hQF hR hT S hG hS hQ hp
    have := ih k' Pi' _ S' G' s' (fun τ => bd _) (by
      rw [dg]
      calc _ ≤ _ := hd
        _ = _ := by ring)
    exact box_down h (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa) this
end
end CrystallineTowerWeights
open ResidualFieldFrobenius CrystallineTowerWeights in
theorem crystallinityFromBaseField : CrystallinityFromBaseField₂ := by
  intro hQF hL hCS hP hR hC k _ _ p _ ι n Pi a r pos rc wt rep ss rm fr w v hw hsph
  have hfin := (hCS k p ι (n + 1) Pi (fun _ => 1) (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have S : Sw ι n r T v.P Pi a := by
    refine ⟨rc, wt, rep, ss, rm, fun w' v' ho => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact hsph
  obtain ⟨M, ev, bd⟩ : ∃ M : ℕ, Even M ∧ ∀ τ, a τ 0 - a τ (Fin.last n) + n ≤ M := by
    obtain ⟨C, hC'⟩ := (Set.finite_range fun τ : k →+* ℂ => a τ 0 - a τ (Fin.last n) + n).bddAbove
    refine ⟨2 * C.toNat, even_two_mul _, fun τ => ?_⟩
    have : a τ 0 - a τ (Fin.last n) + n ≤ C := hC' (Set.mem_range_self τ)
    push_cast
    omega
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (M + 4)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := exists_towerStageData_step hL hR hT1 S q gX.1 hX
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) (M + 1) p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  have sa : SplitAt v.P k k' := q.at' _ (q.spl p (by simp) Fact.out v.P v.max hpv)
  have hf : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have hd : 2 * (M + 1) + 8 ≤ 2 ^ (2 * (M + 1) + 8 + 2) * Module.finrank ℚ k' := by
    have h1 : 2 * (M + 1) + 8 < 2 ^ (2 * (M + 1) + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * (M + 1) + 8) ≤ 2 ^ (2 * (M + 1) + 8 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (M + 1) + 8 ≤ 2 ^ (2 * (M + 1) + 8 + 2) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact box_down hle (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq hle sa)
    (cl hL hP hQF hR hC hT1 v.max hpv ev pos (2 * (M + 1) + 8) k' Pi' _ S' gd sph (fun τ => bd _) hd)
end Crystallinity
end
end
section
open scoped NumberField Classical
open NumberField Filter
open AutomorphicRepresentationsGL (Cusp)
open PadicHodge CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace Crystallinity.LocalCyclotomicTwistRelation
variable {l : ℕ} [Fact l.Prime] {n : ℕ}

theorem rel {k : Fld} {P : Ideal Zb} {R R' : AutomorphyLiftingStatement.Rep n (Ol l)} {c : ℕ}
    (he : ∀ g ∈ Gal k, eps l g ^ c • (gen R' g).val = (gen R g).val) {j : Qb →+* Ql l} :
    ∀ g ∈ localGaloisComap j k P, (localPullbackRep j R' g).val = ((epsL g ^ (-(c : ℤ)) : (Qp l)ˣ) : Qp l) • (localPullbackRep j R g).val := by
  intro g hg
  have hX := PadicHodge.trans l
  have e := he _ (UnitarySimilitudeShimura.Cr.gal_of hg)
  have u : ((epsL g ^ (-(c : ℤ)) : (Qp l)ˣ)) * (epsL g) ^ c = 1 := by
    rw [← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero]
  have u' := congrArg Units.val u
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one] at u'
  show (gen R' (res j g)).val = _ • (gen R (res j g)).val
  rw [← e, hX.eps, smul_smul, u', one_smul]
end Crystallinity.LocalCyclotomicTwistRelation
namespace Crystallinity
open LocalCyclotomicTwistRelation in
theorem crystallineTwistInWeightRange' : CrystallineTwistReduction := by
  intro hR hW l n _ K _ ι π R R' a c b hn h1 cs wt att irr hb hE P hP hl hS
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨-, cm, hcj⟩ := cs
  obtain ⟨rep, B, hB⟩ := att
  have hL := local_admissibility_laws l
  let v : UnitarySimilitudeShimura.Over K (PolarisedDeformation.pt K P hP).v := ⟨P, hP, rfl⟩
  have hw : (PolarisedDeformation.pt K P hP).v ∈ UnitaryTraceFormula.ovP K l := (UnitarySimilitudeShimura.Cg.nat_over v l).2 hl
  obtain ⟨_, hs⟩ := hS
  have rmf : IsResiduallyMultiplicityFree (Gal K) R := (hR l _ (Gal K) R rep.1).1 irr
  obtain ⟨cR, M, hM, hMw⟩ := hW K l ι (2 * m) π a R (by omega) ⟨⟨a, wt⟩, hcj⟩ wt rep
    (ResidualFieldFrobenius.semis (TensorProductLifting.irr_gen irr)) rmf (HeckePolynomialFrobenius.ae_frob ι B hB) _ v hw hs
  refine ⟨cR, ?_⟩
  have key : ∀ j, PadicHodge.Ind j P → PerfectRingCohomology.IsCrystallineWithWeights (localGaloisComap j K P) (localPullbackRep j R') (Set.Icc 0 (b : ℤ)) := fun j hj => by
    have tw := hL.twist _ (localGaloisComap j K P) (localPullbackRep j R) (localPullbackRep j R') (-(c : ℤ)) (rel hE)
    refine ⟨tw.1 (cR.2 j hj), fun γ i hi => ?_⟩
    rw [tw.2.2.2 γ i, ← PadicHodge.deRhamWithHodgeTateWeights.ht hM hj γ _, Multiset.count_ne_zero] at hi
    obtain ⟨w1, w2⟩ := hMw _ (LarsenPink.Ind.gal hj γ) _ hi
    generalize ι.toRingHom.comp (((γ : Ql l →+* Ql l).comp j).comp (algebraMap K Qb)) = τ at w1 w2
    have h3 := (hb τ (Fin.last _)).1
    have h4 := (hb τ 0).2
    simp only [Set.mem_Icc]
    omega
  have locr : PadicHodge.Loc l K P R' := PadicHodge.loc_of (PadicHodge.Loc.at cR.1) fun j hj => (key j hj).1.1
  obtain ⟨c', M', hM', w⟩ := UnitarySimilitudeShimura.Cr.boxOf locr key
  exact ⟨c', M', hM', fun j _ a ha => w j a ha⟩
end Crystallinity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation

theorem CrystallineTwistLimits.eq_of_plOf_of_plOf {k : Fld} [NumberField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {i : AutomorphicRepresentationsGL.CP k} {a b : Pl k}
    (ha : IsPlaceOfEmbedding ι i a) (hb : IsPlaceOfEmbedding ι i b) : a = b :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun x => (ha x).trans (hb x).symm)

theorem cRT : WeightZeroCrystallinityReduction := by
  intro I hU hDn hL hGC h11 ex hE hF hPl hG hC1 hC2 k _ _ p _ ι E₀ n P S r r' μ R ν od hBl hc0 hsph fS hat hI hμ hR hν ht
    w v hw wR cwR hPw hspw ⟨w₀, h0, h1, h2⟩
  have hBl' := hBl
  obtain ⟨hB, hB2, hsp⟩ := hBl
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hB2.1.1
  have ev' : Even (n + 1) := od.add_one
  have n1 : 0 < n := od.pos
  have hBs := baseFieldCondition_pred hB2
  have hcw : cP w ≠ w := split_ne hspw
  have hcw' : cP (cP w) ≠ cP w := by rw [cc]; exact hcw.symm
  have c0 := hsp w₀ h0
  obtain ⟨k₀, hk₀, hE'⟩ := hE n ev'
  have hk : (0 : ℤ) ≤ (k₀ : ℤ) - 1 := by omega
  obtain ⟨i₀, hi₀⟩ := hPl k p ι w₀ h0
  let f : AutomorphicRepresentationsGL.CP k → Fin (n + 1 + 1) → ℤ := fun i j => if i = i₀ then 0 - ((k₀ : ℤ) - 1) * (j : ℕ) else 0
  have anti : ∀ i, Antitone (f i) := fun i a b h => by
    have : (a : ℤ) ≤ (b : ℕ) := by exact_mod_cast h
    simp only [f]
    split_ifs
    · nlinarith
    · exact le_rfl
  obtain ⟨L, hLw⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n + 1) f anti
  have antL : ∀ i, Antitone (wt L i) := fun i => by rw [hLw]; exact anti i
  obtain ⟨l', hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i j => wt L i j.succ) fun i a b h => antL i (Fin.succ_le_succ_iff.2 h)
  obtain ⟨l₁, hl₁⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := 0) (fun i _ => wt L i 0 + (n + 1 : ℕ)) fun i a b _ => le_rfl
  obtain ⟨DL⟩ := ex_df I L
  obtain ⟨D'⟩ := ex_df I l'
  obtain ⟨l0, D0, la⟩ := ResidualFieldFrobenius.exD I k n
  obtain ⟨l3, D3, l30⟩ := ResidualFieldFrobenius.exD I k (n + 1)
  have ap : IsArithmeticProgressionAt k₀ (wt L) i₀ := ⟨0, k₀, le_rfl, fun j => by rw [hLw]; simp [f]⟩
  have hLi : ∀ i, i ≠ i₀ → wt L i = 0 := fun i h => by
    rw [hLw]
    funext j
    simp [f, h]
  obtain ⟨Y, irr, sph, bc⟩ := hDn k n hBs l0 D0 P (by rw [la]; exact hc0) hsph
  have hPcw : (P.loc (cP w)).Sph := by
    obtain ⟨ρ', a', -, b', -⟩ := loc_conj hL D0 rfl hcw (bc.2.2 w hcw)
    exact (sat_eq I a'.1 (uniq I D0 irr hcw' a' (bc.2.2 _ hcw')) (b'.2 hPw)).1
  have fN : {x : Pl k | ¬ (P.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  let T : Set (Pl k) := {x | ¬ (P.loc x).Sph} ∪ cP '' {x | ¬ (P.loc x).Sph} ∪ {w₀, cP w₀}
  have fT : T.Finite := (fN.union (fN.image _)).union (by simp)
  let S₁ : Finset (Pl k) := fT.toFinset
  have mS : ∀ x, x ∈ S₁ ↔ x ∈ T := fun x => by simp only [S₁, Set.Finite.mem_toFinset]
  have w₀S : w₀ ∈ S₁ := (mS _).2 (.inr (by simp))
  have cw₀S : cP w₀ ∈ S₁ := (mS _).2 (.inr (by simp))
  have clS : ∀ x ∈ S₁, cP x ∈ S₁ := fun x q₀ => by
    rcases (mS x).1 q₀ with (q | ⟨y, q, rfl⟩) | q
    · exact (mS _).2 (.inl (.inr ⟨x, q, rfl⟩))
    · refine (mS _).2 (.inl (.inl ?_))
      rw [cc]
      exact q
    · rcases q with rfl | q
      · exact cw₀S
      · obtain rfl := Set.mem_singleton_iff.1 q
        rw [cc]
        exact w₀S
  have nsP : ∀ x ∉ S₁, (P.loc x).Sph := fun x hx => by
    by_contra q
    exact hx ((mS x).2 (.inl (.inl q)))
  have wS : w ∉ S₁ := fun q₀ => by
    rcases (mS w).1 q₀ with (q | ⟨y, q, e⟩) | q
    · exact q hPw
    · obtain rfl : y = cP w := by rw [← e, cc]
      exact q hPcw
    · rcases q with q | q
      · exact h1 q.symm
      · obtain e := Set.mem_singleton_iff.1 q
        exact h2 (by rw [e, cc])
  have cwS : cP w ∉ S₁ := fun q => wS (by simpa [cc] using clS _ q)
  have hi : ∀ x, IsPlaceOfEmbedding ι i₀ x → x ∈ S₁ := fun x hx => by
    rcases hi₀ with q | q
    · rw [CrystallineTwistLimits.eq_of_plOf_of_plOf hx q]
      exact w₀S
    · rw [CrystallineTwistLimits.eq_of_plOf_of_plOf hx q]
      exact cw₀S
  have off : D0.Off Y S₁ fun x => AutomorphicTensorProduct.sat (P.loc x) := fun x hx hc =>
    ⟨P.loc x, bc.2.2 x hc, nsP x (by simpa using hx), rfl⟩
  have cond : ∀ i, (wt l0 i = 0 ∧ wt l' i = 0) ∨ ∀ x, IsPlaceOfEmbedding ι i x → x ∈ S₁ := fun i => by
    by_cases h : i = i₀
    · subst h
      exact .inr hi
    · refine .inl ⟨?_, ?_⟩
      · show l0.a _ = 0
        rw [la]
        rfl
      · rw [hl']
        funext j
        show wt L i j.succ = 0
        rw [hLi i h]
        rfl
  obtain ⟨a, ha, hm⟩ := hF k p ι n l0 l' D0 D' Y S₁ _ w₀ unr hsp h0 w₀S clS cond irr sph off
  have fU : ((S₁ : Set (Pl k)) ∪ ↑R ∪ cP '' (R : Set (Pl k)) ∪ {w, cP w}).Finite :=
    ((S₁.finite_toSet.union R.finite_toSet).union (R.finite_toSet.image _)).union (by simp)
  obtain ⟨u, hu, hu'⟩ := ((UnitaryTraceComparison.Gl.split_inf k).sdiff fU).nonempty
  have hu : cP u ≠ u := hu
  have uS : u ∉ S₁ := fun q => hu' (.inl (.inl (.inl q)))
  have uR : u ∉ R := fun q => hu' (.inl (.inl (.inr q)))
  have cuR : cP u ∉ R := fun q => hu' (.inl (.inr ⟨_, q, cc u⟩))
  have wu : w ≠ u := fun q => hu' (.inr (by simp [q]))
  have wcu : w ≠ cP u := fun q => hu' (.inr (by simp [q, cc]))
  obtain ⟨P₁, P₂, -, c1, -, s1, -, hT⟩ := ex k unr ({w, cP w, u, cP u} : Finset (Pl k)) l₁.a fun τ i => by
    rw [l₁.cj, Subsingleton.elim i.rev i]
  obtain ⟨χ, rfl⟩ := ex_char P₁
  obtain ⟨b₁, b₂, t1⟩ := exists_hasInfinityType_twist hμ (hasInfinityType_of_weight c1.2.2) (n + 1)
  obtain ⟨c, hc, fc⟩ := char_rep h11 ι t1
  have he : ∀ Pi : Cusp k (Fin (n + 1)), Coh l'.a Pi → SphIn Pi → (Pi.loc u).Sph → ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
      ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (Pi.loc w).Sph → (χ.cusp.loc w).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (Pi.loc w)) (AutomorphicTensorProduct.sat (χ.cusp.loc w)) :=
    fun Pi e s su => hE' k hB2 l' l₁ L DL i₀ ap (fun i j => by rw [hl']) (fun i => by rw [hl₁]; push_cast; rfl) Pi χ.cusp e s c1 s1 μ R hμ hR u hu
      uR cuR su (hT u (by simp)).1
  let R₀ : Set (Pl k) := ↑S₁ ∪ S ∪ ovP k p
  have fR : R₀.Finite := (S₁.finite_toSet.union fS).union finite_placesOver₄
  have out : ∀ {x}, x ∉ R₀ → x ∉ S₁ ∧ x ∉ S ∧ x ∉ ovP k p := fun {x} h => by
    simp only [R₀, Set.mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  refine CrystallineTwistLimits.lim1 hC1 hB (Nat.succ_pos n) S₁ fR (fun x hx => .inl (.inl hx)) ha hat.1 hν.1 ht hI
    (fun x v' hx hs => hat.2.2 x v' (out hx).2.1 hs) v hw fun m => ?_
  obtain ⟨J, fJ, Y', lam', b, hj, hq⟩ := hm m
  have : ∀ j, ∃ ρ : Rep (n + 1) (Ol p), IsRep (Gal k) ρ ∧
      (Irr (Gal k) (red (TensorProductLifting.tw ρ ν)) → TameTaylorWilesSystems.Box (n + 1) (n + 1) k v.P (TensorProductLifting.tw ρ ν)) ∧
      ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P ρ (NormalizedHeckePolynomial (n + 1) x (lam' j x)) := fun j => by
    obtain ⟨i1, i2, ⟨ρ₀, a₀, s₀⟩, o, e⟩ := hj j
    obtain ⟨Pi, hc', hs, hl⟩ := (hU k n hBs l' D' (Y' j) i1 i2).2 ⟨w₀, ρ₀, c0, a₀, s₀⟩
    have bc' : D'.IsUnitaryBaseChange₃ (Y' j) Pi := ⟨hc', hs, hl⟩
    have sat : ∀ x ∉ S₁, cP x ≠ x → (Pi.loc x).Sph ∧ lam' j x = AutomorphicTensorProduct.sat (Pi.loc x) := fun x a b =>
      spherical_and_eq_satake_of_split I D' i1 bc' o (by simpa using a) b
    have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
    obtain ⟨rj, hrj, -⟩ := hGC k p ι E₀ (n + 1) Pi (Nat.succ_pos n) hBl' rc hs
    refine ⟨rj, hrj.1, fun hI' => CrystallineTwistLimits.box_j I hU hF hG hC2 hB hB2 hsp ev' n1 DL D3 l30 he i₀ hLi hi h0 w₀S hR uS hu fS hν hc fc v hw
      hspw wS cwS wR cwR wu wcu (hT w (by simp)).1 (hT (cP w) (by simp)).1 hc' hs (fun x a b => (sat x a b).1)
      (fun x a b => by rw [← (sat x a b).2]; exact (e (⟨x, a, b⟩, 0)).1) hrj clS hI', fun x v' hx hsx => ?_⟩
    obtain ⟨o1, o2, o3⟩ := out hx
    obtain ⟨t1, t2⟩ := sat x o1 (split_ne hsx)
    rw [t2]
    exact hrj.2.2 x v' (fun q => q.elim o3 fun y => y t1) hsx
  choose ρ q1 q2 q3 using this
  exact ⟨J, fJ, lam', b, ρ, fun j => ⟨(hj j).2.2.2.2, q1 j, q2 j, q3 j⟩, hq⟩
end Crystallinity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
open TwistedDualForm in
theorem cRB : CrystallineBoxReduction := by
  intro I hMU hTw hCT k _ _ p _ ι E₀ n P S r odd bl coh sph fS at' irr w v hw hsph hsp hex
  have hN : 0 < n + 1 := Nat.succ_pos n
  have gl : BaseChangeAndInduction.Glob := I.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have unr : UnitaryLift.Unr k := bl.2.1.1.1
  obtain ⟨μ, R, hμ, hR, dj⟩ := hMU k unr {w, cP w}
  have wR : w ∉ R := fun h => Finset.disjoint_left.1 dj h (by simp)
  have cR : cP w ∉ R := fun h => Finset.disjoint_left.1 dj h (by simp)
  obtain ⟨ν, a, hν⟩ := ex_nu ι hμ
  obtain ⟨θ, hθ, hθr⟩ := LocalLiftingRing.exists_theta (l := p) (n + 1 - 1)
  have hpv : (p : Zb) ∈ v.P := by
    have : (p : 𝓞 k) ∈ w.asIdeal := hw
    rw [v.ov, Ideal.mem_comap] at this
    simpa using this
  let S₁ : Set (Pl k) := S ∪ R ∪ ovP k p ∪ {u | ¬ (P.loc u).Sph}
  have fS₁ : S₁.Finite := ((fS.union R.finite_toSet).union AttachedGaloisRepresentation.finite_placesOver₄).union (BaseChangeAndInduction.SupportCharacterSeparation.sph_ae gl P hN)
  have rs : IsRep (Gal k) (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd θ r) := LocalLiftingRing.isRep_dual at'.1 (hθr _ _)
  have is : Irr (Gal k) (red (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd θ r)) := irreducible_reduction_twistedDual at'.1 irr
  have atr : AtS ι E₀ S₁ (fun u => AutomorphicTensorProduct.sat (P.loc u)) r :=
    ⟨at'.1, at'.2.1, fun u v' hu hs => at'.2.2 u v' (fun h => hu (.inl (.inl (.inl h)))) hs⟩
  have ats : AtS ι E₀ S₁ (fun u => AutomorphicTensorProduct.sat (P.dual.loc u)) (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd θ r) := by
    refine ⟨rs, ResidualFieldFrobenius.semis (TensorProductLifting.irr_gen is), fun u v' hu hs => ?_⟩
    have h1 : (P.loc u).Sph := not_not.1 fun h => hu (.inr h)
    have h2 : (p : Zb) ∉ v'.P := fun c => hu (.inl (.inr (by
      show (p : 𝓞 k) ∈ u.asIdeal
      rw [v'.ov, Ideal.mem_comap]
      simpa using c)))
    have := frobenius_twistedDual hθ hN v' h2 (atr.2.2 u v' hu hs)
    rwa [← (BaseChangeAndInduction.UnitarityOfLifts.sat_dual gl BaseChangeAndInduction.Main.exponentBounds_holds P hN coh.1 u h1).2] at this
  have sphd : SphIn P.dual := fun u hu => (BaseChangeAndInduction.UnitarityOfLifts.sat_dual gl BaseChangeAndInduction.Main.exponentBounds_holds P hN coh.1 u (sph u hu)).1
  have atν := attached_char_inv_mul_norm_half (E₀ := E₀) hν (S := S₁) (fun x hx => .inl (.inr hx)) (fun x hx => .inl (.inl (.inr hx))) hR
  have b1 := hCT k p ι E₀ n P S₁ r (TensorProductLifting.tw r ν) μ R ν odd bl coh sph fS₁ atr irr hμ hR atν (fun g _ => tw_val _ _ _)
    w v hw wR cR hsph hsp hex
  have b2 := hCT k p ι E₀ n P.dual S₁ _ (TensorProductLifting.tw (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd θ r) ν) μ R ν odd bl (coh_dual coh) sphd fS₁ ats is hμ hR atν
    (fun g _ => tw_val _ _ _) w v hw wR cR (BaseChangeAndInduction.UnitarityOfLifts.sat_dual gl BaseChangeAndInduction.Main.exponentBounds_holds P hN coh.1 w hsph).1 hsp hex
  have cr : PadicHodge.cris 1 p k v.P (r1 ν) := nu_cris hν v hpv (AttachedGaloisRepresentation.kap_unr (hR w wR))
  refine CrystallineDefiniteCongruences.of_box (hTw p (n + 1) k v.P r (TensorProductLifting.tw r ν) _ (TensorProductLifting.tw (UnitarySimilitudeShimura.SemisimpleMatrixFamilies.rd θ r) ν) ν v.max hpv hN at'.1 cr
    (fun g _ => tw_val _ _ _) (fun g _ => tw_val _ _ _) (fun g hg => ?_) b1 b2)
  rw [UnitarySimilitudeShimura.SemisimpleMatrixFamilies.generic_twistedDual_val, smul_smul, hθ, one_smul]
namespace TwistedDualForm
variable {p : ℕ} [Fact p.Prime]
open ResidualFieldFrobenius
section
variable {ι : Ql p ≃+* ℂ} {n : ℕ} {r : Rep (n + 1) (Ol p)} {T : Finset ℕ} {Q : Ideal Zb}
theorem exists_real_quadratic_step_any_rank {N : ℕ} (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hT : ∀ l ∈ T, l.Prime) {k E₀ : Fld} [NumberField k] [IsCMField k]
    {Pi : Cusp k (Fin (n + 1))} (S : TowerStageData₂ ι n r T Q Pi) (hG : Gd k E₀ N p) (hS : SphIn Pi) (hQ : Q.IsMaximal)
    (hp : (p : Zb) ∈ Q) :
    ∃ (k' : Fld) (_ : NumberField k') (_ : IsCMField k') (Pi' : Cusp k' (Fin (n + 1))) (h : k ≤ k'),
      TowerStageData₂ ι n r T Q Pi' ∧ Gd k' E₀ N p ∧ SphIn Pi' ∧ Module.finrank ℚ k' = 2 * Module.finrank ℚ k ∧
      (∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ k' ∧ x ^ 2 = m) ∧ SplitAt Q k k' ∧ ∃ σ ∈ Gal k, σ ∉ Gal k' := by
  obtain ⟨X, fX, gX, hX⟩ := exY S.rep
  obtain ⟨k', i1, i2, m, δ, η, q, hU⟩ := (hQF k).1 {p} T X fX gX hG.unr
  obtain ⟨hle, Pi', S', sp⟩ := st_step hL hT S q gX.1 hX
  have hsa : SplitAt Q k k' := q.at' _ (q.spl p (by simp) Fact.out Q hQ hp)
  refine ⟨k', i1, i2, Pi', hle, S', ⟨hG.iq, hG.le.trans hle, hG.two, hU, hG.spl⟩, ?_, q.deg,
    ⟨m, δ, q.pr.1.prime.irreducible.not_isSquare, q.mem, by
      have := q.sq
      simpa using this⟩, hsa, ?_⟩
  · exact fun w hw => sp w (hS _ ((hL.2.2.2 k k' hle w (Classical.choice ((hL.2.2.1 k').2.2.1 w))).2.2.1 hw))
  · by_contra hc
    push Not at hc
    have e := q.idx
    rw [Subgroup.relIndex_eq_one.2 hc] at e
    omega
theorem last (hL : PlaceSplittingProperties) (hC : CrB) (hT : ∀ l ∈ T, l.Prime) {k₀ K E₀ : Fld} [NumberField k₀]
    [NumberField K] [IsCMField K] (h : k₀ ≤ K) (hE : E₀ ≤ k₀) {Pi : Cusp K (Fin (n + 1))} (S : TowerStageData₂ ι n r T Q Pi)
    (hG : Gd K E₀ (n + 1) p) (hS : SphIn Pi) (rq : ∃ (m : ℕ) (x : Qb), ¬ IsSquare m ∧ x ∈ K ∧ x ^ 2 = m)
    (deg : 2 * (n + 1) + 8 ≤ Module.finrank ℚ K) (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (sa : SplitAt Q k₀ K) {σ : G}
    (hσ : σ ∈ Gal k₀) (hn : σ ∉ Gal K) (od : Odd n) : UnitarySimilitudeShimura.CrisBox n K Q r := by
  have bl : IsLargeBaseField K E₀ (n + 1) p := hL.1 K E₀ (n + 1) p Fact.out hG rq deg
  have coh : Coh 0 Pi := ⟨AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers.unitary_of_RACSDC S.rc, S.rc.2, S.wt⟩
  obtain ⟨w, v, hv⟩ := (hL.2.2.1 K).1 Q hQ
  have fS' := finite_places_over_primes (K := K) hT
  have at' : AtS ι E₀ {w : Pl K | ∃ l ∈ T, (l : 𝓞 K) ∈ w.asIdeal} (fun w => AutomorphicTensorProduct.sat (Pi.loc w)) r :=
    ⟨S.rep, semis (TensorProductLifting.irr_gen S.irr), fun w v hw hE => (S.fr w v (off_of hL v fun l hl hm => hw ⟨l, hl, hm⟩)).2⟩
  have wS : UnitarySimilitudeShimura.SplitE E₀ w := (hL.2.1 K E₀ w v hG.iq hG.le).1 (hG.spl p Fact.out (Or.inr rfl) v.P v.max (hv ▸ hp))
  have wo : w ∈ ovP K p := ((hL.2.2.1 K).2.2.2.1 w v p).2 (hv ▸ hp)
  have := hC K p ι E₀ n Pi _ r od bl coh hS fS' at' S.irr w v wo (S.sq w v hv) wS (third hL h hE hQ sa hσ hn hp v hv wS)
  exact hv ▸ this
theorem cl (hL : PlaceSplittingProperties) (hQF : QuadraticStepExistence) (hC : CrB) (hT : ∀ l ∈ T, l.Prime) {E₀ : Fld}
    (hQ : Q.IsMaximal) (hp : (p : Zb) ∈ Q) (od : Odd n) (j : ℕ) :
    ∀ (k : Fld) [NumberField k] [IsCMField k] (Pi : Cusp k (Fin (n + 1))), TowerStageData₂ ι n r T Q Pi → Gd k E₀ (n + 1) p → SphIn Pi →
      2 * (n + 1) + 8 ≤ 2 ^ (j + 1) * Module.finrank ℚ k → UnitarySimilitudeShimura.CrisBox n k Q r := by
  induction j with
  | zero =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := exists_real_quadratic_step_any_rank hL hQF hT S hG hS hQ hp
    have := last hL hC hT h hG.le S' G' s' rq (by rw [dg]; simpa using hd) hQ hp sa hσ hn od
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
  | succ j ih =>
    intro k _ _ Pi S hG hS hd
    obtain ⟨k', i1, i2, Pi', h, S', G', s', dg, rq, sa, σ, hσ, hn⟩ := exists_real_quadratic_step_any_rank hL hQF hT S hG hS hQ hp
    have := ih k' Pi' S' G' s' (by
      rw [dg]
      rw [pow_succ] at hd
      linarith)
    exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq h sa)).2 this
end
end TwistedDualForm
open ResidualFieldFrobenius TwistedDualForm in
theorem tOW : TOW := by
  intro hQF hL hCS hC k _ _ p _ ι n Pi r od rc wt rep irr fr w v hw hsph
  have hfin := (hCS k p ι (n + 1) Pi (fun _ => 1) (Nat.succ_pos n) rc).1
  have hb := hfin.and fr
  obtain ⟨T, hT1, -, hT3⟩ := (hL.2.2.1 k).2.2.2.2 _ (Filter.eventually_cofinite.1 hb)
  have hpv : (p : Zb) ∈ v.P := ((hL.2.2.1 k).2.2.2.1 w v p).1 hw
  have S : TowerStageData₂ ι n r T v.P Pi := by
    refine ⟨rc, wt, rep, irr, fun w' v' ho => ?_, fun w' v' e => ?_⟩
    · have := not_not.1 (hT3 w' v' ho)
      exact ⟨this.1, this.2 v'⟩
    · obtain rfl := (hL.2.2.1 k).2.1 _ _ v' v e
      exact hsph
  obtain ⟨R₀, hR₀⟩ := (hQF k).2
  obtain ⟨X, fX, gX, hX⟩ := exY rep
  obtain ⟨k', i1, i2, m, δ, η, q, h7, hU⟩ := hR₀ (R₀ ∪ insert p (Finset.range (n + 4)) ∪ T) T X
    (by intro x hx; simp [hx]) fX gX
  obtain ⟨hle, Pi', S', sp⟩ := st_step hL hT1 S q gX.1 hX
  have hm0 : 0 < m := q.pr.1.pos
  have hsq : δ ^ 2 = -(m : Qb) := by
    have := q.sq
    simpa using this
  have hE0 : IntermediateField.adjoin ℚ {δ} ≤ k' := IntermediateField.adjoin_le_iff.2 (by
    intro x hx
    rw [Set.mem_singleton_iff.1 hx]
    exact q.mem)
  have iq : ImaginaryQuadratic (IntermediateField.adjoin ℚ {δ}) := ⟨m, δ, hm0, hsq, rfl⟩
  have gd : Gd k' (IntermediateField.adjoin ℚ {δ}) (n + 1) p := by
    refine ⟨iq, hE0, ⟨m, δ, h7, IntermediateField.mem_adjoin_simple_self ℚ δ, hsq⟩, hU, ?_⟩
    intro l hl hor Q hQ' hlQ
    refine q.spl l ?_ hl Q hQ' hlQ
    rcases hor with h | h
    · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_range]
      left; right; right; omega
    · simp [h]
  have sph : SphIn Pi' := by
    intro w' hw'
    refine sp w' ?_
    by_contra hn
    obtain ⟨l, hl, hlw⟩ := S.cov hL _ hn
    let v' : UnitarySimilitudeShimura.Over k' w' := Classical.choice ((hL.2.2.1 k').2.2.1 w')
    obtain ⟨⟨u, hu⟩, -, -⟩ := hL.2.2.2 k k' hle w' v'
    have hlv : (l : Zb) ∈ v'.P := hu ▸ ((hL.2.2.1 k).2.2.2.1 _ u l).1 hlw
    have h8 := q.spl l (by simp [hl]) (hT1 l hl) v'.P v'.max hlv
    have h9 := hL.2.1 k' _ w' v' iq hE0
    exact h9.2 (h9.1 h8) hw'
  have sa : SplitAt v.P k k' := q.at' _ (q.spl p (by simp) Fact.out v.P v.max hpv)
  have hf : 0 < Module.finrank ℚ k' := Module.finrank_pos
  have hd : 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 1) * Module.finrank ℚ k' := by
    have h1 : 2 * (n + 1) + 8 < 2 ^ (2 * (n + 1) + 8) := Nat.lt_two_pow_self
    have h2 : 2 ^ (2 * (n + 1) + 8) ≤ 2 ^ (2 * (n + 1) + 8 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (n + 1) + 8 ≤ 2 ^ (2 * (n + 1) + 8 + 1) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hf
  exact (UnitarySimilitudeShimura.FromSplitPrimes.cris_iff (UnitarySimilitudeShimura.FromSplitPrimes.loc_eq hle sa)).2
    (TwistedDualForm.cl hL hQF hC hT1 v.max hpv od (2 * (n + 1) + 8) k' Pi' S' gd sph hd)
end Crystallinity
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem residualFieldCondition_of_le {a b : ℕ} (h : a ≤ b) (bs : IsLargeCMField k b) : IsLargeCMField k a := by
  induction h with
  | refl => exact bs
  | step _ ih => exact ih (baseFieldCondition_pred bs)

theorem mem_placesOver_of_isPlaceOfEmbedding {i : AutomorphicRepresentationsGL.CP k} {w : Pl k} (h : IsPlaceOfEmbedding ι i w) : w ∈ ovP k p :=
  (h (p : 𝓞 k)).2 (by simpa using DefiniteUnitaryGroup.norm_prime_lt_one₇ (l := p))

theorem step (I : SpectralInputs) (hU : Up) (hDn : Down) (hL : ConjugatePlaceComponent) (hGC : GaloisRepresentationsOfCuspForms) (h11 : GaloisAlgebraicCharacter) (ex : ExistsCharactersOfWeight) (hE : EvG) (hFE : FsE)
    (hRm : Rmf) (hCG : CrystallineLimitMultFree) {M m : ℕ} (n0 : 0 < n) (hM : M = n + (m + 1)) (hBl : IsLargeBaseField k E₀ (M + 1) p)
    {P : Cusp k (Fin (n + 1))} {l : AlgebraicWeight₂ (A0 k n)} {S : Set (Pl k)} {r r' : Rep (n + 1) (Ol p)} {μ : Hecke k} {R : Finset (Pl k)}
    {ν : G → (Ol p)ˣ} (hc : Coh l.a P) (hs : SphIn P) (fS : S.Finite) (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r)
    (mr : IsResiduallyMultiplicityFree (Gal k) r) (hμ : IsSplittingCharacter μ) (hR : UnrOff μ R)
    (hν : AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν))
    (ht : IsTw (Gal k) (ν ^ (m + 1)) r r') {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p) (wR : w ∉ R) (cwR : cP w ∉ R)
    (hPw : (P.loc w).Sph) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) (hfree : Free ι w)
    (hwt : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ M)
    (ih : ∀ (L : AlgebraicWeight₂ (A0 k (n + 1))) (P3 : Cusp k (Fin (n + 1 + 1))) (S' : Set (Pl k)) (r r' : Rep (n + 1 + 1) (Ol p)),
      Coh L.a P3 → SphIn P3 → S'.Finite → AtS ι E₀ S' (fun w => AutomorphicTensorProduct.sat (P3.loc w)) r → IsResiduallyMultiplicityFree (Gal k) r →
      AtS ι E₀ S' (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) →
      IsTw (Gal k) (ν ^ m) r r' → (P3.loc w).Sph →
      (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt L i (Fin.last (n + 1)) ∧ wt L i 0 + (n + 1 : ℕ) ≤ M) →
      TameTaylorWilesSystems.Box (n + 1 + 1) M k v.P r') : TameTaylorWilesSystems.Box (n + 1) M k v.P r' := by
  obtain ⟨hB, hB2M, hsp⟩ := hBl
  have hBn2 : IsLargeCMField k (n + 1 + 1) := residualFieldCondition_of_le (by omega) hB2M
  have hBn1 : IsLargeCMField k (n + 1) := baseFieldCondition_pred hBn2
  have hBl3 : IsLargeBaseField k E₀ (n + 1 + 1) p := ⟨hB, residualFieldCondition_of_le (by omega) hB2M, hsp⟩
  have hBl2 : IsLargeBaseField k E₀ (n + 1) p := ⟨hB, hBn2, hsp⟩
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hBn1.1.1
  have hcw : cP w ≠ w := split_ne hspw
  have hcw' : cP (cP w) ≠ cP w := by rw [cc]; exact hcw.symm
  obtain ⟨i₀, i₁, ne, hfr⟩ := hfree
  obtain ⟨w₀, hi₀⟩ := exists_isPlaceOfEmbedding (k := k) ι i₀
  have h0 : w₀ ∈ ovP k p := mem_placesOver_of_isPlaceOfEmbedding hi₀
  obtain ⟨w₀w, w₀c⟩ := hfr w₀ (.inl hi₀)
  have c0 := hsp w₀ h0
  obtain ⟨k₀, hk₀, hEv⟩ := hE n n0
  obtain ⟨W⟩ := UnitaryTraceComparison.Loc.half_ex (E := k)
  let Iw : Set (AutomorphicRepresentationsGL.CP k) := {i | IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w)}
  have h0I : i₀ ∉ Iw := fun c => c.elim (fun q => (hfr w (.inl q)).1 rfl) fun q => (hfr _ (.inl q)).2 rfl
  have h1I : i₁ ∉ Iw := fun c => c.elim (fun q => (hfr w (.inr q)).1 rfl) fun q => (hfr _ (.inr q)).2 rfl
  obtain ⟨f, pos, fa, fI, f0, f1, sg⟩ := ex_pos (n := n) (M := M) k₀ hk₀ (wt l) Iw i₀ i₁ h0I h1I (by omega)
    (fun i hi => ⟨l.anti _, (hwt i hi).1, (hwt i hi).2⟩) (UnitaryTraceFormula.centralSignProduct W μ (n + 1) 1) (sign_eq_one_or_neg_one W μ _ _)
  obtain ⟨L, hLw⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n + 1) f fa
  obtain ⟨l', hl'⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := n) (fun i => sub (f i) {pos i}ᶜ (n + 1)) fun i => sub_anti (fa i) _
  obtain ⟨l₁, hl₁⟩ := exists_algebraicWeight_of_antitone I (k := k) (n := 0) (fun i => sub (f i) {pos i} 1) fun i a b h =>
    le_of_eq (congrArg _ (Fin.ext (by have := a.2; have := b.2; omega)))
  obtain ⟨DL⟩ := ex_df I L
  obtain ⟨D'⟩ := ex_df I l'
  obtain ⟨D⟩ := ex_df I l
  have ap0 : IsArithmeticProgressionAt k₀ (wt L) i₀ := ⟨0, k₀, le_rfl, fun j => by rw [hLw]; exact f0 j⟩
  have ap1 : IsArithmeticProgressionAt k₀ (wt L) i₁ := ⟨0, k₀, le_rfl, fun j => by rw [hLw]; exact f1 j⟩
  have h3 : 3 ≤ Fintype.card (AutomorphicRepresentationsGL.CP k) := by
    have := hB2M.2.1
    omega
  obtain ⟨Y, irr, sph, bc⟩ := hDn k n hBn1 l D P hc hs
  have hPcw : (P.loc (cP w)).Sph := by
    obtain ⟨ρ', a', -, b', -⟩ := loc_conj hL D rfl hcw (bc.2.2 w hcw)
    exact (sat_eq I a'.1 (uniq I D irr hcw' a' (bc.2.2 _ hcw')) (b'.2 hPw)).1
  have fN : {x : Pl k | ¬ (P.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  let T : Set (Pl k) := {x | ¬ (P.loc x).Sph} ∪ cP '' {x | ¬ (P.loc x).Sph} ∪ ovP k p
  have fT : T.Finite := (fN.union (fN.image _)).union finite_placesOver₄
  let S₁ : Finset (Pl k) := fT.toFinset
  have mS : ∀ x, x ∈ S₁ ↔ x ∈ T := fun x => by simp only [S₁, Set.Finite.mem_toFinset]
  have ovS : ∀ x ∈ ovP k p, x ∈ S₁ := fun x q => (mS x).2 (.inr q)
  have clS : ∀ x ∈ S₁, cP x ∈ S₁ := fun x q₀ => by
    rcases (mS x).1 q₀ with (q | ⟨y, q, rfl⟩) | q
    · exact (mS _).2 (.inl (.inr ⟨x, q, rfl⟩))
    · refine (mS _).2 (.inl (.inl ?_))
      rw [cc]
      exact q
    · exact ovS _ (conjPlace_mem_placesOver₆ q)
  have nsP : ∀ x ∉ S₁, (P.loc x).Sph := fun x hx => by
    by_contra q
    exact hx ((mS x).2 (.inl (.inl q)))
  have off : D.Off Y S₁ fun x => AutomorphicTensorProduct.sat (P.loc x) := fun x hx hc =>
    ⟨P.loc x, bc.2.2 x hc, nsP x (by simpa using hx), rfl⟩
  let T₁ : Finset (Pl k) := {w, cP w}
  have mT : ∀ x, x ∈ T₁ ↔ x = w ∨ x = cP w := fun x => by simp [T₁]
  obtain ⟨a, ha, hm⟩ := hFE k p ι n l l' D D' Y S₁ T₁ _ w₀ unr (fun x hx => ⟨hsp x hx, ovS x hx⟩) h0
    (fun e => ((mT _).1 e).elim w₀w w₀c) clS
    (fun x hx => by
      rcases (mT x).1 hx with rfl | rfl
      · exact ⟨hw, (mT _).2 (.inr rfl)⟩
      · exact ⟨conjPlace_mem_placesOver₆ hw, (mT _).2 (.inl (cc w))⟩)
    (fun i x hx hT => by
      have hi : i ∈ Iw := by
        rcases (mT x).1 hT with rfl | rfl
        · exact .inl hx
        · exact .inr hx
      rw [hl']
      exact (fI i hi).1.symm)
    irr sph off
    (fun x hx => by
      rcases (mT x).1 hx with rfl | rfl
      · exact ⟨_, bc.2.2 x hcw, hPw⟩
      · exact ⟨_, bc.2.2 _ hcw', hPcw⟩)
  have fU : ((S₁ : Set (Pl k)) ∪ ↑R ∪ cP '' (R : Set (Pl k)) ∪ {w, cP w}).Finite :=
    ((S₁.finite_toSet.union R.finite_toSet).union (R.finite_toSet.image _)).union (by simp)
  obtain ⟨u, hu, hu'⟩ := ((UnitaryTraceComparison.Gl.split_inf k).sdiff fU).nonempty
  have hu : cP u ≠ u := hu
  have uS : u ∉ S₁ := fun q => hu' (.inl (.inl (.inl q)))
  have uR : u ∉ R := fun q => hu' (.inl (.inl (.inr q)))
  have cuR : cP u ∉ R := fun q => hu' (.inl (.inr ⟨_, q, cc u⟩))
  have wu : w ≠ u := fun q => hu' (.inr (by simp [q]))
  have wcu : w ≠ cP u := fun q => hu' (.inr (by simp [q, cc]))
  obtain ⟨χ, κ, q, hq, mq, κq, κ1, hT⟩ := ex k unr ({w, cP w, u, cP u} : Finset (Pl k)) l₁.a (max p (n + 2)) fun τ i => by
    rw [l₁.cj, Subsingleton.elim i.rev i]
  have pq : p < q := lt_of_le_of_lt (le_max_left _ _) mq
  have nq : n + 2 < q := lt_of_le_of_lt (le_max_right _ _) mq
  have ty : ∀ i : Fin (n + 1 + 1), ∃ c : Rep 1 (Ol p), IsRep (Gal k) c ∧ ∀ w (v : UnitarySimilitudeShimura.Over k w), w ∉ ovP k p →
      LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((tw μ (χ.mul (κ.pow (i : ℕ))) (n + 1)).loc w) →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v.P c (X - C ((tw μ (χ.mul (κ.pow (i : ℕ))) (n + 1)).loc w (SymplecticTransfer.unif w) : ℂ)) := fun i => by
    obtain ⟨b₁, b₂, t1⟩ := exists_hasInfinityType_twist hμ (hasInfinityType_of_weight (hT i).1.2.2) (n + 1)
    exact char_rep h11 ι t1
  choose cs hcs fcs using ty
  have sep0 : ∀ i j : Fin (n + 1 + 1), (i : ℕ) < j → ∃ g ∈ Gal k, red (cs i) g ≠ red (cs j) g := fun i j hij =>
    res_sep I hB hq pq κq κ1 hR l₁.cj hij (by have := j.2; omega) (hT i).1 (hT j).1 (hcs i) (hcs j) (fcs i) (fcs j)
  have sep : ∀ i j : Fin (n + 1 + 1), i ≠ j → ∃ g ∈ Gal k, red (cs i) g ≠ red (cs j) g := fun i j hij => by
    rcases lt_or_gt_of_ne (fun e => hij (Fin.ext e) : (i : ℕ) ≠ j) with c | c
    · exact sep0 i j c
    · obtain ⟨g, hg, e⟩ := sep0 j i c
      exact ⟨g, hg, e.symm⟩
  have he : ∀ (i : Fin (n + 1 + 1)) (Pi : Cusp k (Fin (n + 1))), Coh l'.a Pi → SphIn Pi → (Pi.loc u).Sph → ∃ Y, IsIrreducibleSubrepresentation DL.M Y ∧ IsSphericalAtInertPlaces DL.q DL.M Y ∧
      ∀ w, cP w ≠ w → w ∉ R → cP w ∉ R → w ≠ u → w ≠ cP u → (Pi.loc w).Sph → ((χ.mul (κ.pow (i : ℕ))).cusp.loc w).Sph →
        ∃ ρ, IsSplitLocalComponent DL.q DL.M Y w ρ ∧ ρ.Sph ∧ AutomorphicTensorProduct.sat ρ = twistedParameterSum μ (n + 1) 1 w (AutomorphicTensorProduct.sat (Pi.loc w)) (AutomorphicTensorProduct.sat ((χ.mul (κ.pow (i : ℕ))).cusp.loc w)) :=
    fun i Pi e s su => hEv k hBn2 h3 l' l₁ L DL i₀ i₁ pos W ne ap0 ap1 (fun i => by rw [hl', hLw]) (fun i => by rw [hl₁, hLw]) Pi _ e s
      (hT i).1 (hT i).2.1 μ R hμ hR sg u hu uR cuR su ((hT i).2.2 u (by simp))
  let R₀ : Set (Pl k) := ↑S₁ ∪ S ∪ ovP k p
  have fR : R₀.Finite := (S₁.finite_toSet.union fS).union finite_placesOver₄
  have out : ∀ {x}, x ∉ R₀ → x ∉ S₁ ∧ x ∉ S ∧ x ∉ ovP k p := fun {x} h => by
    simp only [R₀, Set.mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have rm1 := rep_pow hν.1 (m + 1)
  have mr' := ((hRm p (n + 1) (Gal k) r hat.1.1).2.1 _ _ ht).1 mr
  refine limG (ι := ι) (E₀ := E₀) hCG hB (Nat.succ_pos n) S₁ fR (fun x hx => .inl (.inl hx)) ha rm1
    (tr_at (Nat.succ_pos n) (fun x hx => .inl (.inl hx)) ha fun x v' hx hs => hat.2.2 x v' (out hx).2.1 hs)
    (rep_of hat.1 rm1 ht) (semi_tw ht hat.2.1) mr' (fun g hg => by rw [tw_eq ht hg, tr_tw]) v hw fun m' => ?_
  obtain ⟨J, fJ, Y', lam', b, hj, hq'⟩ := hm m'
  have : ∀ j, ∃ ρ : Rep (n + 1) (Ol p), IsRep (Gal k) ρ ∧
      (IsResiduallyMultiplicityFree (Gal k) (TensorProductLifting.tw ρ (ν ^ (m + 1))) → TameTaylorWilesSystems.Box (n + 1) M k v.P (TensorProductLifting.tw ρ (ν ^ (m + 1)))) ∧
      ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P ρ (NormalizedHeckePolynomial (n + 1) x (lam' j x)) := fun j => by
    obtain ⟨i1, i2, ⟨ρ₀, a₀, s₀⟩, o, tT, e⟩ := hj j
    obtain ⟨Pi, hc', hs', hl⟩ := (hU k n hBn1 l' D' (Y' j) i1 i2).2 ⟨w₀, ρ₀, c0, a₀, s₀⟩
    have bc' : D'.IsUnitaryBaseChange₃ (Y' j) Pi := ⟨hc', hs', hl⟩
    have sat : ∀ x ∉ S₁, cP x ≠ x → (Pi.loc x).Sph ∧ lam' j x = AutomorphicTensorProduct.sat (Pi.loc x) := fun x a b =>
      spherical_and_eq_satake_of_split I D' i1 bc' o (by simpa using a) b
    have rc : Pi.IsRegularAlgebraicConjSelfDual := ⟨⟨_, hc'.2.2⟩, hc'.2.1⟩
    obtain ⟨rj, hrj, -⟩ := hGC k p ι E₀ (n + 1) Pi (Nat.succ_pos n) hBl2 rc hs'
    have Piw : (Pi.loc w).Sph := by
      obtain ⟨ρ', a', b'⟩ := tT w ((mT _).2 (.inl rfl))
      exact (sat_eq I a'.1 (uniq I D' i1 hcw a' (hl w hcw)) b').1
    have Picw : (Pi.loc (cP w)).Sph := by
      obtain ⟨ρ', a', b'⟩ := tT _ ((mT _).2 (.inr rfl))
      exact (sat_eq I a'.1 (uniq I D' i1 hcw' a' (hl _ hcw')) b').1
    have rt : IsRep (Gal k) (TensorProductLifting.tw rj ν) := rep_tw hrj.1 hν.1
    refine ⟨rj, hrj.1, fun hI' => ?_, fun x v' hx hsx => ?_⟩
    · have mt := ((hRm p (n + 1) (Gal k) (TensorProductLifting.tw rj ν) rt.1).2.1 (ν ^ m) _ (tw_tw rj ν m _)).2 hI'
      obtain ⟨i, hi⟩ := (hRm p (n + 1) (Gal k) (TensorProductLifting.tw rj ν) rt.1).2.2.2 cs (fun i => (hcs i).1) sep mt
      have mD := hi (directSumWithCharacter (TensorProductLifting.tw rj ν) (cs i)) fun g _ => rfl
      exact box_one I hU hFE hGC hCG hRm hBl3 DL (he i) h0 hR uS hu ovS fS hν (hcs i) (fcs i) v hw hspw wR cwR wu wcu
        ((hT i).2.2 w (by simp)) ((hT i).2.2 (cP w) (by simp)) w₀w w₀c hc' hs' (fun x a b => (sat x a b).1)
        (fun x a b => by rw [← (sat x a b).2]; exact (e (⟨x, a, b⟩, 0)).1) hrj clS Piw Picw
        (fun P3 S' r r' a1 a2 a3 a4 a5 a6 a7 a8 => ih L P3 S' r r' a1 a2 a3 a4 a5 a6 a7 a8 fun i hi => by
          rw [hLw]
          exact (fI i hi).2) mD
    · obtain ⟨o1, o2, o3⟩ := out hx
      obtain ⟨t1, t2⟩ := sat x o1 (split_ne hsx)
      rw [t2]
      exact hrj.2.2 x v' (fun q => q.elim o3 fun y => y t1) hsx
  choose ρ q1 q2 q3 using this
  exact ⟨J, fJ, lam', b, ρ, fun j => ⟨(hj j).2.2.2.2.2, q1 j, q2 j, q3 j⟩, hq'⟩
end Crystallinity.TowerInductionStep
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity.TowerInductionStep
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation UnitaryTraceFormula.HeckePolynomialLimits Crystallinity.CrystallineTwistLimits
variable {k : Fld} [NumberField k] [IsCMField k] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld} {n : ℕ}

theorem base (I : SpectralInputs) (hU : Up) (hDn : Down) (hL : ConjugatePlaceComponent) (hF : FsK) (hG : CrystallineOfSupercuspidalPlace) (hRm : Rmf) (hCG : CrystallineLimitMultFree)
    (ev : Even n) (n0 : 0 < n) (hBl : IsLargeBaseField k E₀ (n + 1) p) {P : Cusp k (Fin (n + 1))} {l : AlgebraicWeight₂ (A0 k n)} {S : Set (Pl k)}
    {r r' : Rep (n + 1) (Ol p)} {ν : G → (Ol p)ˣ} (hc : Coh l.a P) (hs : SphIn P) (fS : S.Finite)
    (hat : AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r) (mr : IsResiduallyMultiplicityFree (Gal k) r) (hν : IsRep (Gal k) (r1 ν))
    (ht : IsTw (Gal k) (ν ^ 0) r r') {w : Pl k} (v : UnitarySimilitudeShimura.Over k w) (hw : w ∈ ovP k p)
    (hPw : (P.loc w).Sph) (hspw : UnitarySimilitudeShimura.SplitE E₀ w) (hfree : Free ι w)
    (hwt : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ n) : TameTaylorWilesSystems.Box (n + 1) n k v.P r' := by
  obtain ⟨hB, hB2, hsp⟩ := hBl
  have hBn1 : IsLargeCMField k (n + 1) := baseFieldCondition_pred hB2
  have cc : ∀ x : Pl k, cP (cP x) = x := AutomorphyLiftingStatement.cPl_cPl
  have unr : UnitaryLift.Unr k := hBn1.1.1
  have hcw : cP w ≠ w := split_ne hspw
  have hcw' : cP (cP w) ≠ cP w := by rw [cc]; exact hcw.symm
  obtain ⟨i₀, i₁, ne, hfr⟩ := hfree
  obtain ⟨w₀, hi₀⟩ := exists_isPlaceOfEmbedding (k := k) ι i₀
  have h0 : w₀ ∈ ovP k p := mem_placesOver_of_isPlaceOfEmbedding hi₀
  obtain ⟨w₀w, w₀c⟩ := hfr w₀ (.inl hi₀)
  have c0 := hsp w₀ h0
  obtain ⟨l3, D3, l30⟩ := ResidualFieldFrobenius.exD I k n
  obtain ⟨D⟩ := ex_df I l
  have hz : ∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → wt l i = 0 := fun i hi => by
    obtain ⟨h1, h2⟩ := hwt i hi
    funext j
    have a1 := l.anti (AutomorphicRepresentationsGL.coE i) (Fin.le_last j)
    have a2 := l.anti (AutomorphicRepresentationsGL.coE i) (Fin.zero_le j)
    have e1 : wt l i j = l.a (AutomorphicRepresentationsGL.coE i) j := rfl
    have e2 : wt l i (Fin.last n) = l.a (AutomorphicRepresentationsGL.coE i) (Fin.last n) := rfl
    have e3 : wt l i 0 = l.a (AutomorphicRepresentationsGL.coE i) 0 := rfl
    show wt l i j = 0
    omega
  obtain ⟨Y, irr, sph, bc⟩ := hDn k n hBn1 l D P hc hs
  have hPcw : (P.loc (cP w)).Sph := by
    obtain ⟨ρ', a', -, b', -⟩ := loc_conj hL D rfl hcw (bc.2.2 w hcw)
    exact (sat_eq I a'.1 (uniq I D irr hcw' a' (bc.2.2 _ hcw')) (b'.2 hPw)).1
  have fN : {x : Pl k | ¬ (P.loc x).Sph}.Finite := eventually_cofinite.1 (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae P)
  let T : Set (Pl k) := {x | ¬ (P.loc x).Sph} ∪ cP '' {x | ¬ (P.loc x).Sph} ∪ (ovP k p \ {w, cP w})
  have fT : T.Finite := (fN.union (fN.image _)).union (finite_placesOver₄.subset Set.diff_subset)
  let S₁ : Finset (Pl k) := fT.toFinset
  have mS : ∀ x, x ∈ S₁ ↔ x ∈ T := fun x => by simp only [S₁, Set.Finite.mem_toFinset]
  have ovS : ∀ x ∈ ovP k p, x ≠ w → x ≠ cP w → x ∈ S₁ := fun x q a b => (mS x).2 (.inr ⟨q, by simp [a, b]⟩)
  have clS : ∀ x ∈ S₁, cP x ∈ S₁ := fun x q₀ => by
    rcases (mS x).1 q₀ with (q | ⟨y, q, rfl⟩) | ⟨q, e⟩
    · exact (mS _).2 (.inl (.inr ⟨x, q, rfl⟩))
    · refine (mS _).2 (.inl (.inl ?_))
      rw [cc]
      exact q
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at e
      exact ovS _ (conjPlace_mem_placesOver₆ q) (fun c => e.2 (by rw [← c, cc])) fun c => e.1 (by rw [← cc x, c, cc])
  have nsP : ∀ x ∉ S₁, (P.loc x).Sph := fun x hx => by
    by_contra q
    exact hx ((mS x).2 (.inl (.inl q)))
  have wS : w ∉ S₁ := fun q₀ => by
    rcases (mS w).1 q₀ with (q | ⟨y, q, e⟩) | ⟨-, q⟩
    · exact q hPw
    · obtain rfl : y = cP w := by rw [← e, cc]
      exact q hPcw
    · exact q (by simp)
  have off : D.Off Y S₁ fun x => AutomorphicTensorProduct.sat (P.loc x) := fun x hx hc =>
    ⟨P.loc x, bc.2.2 x hc, nsP x (by simpa using hx), rfl⟩
  have cond : ∀ i, (wt l i = 0 ∧ wt l3 i = 0) ∨ ∀ x, IsPlaceOfEmbedding ι i x → x ∈ S₁ := fun i => by
    by_cases h : IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w)
    · refine .inl ⟨hz i h, ?_⟩
      show l3.a _ = 0
      rw [l30]
      rfl
    · refine .inr fun x hx => ovS x (mem_placesOver_of_isPlaceOfEmbedding hx) (fun e => h (.inl (e ▸ hx))) fun e => h (.inr (e ▸ hx))
  obtain ⟨a, ha, hm⟩ := hF k p ι n l l3 D D3 Y S₁ _ w₀ unr hsp h0 (ovS w₀ h0 w₀w w₀c) clS cond irr sph off
  let R₀ : Set (Pl k) := ↑S₁ ∪ S ∪ ovP k p
  have fR : R₀.Finite := (S₁.finite_toSet.union fS).union finite_placesOver₄
  have out : ∀ {x}, x ∉ R₀ → x ∉ S₁ ∧ x ∉ S ∧ x ∉ ovP k p := fun {x} h => by
    simp only [R₀, Set.mem_union, Finset.mem_coe, not_or] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have rm := rep_pow hν 0
  have mr' := ((hRm p (n + 1) (Gal k) r hat.1.1).2.1 _ _ ht).1 mr
  refine limG (ι := ι) (E₀ := E₀) hCG hB (Nat.succ_pos n) S₁ fR (fun x hx => .inl (.inl hx)) ha rm
    (tr_at (Nat.succ_pos n) (fun x hx => .inl (.inl hx)) ha fun x v' hx hs => hat.2.2 x v' (out hx).2.1 hs)
    (rep_of hat.1 rm ht) (semi_tw ht hat.2.1) mr' (fun g hg => by rw [tw_eq ht hg, tr_tw]) v hw fun m' => ?_
  obtain ⟨J, fJ, Y', lam', b, hj, hq'⟩ := hm m'
  have : ∀ j, ∃ ρ : Rep (n + 1) (Ol p), IsRep (Gal k) ρ ∧ TameTaylorWilesSystems.Box (n + 1) n k v.P ρ ∧
      ∀ (x : Pl k) (v' : UnitarySimilitudeShimura.Over k x), x ∉ R₀ → UnitarySimilitudeShimura.SplitE E₀ x → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι k v'.P ρ (NormalizedHeckePolynomial (n + 1) x (lam' j x)) := fun j => by
    obtain ⟨i1, i2, ⟨ρ₀, a₀, s₀⟩, o, e⟩ := hj j
    obtain ⟨Pj, hc', hs', hl⟩ := (hU k n hBn1 l3 D3 (Y' j) i1 i2).2 ⟨w₀, ρ₀, c0, a₀, s₀⟩
    rw [l30] at hc'
    have sc : AutomorphicRepresentationsGL.SC (Pj.loc w₀) := AutomorphicRepresentationsGL.ZelevinskyClassification.Supercuspidal₂.iso (x := WeilDeligneTheory.ptV k w₀) s₀ (uniq I D3 i1 c0 a₀ (hl w₀ c0))
    obtain ⟨ρ, h3, h4⟩ := hG k p ι E₀ n Pj w₀ hB unr ev n0 hc' hs' c0 sc
    have sat : ∀ x, x ∉ (S₁ : Set (Pl k)) → cP x ≠ x → (Pj.loc x).Sph ∧ AutomorphicTensorProduct.sat (Pj.loc x) = lam' j x := fun x hx hc'' => by
      obtain ⟨ρ', a', b', e'⟩ := o x hx hc''
      obtain ⟨s', e''⟩ := sat_eq I a'.1 (uniq I D3 i1 hc'' a' (hl x hc'')) b'
      exact ⟨s', e''.trans e'⟩
    refine ⟨ρ, h3.1, CrystallineDefiniteCongruences.box_of (h4 w v hw hspw (sat w (fun q => wS (Finset.mem_coe.1 q)) hcw).1), fun x v' hx hsx => ?_⟩
    obtain ⟨o1, o2, o3⟩ := out hx
    obtain ⟨t1, t2⟩ := sat x (fun q => o1 (Finset.mem_coe.1 q)) (split_ne hsx)
    rw [← t2]
    exact h3.2.2 x v' (fun q => q.elim o3 fun y => y t1) hsx
  choose ρ q1 q2 q3 using this
  exact ⟨J, fJ, lam', b, ρ, fun j => ⟨(hj j).2.2.2.2, q1 j, fun _ => by rw [tw_one]; exact q2 j, q3 j⟩, hq'⟩
end Crystallinity.TowerInductionStep
end
end
section
open scoped NumberField Matrix Classical
open NumberField Polynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open AutomorphicRepresentationsGL (Cusp)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open UnitaryBaseChange UnitaryTraceFormula
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace Crystallinity
open AutomorphicRepresentationsGL (Hecke)
open UnitaryTraceFormula.AttachedGaloisRepresentation TowerInductionStep

theorem cRI : ArbitraryWeightCrystallinityReduction := by
  intro I hU hDn hL hGC h11 ex hE hF hFE hG hRm hCG k _ _ p _ ι E₀ M n P l S r r' μ R ν ev n0 nM hBl hc hs fS hat mr hμ hR hν ht
    w v hw wR cwR hPw hspw hfree hwt
  have key : ∀ (d n : ℕ) (l : AlgebraicWeight₂ (A0 k n)) (P : Cusp k (Fin (n + 1))) (S : Set (Pl k)) (r r' : Rep (n + 1) (Ol p)), M = n + d →
      0 < n → Coh l.a P → SphIn P → S.Finite → AtS ι E₀ S (fun w => AutomorphicTensorProduct.sat (P.loc w)) r → IsResiduallyMultiplicityFree (Gal k) r →
      AtS ι E₀ S (fun w => {(SymplecticTransfer.qv w : ℂ) ^ (1 / 2 : ℂ) * ((μ.loc w (SymplecticTransfer.unif w) : ℂ))⁻¹}) (r1 ν) →
      IsTw (Gal k) (ν ^ d) r r' → (P.loc w).Sph →
      (∀ i, IsPlaceOfEmbedding ι i w ∨ IsPlaceOfEmbedding ι i (cP w) → 0 ≤ wt l i (Fin.last n) ∧ wt l i 0 + n ≤ M) → TameTaylorWilesSystems.Box (n + 1) M k v.P r' := by
    intro d
    induction d with
    | zero =>
      intro n l P S r r' e n0 hc hs fS hat mr hν ht hPw hwt
      obtain rfl : M = n := by omega
      exact base I hU hDn hL hF hG hRm hCG ev n0 hBl hc hs fS hat mr hν.1 ht v hw hPw hspw hfree hwt
    | succ m ih =>
      intro n l P S r r' e n0 hc hs fS hat mr hν ht hPw hwt
      exact step I hU hDn hL hGC h11 ex hE hFE hRm hCG n0 e hBl hc hs fS hat mr hμ hR hν ht v hw wR cwR hPw hspw hfree hwt
        fun L P3 S' r r' a1 a2 a3 a4 a5 a6 a7 a8 a9 =>
          ih (n + 1) L P3 S' r r' (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 a9
  exact key (M - n) n l P S r r' (by omega) n0 hc hs fS hat mr hν ht hPw hwt
end Crystallinity
end
end
