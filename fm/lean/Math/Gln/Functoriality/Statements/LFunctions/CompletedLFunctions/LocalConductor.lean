import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.PolePolynomials
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.FiniteFactors
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Conductors
import Gln.Functoriality.Statements.LocalFields.WeilDeligneConductor.InertiaField
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Main
import Gln.Functoriality.Statements.AutomorphicForms.ModelComparison.FormalSumsMain
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.LocalLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.GaloisSide
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Main
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.LocalConductor
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam)
open AutomorphicRepComparison (FamPar ExtendsToCompletion)
open WeilDeligneDictionary (ptOf)
open LocalCorrespondence (lf)
open WeilDeligneTheory (ptV psi)
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]

theorem scaledAddChar_one (v : AdelicSymplecticBasics.Pl k) : scaledAddChar 1 v = psi (ptV k v) := by
  refine DFunLike.ext _ _ fun y => ?_
  show psi (ptV k v) (AdelicSymplecticBasics.toV v ((1 : kˣ) : k) * (show AdelicSymplecticBasics.Fv k v from y)) = _
  rw [Units.val_one, map_one, one_mul]

theorem lev (P : AdditiveCharacterUniqueness) (σ : k ≃+* K) (A : Aux K) (h1 : cOf σ A = 1) (v : RamanujanSelberg.Pl K) :
    ∃ D : LocalCorrespondence.Ms (lf v), D.ψ = A.ψ v ∧ WeilDeligneDictionary.level (x := lf v) (A.ψ v) = WeilDeligneTheory.nPsi (ptV k (plE σ v)) (psi (ptV k (plE σ v))) := by
  obtain ⟨M, h, E⟩ := WeilDeligneDictionary.gMod LocalCorrespondence.Fin0.modelExistsAtPoint_holds k K σ v
  obtain ⟨c, hc⟩ := WeilDeligneDictionary.ModelCompletionParameter.exists_c σ v M h E
  have hψ := P k K σ A v
  have ne : A.ψ v ≠ 1 := fun e => FiniteLocalFactors.psi_ne (cOf σ A) (AutomorphicRepresentationsGL.plE σ v) (AddChar.ext _ _ fun y => by
    rw [← hψ c hc y, e]; rfl)
  obtain ⟨D, hD⟩ := (LocalCorrespondence.local_langlands_aux_statement_holds (LocalCorrespondence.lf v)).2 _ (A.cont v) ne
  refine ⟨D, hD, ?_⟩
  have L := (WeilDeligneDictionary.kLev (lf v) M (A.ψ v) (A.cont v) ne).2
  obtain ⟨pt, c', tp, i, al, id, θ, eq, dg, q, sm⟩ := M
  cases h
  have : AutomorphicRepresentationsGL.Ld.pψ c' (A.ψ v) = psi (ptV k (plE σ v)) := by
    refine DFunLike.ext _ _ fun y => ?_
    have := hψ c' ⟨tp, E⟩ y
    rw [h1, scaledAddChar_one] at this
    exact this
  rw [L, this]
  rfl

theorem infiniteEpsilon_eq_at_half {φ : TotallyRealAndCMFunctoriality.Fam k} (s : ℂ) : eI 1 φ s = eI 1 φ (1 / 2) := by
  refine Finset.prod_congr rfl fun w _ => ?_
  unfold eW
  split_ifs with h
  · simp only [eR, map_one, Units.val_one, Complex.one_re, chR]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    rcases a with ⟨p | p, u⟩ <;> simp
  · simp only [eC, map_one, Units.val_one, chC]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp

theorem cpow_exp {q : ℝ} (hq : 0 < q) (c n : ℕ) (l : ℤ) (z : ℂ) :
    ((q : ℝ) : ℂ) ^ (((c : ℂ) + n * l) * z) = ((q ^ c * (q ^ (l : ℝ)) ^ n : ℝ) : ℂ) ^ z := by
  have e : q ^ c * (q ^ (l : ℝ)) ^ n = q ^ ((c : ℝ) + n * l) := by
    rw [Real.rpow_add hq, Real.rpow_natCast, mul_comm (n : ℝ), Real.rpow_mul_natCast hq.le]
  have := Complex.cpow_mul_ofReal_nonneg hq.le ((c : ℝ) + n * l) z
  rw [e, ← this]
  push_cast
  rfl

theorem prod_cpow {ι : Type} (r : ι → ℝ) (h0 : ∀ i, 0 < r i) (hf : (Function.mulSupport r).Finite) (z : ℂ) :
    ∏ᶠ i, ((r i : ℝ) : ℂ) ^ z = ((∏ᶠ i, r i : ℝ) : ℂ) ^ z := by
  have hs : Function.mulSupport (fun i => ((r i : ℝ) : ℂ) ^ z) ⊆ hf.toFinset := fun i hi => by
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro e
    apply hi
    simp [e]
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, finprod_eq_prod_of_mulSupport_subset r (s := hf.toFinset) (by simp)]
  induction hf.toFinset using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (h0 a).le (Finset.prod_nonneg fun i _ => (h0 i).le)]

section
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {n : ℕ}
theorem fin_shape (S : SupercuspidalCorrespondenceExists) (P : AdditiveCharacterUniqueness) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) (A : Aux K) (h1 : cOf σ A = 1) (χ : Fam K n)
    (v : RamanujanSelberg.Pl K) (s : ℂ) : epsAt ε A χ (.inl v) s = epsAt ε A χ (.inl v) (1 / 2) *
      ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((WeilDeligneDictionary.cond (χ.fin v) : ℂ) + n * (WeilDeligneTheory.nPsi (ptV k (plE σ v)) (psi (ptV k (plE σ v))) : ℤ)) * (1 / 2 - s)) := by
  obtain ⟨D, hD, hl⟩ := lev P σ A h1 v
  have := ((WeilDeligneDictionary.condFunS S).2 a ε rec hL (lf v) D n (χ.fin v) (A.Φ v) (A.frob v)).2.2 s
  rw [hD, hl] at this
  exact this
end
end CompletedLFunctionTheory.LocalConductor
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.LocalConductor
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam)
open AutomorphicRepComparison (FamPar ExtendsToCompletion)
open LocalCorrespondence (lf)
open WeilDeligneTheory (ptV psi)
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rec : LocalCorrespondence.Rec} {n : ℕ}

theorem q_gt (v : RamanujanSelberg.Pl K) : 1 < RamanujanSelberg.q v := by
  have h := SymplecticTransfer.one_lt_residueCard₇ v
  exact h

theorem pull {p : AdelicSymplecticBasics.Pl k → Prop} (σ : k ≃+* K) (h : ∀ᶠ u in cofinite, p u) :
    ∀ᶠ v in cofinite, p (plE σ v) :=
  (plE σ).injective.tendsto_cofinite.eventually h

theorem global (S : SupercuspidalCorrespondenceExists) (P : AdditiveCharacterUniqueness) (hL : LocalCorrespondence.IsLocalLanglandsData a ε rec) (σ : k ≃+* K) (A : Aux K) (h1 : cOf σ A = 1) (χ : Fam K n)
    (χ₀ : TotallyRealAndCMFunctoriality.Fam k) (hF : ∀ v s, epsAt ε A χ (.inl v) s = eF 1 χ₀ (plE σ v) s) (hae : ∀ᶠ u in cofinite, eF 1 χ₀ u = 1) :
    (∀ᶠ v in cofinite, WeilDeligneDictionary.cond (χ.fin v) = 0) ∧ ∀ s, eG 1 χ₀ s = eG 1 χ₀ (1 / 2) * (globalConductorNorm χ : ℂ) ^ (1 / 2 - s) := by
  have hsh : ∀ v s, eF 1 χ₀ (plE σ v) s = eF 1 χ₀ (plE σ v) (1 / 2) *
      ((RamanujanSelberg.q v : ℝ) : ℂ) ^ (((WeilDeligneDictionary.cond (χ.fin v) : ℂ) + n * (WeilDeligneTheory.nPsi (ptV k (plE σ v)) (psi (ptV k (plE σ v))) : ℤ)) * (1 / 2 - s)) :=
    fun v s => by
      have := fin_shape S P hL σ A h1 χ v s
      rwa [hF, hF] at this
  have hl : ∀ᶠ v in cofinite, WeilDeligneTheory.nPsi (ptV k (plE σ v)) (psi (ptV k (plE σ v))) = 0 := pull σ (LocalCoefficients.wlf.psi.ae k)
  have he := pull σ hae
  have hc : ∀ᶠ v in cofinite, WeilDeligneDictionary.cond (χ.fin v) = 0 := by
    filter_upwards [hl, he] with v l e
    have := hsh v (-(1 / 2))
    rw [e, l] at this
    have q1 := q_gt v
    simp only [Pi.one_apply, one_mul, Int.cast_zero, mul_zero, add_zero] at this
    have e2 : (1 / 2 - -(1 / 2) : ℂ) = 1 := by ring
    rw [e2, mul_one, Complex.cpow_natCast] at this
    have r : RamanujanSelberg.q v ^ WeilDeligneDictionary.cond (χ.fin v) = 1 := by exact_mod_cast this.symm
    by_contra c
    exact (one_lt_pow₀ q1 c).ne' r
  refine ⟨hc, fun s => ?_⟩
  set r : RamanujanSelberg.Pl K → ℝ := fun v => RamanujanSelberg.q v ^ WeilDeligneDictionary.cond (χ.fin v) *
    (RamanujanSelberg.q v ^ (WeilDeligneTheory.nPsi (ptV k (plE σ v)) (psi (ptV k (plE σ v))) : ℝ)) ^ n with hr
  have r0 : ∀ v, 0 < r v := fun v => by
    have q0 : 0 < RamanujanSelberg.q v := by linarith [q_gt v]
    exact mul_pos (pow_pos q0 _) (pow_pos (Real.rpow_pos_of_pos q0 _) _)
  have s1 : (Function.mulSupport fun v => RamanujanSelberg.q v ^ WeilDeligneDictionary.cond (χ.fin v)).Finite :=
    (Filter.eventually_cofinite.1 hc).subset fun v hv e => hv (by simp [e])
  have s2 : (Function.mulSupport fun v : RamanujanSelberg.Pl K => RamanujanSelberg.q v ^ (WeilDeligneTheory.nPsi (ptV k (plE σ v)) (psi (ptV k (plE σ v))) : ℝ)).Finite :=
    (Filter.eventually_cofinite.1 hl).subset fun v hv e => hv (by simp [e])
  have s2' : (Function.mulSupport fun v : RamanujanSelberg.Pl K => (RamanujanSelberg.q v ^ (WeilDeligneTheory.nPsi (ptV k (plE σ v)) (psi (ptV k (plE σ v))) : ℝ)) ^ n).Finite :=
    s2.subset fun v hv e => hv (by simp [e])
  have s3 : (Function.mulSupport r).Finite := (s1.union s2').subset (Function.mulSupport_mul _ _)
  have hC : ∏ᶠ v, r v = globalConductorNorm χ := by
    have d : ∏ᶠ v : RamanujanSelberg.Pl K, RamanujanSelberg.q v ^ (WeilDeligneTheory.nPsi (ptV k (plE σ v)) (psi (ptV k (plE σ v))) : ℝ) = |(discr K : ℝ)| := by
      have := WeilDeligneDictionary.discPsi k
      rw [← finprod_comp_equiv (plE σ)] at this
      rw [← discr_eq_discr_of_ringEquiv k σ, ← this]
      exact finprod_congr fun v => by rw [AutomorphicRepComparison.FormalSumUnramified.residueCard_modelPlace_eq]
    rw [hr, finprod_mul_distrib s1 s2', ← finprod_pow s2, d, globalConductorNorm, mul_comm]
    push_cast
    rfl
  have s4 : (Function.mulSupport fun v => eF 1 χ₀ (plE σ v) (1 / 2)).Finite :=
    (Filter.eventually_cofinite.1 he).subset fun v hv e => hv (by simp [e])
  have s5 : ∀ z : ℂ, (Function.mulSupport fun v => ((r v : ℝ) : ℂ) ^ z).Finite := fun z =>
    s3.subset fun v hv e => hv (by simp [e])
  have key : ∀ s', ∏ᶠ u, eF 1 χ₀ u s' = (∏ᶠ v, eF 1 χ₀ (plE σ v) (1 / 2)) * (globalConductorNorm χ : ℂ) ^ (1 / 2 - s') := fun s' => by
    rw [← finprod_comp_equiv (plE σ), ← hC, ← prod_cpow r r0 s3, ← finprod_mul_distrib s4 (s5 _)]
    refine finprod_congr fun v => ?_
    rw [hsh v s', cpow_exp (by linarith [q_gt v] : 0 < RamanujanSelberg.q v)]
  rw [eG, eG, key s, key (1 / 2), infiniteEpsilon_eq_at_half s, sub_self, Complex.cpow_zero]
  ring
end CompletedLFunctionTheory.LocalConductor
end
end
section
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.LocalConductor
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam)
open LocalCorrespondence (lf)
open WeilDeligneTheory (ptV psi)
open CompletedLFunctionTheory.LocalAdjointLifts (oneF)
open LocalCoefficients (wlf)
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]

theorem zpow_mul_cpow_eq_cpow_half_sub {Q : ℝ} (hQ : 0 < Q) (n : ℤ) (s : ℂ) :
    (Q : ℂ) ^ n * ((Q ^ (-(n : ℝ) / 2) : ℝ) : ℂ) * ((Q ^ (-((0 : ℤ) + n)) : ℝ) : ℂ) ^ s = (Q : ℂ) ^ ((n : ℂ) * (1 / 2 - s)) := by
  have h0 : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have e1 : ((Q ^ (-((0 : ℤ) + n)) : ℝ) : ℂ) ^ s = (Q : ℂ) ^ (((-(n : ℝ) : ℝ) : ℂ) * s) := by
    rw [Complex.cpow_mul_ofReal_nonneg hQ.le, zero_add, ← Real.rpow_intCast]
    push_cast
    rfl
  rw [e1, Complex.ofReal_cpow hQ.le, ← Complex.cpow_intCast, ← Complex.cpow_add _ _ h0, ← Complex.cpow_add _ _ h0]
  congr 1
  push_cast
  ring

theorem eps_one (x : WeilDeligneTheory.Pt) (s : ℂ) : WeilDeligneTheory.epsPsi x (psi x) {((WeilDeligneTheory.locOf x).one, 0)} s =
    ((x.q : ℝ) : ℂ) ^ ((WeilDeligneTheory.nPsi x (psi x) : ℂ) * (1 / 2 - s)) := by
  have g := (wlf.psi.std x).2
  rw [WeilDeligneTheory.epsPsi, Multiset.map_singleton, Multiset.prod_singleton]
  show WeilDeligneTheory.indecomposableEpsilon x (psi x) (WeilDeligneTheory.trivialIrreducibleWeilCharacter x.k x.P, 0) _ = _
  rw [WeilDeligneTheory.indecomposableEpsilon]
  simp only [WeilDeligneTheory.seg, Finset.range_zero, Finset.prod_empty, ite_self, mul_one, zero_add, Finset.range_one, Finset.sum_singleton,
    Nat.cast_zero, zero_div, add_zero, sub_zero, Complex.ofReal_zero]
  have e : (WeilDeligneTheory.trivialIrreducibleWeilCharacter x.k x.P).1 * WeilDeligneTheory.nrm x.k x.P s = WeilDeligneTheory.chQ x (1 * WeilDeligneTheory.E.om x s) := by
    rw [WeilDeligneTheory.E.character_mul_normQuasicharacter wlf.rc]
    rfl
  have c0 : WeilDeligneTheory.cond x 1 = 0 := Nat.eq_zero_of_le_zero (Nat.sInf_le (by simp))
  rw [e, (WeilDeligneTheory.E.isEps ClassFieldsTheory.deligne41).one x _ _ _ g (wlf.psi.sd x _ g).1 (continuous_one.mul (WeilDeligneTheory.E.continuous_normQuasicharacter s)), WeilDeligneTheory.E.tate_mul_normQuasicharacter,
    WeilDeligneTheory.tate, if_pos c0, (wlf.psi.sd x _ g).2, c0]
  simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  have := zpow_mul_cpow_eq_cpow_half_sub (Q := x.q) (by exact_mod_cast (wlf.weil.phi x).2.2.1.trans' Nat.zero_lt_one) (WeilDeligneTheory.nPsi x (psi x)) s
  simpa using this

theorem finiteLFactor_oneFamily (u : AdelicSymplecticBasics.Pl k) (s : ℂ) : LF (oneF k) u s = 1 - (((ptV k u).q : ℝ) : ℂ) ^ (-s) := by
  rw [LF]
  show SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := WeilDeligneTheory.locOf (ptV k u)) {((WeilDeligneTheory.locOf (ptV k u)).one, 0)} s = _
  rw [SymmetricPowerDeduction.Loc.ParameterLFactorInv, Multiset.map_singleton, Multiset.prod_singleton]
  have e : (WeilDeligneTheory.trivialIrreducibleWeilCharacter (ptV k u).k (ptV k u).P).1 (WeilDeligneTheory.Phi (ptV k u).k (ptV k u).P) = 1 := WeilDeligneTheory.trivialIrreducibleWeilCharacter_apply (wlf.weil.phi _).1
  refine (if_pos fun _ hg => WeilDeligneTheory.trivialIrreducibleWeilCharacter_apply ((wlf.weil.le _).1 hg)).trans ?_
  change 1 - (WeilDeligneTheory.trivialIrreducibleWeilCharacter (ptV k u).k (ptV k u).P).1 (WeilDeligneTheory.Phi (ptV k u).k (ptV k u).P) *
    ((ptV k u).q : ℂ) ^ (-(s + ((0 : ℝ) : ℂ) + ((0 : ℕ) : ℂ) / 2)) = _
  rw [e]
  simp

theorem infinitePlaceLFactor_oneFamily (w : InfinitePlace k) (s : ℂ) : InfinitePlaceLFactor (oneF k) w s = if w.IsReal then (Gammaℝ s)⁻¹ else (Gammaℂ s)⁻¹ := by
  unfold InfinitePlaceLFactor
  split_ifs with h
  · show SymmetricPowerDeduction.Loc.ParameterLFactorInv (l := WeilDeligneTheory.locR) {(WeilDeligneTheory.locR.one, 0)} s = _
    rw [SymmetricPowerDeduction.Loc.ParameterLFactorInv, Multiset.map_singleton, Multiset.prod_singleton]
    simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.RealWeilLFactorInv]
  · show LC {(0, 0)} s = _
    simp [LC, RankinSelbergTheory.iC]

theorem infiniteEpsilon_oneFamily (s : ℂ) : eI 1 (oneF k) s = 1 := by
  refine Finset.prod_eq_one fun w _ => ?_
  unfold eW
  split_ifs with h
  · show eR _ {(WeilDeligneTheory.locR.one, 0)} s = 1
    simp [eR, chR, WeilDeligneTheory.locR]
  · show eC _ {(0, 0)} s = 1
    simp [eC, chC]

theorem eG_oneF_eq_abs_discr_cpow (s : ℂ) : eG 1 (oneF k) s = ((|(discr k : ℝ)| : ℝ) : ℂ) ^ (1 / 2 - s) := by
  have e : ∀ u : AdelicSymplecticBasics.Pl k, eF 1 (oneF k) u s = ((((ptV k u).q : ℝ) ^ (WeilDeligneTheory.nPsi (ptV k u) (psi (ptV k u)) : ℝ) : ℝ) : ℂ) ^ (1 / 2 - s) := fun u => by
    have q0 : (0 : ℝ) < (ptV k u).q := by exact_mod_cast (wlf.weil.phi (ptV k u)).2.2.1.trans' Nat.zero_lt_one
    rw [eF, scaledAddChar_one]
    refine (eps_one (ptV k u) s).trans ?_
    rw [← Complex.cpow_mul_ofReal_nonneg q0.le]
    push_cast
    rfl
  have hf : (Function.mulSupport fun u : AdelicSymplecticBasics.Pl k => ((ptV k u).q : ℝ) ^ (WeilDeligneTheory.nPsi (ptV k u) (psi (ptV k u)) : ℝ)).Finite :=
    (Filter.eventually_cofinite.1 (wlf.psi.ae k)).subset fun v hv e => hv (by simp [e])
  rw [eG, infiniteEpsilon_oneFamily, mul_one, finprod_congr e, prod_cpow _ (fun u => Real.rpow_pos_of_pos
    (by exact_mod_cast (wlf.weil.phi (ptV k u)).2.2.1.trans' Nat.zero_lt_one) _) hf, WeilDeligneDictionary.discPsi]

theorem prod_infinitePlace_ite_isReal (a b : ℂ) : ∏ w : InfinitePlace K, (if w.IsReal then a else b) =
    a ^ InfinitePlace.nrRealPlaces K * b ^ InfinitePlace.nrComplexPlaces K := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  · rw [InfinitePlace.nrRealPlaces, Fintype.card_subtype]
  · rw [InfinitePlace.nrComplexPlaces, Fintype.card_subtype]
    simp [InfinitePlace.not_isReal_iff_isComplex]

theorem rep_eq {n : ℕ} {π ρ : AutomorphicRepresentation.Rep K n} (hV : π.V = ρ.V) (hW : π.W = ρ.W) : π = ρ := by
  obtain ⟨V, W, a, i⟩ := π
  obtain ⟨V', W', a', i'⟩ := ρ
  dsimp only at hV hW
  subst hV hW
  rfl
end CompletedLFunctionTheory.LocalConductor
end
end
