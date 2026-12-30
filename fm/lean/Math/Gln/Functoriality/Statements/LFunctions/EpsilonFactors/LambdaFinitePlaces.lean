import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.InducedParameters
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.Contragredient
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.InducedFamilies
import Gln.Functoriality.Statements.AutomorphicForms.AdjointLift.LocalLifts
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.FiniteFactors
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeInductionRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.Statement
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.StandardAdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.DeligneTheorems
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.La
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts
open CharactersWithLocalConditions (Fld)
open WeilDeligneTheory (ptV psi epsPsi GoodPsi nPsi Ov)
open SymmetricPowerDeduction.Loc (parameterDim Unr)
open AdmissibleField.In (IndFin IndInf)
variable {f k : Fld} [NumberField f] [NumberField k]
theorem good (c : kˣ) (v : AdelicSymplecticBasics.Pl k) : GoodPsi (ptV k v) (scaledAddChar c v) := by
  refine ⟨?_, FiniteLocalFactors.psi_ne c v⟩
  have := (LocalCoefficients.wlf.psi.std (ptV k v)).2.1
  exact this.comp (continuous_const.mul continuous_id)
theorem psi_tr (h : f ≤ k) {v : AdelicSymplecticBasics.Pl f} {w : AdelicSymplecticBasics.Pl k} {s} (o : Ov (ptV f v) (ptV k w) s) (c : fˣ) (b : (ptV k w).K) :
    scaledAddChar (upC h c) w b = scaledAddChar c v (o.mid.tr (ptV k w) b) := by
  have l := o.mid_le
  let a : o.mid.Kˣ := Units.map (AdelicSymplecticBasics.toV v).toMonoidHom c
  let a' : (ptV k w).Kˣ := Units.map (AdelicSymplecticBasics.toV w).toMonoidHom (upC h c)
  have u : ClassFieldsTheory.Up o.mid (ptV k w) a a' := fun g hg => (hg.2 c.val (upC h c).val rfl).symm
  have t := ClassFieldsTheory.D.tr_div l u ((a' : (ptV k w).K) * b)
  rw [mul_div_cancel_left₀ _ a'.ne_zero] at t
  have e1 : scaledAddChar (upC h c) w b = psi (ptV k w) ((a' : (ptV k w).K) * b) := rfl
  have e2 : scaledAddChar c v (o.mid.tr (ptV k w) b) = psi o.mid ((a : o.mid.K) * o.mid.tr (ptV k w) b) := rfl
  rw [e1, e2, t, mul_div_cancel₀ _ a.ne_zero]
  exact LocalCoefficients.wlf.psi.tr o.mid _ l _
theorem eventually_nPsi_psiC_eq_zero (c : kˣ) : ∀ᶠ v in cofinite, nPsi (ptV k v) (scaledAddChar c v) = 0 := by
  filter_upwards [LocalCoefficients.wlf.psi.ae k, WeilDeligneTheory.F.val_one_ae c.ne_zero] with v a b
  have e := ClassFieldsTheory.X.nPsi_eq_nPsi_add_od (LocalCoefficients.wlf.psi.std (ptV k v)).2 (good c v) (a := Units.map (AdelicSymplecticBasics.toV v).toMonoidHom c) (fun u => rfl)
  rw [e, a]
  have e3 : Valued.v (AdelicSymplecticBasics.toV v c.val) = 1 := (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v c.val).trans b
  have e4 : WeilDeligneTheory.F.od (Units.map (AdelicSymplecticBasics.toV v).toMonoidHom c : (ptV k v).Kˣ) = 0 := by
    rw [WeilDeligneTheory.F.od]
    erw [e3]
    simp
  exact (zero_add _).trans e4
abbrev fib (h : f ≤ k) (v : AdelicSymplecticBasics.Pl f) : Finset (AdelicSymplecticBasics.Pl k) := (finite_placeLiesOver h v).toFinset
theorem eF_mul_prod_fib_pow_eq (h : f ≤ k) {o φ : TotallyRealAndCMFunctoriality.Fam k} {i ψ : TotallyRealAndCMFunctoriality.Fam f} (c : fˣ) (ho : ∀ w, parameterDim (o.fin w) = 1) (n : ℕ)
    (hn : ∀ w, parameterDim (φ.fin w) = n) (Io : IndFin h o i) (Ip : IndFin h φ ψ) (v : AdelicSymplecticBasics.Pl f) (s : ℂ) :
    eF c ψ v s * (∏ w ∈ fib h v, eF (upC h c) o w s) ^ n = eF c i v s ^ n * ∏ w ∈ fib h v, eF (upC h c) φ w s := by
  have e : ∀ (a : TotallyRealAndCMFunctoriality.Fam k) (b : TotallyRealAndCMFunctoriality.Fam f), IndFin h a b → eF c b v s =
      ∏ w ∈ fib h v, epsPsi (ptV f v) (scaledAddChar c v) (indP (ptV f v) (ptV k w) (WeilDeligneTheory.mv (ptV f v) (ptV k w)) (a.fin w)) s := fun a b I => by
    rw [eF, I v, indFin]
    exact AutomorphicRepresentationsGL.Ld.eps_sum _ _ _
  rw [e φ ψ Ip, e o i Io, ← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  have := ind_pair ClassFieldsTheory.deligne41 LocalCoefficients.wlf.psi (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (h := h) ((finite_placeLiesOver h v).mem_toFinset.1 hw)) (good c v) (good (upC h c) w)
    (fun b => psi_tr h _ c b) (φ.fin w) (o.fin w) (ho w) s
  rw [hn w] at this
  exact this
theorem eventually_finiteEpsilon_eq_one_of_unramified (c : kˣ) {φ : TotallyRealAndCMFunctoriality.Fam k} (H : ∀ᶠ w in cofinite, Unr (φ.fin w)) : ∀ᶠ w in cofinite, eF c φ w = 1 := by
  filter_upwards [H, eventually_nPsi_psiC_eq_zero c] with w a b
  funext s
  exact LocalCoefficients.wlf.eps.unr _ _ _ s (good c w) b a
theorem unr_ind (h : f ≤ k) {φ : TotallyRealAndCMFunctoriality.Fam k} {ψ : TotallyRealAndCMFunctoriality.Fam f} (H : ∀ᶠ w in cofinite, Unr (φ.fin w)) (I : IndFin h φ ψ) :
    ∀ᶠ v in cofinite, Unr (ψ.fin v) := by
  let _ : Algebra f k := (incl h).toAlgebra
  have hi : RamanujanSelberg.Inc f k := fun x => rfl
  have e1 := AutomorphicRepComparison.SatakeInductionRestriction.down_ev (F := f) (K := k) _ H
  have e2 := AutomorphicRepComparison.SatakeInductionRestriction.unr_ev (F := f) (K := k)
  filter_upwards [e1, e2] with v g r
  rw [I v]
  exact (RamanujanSelberg.unramifiedParameterInduction_holds f k h hi φ.fin v fun w e => ⟨r w e, g w e⟩).1
theorem hp {α : Type} {g : α → ℂ} (H : ∀ᶠ w in cofinite, g w = 1) : HasProd g (∏ᶠ w, g w) := by
  have hf : (Function.mulSupport g).Finite := eventually_cofinite.1 H
  rw [← tprod_eq_finprod (L := SummationFilter.unconditional α) hf]
  exact (multipliable_of_finite_mulSupport (L := SummationFilter.unconditional α) hf).hasProd
theorem fib_ae (h : f ≤ k) (g : AdelicSymplecticBasics.Pl k → ℂ) (H : ∀ᶠ w in cofinite, g w = 1) : ∀ᶠ v in cofinite, ∏ w ∈ fib h v, g w = 1 := by
  rw [eventually_cofinite] at H ⊢
  refine (H.image (InducedFamilyEpsilon.und h)).subset fun v hv => ?_
  by_contra e
  refine hv (Finset.prod_eq_one fun w hw => by_contra fun q => e ⟨w, q, ?_⟩)
  exact (InducedFamilyEpsilon.liesOver_iff_under_eq h v w).1 ((finite_placeLiesOver h v).mem_toFinset.1 hw)
theorem fib_prod (h : f ≤ k) (g : AdelicSymplecticBasics.Pl k → ℂ) (H : ∀ᶠ w in cofinite, g w = 1) : ∏ᶠ v, ∏ w ∈ fib h v, g w = ∏ᶠ w, g w :=
  (InducedFamilyEpsilon.regroup h g (hp H) (hp (fib_ae h g H))).symm
theorem at_s {α : Type} {F : α → ℂ → ℂ} (H : ∀ᶠ v in cofinite, F v = 1) (s : ℂ) : ∀ᶠ v in cofinite, F v s = 1 :=
  H.mono fun v e => by rw [e]; rfl
theorem fs {α : Type} {g : α → ℂ} (H : ∀ᶠ w in cofinite, g w = 1) : (Function.mulSupport g).Finite := eventually_cofinite.1 H
theorem fin_main (h : f ≤ k) {o φ : TotallyRealAndCMFunctoriality.Fam k} {i ψ : TotallyRealAndCMFunctoriality.Fam f} (c : fˣ) (ho : ∀ w, parameterDim (o.fin w) = 1) (n : ℕ)
    (hn : ∀ w, parameterDim (φ.fin w) = n) (Io : IndFin h o i) (Ip : IndFin h φ ψ) (a1 : ∀ᶠ v in cofinite, eF c ψ v = 1)
    (a2 : ∀ᶠ v in cofinite, eF c i v = 1) (a3 : ∀ᶠ w in cofinite, eF (upC h c) o w = 1)
    (a4 : ∀ᶠ w in cofinite, eF (upC h c) φ w = 1) (s : ℂ) :
    (∏ᶠ v, eF c ψ v s) * (∏ᶠ w, eF (upC h c) o w s) ^ n = (∏ᶠ v, eF c i v s) ^ n * ∏ᶠ w, eF (upC h c) φ w s := by
  have b3 := fib_ae h _ (at_s a3 s)
  have b4 := fib_ae h _ (at_s a4 s)
  rw [← fib_prod h _ (at_s a3 s), ← fib_prod h _ (at_s a4 s), finprod_pow (fs b3), finprod_pow (fs (at_s a2 s)),
    ← finprod_mul_distrib (fs (at_s a1 s)) (fs (b3.mono fun v e => by rw [e, one_pow])),
    ← finprod_mul_distrib (fs ((at_s a2 s).mono fun v e => by rw [e, one_pow])) (fs b4)]
  exact finprod_congr fun v => eF_mul_prod_fib_pow_eq h c ho n hn Io Ip v s
theorem fp_ne {α : Type} (F : α → ℂ) (hF : ∀ v, F v ≠ 0) : ∏ᶠ v, F v ≠ 0 := by
  by_cases hf : (Function.mulSupport F).Finite
  · rw [finprod_eq_prod _ hf]; exact Finset.prod_ne_zero_iff.2 fun v _ => hF v
  · rw [finprod_of_infinite_mulSupport hf]; exact one_ne_zero
theorem eF_ne_zero (c : kˣ) (φ : TotallyRealAndCMFunctoriality.Fam k) (v : AdelicSymplecticBasics.Pl k) (s : ℂ) : eF c φ v s ≠ 0 :=
  eps_ne ClassFieldsTheory.deligne41 LocalCoefficients.wlf.psi (good c v) _ s
theorem one_dim (w : AdelicSymplecticBasics.Pl k) : parameterDim ((LocalAdjointLifts.oneF k).fin w) = 1 := by
  simp [LocalAdjointLifts.oneF, parameterDim, (LocalCoefficients.wlf.laws (ptV k w)).dim_one]
theorem one_unr (w : AdelicSymplecticBasics.Pl k) : Unr ((LocalAdjointLifts.oneF k).fin w) := fun a ha => by
  obtain rfl := Multiset.mem_singleton.1 ha
  exact ⟨rfl, fun _ hg => WeilDeligneTheory.trivialIrreducibleWeilCharacter_apply ((WeilDeligneTheory.weil.le _).1 hg)⟩
end CompletedLFunctionTheory.La
