import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Induction.Model
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.Induction.LogPowerSums
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.EulerProductConvergence
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedFunctionalEquation.InducedDimension
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.Nonvanishing
noncomputable section
namespace ArtinSoluble.X.D10.InducedFactors
open ArtinGalois.Par ArtinGalois.Pair NumberField Polynomial Filter
open LocalCorrespondence (WD lf)
open ArtinGaloisProofs.InductionFunctionalEquation (fib mem_fib inverse_lFactor_induced_eq_prod)

structure InductionHypotheses : Prop where
  lent : ArtinGalois.AutomorphicParameterComparison.Lent
  main : ArtinGalois.LocalGlobalCompatibilityInputs.Main
  ops : ArtinGalois.E.Ops
  funGam : ArtinGalois.E.FunGam
  funSum : open ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.EN in FunSum
  e22 : ArtinGalois.E.ParameterEqOfGammaFactorEq
  e23 : ArtinGalois.E.WeakInductionBaseChangeTransfer
  wdc : ArtinGalois.EL.WDc
  weilDeligneDiagonal : ArtinGalois.EL.WDd

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}
  {A : Std F} {B : Std K}

theorem ext_cpow (v : RamanujanSelberg.Pl F) {P Q : ℂ[X]} (h : ∀ s : ℂ, P.eval (((lf v).q : ℂ) ^ (-s)) = Q.eval (((lf v).q : ℂ) ^ (-s))) : P = Q :=
  eq_of_infinite_eval_eq _ _ ((ArtinGaloisProofs.InductionFunctionalEquation.range_inf (lf v)).mono (Set.range_subset_iff.2 h))

theorem dual_fin {φ φ' : Fam F} (h : Dual φ φ') (v) : ∃ V, (φ.fin v).IsDual V ∧ V.WeilDeligneLFactorInv = (φ'.fin v).WeilDeligneLFactorInv := by
  obtain ⟨n, _⟩ := φ'
  obtain ⟨rfl : _ = n, h, -⟩ := h
  exact ⟨_, h v, rfl⟩

theorem trace_pow (A : Std F) {φ : Fam F} {b} (h : HasDat φ b) : ∀ᶠ v in cofinite, ∀ m > 0, ((φ.fin v).ρ (A.Φ v) ^ m).trace = b v m :=
  h.mono fun v h m pos => by rw [← map_pow]; exact h _ m (by rw [ArtinGaloisProofs.InductionFunctionalEquation.deg_pow, A.frob, mul_neg_one]) pos

variable (kit : InductionHypotheses) (L : LocalCorrespondence.IsLocalLanglandsData a ε r)
include kit L

theorem InductionHypotheses.exists_fam {f : RamanujanSelberg.Form F} (h : ArtinGalois.Aut.Sph f.φ) : ∃ φ, OfForm r f φ ∧ OfSum r (single f) φ ∧ HasDat φ (cuspFormDatum f) ∧ HasAutomorphicDeterminant r φ := by
  obtain ⟨⟨φ, o⟩, k⟩ := kit.main.comp a ε r L F (single f) fun _ => h
  refine ⟨φ, ((kit.ops.1 a ε r L F F).2.2.2.2.2 f φ).1 o, o, ?_, (k φ o).2.2.1⟩
  exact (k φ o).2.1.mono fun v h w m d p => (h w m d p).trans ((Fin.sum_univ_one _).trans (by simp [single]))

theorem InductionHypotheses.log (M : Model ε r A) : ∀ᶠ w in cofinite, ∀ k > 0,
    Log ((M.H w).comp (Polynomial.X ^ k)) fun m => if k ∣ m then k * ((((lf w).q : ℂ) ^ (-M.x : ℂ)) ^ (m / k) * cuspFormDatum M.f w (m / k)) else 0 := by
  obtain ⟨φ, o, -, d, -⟩ := kit.exists_fam L M.sph
  filter_upwards [trace_pow A d, φ.unr] with w t u k pos
  rw [show M.H w = (((φ.fin w).ρ (A.Φ w)).charpoly.roots.map fun b => 1 - Polynomial.C (((lf w).q : ℂ) ^ (-M.x : ℂ) * b) * Polynomial.X).prod from
    ext_cpow w fun s => by
      rw [M.euler o, ArtinGaloisProofs.FunctionalEquationGammaDivision.inverse_lFactor_unramified_eq_det _ u, ArtinGaloisProofs.InductionFunctionalEquation.det_one_sub, eval_multiset_prod, Multiset.map_map, neg_add,
        Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (show 1 < (lf w).q from NumberField.HeightOneSpectrum.one_lt_absNorm w).ne_bot)]
      exact congrArg _ (Multiset.map_congr rfl fun b _ => by simp; ring)]
  refine (log_roots _ _ pos).imp_right (.imp fun _ => .imp_left fun h m p => (h m p).trans (ite_congr rfl (fun d => ?_) fun _ => rfl))
  rw [← ArtinGaloisProofs.InductionFunctionalEquation.trace_pow_eq_sum_roots_of_isSemisimple _ ((φ.fin w).ss _), t _ (Nat.div_pos (Nat.le_of_dvd p d) pos)]

variable {k : ℕ} (M : Fin k → Model ε r A) (N : Model ε r B)
  (h : ∀ᶠ v in cofinite, ∏ i, (M i).H v = ∏ w ∈ fib v, (N.H w).comp (Polynomial.X ^ w.asIdeal.inertiaDeg (𝓞 F)))
include h

theorem InductionHypotheses.ae : EqAtAlmostAllPlaces (ind F (cuspFormDatum N.f)) (isobaricSumDatum ⟨k, fun i => (M i).f, fun i => (M i).x - N.x⟩) := by
  filter_upwards [h, eventually_all.2 fun i => kit.log L (M i),
    ((eventually_cofinite.1 (kit.log L N)).image (·.under (𝓞 F))).eventually_cofinite_notMem] with v h lM lN m pos
  have l1 := Log.prod Finset.univ fun i _ => lM i 1 one_pos
  have l2 := Log.prod (fib (K := K) v) fun w hw =>
    not_not.1 (not_and'.1 (not_exists.1 lN w) (mem_fib.1 hw)) _ (ArtinGaloisProofs.InductionFunctionalEquation.inertia_pos (F := F) w)
  simp only [pow_one, comp_X, h, one_dvd, if_true, Nat.div_one, Nat.cast_one, one_mul] at l1
  have q0 : ((lf v).q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NumberField.HeightOneSpectrum.one_lt_absNorm v).ne_bot
  refine mul_left_cancel₀ (a := (((lf v).q : ℂ) ^ (-N.x : ℂ)) ^ m) (by simp [q0]) (.trans ?_ ((l2.unique l1 pos).trans ?_))
  · rw [ind, show {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v} = fib (K := K) v from Set.ext fun _ => mem_fib.symm, finsum_mem_coe_finset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    split_ifs with d
    · rw [ArtinGaloisProofs.InductionFunctionalEquation.q_over w v (mem_fib.1 hw), ArtinGaloisProofs.InductionFunctionalEquation.natpow_cpow, ← pow_mul, Nat.mul_div_cancel' d]; ring
    · exact mul_zero _
  · rw [isobaricSumDatum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, show RamanujanSelberg.q v = ((lf v).q : ℝ) from rfl, Complex.ofReal_cpow (Nat.cast_nonneg _), ← Complex.cpow_nat_mul, ← Complex.cpow_nat_mul,
      Complex.ofReal_natCast, ← Complex.cpow_add _ _ q0]
    congr 2; push_cast; ring

theorem InductionHypotheses.exact : ∑ i, (M i).f.n = Module.finrank F K * N.f.n ∧
    (∀ τ : K →+* ℂ, (InfinitePlace.mk (τ.comp (algebraMap F K))).IsComplex → ∀ j ∈ N.wt τ, ∃ i, j ∈ (M i).wt (τ.comp (algebraMap F K))) ∧
    ∀ v, ∏ i, (M i).H v = ∏ w ∈ fib v, (N.H w).comp (Polynomial.X ^ w.asIdeal.inertiaDeg (𝓞 F)) ∧ ∀ u : ℂ,
      (∀ (φ : Fam K) (θ : Fam F), Ind φ θ → ∀ s, (θ.fin v).eps ε (A.Φ v) (A.D v).ψ s = u ^ φ.n * ∏ w ∈ fib v, (φ.fin w).eps ε (B.Φ w) (B.D w).ψ s) →
      ∀ s, ∏ i, (M i).γ v s = u ^ N.f.n * ∏ w ∈ fib v, N.γ w s := by
  have ae := kit.ae L M N h
  let T : RamanujanSelberg.RealIsobaricSum F := ⟨k, fun i => (M i).f, fun i => (M i).x - N.x⟩
  have sT : IsSum T := ⟨(kit.e23 F K).1 _ T N.sph (fun i => (M i).sph) ae, fun i => (M i).sph⟩
  have ex (i) : (M i).x = N.x := sub_eq_zero.1 (sT.1 i)
  have sN : IsSum (single N.f) := ⟨fun _ => rfl, fun _ => N.sph⟩
  obtain ⟨φ, o, oφ, dφ, detφ⟩ := kit.exists_fam L N.sph
  obtain ⟨⟨ψ, oψ⟩, c⟩ := kit.main.comp a ε r L F T sT.2
  obtain ⟨rk, dψ, detψ, -⟩ := c ψ oψ
  obtain ⟨θ, i⟩ := (kit.ops.1 a ε r L F K).2.1 φ
  obtain ⟨keep, -, -, -, poly, near⟩ := kit.ops.2.1 a ε r L F K
  obtain ⟨smθ, detθ, -, dθ⟩ := keep φ θ i
  specialize smθ (kit.main.small a ε r L K _ _ sN oφ)
  specialize dθ _ dφ
  have smψ := kit.main.small a ε r L F _ _ sT oψ
  have dim : θ.n = ψ.n := by
    have : Infinite (RamanujanSelberg.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨v, a, b, c⟩ := ((trace_pow A dθ).and ((trace_pow A dψ).and ae)).exists
    exact size_eq ((Group.isUnit _).map _) ((Group.isUnit _).map _) fun m p => (a m p).trans ((c m p).trans (b m p).symm)
  have near := (near θ ψ _ _ dθ dψ).2 ⟨dim, ae⟩
  obtain ⟨fin, -, co⟩ := kit.e22 a ε r L F θ ψ near (detθ detφ) detψ (kit.funGam a ε r L F θ ψ near
    ((kit.funSum a ε r L F K _ _ φ φ φ sN sN oφ oφ).2.2 θ i) (kit.funSum a ε r L F F _ _ ψ ψ ψ sT sT oψ oψ).1 ((poly θ θ).2.2 smθ))
  obtain ⟨η : Fin k → _, oη : ∀ i, OfForm r (M i).f (η i), sum, -, sumC⟩ := oψ
  simp only [sT.1 _, Complex.ofReal_zero, add_zero, Prod.mk.eta, Multiset.map_id'] at sum sumC
  refine ⟨(dim.trans rk).symm.trans (by rw [ArtinGaloisProofs.InductionFunctionalEquation.ind_dim i, o.1, mul_comm]), fun τ hv j m => ?_, fun v => ?_⟩
  · have hw : (InfinitePlace.mk τ).IsComplex := .of_comap (algebraMap F K) hv
    obtain ⟨c, m, e⟩ := (N.inf o τ hw j).1 m
    obtain ⟨d, m, e'⟩ := wt_ind i τ hw hv m
    rw [co _ _ (smθ.2.2 _ _) (smψ.2.2 _ _), sumC] at m
    obtain ⟨i : Fin k, -, m⟩ := Multiset.mem_sum.1 m
    exact ⟨i, ((M i).inf (oη i) _ hv j).2 ⟨d, m, by rw [e', e, ex]⟩⟩
  obtain ⟨φ', dφ⟩ := ((kit.ops.1 a ε r L K K).1 φ φ).2.1
  obtain ⟨θ', dθ⟩ := ((kit.ops.1 a ε r L F F).1 θ θ).2.1
  have i' := ((kit.ops.2.2.2.2 a ε r L F K).2.2.1 _ _ _ _ dθ dφ).1 i
  obtain ⟨U, dU, eU⟩ := dual_fin dθ v
  obtain ⟨V, dV⟩ := FactorInvariance.exists_dual (ψ.fin v)
  choose W dW using fun i => FactorInvariance.exists_dual ((η i).fin v)
  choose Y dY eY using dual_fin dφ
  have e := kit.weilDeligneDiagonal a ε r L _ (A.D v) _ _ _ _ _ _ _ (smθ.1 v) (smψ.1 v) dU dV (A.frob v)
    ((fin v).2.2 _ _ 1 _ _ _ _ continuous_const (A.frob v) ⟨rfl, by simp⟩ dU ⟨rfl, by simp⟩ dV)
  have pr := ArtinGaloisProofs.FunctionalEquationOperations.sum_loc (k := k) L.2.1 (A.D v) (A.frob v) (sum v) dV dW
  refine ⟨ext_cpow v fun s => ?_, fun u hu s => ?_⟩
  · simp only [eval_prod, (M _).euler (oη _), ex]
    rw [← (pr _).1, ← (e _).1, inverse_lFactor_induced_eq_prod kit.wdc i A.frob B.frob]
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [← N.euler o, ArtinGaloisProofs.InductionFunctionalEquation.q_over w v (mem_fib.1 hw), ArtinGaloisProofs.InductionFunctionalEquation.natpow_cpow]; simp
  · simp only [(M _).gamma (oη _) (dW _), N.gamma o (dY _), ex, eY, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [← (pr _).1, ← (pr _).2.1, ← (pr _).2.2, ← (e _).1, ← (e _).2.1, ← (e _).2.2, eU, inverse_lFactor_induced_eq_prod kit.wdc i A.frob B.frob,
      inverse_lFactor_induced_eq_prod kit.wdc i' A.frob B.frob, hu φ θ i, o.1]
    ring

end ArtinSoluble.X.D10.InducedFactors
