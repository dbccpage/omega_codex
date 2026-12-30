import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.FrameAtMostPrimes
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Lift.InducedPointsReductions

open Filter Topology Matrix Fintype NumberField MvPolynomial
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Lf
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.UltrafilterModuleSystem Classical
open JetModuleSystems.Vl hiding ex
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S.Kv (le_one)
open JetModuleSystems.S (one deg_map mulCoeffMatrix_map quasiIso_for_most_places)
open MumfordTateTateForms.LU MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx Rc
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ M : ExponentialSizeIndexSets c.b} {e a a₀ q : BoxSides c.b c.V} {v : Win c.F}

variable {y : c.S.X ((ι.mul c.β).mul e.ix)}
theorem uniformlySmall_of_good_cover (G : c.cov.Good e) : PolynomialMatrixSetCondition e fun j => Set.range fun i => c.cov.a j (some i) := uniformlySmall_of_forall_small fun i => G.1 fun j => some (i j)
theorem fam_fix (f : Fam e y) {d : Dat c} (o : d.IsAdmissibleLowDatum e) : c.S.op (d.m ι e) y = y := (fix_le (quasiIso_evalModule_oneKronecker o.2 ι)).2 (le_lin (HT c) (uniformlySmall_of_good_cover f.1) f.2.1
  (Into.span f.2.2 (.of_forall fun j => by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨some i, rfl⟩)) ((θK d).mono fun j z => mem_of_eq_of_mem z (lc_mem _ _ _)))
section
variable {O L V α β ν : Type} [CommRing O] [CommRing L] [Fintype V] [DecidableEq V] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype ν] [DecidableEq ν]
  (f : O →+* L) (t : β → Matrix β β (MvPolynomial V O))
theorem lc_X (ψ : PolynomialModuleStructure V L ν) (u d) : atM ψ (oneKronecker α ((lc (.X u ^ d) 0 t).map (MvPolynomial.map f))) = oneKronecker _ (ψ (.X u ^ d)) := by
  simp only [lc_map, Pi.zero_apply, map_zero, zero_smul, Finset.sum_const_zero, add_zero, map_pow (MvPolynomial.map f), map_X]
  rw [oneKronecker, kronecker_smul, one_kronecker_one, smul_one_eq_diagonal, atM_diag]
theorem lc_01 (e : V → ℕ) (b u d y x) : atM (md O e b) (lc (.X u ^ d) 0 t) y x = 0 ∨ atM (md O e b) (lc (.X u ^ d) 0 t) y x = 1 := by
  rw [show lc (.X u ^ d) 0 t = diagonal fun _ => .X u ^ d by simp [lc, smul_one_eq_diagonal], atM_diag, X_pow_eq_monomial]
  cases b <;> simp only [md, cond, cyclicModule_monomial, kroneckerMap_apply, J_apply, monomial_mul, coeff_monomial, one_apply, mx] <;> split_ifs <;> simp
theorem lc_co (r : β → ℕ) (y x μ) : f ((lc 0 (fun i => (r i : O)) t y x).coeff μ) = ∑ i, r i * f ((t i y x).coeff μ) := by simp [lc, Matrix.sum_apply, coeff_sum]
theorem lc_at (ψ : PolynomialModuleStructure V L ν) (r : β → ℕ) : atM ψ (oneKronecker α ((lc 0 (fun i => (r i : O)) t).map (MvPolynomial.map f))) = ∑ i, r i • atM ψ (oneKronecker α ((t i).map (MvPolynomial.map f))) := by
  rw [lc_map, map_zero, zero_smul, zero_add, oneKronecker_sum_smul]
  refine (map_sum (atL ψ) _ _).trans (Finset.sum_congr rfl fun i _ => ((atL ψ).map_smul _ _).trans ?_)
  rw [map_natCast, Nat.cast_smul_eq_nsmul]; rfl
theorem can_m (m : ℕ) (T : Matrix α α L) : T = m • 1 + T + -(m : L) • 1 := by rw [neg_smul, Nat.cast_smul_eq_nsmul, add_neg_cancel_comm]
end
theorem low_r (r : ∀ j, c.β.ι j → Fin (card (c.β.ι j) * (c.τ j + 1))) : Dat.Low e (false, 0, fun j i => (r j i : ℕ)) := by
  obtain ⟨C, b⟩ := card_le c.β
  refine ⟨C + (C + 1 + 1), ?_⟩
  filter_upwards [b, integralCoordinate_map_eq_and_height c, c.H₀_ge, c.τ_pos] with j b a h t
  refine JetModuleSystems.S.height_mulCoeffMatrix fun y x μ σ => ?_
  have t : (1 : ℝ) ≤ c.τ j := Nat.one_le_cast.2 t
  have t₃ : (c.τ j : ℝ) ^ 3 ≤ c.b.H₀ j ^ 2 := (pow_le_pow_right₀ t (by omega)).trans ((pow_mul _ 2 2).trans_le (pow_le_pow_left₀ (by positivity) h 2))
  refine (congrArg norm (lc_co (σ.comp (algebraMap (𝓞 K) K)) _ _ y x μ)).trans_le ((norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (Real.exp (C * c.b.H₀ j ^ 2) * Real.exp (c.b.H₀ j ^ 2) * Real.exp (c.b.H₀ j ^ 2)) fun i _ => ?_).trans ?_))
  · rw [norm_mul, Complex.norm_natCast]
    refine mul_le_mul ((Nat.cast_le.2 (r j i).2.le).trans ?_) (((a _).2 μ y x σ).trans (Real.exp_le_exp.2 t₃)) (norm_nonneg _) (by positivity)
    push_cast
    exact mul_le_mul b ((Real.add_one_le_exp _).trans (Real.exp_le_exp.2 ((le_self_pow₀ t three_ne_zero).trans t₃))) (by positivity) (by positivity)
  · push_cast; rw [nsmul_eq_mul, add_mul, add_mul, add_mul, one_mul, Real.exp_add, Real.exp_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right b (by positivity)
theorem fix_mod (h : ∀ d : Dat c, d.IsAdmissibleLowDatum e → c.S.op (d.m ι e) y = y) : c.S.Mod e y := mod_of (HT c) fun u d b _ => by
  obtain ⟨m, d', o, z⟩ := Dat.ok (ι := ι) (e := e) (d := (b, fun j => .X u ^ d j, 0)) ⟨0, .of_forall fun j y x σ =>
    (lc_01 (fun i => ai c j (some i)) (e.e j) b u (d j) y x).elim (fun z => (congrArg (fun r : 𝓞 K => ‖σ r‖) z).trans_le (by simp))
      fun z => (congrArg (fun r : 𝓞 K => ‖σ r‖) z).trans_le (by simp)⟩
  exact (((fix_le (quasiIso_evalModule_oneKronecker o.2 ι)).1 (h d' o)).add ((le_one y).smul fun j => -(m j : K))).congr (.of_forall fun j =>
    ((lc_X (ρK K j) (fun i => ai c j (some i)) _ u (d j)).symm.trans (can_m (m j) _)).trans (congrArg (· + _) (z j).symm))
theorem coverCondition_of_fixed (h : ∀ d : Dat c, d.IsAdmissibleLowDatum e → c.S.op (d.m ι e) y = y) : Fa c.S (fun j i => c.cov.a j (some i)) (JetModuleFamily _ e) y := by
  have := UltrafilterModuleSystem.grid (S := c.S) (ι := (ι.mul c.β).mul e.ix) (x := y) (fun j i => atM (JetModuleFamily _ e j) (oneKronecker (ι.ι j) ((ai c j (some i)).map (oK c)))) (N := fun j => card (c.β.ι j) * (c.τ j + 1))
    (fun _ => inferInstance) .one (((tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp c.τ_top)).inv_tendsto_atTop).congr fun j => by
      have := (c.β.pos j).ne'; simp only [Pi.inv_apply, Function.comp, Nat.cast_mul]; field_simp) (fun j => mul_pos card_pos (Nat.succ_pos _)) fun r =>
    let ⟨m, d', o, z⟩ := Dat.ok (ι := ι) (low_r (e := e) r)
    ⟨m, _, fun j => (z j).trans (congrArg _ (lc_at (ρK K j) _ _ _)), quasiIso_evalModule_oneKronecker o.2 ι, (h d' o).trans (op_one' y).symm⟩
  rw [op_one'] at this
  exact this.span ((integralCoordinate_map_eq_and_height c).mono fun j z => by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact Submodule.subset_span ⟨i, congrArg (fun t => atM _ (oneKronecker _ t)) (z _).1⟩)
section
variable {b : Base} {k G : ℕ → Type} [∀ j, Field (k j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b k G} {ι β : ExponentialSizeIndexSets b} {V : Type} [Fintype V] [DecidableEq V]
  {e : BoxSides b V} {θ θ' : PM k V β β} {y : S.X ((ι.mul β).mul e.ix)}
theorem ex_pt {k β : Type} [Field k] [CharZero k] [Fintype β] [DecidableEq β] {T : Matrix β β (MvPolynomial V k)} (n : T.det ≠ 0) :
    ∃ (s : V → k) (φ : Matrix β β k), φ * T.map (aeval s) = 1 := by
  obtain ⟨s, -, z⟩ := gridPointOffZeros_holds k V β T (Finset.univ.sup fun x : β × β × V => (T x.1 x.2.1).degreeOf x.2.2) n fun y y' u =>
    Finset.le_sup (f := fun x : β × β × V => (T x.1 x.2.1).degreeOf x.2.2) (Finset.mem_univ (y, y', u))
  rw [← aeval_eq_eval] at z
  exact ⟨_, _, nonsing_inv_mul _ z.isUnit⟩
theorem quasiIso_jetModule_of_det_ne_zero [∀ j, CharZero (k j)] (l : e.HasLittleODegrees θ) (n : ∀ j, (θ j).det ≠ 0) : S.AsymptoticMatrixCondition (aM (JetModuleFamily k e) θ) := by
  choose s φ z using fun j => ex_pt (n j)
  exact quasiIso_jetModule_of_quasiIso_eval (s := s) l (.left (.refl _) (.of_forall fun j => ⟨φ j, z j⟩))
theorem le_can (p : S.AsymptoticMatrixCondition (jP ι e θ)) (f : S.MatrixCarriesInto (jP ι e θ) y y) (o : S.MatrixCarriesInto (jP ι e fun j => θ' j * θ j) y y) : S.MatrixCarriesInto (jP ι e θ') y y := by
  have z : jP ι e (fun j => θ' j * θ j) = fun j => jP ι e θ' j * jP ι e θ j := funext fun j => (congrArg (atM _) (oneKronecker_mul _ _)).trans (atM_mul _ _ _)
  have := canR (t := jP ι e θ') p .rfl (z ▸ o)
  rwa [(fix_le p).2 f] at this
theorem coverCondition_none_case [∀ j, CharZero (k j)] {A : PolynomialMatrixTupleFamily k V β} (H : Tendsto b.H₀ b.U atTop) (u : PolynomialMatrixSetCondition e fun j => Set.range fun i => A j (some i))
    (a : ∀ᶠ j in (b.U : Filter ℕ), FAlg (A j)) (n : ∀ j x, (A j (some x)).det ≠ 0) (m : S.Mod e y) (f : Fa S (fun j i => A j (some i)) (JetModuleFamily k e) y) :
    IsStableUnderMatrixSets S (fun j => Set.range fun i => atM (JetModuleFamily k e j) (oneKronecker (ι.ι j) (A j i))) y := by
  have x : ∀ j, β.ι j := fun _ => Classical.arbitrary _
  have p : S.AsymptoticMatrixCondition (jP ι e fun j => A j (some (x j))) := quasiIso_evalModule_oneKronecker (quasiIso_jetModule_of_det_ne_zero (u.sm fun j => Submodule.subset_span ⟨x j, rfl⟩) fun j => n j (x j)) ι
  have l := le_lin (c := false) (θ := fun j => A j none * A j (some (x j))) H u m f
    (a.mono fun j a => mem_of_eq_of_mem (a.mul _ _) (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, rfl⟩))))
  rw [show cutOrCyclicModuleFamily k e false = JetModuleFamily k e from rfl] at l
  have o := le_can (θ' := fun j => A j none) p (Into.one f (.of_forall fun j => Submodule.subset_span ⟨_, ⟨x j, rfl⟩, rfl⟩)) l
  refine (Into.union o f).span (.of_forall fun j => ?_)
  rintro _ ⟨_ | i, rfl⟩
  exacts [Submodule.subset_span (.inl rfl), Submodule.subset_span (.inr ⟨_, ⟨i, rfl⟩, rfl⟩)]
end
theorem fix_fam (G : c.cov.Good e) (h : ∀ d : Dat c, d.IsAdmissibleLowDatum e → c.S.op (d.m ι e) y = y) : Fam e y :=
  ⟨G, fix_mod h, coverCondition_none_case (A := c.cov.a) (HT c) (uniformlySmall_of_good_cover G) (((nd c).and (integralCoordinate_map_eq_and_height c)).mono fun j ⟨a, z⟩ => (congrArg FAlg (funext fun i => (z i).1)).mp (a.1.map (oK c)))
    det_ne (fix_mod h) (coverCondition_of_fixed h)⟩
theorem sizeBound_eval_kronecker {L V α β ν : Type} [Field L] [Fintype V] [DecidableEq V] [DecidableEq α] [Fintype ν] [DecidableEq ν] {h : ℝ} {ψ : PolynomialModuleStructure V (𝓞 L) ν}
    {t : Matrix β β (MvPolynomial V (𝓞 L))} (a : HasEntriesOfHouseLe h (atM ψ t)) : HasEntriesOfHouseLe h (atM ψ (oneKronecker α t)) := fun y x σ => by
  by_cases o : y.1.1 = x.1.1
  · simpa [atM, one_apply, o] using a (y.1.2, y.2) (x.1.2, x.2) σ
  · simpa [atM, one_apply, o] using Real.exp_nonneg _
theorem m_mem {d : Dat c} (o : d.IsAdmissibleLowDatum e) (H : ℕ → ℕ) (x) : c.S.op (d.m ι e) x ∈ c.BoundedElements₂ H _ ↔ x ∈ c.BoundedElements₂ H _ := by
  obtain ⟨C, h⟩ := o.1
  have p : c.S.AsymptoticMatrixCondition (d.m ι e) := quasiIso_evalModule_oneKronecker o.2 ι
  rw [Dat.m, ← d.map (e := e) (ρK K) ι] at p ⊢
  exact c.g.toGlobalLocalConeSystem.int_mem _ _ _ (aM (cutOrCyclicModuleFamily _ e d.1) (oneKroneckerPolynomialMatrix ι d.θ)) C (c.heightBound_admissible H) p (h.mono fun j h => sizeBound_of_sq_baseHeight H (sizeBound_eval_kronecker h)) x
theorem m_o₂ {d : Dat c} (o : d.IsAdmissibleLowDatum e) {t : Mat (fun _ => K) ι ι} (p : c.S.AsymptoticMatrixCondition t) (y) : c.S.op (d.m ι e) (o₂ c.S e t y) = o₂ c.S e t (c.S.op (d.m ι e) y) :=
  (op_sq (S := c.S) (qi1 (qi1 p _) _) (quasiIso_evalModule_oneKronecker o.2 ι) (quasiIso_evalModule_oneKronecker o.2 ι) (qi1 (qi1 p _) _) (k_nr t) y).symm
def lowMoveFamily (G : c.cov.Good a₀) (H : ℕ → ℕ) : Mov a₀ H where
  I := {d : Dat c // d.IsAdmissibleLowDatum a₀}
  f d := c.S.op (d.1.m _ a₀)
  iso d := have p := quasiIso_evalModule_oneKronecker d.2.2 (c.Fx.mul (one c.b)); have i := (lw _).op_iso _ p
    ⟨i.1, ⟨fun x => (m_mem d.2 H x).2, (op_inj p).injOn, fun y a => let ⟨x, e⟩ := i.2 y; ⟨x, (m_mem d.2 H x).1 (Set.mem_of_eq_of_mem e a), e⟩⟩, i.2,
      fun r y => ((lw _).rename_operator_comm r _ p y).symm, fun _ y o => m_o₂ d.2 o y⟩
  fix _ := ⟨fun f d => fam_fix f d.2, fun h => fix_fam G fun d o => h ⟨d, o⟩⟩
  red d := by
    obtain ⟨C, h⟩ := d.2.1
    filter_upwards [fq (c := c), Filter.Eventually.filter_mono (most_le (H := 0) 0 (.of_forall fun _ => Nat.zero_le _)) (quasiIso_for_most_places (F := cF K) (θ := aM (cutOrCyclicModuleFamily _ a₀ d.1.1) d.1.θ) (c.heightBound_admissible 0)
      ((congrArg c.S.AsymptoticMatrixCondition (at_map (e := a₀) (ρK K) d.1.1 d.1.θ)).mpr d.2.2 :) (h.mono fun _ => sizeBound_of_sq_baseHeight 0))] with v F p D a q hi y z o
    obtain ⟨⟨s, F⟩, h', G⟩ := And.intro (F D) (hq hi)
    replace p : (NodeModuleSystem v).AsymptoticMatrixCondition (aM (cutOrCyclicModuleFamily _ a₀ d.1.1) (d.1.θ' (ρq v))) := by rw [← at_map]; exact p
    have r := ((c.g.r.hD v).op _ _ (aM (cutOrCyclicModuleFamily _ a₀ d.1.1) (oneKroneckerPolynomialMatrix (c.Fx.mul (one c.b)) d.1.θ)) (by rw [d.1.map]; exact quasiIso_evalModule_oneKronecker p _)).2 y
    rw [d.1.map, d.1.map] at r
    have t := F.tw (c := d.1.1) h' (uq G) (fun j => (d.1.2.1 j).map (ρq v j)) fun j i => ρq v j (d.1.2.2 j i)
    rw [show (fun j => _ • 1 + ∑ i, _ • aq v j (some i)) = d.1.θ' (ρq v) from funext fun j => (d.1.eq _ j).symm] at t
    have w := F.tw_op (y := Cx.ex (NodeModuleSystem v) a₀ (P v) (c.red v y)) h' (uq G) t (quasiIso_evalModule_oneKronecker p _)
    rw [show c.red v (c.S.op (d.1.m _ a₀) y) = _ from r, ex_op p, frobenius_eq_of_finiteFieldLiftData F hi, frobenius_eq_of_finiteFieldLiftData F hi]
    refine (congrArg₂ dist w.2 ((fix_le w.1).2 (F.le_self_scalar_add_sum_pow h' (uq G) (HT c) o.1 (st_iff.1 o).2.1 _ _)).symm).trans (((lw _).op_iso _ w.1).1.dist_eq _ _)

end TranscendenceDegreeOne.E.Lf
