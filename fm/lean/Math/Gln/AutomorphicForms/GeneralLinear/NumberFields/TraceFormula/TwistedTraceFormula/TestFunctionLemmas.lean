import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Composition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.LatticeComparison.TestFunctionLattice
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Normaliser
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ComplexConjugate ENNReal NNReal Pointwise ContDiff Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.TwistedTrace
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.JacquetLanglandsSteinberg hiding Splits
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi SimpleSupercuspidalTypeProps IsPositiveScalarInvariant mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc Splits Eta)
open RamanujanBound.Statement (HasSatake)
open Module (finrank)
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem nu0 (hm : 0 < m) : IwahoriNormaliserMapRules m (∅ : Finset (Pl k)) := s_nu k (iwahori_eisenstein_cosets k) m hm ∅
theorem finiteComponent_realCentral_eq_one (t : ℝ) (v : Pl k) : gv v (realScalarOfLogDet k m t) = 1 := by
  ext a b; simp [gv, realScalarOfLogDet, blockScalarDiagonal, diagonal_apply, one_apply, apply_ite (pv v), ((adelic_analysis_logarithm_statement k).zr _).2.2 v]
theorem mul_realCentral_comm (t : ℝ) (g : G k m) : g * realScalarOfLogDet k m t = realScalarOfLogDet k m t * g := Units.ext (by simp [realScalarOfLogDet, scalarUnit_val_eq_smul_one])
theorem archEmbedding_comm_of_arch_eq_one (x) {κ : G k m} (h : glInfiniteComponent κ = 1) : jE x * κ = κ * jE x :=
  (adelicAnalysis_aux_three_holds k m).ext _ _ (by simp [h]) fun v => by simp [((adelicAnalysis_aux_three_holds k m).jE x).2]
theorem Fn.congr {c : G k m → ℂ} (h : Fn c) {x y : G k m} (e : ∀ v, gv v x = gv v y) : c x = c y := by
  have A := adelicAnalysis_aux_three_holds k m
  have : ∀ x : G k m, c x = c ((jE (glInfiniteComponent x))⁻¹ * x) := fun x => by rw [← h.inf (_ * x) (glInfiniteComponent x) (by simp [(A.jE _).1]), mul_inv_cancel_left]
  rw [this x, this y]
  exact congrArg c (A.ext _ _ (by simp [(A.jE _).1]) fun v => by simp [(A.jE _).2, e])
theorem Fn.conj {c : G k m → ℂ} (h : Fn c) : Fn (conj c) :=
  ⟨fun y g e => congrArg star (h.inf y g e), h.lev.imp fun _ h => ⟨h.1, fun κ a y => (h.2 κ a y).imp (congrArg star) (congrArg star)⟩,
    h.cpt.imp fun _ h => ⟨h.1, fun y a b => h.2 y a fun e => b (star_eq_zero.2 e)⟩⟩
theorem IsContDiffCompactSupport.le {N : ℕ} {f : GL (Fin m) (EE k) → ℂ} (h : IsContDiffCompactSupport ∞ f) : IsContDiffCompactSupport N f := ⟨h.1, h.2.imp fun _ h => ⟨h.1.of_le (mod_cast le_top), h.2⟩⟩
theorem IsContDiffCompactSupport.cont {N} {f : GL (Fin m) (EE k) → ℂ} (h : IsContDiffCompactSupport N f) : Continuous f :=
  let ⟨_, a, b⟩ := h.2; (a.continuous.comp Units.continuous_val).congr fun g => (b g).symm
theorem near_inf {M} {κ : G k m} (h : Near Set.univ 0 M κ) : glInfiniteComponent κ = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))

theorem exists_j (hm : 0 < m) : ∃ j : GL (Fin m) k × Multiplicative ℤ →* G k m, IsLatticeEmbedding j :=
  ⟨.mk' (fun p => rat p.1 * realScalarOfLogDet k m p.2.toAdd) fun p r => by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, map_mul, (nu0 hm).zz.2.1]
    exact (Commute.mul_mul_mul_comm (mul_realCentral_comm _ _) ..), fun _ _ => rfl⟩

theorem ne_zero_of_average_testFunction_ne_zero {f} {c : G k m → ℂ} (h : Fn c) {y} (e : av (tf f (conj c)) y ≠ 0) : c y ≠ 0 := fun z => e (by
  simp [av, tf, fun t => h.congr (x := y * realScalarOfLogDet k m t) (y := y) fun v => by simp [finiteComponent_realCentral_eq_one], z])

theorem bounded_and_equivariant_of_hasKernelTypes {j} (hj : IsLatticeEmbedding j) (hm : 0 < m) {W} {c : G k m → ℂ} (C : Chr W c) {f} (ct : Continuous (tf f (conj c)) ∧ HasCompactSupport (tf f (conj c)))
    (s : HasCompactSupport (av (tf f (conj c)))) {w} (wa : Auto j w) (h : HasKernelTypes j (av (tf f (conj c))) w) : IsBoundedInvariantOfLevel w ∧ ∀ κ ∈ W, glInfiniteComponent κ = 1 → ∀ g, w (g * κ) = c κ * w g := by
  have N := nu0 (k := k) hm
  have z0 : realScalarOfLogDet k m 0 = 1 := by simpa using N.zz.2.1 0 0
  have ty : ∀ κ ∈ W, glInfiniteComponent κ = 1 → ∀ g, w (g * κ) = c κ * w g := fun κ hκ i => h κ _ fun x y => by
    rw [JacquetLanglandsSteinberg.ker, JacquetLanglandsSteinberg.ker, ← tsum_mul_left]
    refine tsum_congr fun γ => ?_
    rw [← map_mul, av, av, ← integral_const_mul]
    refine congrArg _ (integral_congr_ae (.of_forall fun t => ?_))
    have := ((C.mul κ hκ).2 ((x * κ)⁻¹ * j γ * y * realScalarOfLogDet k m t)).1
    simp only [_root_.mul_inv_rev, mul_assoc, mul_inv_cancel_left] at this
    simp only [tf, Pi.conj_apply, _root_.mul_inv_rev, mul_assoc, this, map_mul glInfiniteComponent κ⁻¹, map_inv, i, inv_one, one_mul, map_mul conj]
    rw [mul_left_comm (c κ), ← mul_assoc (c κ), Complex.mul_conj', (C.mul κ hκ).1]; simp
  obtain ⟨M, hM, lv⟩ := C.fn.lev
  have c1 : c 1 = 1 := mul_left_cancel₀ (norm_ne_zero_iff.1 ((C.mul 1 W.one_mem).1.trans_ne one_ne_zero)) (by simpa using ((C.mul 1 W.one_mem).2 1).1.symm)
  refine ⟨⟨wa.1, wa.2.1, fun γ g _ => by simpa [hj γ, z0] using wa.2.2 (γ, 1) g, fun t g => ?_, M, hM, fun κ g hκ => ?_⟩, ty⟩
  · rw [(N.zz.2.2.2 _ g).eq]
    refine (h _ 1 (fun x y => ?_) g).trans (one_mul _)
    rw [← hj.zi hm N ct.1 ct.2 s (by simp [av]) _ t, map_one, one_mul, JacquetLanglandsSteinberg.ker, JacquetLanglandsSteinberg.ker]
    simp only [_root_.mul_inv_rev, ← mul_assoc, ← (N.zz.2.2.2 (zr k t) _).eq, (N.zz.2.2.2 (zr k t) _).mul_inv_cancel]
  · have e : c κ = 1 := by rw [← c1, ← (lv κ hκ 1).1, mul_one]
    rw [ty κ (C.mem κ (e ▸ one_ne_zero)) (near_inf hκ), e, one_mul]

theorem conv [MeasurableSpace (GL (Fin m) (EE k))] {ν : Measure (GL (Fin m) (EE k))} {W : Subgroup (G k m)} {c F : G k m → ℂ}
    (H : ∀ f (w : G k m → ℂ), Continuous f → Continuous w → (∀ κ ∈ W, glInfiniteComponent κ = 1 → ∀ x, w (jE x * κ) = c κ * w (jE x)) →
      ∫ y, tf f (conj c) y * w y ∂Measure.haar = ∫ x, f x * w (jE x) ∂ν) (hF : Fn F) (e : ∀ κ ∈ W, ∀ t, F (κ * t) = c κ * F t) {h l} (ch : Continuous h)
    (cl : Continuous (tf l (conj F))) (t) : ∫ g, tf h (conj c) g * conj (tf l (conj F) (g * t)) ∂Measure.haar = (∫ g, h g * conj (l (g * glInfiniteComponent t)) ∂ν) * F t := by
  have A := adelicAnalysis_aux_three_holds k m
  rw [H h (fun g => conj (tf l (conj F) (g * t))) ch (Complex.continuous_conj.comp (cl.comp (continuous_mul_const t))) fun κ hκ i x => by
    simp only [tf, archEmbedding_comm_of_arch_eq_one x i, mul_assoc, Pi.conj_apply, e κ hκ, map_mul, i, one_mul, Complex.conj_conj]; ring, ← integral_mul_const]
  simp [tf, (A.jE _).1, fun x => hF.congr (x := jE x * t) (y := t) fun v => by simp [(A.jE _).2], mul_assoc]

end GeneralLinearForms.TwistedTrace
