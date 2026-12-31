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

theorem fr_int {k S ν ν' : Type} [CommRing k] [CommRing S] [Fintype ν] [DecidableEq ν] [Fintype ν'] [DecidableEq ν'] {ψ : S →+* Matrix ν ν k} {ψ' : S →+* Matrix ν' ν' k}
    {i : Matrix ν' ν k} {N : ℕ} (h : ∀ f, i * ψ f = ψ' f ^ N * i) {f Y} (o : Commute (ψ' f) Y) (m) : ψ' f ^ N * (Y * ψ' m ^ N) * i = Y * i * (ψ f * ψ m) := by
  rw [← map_mul, Matrix.mul_assoc Y, h, map_mul, ((Commute.all f m).map ψ').mul_pow, ← mul_assoc, (o.pow_left N).eq, mul_assoc Y, Matrix.mul_assoc Y]
variable {s} (F : FiniteFieldLiftData (NodeModuleSystem v) (aq v) (nq v) s)
include F
theorem lift_mod {𝒜 ψ} {w : Mat _ ν μ} (G : c.cov.Good e) (I : IsInducedFromFullModule (NodeModuleSystem v) (ρq v) e ψ w) : IsQuasiIsomorphism₂ (cy e ψ ι w) ∧ ∀ y z, St (ι := ι) (NodeModuleSystem v) (ρq v) e 𝒜 y →
    z = (NodeModuleSystem v).op (cy e ψ ι w) ((NodeModuleSystem v).cp 1 y) →
    (NodeModuleSystem v).Into (RenamingMatrixPairSets.of (ι := ι.mul ν) (κ := ι.mul ν) fun j => {t | ∃ a ∈ 𝒜 j, ∃ s, (∀ f, Commute s (ψ j f)) ∧ t = a ⊗ₖ s}) z z := by
  obtain ⟨m, ν₀, ψ₀, w₀, i, E, E', p, p', p₀, r⟩ := I
  obtain ⟨Y, hY⟩ := ex_Y m
  have x : ∀ j u, ap (ψ j) (c.cov.y j (.X u)) = Y j (.X u) := fun j u => by rw [MvPolynomial.X, MvPolynomial.X, (Y_mon hY j _).1, (Y_mon hY j _).2, ap_eq]
  have := mod_gen (ι := ι) (𝒜 := 𝒜) (F := fun j x => ψ j (fS j x)) (Y := Y) (w := w) (i := i) (h := fun j => ψ j (hS c j)) (f := fun j i => aq v j (some i)) (HT c) p p' p₀
    ((uq G).sm fun _ => Submodule.subset_span ⟨none, rfl⟩) (F.q₀ (uq G) ι) (fun ε o => (uq G ε o).mono fun _ a _ ⟨_, e⟩ => a _ ⟨_, e⟩) ((r.and (nd c)).mono fun j ⟨r, z⟩ =>
      ⟨r.1, fun y x => by rw [r.2.1, ← ap_eq], fun p => ⟨int_X (fun u => x j u ▸ (r.2.2.2 u).1) p, (int_X (ψ' := T0 (c.β.ι j) (ψ₀ j)) (fun u => by rw [amplifiedModule_eq_kronecker, ← x]; exact (r.2.2.2 u).2) p).trans (by rw [amplifiedModule_eq_kronecker])⟩,
        fun _ => r.2.2.1 _, fun d x => by rw [← map_mul, ← map_mul, mul_right_comm]; exact rel hY (z.2.2.1 (some d) x),
        fun x => by rw [← map_mul]; exact rel hY ((congrArg (· * _) (mul_one _).symm).trans (z.2.2.1 none x))⟩)
  rw [cyclicModule_eq_comp hY]
  refine ⟨this.1, fun y _ h e => e ▸ Into.span (this.2 y h.1 (st_iff.1 h).2.1 h.2.2) (.of_forall fun j _ ⟨a, m, s, o, e⟩ => Submodule.subset_span ⟨a, m, s, ⟨fun _ => o _, fun p => ?_⟩, e⟩)⟩
  obtain ⟨p, rfl⟩ := ρ_surj j p; exact hY j p ▸ o _
theorem lift_val (h : IsPowerMultipleOfSide v a a₀ q) {ν' : ExponentialSizeIndexSets c.b} {ψ ψ'} {w : Mat _ ν μ} {i : Mat _ ν' ν} {t : Mat _ (ι.mul ν') ((ι.mul ν).mul q.ix)} (m : MoO (ρq v) ψ) (m' : MoO (ρq v) ψ')
    (r : ∀ᶠ j in c.UU, (∀ f, i j * ψ j f = ψ' j f ^ qK v j * i j) ∧ ∀ y x, t j y x =
      if y.1 = x.1.1 then (ap (ψ' j) (c.cov.y j (.monomial (mon x.2) 1)) * i j) y.2 x.1.2 else 0) (p : IsQuasiIsomorphism₂ t) (p' : IsQuasiIsomorphism₂ (cy a₀ ψ ι w)) :
    IsQuasiIsomorphism₂ (cy a ψ' ι fun j => i j * w j) ∧ ∀ y, (NodeModuleSystem v).op (cy a ψ' ι fun j => i j * w j) ((NodeModuleSystem v).cp 1 (frobeniusPowerSum v a a₀ q y)) =
      (NodeModuleSystem v).op t ((NodeModuleSystem v).cp 1 ((NodeModuleSystem v).op (cy a₀ ψ ι w) ((NodeModuleSystem v).cp 1 y))) := by
  obtain ⟨Y, hY⟩ := ex_Y m
  obtain ⟨Y', hY'⟩ := ex_Y m'
  simp only [frobenius_eq_of_finiteFieldLiftData F h]
  obtain ⟨h, G⟩ := hq h
  rw [cyclicModule_eq_comp hY] at p' ⊢
  rw [cyclicModule_eq_comp hY']
  refine val_gen (S := NodeModuleSystem v) (h := fun j => ψ j (hS c j)) (h' := fun j => ψ' j (hS c j)) (n := nq v) h.tm ((uq G).sm fun _ => Submodule.subset_span ⟨none, rfl⟩) (h.sm (uq G)).1
    (h.sm (uq G)).2.1 (F.q₀ (uq G) ι) (F.q₁ h (uq G) ι) (F.q₂ h (uq G) ι) p p' ((r.and ((nd c).and h)).mono fun j ⟨r, z, h⟩ => ⟨fun x => ?_, fun x => ?_, fun x => ?_, ?_, fun o => ?_, fun x o u => ?_⟩)
  · rw [← map_mul]; exact rel hY ((congrArg (· * _) (mul_one _).symm).trans (z.2.2.1 none x))
  · rw [← map_pow, ← map_mul, t₁, aq, ← Matrix.map_pow]; exact rel hY' (z.2.2.2 _ x).1
  · rw [← map_pow, ← map_pow, ← map_mul, t₂, show fP (aq v j) _ = _ from (powerMatrix_map _ _).symm]; exact rel hY' (z.2.2.2 _ x).2
  · ext y x; rw [r.2, (Y_mon hY' j _).2, ap_eq, ← (Y_mon hY' j _).1]; rfl
  · rw [← pow_succ', exponent_add_one_eq_modulus, Matrix.mul_assoc, r.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ((Y_comm hY' j _ o).pow_left _).eq]
  · rw [show Vl.ex _ (q.e j) (monomial u 1) = monomial u (1 : (v j).k) ^ (nq v j + 1) by
      rw [expand_monomial_one, monomial_pow, one_pow]; exact congrArg (monomial · _) (Finsupp.ext fun d => congrArg (· * u d) (h d).1), map_mul (Y' j), map_pow (Y' j), (Y_mon hY j _).1, (Y_mon hY' j _).1]
    exact fr_int (fun f => (r.1 f).trans (congrArg (ψ' j f ^ · * i j) (exponent_add_one_eq_modulus j).symm)) (Y_comm hY' j _ o) _
theorem lift (h : IsPowerMultipleOfSide v a a₀ q) : Lift v a a₀ q := by
  obtain ⟨h', G⟩ := hq h
  have u := uq (v := v) G
  refine ⟨fun ι => ⟨?_, fun r y => ?_, fun κ t y p => ?_, fun 𝒜 y o => ?_⟩, fun M y m => ?_, fun e G => ⟨fun M y m => ?_, fun M Γ y => red_st Γ⟩,
    fun _ _ _ _ _ _ _ => lift_mod F, fun _ _ _ _ _ _ _ _ _ => lift_val F h⟩
  · rw [funext (frobenius_eq_of_finiteFieldLiftData F h)]
    exact (leftQuotient_iso (F.q₁ h' u ι) (F.q₂ h' u ι)).comp (((lw _).op_iso _ (admissible_boxLiftMatrix h'.tm)).1.comp ((lw _).cp_iso 1))
  · rw [frobenius_eq_of_finiteFieldLiftData F h, frobenius_eq_of_finiteFieldLiftData F h, Ph, Fr, ← renaming_copy_lift, ← (lw _).rename_operator_comm _ _ (admissible_boxLiftMatrix h'.tm), gate_rename (F.q₁ h' u ι) (F.q₂ h' u ι)]
  · rw [frobenius_eq_of_finiteFieldLiftData F h, frobenius_eq_of_finiteFieldLiftData F h]; exact F.finiteFieldLift_op_kronecker_one h' u p
  · rw [frobenius_eq_of_finiteFieldLiftData F h]; exact st_iff.2 ⟨F.finiteFieldLift_isModule h' u (HT c) o.1, F.finiteFieldLift_coverCondition h' u (HT c) o.1 (st_iff.1 o).2.1, F.finiteFieldLift_preserves_kept h' u o.2.2⟩
  · rw [frobenius_eq_of_finiteFieldLiftData F h, widen_eq₂, widen_eq₂, F.finiteFieldLift_widen h' u (HT c) (isModule_inducedPoint m), wz, fr_k1 h'.tm quasiIso_swap, boxLift_widen_comm h'.tm]
  · rw [widen_eq₂]
    exact st_iff.2 ⟨modular_copies (HT c) (isModule_inducedPoint m) _, coverCondition_iff_forall_le.2 fun _ => le_copies_of_modular (HT c) (isModule_inducedPoint m) _,
      Into.span (le_one _) (.of_forall fun j _ ⟨_, m, e⟩ => Submodule.subset_span (by rw [e, m]; simp))⟩

end TranscendenceDegreeOne.E.Lf
