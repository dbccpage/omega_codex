import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.GeneralisedEigenfunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.CuspidalData
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.IteratedConstantTerms
open NumberField ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs MeasureTheory MulAction
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.X.A12.CapelliOperator
section gen
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {U : Subgroup G}
  (ho : IsOpen (U : Set G)) (hc : IsCompact (U : Set G))
include ho hc
theorem orb_fin (x : G ⧸ U) : (orbit U x).Finite := by
  have := QuotientGroup.discreteTopology ho
  have : CompactSpace U := isCompact_iff_compactSpace.1 hc
  exact (isCompact_range (f := fun u : U => u.1 • x) (continuous_subtype_val.smul continuous_const)).finite_of_discrete
theorem eig_loc (lam : G → ℂ) {f : G → ℂ} (inv : ∀ u ∈ U, ∀ g, f (g * u) = f g)
    (hf : f ∈ Submodule.span ℂ {ψ | ∃ φ : G → ℂ, (∀ u ∈ U, ∀ g, φ (g * u) = φ g) ∧
      (∀ (y : G) g, ∑ᶠ c ∈ orbit U (y : G ⧸ U), φ (g * c.out) = lam y * φ g) ∧ ∃ h, ψ = fun g => φ (g * h)}) (y g : G) :
    ∑ᶠ c ∈ orbit U (y : G ⧸ U), f (g * c.out) = lam y * f g := by
  have := QuotientGroup.discreteTopology ho
  have : CompactSpace U := isCompact_iff_compactSpace.1 hc
  borelize ↥U
  let μ : Measure U := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have int {F : U → ℂ} (c : Continuous F) : Integrable F μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [finsum_mem_eq_finite_toFinset_sum _ (orb_fin ho hc _)] at hf ⊢
  suffices h : Continuous f ∧ ∃ A : G → ℂ, (∀ g, ∫ u : U, f (g * u.1⁻¹) ∂μ = A g) ∧
      ∑ c ∈ (orb_fin ho hc y).toFinset, A (g * c.out) = lam y * A g by
    obtain ⟨-, A, h1, h2⟩ := h
    simpa [← h1, inv] using h2
  clear inv
  induction hf using Submodule.span_induction with
  | zero => exact ⟨continuous_const, 0, by simp, by simp⟩
  | add _ _ _ _ h h' =>
    obtain ⟨c, A, a1, a2⟩ := h; obtain ⟨c', B, b1, b2⟩ := h'
    refine ⟨c.add c', A + B, fun g => ?_, by simp only [Pi.add_apply, Finset.sum_add_distrib, a2, b2, mul_add]⟩
    simp only [Pi.add_apply, ← a1, ← b1]
    exact integral_add (int (by fun_prop)) (int (by fun_prop))
  | smul z _ _ h =>
    obtain ⟨c, A, a1, a2⟩ := h
    exact ⟨c.const_smul z, z • A, fun g => by simp [integral_const_mul, a1], by simp [← Finset.mul_sum, a2, mul_left_comm]⟩
  | mem _ h =>
    obtain ⟨φ, inv, eig, h, rfl⟩ := h
    have out (a b : G) : φ (a * (b : G ⧸ U).out) = φ (a * b) := by
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U b
      rw [hu, ← mul_assoc, inv _ u.2]
    have c : Continuous φ := ((continuous_of_discreteTopology (f := fun x : G ⧸ U => φ x.out)).comp
      QuotientGroup.continuous_mk).congr fun b => by simpa using out 1 b
    have n : ((orb_fin ho hc h).toFinset.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨h, by simp⟩)
    refine ⟨by fun_prop, fun g => lam h / (orb_fin ho hc h).toFinset.card * φ g, fun g => ?_, by
      simp only [← Finset.mul_sum, eig]; ring⟩
    have e : ∫ u : U, ∑ c ∈ (orb_fin ho hc h).toFinset, φ (g * u.1⁻¹ * c.out) ∂μ = lam h * φ g := by simp [eig, inv]
    rw [integral_finsetSum _ fun _ _ => int (by fun_prop), Finset.sum_eq_card_nsmul (b := ∫ u : U, φ (g * u.1⁻¹ * h) ∂μ),
      nsmul_eq_mul] at e
    · beta_reduce; rw [div_mul_eq_mul_div, ← e, mul_div_cancel_left₀ _ n]
    · intro c hc
      obtain ⟨w, rfl⟩ := (Set.Finite.mem_toFinset _).1 hc
      rw [← integral_mul_left_eq_self _ w]
      congr 1; funext u
      refine (out _ (w.1 * h)).trans ?_
      simp [mul_assoc]
end gen
open UnitaryConverseTheorem
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (RamanujanSelberg.Pl K)} {t : RamanujanSelberg.Pl K → Fin n → ℂ}
  {V : Submodule ℂ (GLAdeles K n → ℂ)} {f : GLAdeles K n → ℂ}
theorem isOpen_integralPoints (v : RamanujanSelberg.Pl K) : IsOpen (RamanujanSelberg.KO v n : Set (GL (Fin n) (v.adicCompletion K))) := (RamanujanSelberg.hkL K n v).2.1
theorem isCompact_integralPoints (v : RamanujanSelberg.Pl K) : IsCompact (RamanujanSelberg.KO v n : Set (GL (Fin n) (v.adicCompletion K))) := by
  rw [(RamanujanSelberg.hkL K n v).1]; apply SymplecticTransfer.integralGLSubgroup_compact
theorem eigenfunction_of_mem_of_spherical (hV : IsModerateGrowthHeckeModule S t V) (hf : f ∈ V) (inv : ∀ v ∉ S, ∀ x ∈ RamanujanSelberg.KO v n, ∀ g, f (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) = f g) : EigU S t f := by
  refine fun v hv => ⟨inv v hv, fun y a => ?_⟩
  have := eig_loc (isOpen_integralPoints v) (isCompact_integralPoints v) (sphericalHeckeEigenvalue₂ v (t v)) (f := fun g => f (a * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g))
    (fun u hu g => by simp only [map_mul, ← mul_assoc, inv v hv u hu]) ?_ y 1
  · simpa only [one_mul, map_one, mul_one] using this
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
    (LinearMap.funLeft ℂ ℂ fun g => a * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) (hV.2.2 hf))
  rintro _ ⟨_, ⟨φ, -, hφ, h, rfl⟩, rfl⟩
  obtain ⟨w, x, hw, rfl⟩ : ∃ w x, LocalHarmonicAnalysis.NumberFieldFlath.cA v w = 1 ∧ h = w * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x :=
    ⟨h * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v (LocalHarmonicAnalysis.NumberFieldFlath.cA v h))⁻¹, _, by rw [map_mul, map_inv, LocalHarmonicAnalysis.NumberFieldFlath.cA_jF_eq_self, mul_inv_cancel], (inv_mul_cancel_right _ _).symm⟩
  refine ⟨fun g => φ (a * w * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g), fun u hu g => ?_, fun y g => ?_, x, funext fun g => ?_⟩
  · simp only [map_mul, ← mul_assoc, (hφ v hv).1 u hu]
  · simp only [map_mul, ← mul_assoc]; exact (hφ v hv).2 y _
  · change φ (a * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g * (w * _)) = φ _
    rw [mul_assoc, ← mul_assoc _ w, ← UnitaryConverseTheorem.B.mul_localEmbedding_comm_of_component_eq_one hw]; simp only [map_mul, mul_assoc]
theorem eigenfunction_map (T : (GLAdeles K n → ℂ) →ₗ[ℂ] GLAdeles K n → ℂ) (hT : ∀ g a, T (SymplecticTransfer.rt g f) a = T f (a * g)) (h : EigU S t f) :
    EigU S t (T f) := by
  refine fun v hv => ⟨fun x hx g => ?_, fun y g => ?_⟩
  · rw [← hT, show SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x) f = f from funext ((h v hv).1 x hx)]
  have e := (h v hv).2 y
  have fin := orb_fin (isOpen_integralPoints v) (isCompact_integralPoints v) (QuotientGroup.mk y)
  simp only [finsum_mem_eq_finite_toFinset_sum _ fin] at e ⊢
  have : ∑ c ∈ fin.toFinset, SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v c.out) f = sphericalHeckeEigenvalue₂ v (t v) y • f := funext fun g => (Finset.sum_apply _ _ _).trans (e g)
  simpa only [map_sum, map_smul, Finset.sum_apply, hT, Pi.smul_apply, smul_eq_mul] using congrArg (T · g) this
theorem exists_module_span_eigenfunctions (hV : IsModerateGrowthHeckeModule S t V) {ι : Type} (F : ι → GLAdeles K n → ℂ) (m : ∀ i, F i ∈ V) (e : ∀ i, EigU S t (F i)) (ne : ∃ i, F i ≠ 0) :
    ∃ W, IsModerateGrowthHeckeModule S t W ∧ (∀ i, F i ∈ W) ∧ ∀ {l : UnitaryConverseTheorem.Lev n} (B : SymplecticTransfer.URep (L1 K l)) H, IsEquivariantMapToSections W B H → ∃ i, H (F i) ≠ 0 := by
  let W := Submodule.span ℂ {ψ | ∃ i g, ψ = SymplecticTransfer.rt g (F i)}
  have mW i : F i ∈ W := Submodule.subset_span ⟨i, 1, funext fun a => congrArg (F i) (mul_one a).symm⟩
  have le {P : Submodule ℂ (GLAdeles K n → ℂ)} (h : ∀ i g, SymplecticTransfer.rt g (F i) ∈ P) : W ≤ P :=
    Submodule.span_le.2 (by rintro _ ⟨i, g, rfl⟩; exact h i g)
  have WV : W ≤ V := le fun i => (hV.2.1 _ (m i)).2.2
  refine ⟨W, ⟨(Submodule.ne_bot_iff _).2 (ne.elim fun i h => ⟨_, mW i, h⟩), fun φ h => ⟨(hV.2.1 _ (WV h)).1, (hV.2.1 _ (WV h)).2.1, fun g => ?_⟩,
    le fun i g => Submodule.subset_span ⟨_, mW i, e i, g, rfl⟩⟩, mW, fun B H hH => ?_⟩
  · exact le (P := W.comap (LinearMap.funLeft ℂ ℂ (· * g)))
      (fun i x => Submodule.subset_span ⟨i, g * x, funext fun a => congrArg (F i) (mul_assoc a g x)⟩) h
  · by_contra! z
    obtain ⟨φ, h, n⟩ := hH.1
    exact n (le (P := LinearMap.ker H) (fun i g => by rw [LinearMap.mem_ker, (hH.2 _ (mW i)).2.2.1, z]; rfl) h)
end
theorem exists_induced_of_exponent {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {l : UnitaryConverseTheorem.Lev n} {ρ : ∀ i, AutomorphicRepresentationsGL.Cusp K (Fin (l.m i))} {R : LeviCuspRealisation l ρ}
    {Φ : GLAdeles K n → R.B.E} (c : Continuous Φ) (ne : Φ ≠ 0) (eqv : ∀ y p a, HasLeviComponent₂ l y p → Φ (p * a) = R.B.ρ y (Φ a)) {s : Fin l.β.r → ℂ}
    (h : ∀ x g, Φ (UnitaryConverseTheorem.B.SplitCentreHom K l (.ofAdd x) * g) = Complex.exp (∑ i, s i * x i) • Φ g) : ∃ z, TwistedTraceFormula.S.IsInducedRepresentationElement l z R Φ := by
  refine ⟨fun i => s i / ((Module.finrank ℚ K : ℂ) * l.m i) - TwistedTraceFormula.S.halfModulusExponent₃ l i, c, Function.ne_iff.1 ne, eqv, fun t p a hp => ?_⟩
  have hq := TwistedTraceFormula.S.LeviCongruenceConjugation.isArchimedeanSplitCentral_AL (K := K) l t
  obtain rfl : p = UnitaryConverseTheorem.B.SplitCentreHom K l (.ofAdd t) := Prod.ext (Prod.ext
    (funext fun w => Units.ext (Matrix.ext fun a b => (hp.1 w a b).trans (hq.1 w a b).symm))
    (funext fun w => Units.ext (Matrix.ext fun a b => (hp.2.1 w a b).trans (hq.2.1 w a b).symm))) (hp.2.2.trans hq.2.2.symm)
  rw [h, TwistedTraceFormula.S.eA]
  congr 3; funext i
  rw [sub_add_cancel, mul_div_cancel₀]
  exact mul_ne_zero (Nat.cast_ne_zero.2 Module.finrank_pos.ne') (Nat.cast_ne_zero.2 (TwistedTraceFormula.S.ProjectionCommutation.m_pos l i).ne')
end ArtinSoluble.X.A12.CapelliOperator
