import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.BorelJacquet.BoundedCuspidalFunctions
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology Matrix.Norms.Operator Classical GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.BorelJacquet
open GeneralLinearForms.MultOne (IsInvariant CuspRep)
open GeneralLinearForms.Spectrum (IsUnitary Central IsCell Reps m1 sc IsContinuousCompactSupport₄ rightConvolution₆ IsSubrep space)
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous IsCuspidalFunction₂ Lev Near AdeleTopologyProperties IsSmoothVector₃ gv lnd jE glInfiniteComponent)
open GeneralLinearForms.ConverseTheoremPreliminaries (cv)
open GeneralLinearForms.GodementJacquet (HasModerateGrowthOfOrder IsRapidlyDecreasingOnBands)
open GeneralLinearForms.KernelsHeckeCharacters (Ker)
open GeneralLinearForms.Main.Top
attribute [local instance 100] LieRing.ofAssociativeRing
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {η : (Ad k)ˣ →* ℂ} {r : ℕ} {e : Fin r → Lie k n} {μ : Measure (G k n ⧸ RationalTimesCentre k n)}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {U : G k n →* H ≃ₗᵢ[ℂ] H} {J : (G k n → ℂ) →ₗ[ℂ] H}

namespace BorelJacquetSmoothVectors
section
open GeneralLinearForms.Proofs₂.SmoothVectorOrbitMap (orb orb_unit orb_one nh)
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {π : Aˣ →* (V →L[ℂ] V)}
theorem der {v : V} (h : Proofs₂.SmoothVectorOrbitMap.IsSmoothVector₂ π v) (X : A) (u : ℝ → Aˣ) (hu : ∀ t, (u t).val = NormedSpace.exp (t • X)) :
    ∃ v', Proofs₂.SmoothVectorOrbitMap.IsSmoothVector₂ π v' ∧ HasDerivAt (fun t : ℝ => π (u t) v) v' 0 := by
  have := FiniteDimensional.complete ℝ A
  obtain ⟨L, d, s⟩ := h.lift
  refine ⟨L X, fun r => ((s r).snd.clm_apply ((contDiffAt_id.mul (contDiffAt_const (c := X))).mul
    (contDiffAt_ringInverse ℝ (1 : Aˣ)))).congr_of_eventuallyEq ((nh (1 : Aˣ)).mono ?_), ?_⟩
  · rintro _ ⟨g, rfl⟩
    simp only [orb_unit, Ring.inverse_unit]
    show π g (L X) = π g (L (↑g⁻¹ * (g * X * ↑g⁻¹) * g))
    simp [mul_assoc]
  · have d : HasFDerivAt (orb π v) L (NormedSpace.exp ((0 : ℝ) • X)) := by rw [zero_smul, NormedSpace.exp_zero]; exact d
    simp only [← orb_unit, hu]
    simpa [Function.comp_def] using d.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const X (0 : ℝ))
variable (π) in
def smoothVectorSubmodule : Submodule ℂ V where
  carrier := {v | Proofs₂.SmoothVectorOrbitMap.IsSmoothVector₂ π v}
  add_mem' {p q} hp hq r := ((hp r).add (hq r)).congr_of_eventuallyEq (.of_forall fun m => by
    simp only [orb]; split_ifs <;> simp)
  zero_mem' r := (contDiffAt_const (c := 0)).congr_of_eventuallyEq (.of_forall fun m => by simp [orb])
  smul_mem' c p hp r := ((hp r).const_smul c).congr_of_eventuallyEq (.of_forall fun m => by
    simp only [orb]; split_ifs <;> simp)
end
open GeneralLinearForms.Proofs₂.NearIdentityTestVectors (smooth_iff_orbit_smooth pE RtH)
theorem smooth {w : AdelicBoundedContinuous k n} (h : IsSmoothVector₃ w) : IsSmooth w := fun g =>
  ⟨fun x => RankinSelbergDefinitions.orb w x g, ((BoundedContinuousFunction.evalCLM ℝ g).contDiff.comp_contDiffOn h :), fun x =>
    (congrArg (fun u : AdelicBoundedContinuous k n => u g) (Proofs₂.SmoothVectorOrbitMap.orb_unit (pE k n) w x)).symm⟩
theorem smoothVector_rightTranslate₂ {w : AdelicBoundedContinuous k n} (h : IsSmoothVector₃ w) (y : G k n) : IsSmoothVector₃ (RankinSelbergDefinitions.RightTranslationOperator₂ y w) := by
  have C := adelicAnalysis_aux_three_holds k n
  have T := smooth_vectors_aux_one k n
  have i : glInfiniteComponent (y * (jE (glInfiniteComponent y))⁻¹) = 1 := by rw [map_mul, map_inv, (C.jE _).1, mul_inv_cancel]
  have := (T.sm (RankinSelbergDefinitions.RightTranslationOperator₂ (y * (jE (glInfiniteComponent y))⁻¹)) _ (fun x => by rw [← T.mul.2, ← T.mul.2, Proofs₂.SmoothVectorInvariantSpace.comm2 C i])
    (smooth_iff_orbit_smooth.2 ((smooth_iff_orbit_smooth.1 h).tr (glInfiniteComponent y)))).1
  convert this using 1
  ext g
  exact congrArg w (show g * y = g * (y * (jE (glInfiniteComponent y))⁻¹) * jE (glInfiniteComponent y) by group)
theorem cuspidal_central_rightTranslate {w : AdelicBoundedContinuous k n} (c : IsCuspidalFunction₂ w) (z : Central η w) (y : G k n) : IsCuspidalFunction₂ (RankinSelbergDefinitions.RightTranslationOperator₂ y w) ∧ Central η (RankinSelbergDefinitions.RightTranslationOperator₂ y w) := by
  have e : ∀ g, RankinSelbergDefinitions.RightTranslationOperator₂ y w g = w (g * y) := fun g => rfl
  exact ⟨⟨fun γ g hγ => by rw [e, e, mul_assoc, c.1 γ _ hγ], fun i hi hi' g => by
    simp only [e, mul_assoc]; exact c.2 i hi hi' _⟩, fun x g => by rw [e, e, mul_assoc, z]⟩
theorem der' {w : AdelicBoundedContinuous k n} (h : IsSmoothVector₃ w) (X : Lie k n) :
    ∃ w' : AdelicBoundedContinuous k n, IsSmoothVector₃ w' ∧ ⇑w' = D X w ∧ HasDerivAt (fun t : ℝ => RankinSelbergDefinitions.RightTranslationOperator₂ (ex (t • X)) w) w' 0 := by
  obtain ⟨w', s, d⟩ := der (smooth_iff_orbit_smooth.1 h) X (fun t => (Matrix.isUnit_exp (t • X)).unit) fun t => rfl
  have d : HasDerivAt (fun t : ℝ => RankinSelbergDefinitions.RightTranslationOperator₂ (ex (t • X)) w) w' 0 := d
  exact ⟨w', smooth_iff_orbit_smooth.2 s, funext fun g => ((BoundedContinuousFunction.evalCLM ℝ g).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d).deriv.symm, d⟩
end BorelJacquetSmoothVectors

open BorelJacquetSmoothVectors in
theorem smoothVectors_of_base (b : Base η μ U J) (h2 : St_gen k n) (h3 : St_lie k n) :
    SmoothVectorSpaceProperties η U J := by
  obtain ⟨F, cF, hF⟩ := lin n η
  obtain ⟨-, -, h3, P, d, hP, hd, -⟩ := h3
  have cc : ∀ {φ : G k n → ℂ}, IsSmoothBoundedCuspidalVector η φ → IsSmoothWithLevel φ := fun ⟨l, _, _, _, e, s⟩ => ⟨e ▸ smooth s, l⟩
  have dd : ∀ φ X, IsSmoothBoundedCuspidalVector η φ → IsSmoothBoundedCuspidalVector η (D X φ) ∧ HasDerivAt (fun t : ℝ => U (ex (t • X)) (J φ)) (J (D X φ)) 0 := by
    intro φ X h
    obtain ⟨-, c, z, w, rfl, s⟩ := id h
    obtain ⟨w', s', e, t⟩ := der' s X
    have m : ∀ t : ℝ, RankinSelbergDefinitions.RightTranslationOperator₂ (ex (t • X)) w ∈ F := fun t => (hF _).2 (cuspidal_central_rightTranslate c z _)
    have m' := der_mem cF m t
    have := der_map (J ∘ₗ co) (fun u hu => le2 b ((hF u).1 hu).1 ((hF u).1 hu).2) m m' t
    refine ⟨⟨(hd X ⟨w, (hP _).2 (cc h)⟩ ▸ (hP _).1 (d X _).2 : IsSmoothWithLevel (D X w)).2, e ▸ ((hF _).1 m').1, e ▸ ((hF _).1 m').2, w', e, s'⟩, ?_⟩
    simp only [← (b.act (ll b c z) _).2, ← e]
    exact this
  refine ⟨⟨P ⊓ (F ⊓ smoothVectorSubmodule (Proofs₂.NearIdentityTestVectors.pE k n)).map co, fun φ => ⟨?_, fun h => ⟨(hP φ).2 (cc h), ?_⟩⟩⟩, fun φ h => ?_⟩
  · rintro ⟨p, w, ⟨f, s⟩, rfl⟩
    exact ⟨((hP _).1 p).2, ((hF w).1 f).1, ((hF w).1 f).2, w, rfl, Proofs₂.NearIdentityTestVectors.smooth_iff_orbit_smooth.2 s⟩
  · obtain ⟨-, c, z, w, rfl, s⟩ := h
    exact ⟨w, ⟨(hF w).2 ⟨c, z⟩, Proofs₂.NearIdentityTestVectors.smooth_iff_orbit_smooth.1 s⟩, rfl⟩
  obtain ⟨-, c, z, w, rfl, s⟩ := id h
  refine ⟨cc h, ll b c z, fun ne => ⟨form c z ne, (b.vec.1 _ (form c z ne) z).1⟩,
    fun y => ⟨⟨((h3 _ (cc h)).2.2 y).1.2, (cuspidal_central_rightTranslate c z y).1, (cuspidal_central_rightTranslate c z y).2, _, rfl, smoothVector_rightTranslate₂ s y⟩, (b.act (ll b c z) y).2⟩,
    fun X => ⟨(dd _ X h).1, (dd _ X h).2, fun ψ h' => ?_, fun W hW m => der_mem hW.1 (fun t => hW.2 _ _ m) (dd _ X h).2⟩⟩
  have := HasDerivAt.inner ℂ (dd _ X h).2 (dd _ X h').2
  simp only [LinearIsometryEquiv.inner_map_map, (h2.2.1 X).2.1, map_one, LinearIsometryEquiv.coe_one, id] at this
  exact eq_neg_of_add_eq_zero_right (this.unique (hasDerivAt_const _ _))
end GeneralLinearForms.BorelJacquet
