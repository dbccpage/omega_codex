import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Statement
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryGeneric.CuspidalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.ShintaniLocalBaseChange
open AutomorphicRepresentationsGL.Loc
open SymplecticTransfer (rt)
theorem fubini_deriv_integral_eq_zero {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X) [SFinite ν]
    {P P' : ℝ → X → ℂ} (c : Continuous (Function.uncurry P')) (i : ∀ t, Integrable (P t) ν) (i' : ∀ t, Integrable (P' t) ν)
    {C : ℂ} (m : ∀ t, ∫ x, (‖P' t x‖ : ℂ) ∂ν = C) {κ : ℂ} (k : ∀ t, ∫ x, P' t x ∂ν = κ)
    (e : ∫ x, P 1 x ∂ν = ∫ x, P 0 x ∂ν) (d : ∀ x t, HasDerivAt (P · x) (P' t x) t) : κ = 0 := by
  have I : Integrable (Function.uncurry P') ((volume.restrict (Set.Ioc 0 1)).prod ν) := by
    refine (integrable_prod_iff c.aestronglyMeasurable).2 ⟨.of_forall i', ?_⟩
    have z (t : ℝ) : ∫ x, ‖P' t x‖ ∂ν = C.re := by rw [← m t, integral_complex_ofReal, Complex.ofReal_re]
    simp only [Function.uncurry, z]
    exact integrable_const _
  have := integral_integral_swap I
  simp only [k, ← intervalIntegral.integral_of_le zero_le_one] at this
  simp only [fun x => intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => d x t)
    ((c.comp (Continuous.prodMk_left x)).intervalIntegrable 0 1), integral_sub (i 1) (i 0), e] at this
  simpa using this
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem glob_form (hu : π.Unitary) : ∃ B : π.1 →ₗ⋆[ℂ] π.1 →ₗ[ℂ] ℂ, LocalHarmonicAnalysis.GelfandKazhdan.IsPositiveSemidefiniteForm B ∧ (∀ f, B f f = 0 → f = 0) ∧
    (∀ h (a b a' b' : π.1), a'.1 = rt h a.1 → b'.1 = rt h b.1 → B a' b' = B a b) ∧
    ∀ c : ℝ → GA K (Fin n), Continuous c → (∀ s t, c (s + t) = c s * c t) → ∀ a b a' b' : π.1,
      (∀ g, HasDerivAt (fun t => a.1 (g * c t)) (a'.1 g) 0) → (∀ g, HasDerivAt (fun t => b.1 (g * c t)) (b'.1 g) 0) →
      B a' b + B a b' = 0 := by
  have hA := heckeAbs
  have ct : ∀ a : π.1, Continuous a.1 := fun a => ((inv K _ π).2.2.1 a.1 a.2).1
  obtain ⟨-, μ, D, hμ, hD, hσ, -⟩ := π.2
  obtain ⟨s, s0, hs⟩ := hu
  have := SymplecticTransfer.locallyCompactSpace_closed_subgroup (Loc.isClosed_normOneSubgroup₂ (K := K) (ι := Fin n) hA)
  have : BorelSpace (G1 K (Fin n)) := ⟨rfl⟩
  have := normOneSubgroup_isMulRightInvariant hA μ
  have c2 := fun y : π.1 => hσ.1 (show res1 y.1 ∈ π.1.map res1 from ⟨_, y.2, rfl⟩)
  let p (a b : π.1) (x : GA K (Fin n)) := star (a.1 x) * b.1 x
  have it : ∀ a b, Integrable (fun x : G1 K (Fin n) => p a b x) (μ.restrict D) :=
    fun a b => (c2 a).2.2.1.star.integrable_mul (q := 2) (c2 b).2.2.1
  have sq : ∀ a, ∫ x in D, p a a (x : G1 K (Fin n)) ∂μ = (∫ x in D, ‖a.1 (x : G1 K (Fin n))‖ ^ 2 ∂μ : ℝ) :=
    fun a => by rw [← integral_complex_ofReal]; simp [p, Complex.conj_mul']
  have pa (a b h) (x : G1 K (Fin n)) : p a b (x * h) = p a b (x * pr hA h).1 := by
    have e1 : x.1 * h = aa (tau h) * (x * pr hA h).1 := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← mul_splitCentre_comm, mul_assoc, ← eq_splitCentre_mul_normOnePart]
    simp only [p, e1, aa, hs _ a.2, hs _ b.2, star_mul']
    rw [mul_mul_mul_comm, Complex.star_def, Complex.conj_mul', Complex.norm_exp]
    simp [s0]
  have pg (a b) : ∀ γ ∈ Γ1 K (Fin n), ∀ g : G1 K (Fin n), p a b (γ * g).1 = p a b g := fun γ hγ g =>
    congrArg₂ (· * ·) (congrArg star ((c2 a).2.1 γ hγ g)) ((c2 b).2.1 γ hγ g)
  have iv (Φ : ℂ → ℂ → ℂ) (a b a' b' h) : ∫ x in D, Φ (p a b ((x : G1 K (Fin n)) * h)) (p a' b' (x * h)) ∂μ =
      ∫ x in D, Φ (p a b x) (p a' b' x) ∂μ := by
    simp only [pa]
    exact SymplecticTransfer.WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right hD (f := fun x : G1 K (Fin n) => Φ (p a b x) (p a' b' x))
      (fun γ hγ g => congrArg₂ Φ (pg a b γ hγ g) (pg a' b' γ hγ g)) _
  refine ⟨LinearMap.mk₂'ₛₗ _ _ (fun a b => ∫ x in D, p a b x ∂μ)
    (fun a b c => by simpa [p, add_mul] using integral_add (it a c) (it b c))
    (fun a b c => by simp [p, ← integral_const_mul, mul_assoc])
    (fun a b c => by simpa [p, mul_add] using integral_add (it a b) (it a c))
    (fun a b c => by simp [p, ← integral_const_mul, mul_left_comm]), ⟨fun a b => ?_, fun a => ?_⟩, fun a z => ?_,
    fun h a b a' b' e e' => ?_, fun c c1 c3 a b a' b' da db => ?_⟩ <;> simp only [LinearMap.mk₂'ₛₗ_apply] at *
  · rw [← integral_conj]; simp [p, mul_comm]
  · rw [sq, Complex.ofReal_re]; positivity
  · have z1 : res1 a.1 = 0 := by
      refine SymplecticTransfer.WhittakerL2Bounds.zero_of_norm hD (c2 a).1 (c2 a).2.1 ?_
      have i2 : Integrable (fun x : G1 K (Fin n) => ‖a.1 x‖ ^ 2) (μ.restrict D) := by
        simpa [p, pow_two] using (it a a).norm
      rw [sq, Complex.ofReal_eq_zero, integral_eq_zero_iff_of_nonneg (fun _ => by positivity) i2] at z
      refine (lintegral_congr_ae (z.mono fun x hx => ?_)).trans lintegral_zero
      have : a.1 x = 0 := by simpa using hx
      simp [res1, this]
    refine Subtype.ext (funext fun g => ?_)
    rw [eq_splitCentre_mul_normOnePart hA g, aa, hs _ a.2, show a.1 _ = 0 from congrFun z1 _]; simp
  · rw [← iv (fun x _ => x) a b a b h]; simp only [p, e, e', rt]
  have rt' (a : π.1) (h) : rt h a.1 ∈ π.1 := (inv K _ π).1 h _ a.2
  have it' (a b h) : Integrable (fun x : G1 K (Fin n) => p a b (x * h)) (μ.restrict D) := it ⟨_, rt' a h⟩ ⟨_, rt' b h⟩
  have cp (a b) : Continuous fun z : ℝ × G1 K (Fin n) => p a b (z.2 * c z.1) :=
    ((ct a).comp (by fun_prop)).star.mul ((ct b).comp (by fun_prop))
  have dt {a a' : π.1} (da : ∀ g, HasDerivAt (fun t => a.1 (g * c t)) (a'.1 g) 0) (g t) :
      HasDerivAt (fun t => a.1 (g * c t)) (a'.1 (g * c t)) t := by
    have h1 := da (g * c t)
    rw [← sub_self t] at h1
    refine (h1.comp_sub_const t t).congr_of_eventuallyEq (.of_forall fun s => congrArg a.1 ?_)
    rw [mul_assoc, ← c3, add_sub_cancel]
  rw [← integral_add (it _ _) (it _ _)]
  have : SigmaFinite μ := inferInstance
  exact fubini_deriv_integral_eq_zero (μ.restrict D) (P := fun t x => p a b (x * c t)) (P' := fun t x => p a' b (x * c t) + p a b' (x * c t))
    ((cp a' b).add (cp a b')) (fun t => it' _ _ _) (fun t => (it' _ _ _).add (it' _ _ _))
    (fun t => iv (fun x y => ‖x + y‖) a' b a b' _) (fun t => iv (· + ·) a' b a b' _)
    ((iv (fun x _ => x) a b a b _).trans (iv (fun x _ => x) a b a b _).symm) fun x t => (dt da x t).star.mul (dt db x t)
theorem isUnitaryGKModule_of_component {𝕜 : Type} [RCLike 𝕜] (hu : π.Unitary) {j : GL (Fin n) 𝕜 →* GA K (Fin n)} (hj : Continuous j) {M}
    (h : Comp j π.1 M) : IsUnitaryGKModule M := by
  obtain ⟨B, p, d, i, l⟩ := glob_form hu
  obtain ⟨hM, T, t, f0, hf, t0⟩ := h
  let S : M →ₗ[ℂ] π.1 := (T ∘ₗ M.subtype).codRestrict _ fun f => (t f f.2).1
  refine ⟨(B.comp S).compl₂ S, ⟨fun _ _ => p.symm _ _, fun _ => p.pos _⟩, fun f z => ?_, fun f g f' g' =>
    ⟨fun k hk e e' => i (j k) _ _ _ _ ((congrArg T e).trans ((t f f.2).2.1 k hk)) ((congrArg T e').trans ((t g g.2).2.1 k hk)),
    fun X e e' => l (fun s => j (matrixExpGL X s)) (hj.comp (continuous_expG X)) (fun s t => by simp [expG_add]) _ _ _ _
      (fun x => show HasDerivAt _ (T f' x) 0 from e ▸ (t f f.2).2.2 X x)
      fun x => show HasDerivAt _ (T g' x) 0 from e' ▸ (t g g.2).2.2 X x⟩⟩
  rcases eq_bot_or_top_of_opM_stable hM (T ∘ₗ M.subtype).ker (fun i m hm => rel_fun j i _ (by
    have := gkModule_rel hM.1 t i m
    rwa [show T m = 0 from hm] at this)) with e | e
  · exact (Submodule.eq_bot_iff _).1 e f (congrArg Subtype.val (d _ z))
  · exact absurd (Submodule.eq_top_iff'.1 e ⟨f0, hf⟩) t0
end AutomorphicRepresentationsGL.ShintaniLocalBaseChange
