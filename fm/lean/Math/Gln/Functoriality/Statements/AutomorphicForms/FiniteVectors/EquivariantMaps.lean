import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.BorelJacquetModules
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.WhittakerBounds
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter
open scoped Classical ComplexConjugate ContDiff Matrix.Norms.Operator
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation hiding rt HasVanishingConstantTerms
open RamanujanSelberg (GK GLFin SquareMatrix₇ Cb ipK PairsWithCuspidal cj capelli Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (ArchimedeanGL₃ ArchimedeanMatrixAlgebra₂ GF rI)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (glL)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
open AutomorphicComparison (Rp GLv)
namespace End
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem atInfinitePlaces_imp {P Q : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop}
    (h : ∀ (𝕜 : Type) [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n), P 𝕜 j → Q 𝕜 j) (a : AtI P) : AtI Q :=
  ⟨fun w => h _ _ (a.1 w), fun w => ⟨h _ _ (a.2 w).1, h _ _ (a.2 w).2⟩⟩
theorem atInfinitePlaces_and {P Q : ∀ (𝕜 : Type) [RCLike 𝕜], (GLFin n 𝕜 →* GK K n) → Prop} (a : AtI P) (b : AtI Q) :
    AtI fun 𝕜 _ j => P 𝕜 j ∧ Q 𝕜 j :=
  ⟨fun w => ⟨a.1 w, b.1 w⟩, fun w => ⟨⟨(a.2 w).1, (b.2 w).1⟩, ⟨(a.2 w).2, (b.2 w).2⟩⟩⟩
theorem exp_complexPlace_inclusion (w : AutomorphicRepresentationsGL.CP K) (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    jC (ι := Fin n) w (matrixExpGL X t) = ((RankinSelbergTheory.S1.eX (K := K) ((0, Pi.single w X) : ArchimedeanMatrixAlgebra₂ K n) t, 1) : GK K n) := by
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext v
    apply Units.ext
    simp [jC, RankinSelbergTheory.S1.eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
  · funext v
    apply Units.ext
    by_cases h : v = w
    · subst h
      simp [jC, RankinSelbergTheory.S1.eX, matrixExpGL, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL]
    · simp [jC, RankinSelbergTheory.S1.eX, LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL, h]
theorem differentiableAt_exp_of_smooth {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) :
    AtI fun _ _ j => ∀ X g, DifferentiableAt ℝ (fun t : ℝ => φ (g * j (matrixExpGL X t))) 0 := by
  have d : ∀ (X : ArchimedeanMatrixAlgebra₂ K n) (g : GK K n), DifferentiableAt ℝ (fun s : ℝ => φ (g * (RankinSelbergTheory.S1.eX X s, 1))) 0 :=
    fun X g => (RankinSelbergTheory.S1.hasDerivAt_lieDerivative hs X g 0).differentiableAt
  have c : ∀ (w : AutomorphicRepresentationsGL.CP K) (X : Matrix (Fin n) (Fin n) ℂ) (g : GK K n),
      DifferentiableAt ℝ (fun t : ℝ => φ (g * jC w (matrixExpGL X t))) 0 := fun w X g => by
    simp only [exp_complexPlace_inclusion]
    exact d _ g
  refine ⟨fun w X g => ?_, fun w => ⟨c w, fun X g => ?_⟩⟩
  · have e : ∀ t : ℝ, jR (ι := Fin n) w (matrixExpGL X t) = ((RankinSelbergTheory.S1.eX (DedekindConjecture.WhittakerGaugeGlobal.iX w X) t, 1) : GK K n) := fun t => by
      rw [← DedekindConjecture.WhittakerGaugeGlobal.realEmbed_exp]
      congr 1
    simp only [e]
    exact d _ g
  · obtain ⟨Y, hY⟩ := RamanujanSelberg.CapelliAlongHomomorphism.cEx X
    simp only [MonoidHom.comp_apply, hY]
    exact c w Y g
theorem lie_sub {𝕜 : Type} [RCLike 𝕜] {j : GLFin n 𝕜 →* GK K n} {X : Matrix (Fin n) (Fin n) 𝕜} {φ ψ : Fa K n}
    (a : ∀ g, DifferentiableAt ℝ (fun t : ℝ => φ (g * j (matrixExpGL X t))) 0)
    (b : ∀ g, DifferentiableAt ℝ (fun t : ℝ => ψ (g * j (matrixExpGL X t))) 0) :
    lieDerivativeAlong j X (φ - ψ) = lieDerivativeAlong j X φ - lieDerivativeAlong j X ψ := funext fun g => deriv_fun_sub (a g) (b g)
theorem lie_zero {𝕜 : Type} [RCLike 𝕜] (j : GLFin n 𝕜 →* GK K n) (X : Matrix (Fin n) (Fin n) 𝕜) :
    lieDerivativeAlong j X (0 : Fa K n) = 0 := funext fun g => by simp [lieDerivativeAlong]
theorem cont_of {φ : Fa K n} (hs : RankinSelbergTheory.Sm φ) {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n)))
    (hf : RankinSelbergTheory.Fix U φ) : Continuous φ := continuous_iff_continuousAt.2 fun g0 => by
  let Ψ : ArchimedeanGL₃ K n → ℂ := fun h => RankinSelbergTheory.lc φ g0 (rI h)
  have cΨ : Continuous Ψ := (hs g0).continuousOn.comp_continuous RankinSelbergTheory.A1.isEmbedding_rI.continuous fun h => ⟨h, rfl⟩
  have cp : Continuous fun g : GK K n => (g0⁻¹ * g) := continuous_const.mul continuous_id
  refine ((cΨ.comp (continuous_fst.comp cp)).continuousAt).congr ?_
  have o : IsOpen {g : GK K n | (g0⁻¹ * g).2 ∈ U} := hU.preimage (continuous_snd.comp cp)
  filter_upwards [o.mem_nhds (show (g0⁻¹ * g0).2 ∈ U by simp [U.one_mem])] with g hg
  have e : g = g0 * ((g0⁻¹ * g).1, 1) * (1, (g0⁻¹ * g).2) := by ext <;> simp
  simp only [Function.comp, Ψ]
  rw [RankinSelbergTheory.A1.localChart_matrixRealisation]
  conv_rhs => rw [e]
  exact (hf _ hg _).symm
theorem adelic_smooth_sub {φ ψ : Fa K n} (a : RankinSelbergTheory.Sm φ) (b : RankinSelbergTheory.Sm ψ) : RankinSelbergTheory.Sm (φ - ψ) := fun g => (a g).sub (b g)
theorem fix_sub {φ ψ : Fa K n} (a : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ)
    (b : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U ψ) :
    ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U (φ - ψ) := by
  obtain ⟨U, hU, f⟩ := a
  obtain ⟨U', hU', f'⟩ := b
  refine ⟨U ⊓ U', hU.inter hU', fun u hu g => ?_⟩
  simp only [Pi.sub_apply]
  rw [f u hu.1 g, f' u hu.2 g]
theorem translateFinite_sub {S : Set (GK K n)} {φ ψ : Fa K n} (a : IsRightTranslationFinite S φ) (b : IsRightTranslationFinite S ψ) : IsRightTranslationFinite S (φ - ψ) := by
  unfold IsRightTranslationFinite at *
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
    _ ≤ Submodule.span ℂ ((fun k => rt k φ) '' S) ⊔ Submodule.span ℂ ((fun k => rt k ψ) '' S))
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk, rfl⟩))
    (Submodule.mem_sup_right (Submodule.subset_span ⟨k, hk, rfl⟩))
theorem mod_sub {φ ψ : Fa K n} (a : Mod φ) (b : Mod ψ) : Mod (φ - ψ) := fun g => by
  obtain ⟨C, N, h⟩ := a g
  obtain ⟨C', N', h'⟩ := b g
  refine ⟨|C| + |C'|, N + N', fun x => ?_⟩
  have h1 : 1 ≤ ArchimedeanWhittakerTheory.ht x := by
    unfold ArchimedeanWhittakerTheory.ht
    rw [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  have h0 : 0 ≤ ArchimedeanWhittakerTheory.ht x := by linarith
  calc ‖(φ - ψ) (g * (x, 1))‖ ≤ ‖φ (g * (x, 1))‖ + ‖ψ (g * (x, 1))‖ := norm_sub_le _ _
    _ ≤ C * ArchimedeanWhittakerTheory.ht x ^ N + C' * ArchimedeanWhittakerTheory.ht x ^ N' := add_le_add (h x) (h' x)
    _ ≤ |C| * ArchimedeanWhittakerTheory.ht x ^ (N + N') + |C'| * ArchimedeanWhittakerTheory.ht x ^ (N + N') :=
      add_le_add (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1 (by omega)) (by positivity) (abs_nonneg _))
        (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ h1 (by omega)) (by positivity) (abs_nonneg _))
    _ = (|C| + |C'|) * ArchimedeanWhittakerTheory.ht x ^ (N + N') := by ring
theorem fin_sub {φ ψ : Fa K n} (a : Fin' φ) (b : Fin' ψ) : Fin' (φ - ψ) :=
  ⟨adelic_smooth_sub a.sm b.sm, fix_sub a.lev b.lev, translateFinite_sub a.kf b.kf⟩
theorem pre_sub {φ ψ : Fa K n} (a : Pre φ) (b : Pre ψ) : Pre (φ - ψ) :=
  { toFin' := fin_sub a.toFin' b.toFin'
    inv := fun γ g => by simp only [Pi.sub_apply]; rw [a.inv, b.inv]
    mod := mod_sub a.mod b.mod }
theorem pre_cont {φ : Fa K n} (a : Fin' φ) : Continuous φ := by
  obtain ⟨U, hU, f⟩ := a.lev
  exact cont_of a.sm hU f
theorem csp_sub_of_continuous {φ ψ : Fa K n} (ca : Continuous φ) (cb : Continuous ψ) (a : IsCuspidalFunction φ) (b : IsCuspidalFunction ψ) : IsCuspidalFunction (φ - ψ) := by
  intro g0 U hU ν E hq g
  have hb : BorelSpace (G1 K (Fin n)) := ⟨rfl⟩
  have key : ∀ f : Fa K n, Continuous f → IntegrableOn (fun u : U => res1 (rt g0 f) (u.1 * g)) E ν := fun f hf => by
    obtain ⟨hh, -, -, L, hL, hE⟩ := hq
    have hf' : Continuous (rt g0 f) := hf.comp (continuous_id.mul continuous_const)
    have c : Continuous fun u : U => res1 (rt g0 f) (u.1 * g) :=
      hf'.comp (continuous_subtype_val.comp ((continuous_subtype_val).mul continuous_const))
    exact (c.continuousOn.integrableOn_compact hL).mono_set hE
  have e : (fun u : U => res1 (rt g0 (φ - ψ)) (u.1 * g)) =
      fun u => res1 (rt g0 φ) (u.1 * g) - res1 (rt g0 ψ) (u.1 * g) := rfl
  rw [e, integral_sub (key φ ca) (key ψ cb), a g0 U hU ν E hq g, b g0 U hU ν E hq g, sub_zero]
variable {V Q : Submodule ℂ (Fa K n)} {T A B L : Fa K n →ₗ[ℂ] Fa K n}
theorem isAdelicLieCompactSubmodule_bot : IsAdelicLieCompactSubmodule (⊥ : Submodule ℂ (Fa K n)) := fun φ hφ => by
  obtain rfl := (Submodule.mem_bot ℂ).1 hφ
  refine ⟨⟨fun w X => ?_, fun w => ⟨fun X => ?_, fun X => ?_⟩⟩, fun k _ => ?_, fun h => ?_⟩
  · rw [lie_zero]; exact Submodule.zero_mem _
  · rw [lie_zero]; exact Submodule.zero_mem _
  · rw [lie_zero]; exact Submodule.zero_mem _
  · exact (Submodule.mem_bot ℂ).2 rfl
  · exact (Submodule.mem_bot ℂ).2 rfl
theorem isAdelicLieCompactSubmodule_inf_comap (hV : IsAdelicLieCompactSubmodule V) (hT : Eqv V T) (hQ : IsAdelicLieCompactSubmodule Q) : IsAdelicLieCompactSubmodule (V ⊓ Q.comap T) := fun φ hφ => by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hφ
  have a := hV φ h1
  have b := hQ (T φ) h2
  have c := hT φ h1
  refine ⟨atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) (atInfinitePlaces_and (atInfinitePlaces_and a.1 b.1) c.1), fun k hk => ?_, fun h => ?_⟩
  · refine Submodule.mem_inf.2 ⟨h.1.1 X, ?_⟩
    show T _ ∈ Q
    rw [h.2 X]; exact h.1.2 X
  · refine Submodule.mem_inf.2 ⟨a.2.1 k hk, ?_⟩
    show T _ ∈ Q
    rw [c.2.1 k hk]; exact b.2.1 k hk
  · refine Submodule.mem_inf.2 ⟨a.2.2 h, ?_⟩
    show T _ ∈ Q
    rw [c.2.2 h]; exact b.2.2 h
theorem isAdelicLieCompactSubmodule_inf_ker (hV : IsAdelicLieCompactSubmodule V) (hT : Eqv V T) : IsAdelicLieCompactSubmodule (V ⊓ LinearMap.ker T) := by
  have := isAdelicLieCompactSubmodule_inf_comap hV hT isAdelicLieCompactSubmodule_bot
  rwa [Submodule.comap_bot] at this
theorem isAdelicLieCompactSubmodule_map (hV : IsAdelicLieCompactSubmodule V) (hT : Eqv V T) : IsAdelicLieCompactSubmodule (V.map T) := by
  rintro _ ⟨φ, hφ, rfl⟩
  have a := hV φ hφ
  have c := hT φ hφ
  refine ⟨atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) (atInfinitePlaces_and a.1 c.1), fun k hk => ?_, fun h => ?_⟩
  · rw [← h.2 X]; exact ⟨_, h.1 X, rfl⟩
  · rw [← c.2.1 k hk]; exact ⟨_, a.2.1 k hk, rfl⟩
  · rw [← c.2.2 h]; exact ⟨_, a.2.2 h, rfl⟩
theorem eqv_comp (hA : Eqv V A) (hB : Eqv (V.map A) B) : Eqv V (B ∘ₗ A) := fun φ hφ => by
  have a := hA φ hφ
  have b := hB (A φ) ⟨φ, hφ, rfl⟩
  refine ⟨atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) (atInfinitePlaces_and a.1 b.1), fun k hk => ?_, fun h => ?_⟩
  · simp only [LinearMap.comp_apply]; rw [h.1 X, h.2 X]
  · simp only [LinearMap.comp_apply]; rw [a.2.1 k hk, b.2.1 k hk]
  · simp only [LinearMap.comp_apply]; rw [a.2.2 h, b.2.2 h]
theorem eqv_inv (hV : IsAdelicLieCompactSubmodule V) (hT : Eqv V T) (hL : ∀ φ ∈ V, L (T φ) = φ) : Eqv (V.map T) L := by
  rintro _ ⟨φ, hφ, rfl⟩
  have a := hV φ hφ
  have c := hT φ hφ
  refine ⟨atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) (atInfinitePlaces_and a.1 c.1), fun k hk => ?_, fun h => ?_⟩
  · rw [← h.2 X, hL _ (h.1 X), hL φ hφ]
  · rw [← c.2.1 k hk, hL _ (a.2.1 k hk), hL φ hφ]
  · rw [← c.2.2 h, hL _ (a.2.2 h), hL φ hφ]
theorem eqv_sub (hT : Eqv V T) (hs : ∀ φ ∈ V, RankinSelbergTheory.Sm φ ∧ RankinSelbergTheory.Sm (T φ)) : Eqv V (LinearMap.id - T) := fun φ hφ => by
  have c := hT φ hφ
  refine ⟨atInfinitePlaces_imp (fun 𝕜 _ j h X => ?_) (atInfinitePlaces_and (atInfinitePlaces_and (differentiableAt_exp_of_smooth (hs φ hφ).1) (differentiableAt_exp_of_smooth (hs φ hφ).2)) c.1),
    fun k hk => ?_, fun h => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [lie_sub (h.1.1 X) (h.1.2 X), h.2 X]
  · simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [c.2.1 k hk]; rfl
  · simp only [LinearMap.sub_apply, LinearMap.id_apply]
    rw [c.2.2 h]; rfl
end End
end AutomorphicRepComparison
