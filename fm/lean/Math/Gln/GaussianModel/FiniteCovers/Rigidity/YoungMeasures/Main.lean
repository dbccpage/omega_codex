import Gln.GaussianModel.FiniteCovers.Rigidity.YoungMeasures.FiniteTranslateContinuity
import Gln.GaussianModel.FiniteCovers.Rigidity.YoungMeasures.LimitLaws
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.NearIdentitySets

namespace FiniteCoverTheory.Rigid
open GaussianFoundations GaussianFoundations.SlidingFunctions Filter MeasureTheory Function Measures

variable {Z : Flow} {𝕜 : Type} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {d : ℕ}

theorem exists_dual {φ : Fin d → Z → 𝕜} (m : ∀ k, Measurable (φ k)) (h : ∀ a : Fin d → 𝕜, (∀ᵐ ζ, ∑ k, a k * φ k ζ = 0) → a = 0) :
    ∃ ψ : Fin d → Z → 𝕜, (∀ k, ψ k ∈ Submodule.span 𝕜 (Set.range φ)) ∧
      ∀ l, ∀ ε > 0, volume {ζ | ∀ k, ‖ψ k ζ - if k = l then 1 else 0‖ ≤ ε} ≠ 0 := by
  let Φ (ζ k) := φ k ζ
  replace m : Measurable Φ := measurable_pi_iff.2 m
  have top := (Independent.eq_top h (.span 𝕜 (volume.map Φ).support)
    ((ae_of_ae_map m.aemeasurable Measure.support_mem_ae).mono fun _ s => Submodule.subset_span s)).ge
  obtain ⟨b, s⟩ : ∃ b : Module.Basis (Fin d) 𝕜 (Fin d → 𝕜), ∀ i, b i ∈ (volume.map Φ).support :=
    let b := Module.Basis.ofSpan top
    ⟨b.reindex (b.indexEquiv (Pi.basisFun ..)), fun i => Module.Basis.ofSpan_subset top ⟨_, (b.reindex_apply ..).symm⟩⟩
  refine ⟨fun k ζ => b.coord k (Φ ζ), fun k => (Submodule.mem_span_range_iff_exists_fun _).2
    ((exists_coeffs (b.coord k)).imp fun a e => by ext; simp only [e]; simp [Φ]), fun l ε p => ?_⟩
  have c (k) := ((b.coord k).continuous_of_finiteDimensional.sub (continuous_const (y := if k = l then 1 else 0))).norm
  have := (Measure.mem_support_iff_forall _).1 (s l) _ (eventually_all.2 fun k =>
    ((c k).tendsto (b l)).eventually_le_const (u := ε) (by simpa [Finsupp.single_apply, eq_comm]))
  rw [Measure.map_apply m (by rw [Set.ofPred_forall]; exact .iInter fun k => measurableSet_le (c k).measurable measurable_const)] at this
  exact this.ne'

theorem Measures.Selects.ae_eq {ν} {φ φ' : Z → 𝕜} (h : Selects ν φ) (k : Selects ν φ') {V : Submodule 𝕜 (Z → 𝕜)} (mem : ∀ φ, Selects ν φ → φ ∈ V)
    (few : ∀ φ : Fin d → Z → 𝕜, (∀ k, φ k ∈ V) → ¬Independent φ) : φ =ᵐ[volume] φ' := by
  classical
  by_contra n
  obtain ⟨x, r, dis, pos⟩ := Space.exists_disjoint (S := fun _ : Fin d => {ζ | φ ζ ≠ φ' ζ}) fun _ => n
  refine few (fun i => (Metric.ball (x i) (r i)).piecewise φ φ' - φ') (fun i => sub_mem (mem _ ⟨h.1.piecewise measurableSet_ball k.1,
    (h.2.and k.2).mono fun ζ m => by unfold Set.piecewise; split_ifs <;> tauto⟩) (mem _ k)) fun a e => funext fun i => ?_
  obtain ⟨ζ, ⟨m, n⟩, e⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (pos i).ne' (ae_restrict_of_ae e)
  rw [Fintype.sum_eq_single i fun j n => by simp [Set.piecewise_eq_of_notMem _ _ _ ((dis n).notMem_of_mem_right m)]] at e
  exact (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 (by rwa [Set.piecewise_eq_of_mem _ _ _ m]))

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : SlidingFunctions.Tower D Z)

theorem exists_space (V : Submodule 𝕜 (Z → 𝕜)) (m : ∀ φ ∈ V, Measurable φ ∧ IsLocallyBounded φ)
    (few : ∀ φ : Fin d → Z → 𝕜, (∀ k, φ k ∈ V) → ∃ a : Fin d → 𝕜, a ≠ 0 ∧ ∀ᵐ ζ, ∑ k, a k * φ k ζ = 0) :
    ∃ 𝒮 : Submodule 𝕜 C(Z, 𝕜), FiniteDimensional 𝕜 𝒮 ∧ (∀ Φ ∈ 𝒮, ∀ g, Φ.comp (.mulRight g) ∈ 𝒮) ∧ ∀ ξ (ψ : ℕ → Z → 𝕜), StaysBounded T ξ ψ →
      (∀ e : ℕ → ℕ, StrictMono e → ∀ g φ, Possible T (fun j => Z.real (ξ (e j)) * g) (ψ ∘ e) φ → φ ∈ V) →
        ∃ Φ ∈ 𝒮, ∃ e : ℕ → ℕ, StrictMono e ∧ ConvergesTo T (ξ ∘ e) (ψ ∘ e) Φ := by
  replace few (w : Fin d → _) (h : ∀ k, w k ∈ V.map germ) (i : LinearIndependent 𝕜 w) : False := by
    choose φ v e using h
    obtain ⟨a, n, z⟩ := few φ v
    exact n (independent_iff.2 (by simpa only [e] using i) a z)
  obtain ⟨𝒮, f, t, core⟩ := exists_core V (fun φ v => (m φ v).1) few
  refine ⟨𝒮, f, t, fun ξ ψ b h => ?_⟩
  obtain ⟨e, ν, s, law⟩ := exists_law b
  have := law.markov
  have mem {φ} (k : Selects ν φ) (g : Z) : germ (fun ζ => φ (ζ * g)) ∈ V.map germ := by
    have a := (measurePreserving_mul_right volume g).quasiMeasurePreserving.ae k.2
    obtain ⟨φ', p, eq⟩ := (law.translate g).possible (φ := fun ζ => φ (ζ * g)) ⟨k.1.comp (measurable_mul_const g), a⟩
    exact ⟨φ', h e s g φ' p, germ_eq.2 eq⟩
  obtain ⟨φ, k, point⟩ := exists_point (ν := ν) fun φ φ' k l => k.ae_eq l (V := (V.map germ).comap germ)
    (fun φ k => by simpa using mem k 1) fun φ v i => few (fun k => germ (φ k)) v (independent_iff.1 i)
  obtain ⟨Φ, v, eq⟩ := core φ k.1 (mem k)
  refine ⟨Φ, v, e, s, law.convergesTo ?_ fun j => ?_⟩
  · filter_upwards [point, eq] with ζ p q
    rwa [← q]
  · have := b.measurable (e j)
    dsimp only [comp]
    fun_prop

end FiniteCoverTheory.Rigid
