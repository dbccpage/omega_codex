import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.LocalMeasures

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConvolutionEquivariantMap
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem core (fin1 : St_fin1) {X : Type} (S : Set X) (𝒬 E : Submodule ℂ (X → ℂ))
    (hinj : ∀ f ∈ 𝒬, (∀ κ ∈ S, f κ = 0) → f = 0) (hEQ : E ≤ 𝒬) [FiniteDimensional ℂ E] (p : X → ℂ) (hp : p ∈ E)
    (Fs : ℂ → X → ℂ) (σ : ℝ) (s₀ : ℂ) (hFs : ∀ s : ℂ, σ < s.re → Fs s ∈ E)
    (hE : ∀ κ ∈ S, ∃ t : ℂ → ℂ, Differentiable ℂ t ∧ t s₀ = p κ ∧ ∀ s : ℂ, σ < s.re → Fs s κ = t s) :
    ∃ (N : ℕ) (t : Fin N → ℂ → ℂ) (e : Fin N → X → ℂ), (∀ r, Differentiable ℂ (t r) ∧ e r ∈ E) ∧
      ∑ r, t r s₀ • e r = p ∧ ∀ s : ℂ, σ < s.re → Fs s = ∑ r, t r s • e r := by
  let L : E →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun y κ => y.1 κ.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfd : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun (y : E) (κ : S) => y.1 κ.1)) := by
    have : Submodule.span ℂ (Set.range fun (y : E) (κ : S) => y.1 κ.1) = LinearMap.range L := by
      have h2 : (Set.range fun (y : E) (κ : S) => y.1 κ.1) = (LinearMap.range L : Set (S → ℂ)) := (LinearMap.coe_range L).symm
      rw [h2, Submodule.span_eq]
    rw [this]; infer_instance
  obtain ⟨N, x, c, hc, hF⟩ := fin1 E S (fun y κ => y.1 κ.1) hfd
  have hP : ∀ r, ∃ t : ℂ → ℂ, Differentiable ℂ t ∧ t s₀ = c r ⟨p, hp⟩ ∧
      ∀ (s : ℂ) (hs : σ < s.re), t s = c r ⟨Fs s, hFs s hs⟩ := by
    intro r
    refine Submodule.span_induction (p := fun c _ => ∃ t : ℂ → ℂ, Differentiable ℂ t ∧ t s₀ = c ⟨p, hp⟩ ∧
      ∀ (s : ℂ) (hs : σ < s.re), t s = c ⟨Fs s, hFs s hs⟩) ?_ ?_ ?_ ?_ (hc r)
    · rintro _ ⟨κ, rfl⟩
      obtain ⟨t, h1, h2, h3⟩ := hE κ.1 κ.2
      exact ⟨t, h1, h2, fun s hs => (h3 s hs).symm⟩
    · exact ⟨fun _ => 0, differentiable_const _, rfl, fun _ _ => rfl⟩
    · rintro c1 c2 _ _ ⟨t1, h1, h2, h3⟩ ⟨t2, g1, g2, g3⟩
      exact ⟨fun s => t1 s + t2 s, h1.add g1, by simp [h2, g2], fun s hs => by simp [h3 s hs, g3 s hs]⟩
    · rintro a c1 _ ⟨t1, h1, h2, h3⟩
      exact ⟨fun s => a * t1 s, h1.const_mul a, by simp [h2], fun s hs => by simp [h3 s hs]⟩
  choose t ht1 ht2 ht3 using hP
  have hy : ∀ y : E, y.1 = ∑ r, c r y • (x r).1 := by
    intro y
    have h0 := hinj (y.1 - ∑ r, c r y • (x r).1)
      (𝒬.sub_mem (hEQ y.2) (𝒬.sum_mem fun r _ => 𝒬.smul_mem _ (hEQ (x r).2))) (fun κ hκ => by
        have := hF y ⟨κ, hκ⟩
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [this, sub_self])
    exact sub_eq_zero.1 h0
  refine ⟨N, t, fun r => (x r).1, fun r => ⟨ht1 r, (x r).2⟩, ?_, fun s hs => ?_⟩
  · refine Eq.trans ?_ (hy ⟨p, hp⟩).symm
    exact Finset.sum_congr rfl fun r _ => by rw [ht2 r]
  · refine (hy ⟨Fs s, hFs s hs⟩).trans ?_
    exact Finset.sum_congr rfl fun r _ => by rw [ht3 r s hs]

theorem exists_entryBound₄ {K : Type} [NormedField K] {n : ℕ} (g : GL (Fin n) K) : ∃ C, HasEntriesBoundedBy C g := by
  obtain ⟨C, hC⟩ := Finite.bddAbove_range fun q : Fin n × Fin n => max ‖g.val q.1 q.2‖ ‖g.inv q.1 q.2‖
  exact ⟨C, fun a b => ⟨(le_max_left _ _).trans (hC (Set.mem_range_self (a, b))),
    (le_max_right _ _).trans (hC (Set.mem_range_self (a, b)))⟩⟩

end GeneralLinearForms.GodementJacquet.ConvolutionEquivariantMap
