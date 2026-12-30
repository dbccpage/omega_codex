import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroupDimension.InertPlaces
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Classical Matrix
open NumberField
open AutomorphicComparison (Rp)
noncomputable section
namespace ArtinGaloisProofs.UnitaryFormDimension
open DefiniteUnitaryGroup UnitaryBaseChange.UnitaryDescentAscent

section abs
variable {Γ G : Type} [Group Γ] [Group G]

theorem small_vec {σ : Rp Γ} {R : Rp G} {i : Γ →* G} {Λ : Module.End ℂ σ.Y →ₗ[ℂ] Module.End ℂ R.Y}
    (Lf : Lift σ R i Λ) (K : Set Γ) {y : R.Y} (hy : y ∈ up R i (⊤ : Submodule ℂ σ.Y)) (y0 : y ≠ 0) (Yd : Submodule ℂ R.Y)
    [FiniteDimensional ℂ Yd] (hK : ∀ k ∈ K, R.π (i k) y ∈ Yd) :
    ∃ u : σ.Y, u ≠ 0 ∧ Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : K => σ.π k u)) ≤
      Module.finrank ℂ Yd := by
  obtain ⟨U, hyU, hann⟩ := Lf.ann y hy
  have hU : U ≠ ⊥ := fun e => y0 (by
    rw [e] at hyU
    exact (Submodule.mem_bot ℂ).1 ((up_le (X := ⊥) fun _ _ u hu => by simp [(Submodule.mem_bot ℂ).1 hu]) hyU))
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 hU
  refine ⟨u, u0, ?_⟩
  let f := Finsupp.linearCombination ℂ (fun k : K => R.π (i k) y)
  let g := Finsupp.linearCombination ℂ (fun k : K => σ.π k u)
  have hle : LinearMap.ker f ≤ LinearMap.ker g := fun c hc => by
    have e : Λ (c.sum fun k a => a • σ.π k) y = f c := by
      simp only [Finsupp.sum, map_sum, map_smul, f, Finsupp.linearCombination_apply]
      rw [LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [LinearMap.smul_apply, Lf.act _ y hy]
    have := hann _ (e.trans hc) u hu
    simp only [Finsupp.sum] at this
    rw [LinearMap.sum_apply] at this
    simp only [LinearMap.smul_apply] at this
    show g c = 0
    simp only [g, Finsupp.linearCombination_apply, Finsupp.sum]
    exact this
  have rf : LinearMap.range f ≤ Yd := by
    rw [Finsupp.range_linearCombination]
    exact Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hK k k.2)
  have : FiniteDimensional ℂ (LinearMap.range f) := Submodule.finiteDimensional_of_le rf
  have : Module.Finite ℂ ((K →₀ ℂ) ⧸ LinearMap.ker f) := Module.Finite.equiv (f.quotKerEquivRange).symm
  rw [← Finsupp.range_linearCombination, ← Submodule.range_liftQ _ g hle]
  calc _ ≤ Module.finrank ℂ ((K →₀ ℂ) ⧸ LinearMap.ker f) := LinearMap.finrank_range_le _
    _ = Module.finrank ℂ (LinearMap.range f) := (f.quotKerEquivRange).finrank_eq
    _ ≤ Module.finrank ℂ Yd := Submodule.finrank_mono rf

theorem dim_bound {d₀ N : ℕ} (r : G →* WeilDeligneTheory.Mat d₀ ℂ) (ri : WeilDeligneTheory.Irred r) (K : Subgroup G) (P : Fin N → G)
    (Zc : Set G) (hZ : ∀ z ∈ Zc, ∀ x, z * x = x * z) (hdec : ∀ g, ∃ i, ∃ z ∈ Zc, ∃ x ∈ K, g = P i * z * x)
    (u : Fin d₀ → ℂ) (u0 : u ≠ 0) :
    d₀ ≤ N * Module.finrank ℂ (Submodule.span ℂ (Set.range fun k : K => r k *ᵥ u)) := by
  set U₀ := Submodule.span ℂ (Set.range fun k : K => r k *ᵥ u)
  have sch := schur_of_finiteDimensional (UnitaryBaseChange.matrixRepOnFin r) (irred_matrixRepOnFin r ri)
  have scal : ∀ z ∈ Zc, ∃ c : ℂ, ∀ x : Fin d₀ → ℂ, r z *ᵥ x = c • x := fun z hz => by
    obtain ⟨c, hc⟩ := sch.2 (Matrix.mulVecLin (r z)) fun h x => by
      have e : ∀ v : Fin d₀ → ℂ, r z *ᵥ (r h *ᵥ v) = r h *ᵥ (r z *ᵥ v) := fun v => by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, hZ z hz h]
      exact e x
    exact ⟨c, hc⟩
  let Ψ : (Fin N → U₀) →ₗ[ℂ] (Fin d₀ → ℂ) :=
    ∑ i, (Matrix.mulVecLin (r (P i))) ∘ₗ U₀.subtype ∘ₗ LinearMap.proj i
  have hΨ : ∀ f : Fin N → U₀, Ψ f = ∑ j, r (P j) *ᵥ ((f j : U₀) : Fin d₀ → ℂ) := fun f => by
    simp only [Ψ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply,
      Matrix.mulVecLin_apply]
  have mem : ∀ g, r g *ᵥ u ∈ LinearMap.range Ψ := fun g => by
    obtain ⟨i, z, hz, x, hx, rfl⟩ := hdec g
    obtain ⟨c, hc⟩ := scal z hz
    have m : c • (r x *ᵥ u) ∈ U₀ := Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
    refine ⟨Pi.single i ⟨_, m⟩, ?_⟩
    rw [hΨ, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; simp) (by simp),
      Pi.single_eq_same]
    show r (P i) *ᵥ (c • (r x *ᵥ u)) = r (P i * z * x) *ᵥ u
    rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc]
  have top : Submodule.span ℂ (Set.range fun g => r g *ᵥ u) = ⊤ := by
    refine (ri.2 _ fun g v hv => ?_).resolve_left fun e => u0 ?_
    · refine Submodule.span_induction (p := fun v _ => r g *ᵥ v ∈ Submodule.span ℂ (Set.range fun g => r g *ᵥ u))
        ?_ (by simp) (fun a b _ _ ha hb => by rw [Matrix.mulVec_add]; exact add_mem ha hb)
        (fun c a _ ha => by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ ha) hv
      rintro _ ⟨h, rfl⟩
      rw [Matrix.mulVec_mulVec, ← map_mul]
      exact Submodule.subset_span ⟨_, rfl⟩
    · have : u ∈ Submodule.span ℂ (Set.range fun g => r g *ᵥ u) := Submodule.subset_span ⟨1, by simp⟩
      rw [e] at this
      exact (Submodule.mem_bot ℂ).1 this
  have le : (⊤ : Submodule ℂ (Fin d₀ → ℂ)) ≤ LinearMap.range Ψ := by
    rw [← top]; exact Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact mem g)
  calc d₀ = Module.finrank ℂ (⊤ : Submodule ℂ (Fin d₀ → ℂ)) := by simp
    _ ≤ Module.finrank ℂ (LinearMap.range Ψ) := Submodule.finrank_mono le
    _ ≤ Module.finrank ℂ (Fin N → U₀) := LinearMap.finrank_range_le _
    _ = N * Module.finrank ℂ U₀ := by simp [Module.finrank_pi_fintype]

end abs
end ArtinGaloisProofs.UnitaryFormDimension
