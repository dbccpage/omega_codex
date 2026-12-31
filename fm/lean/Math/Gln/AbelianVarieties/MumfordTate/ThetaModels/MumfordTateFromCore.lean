import Gln.AbelianVarieties.MumfordTate.ThetaModels.MumfordTateTensorFromCore
import Gln.AbelianVarieties.MumfordTate.ThetaModels.HodgeTateValue
import Gln.AbelianVarieties.MumfordTate.ThetaModels.PointConjugates
import Gln.AbelianVarieties.MumfordTate.ThetaModels.TateTensorRationality
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.ZariskiClosure
import Gln.AbelianVarieties.MumfordTate.ThetaModels.MumfordTateIdealComparison
import Gln.AbelianVarieties.MumfordTate.ThetaModels.TorsionConjugationLaw

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

theorem genus_pos_of_point (z : Pt g) : 0 < g := by
  rcases Nat.eq_zero_or_pos g with rfl | h
  · exact (z.X.ψ_ne (Matrix.ext fun i => i.elim0)).elim
  · exact h

open Abc.ThetaFunction Abc.ComplexTorus Abc.Galois Abc.AbelianVariety Abc.AbelianVariety.Torus
  AlgebraicGeometry Bridge in
theorem mumfordTate (core : CoreGen) : MumfordTate := by
  intro K _ e A g hg U s u hu b l hl
  rcases Nat.eq_zero_or_pos g with rfl | g0
  · refine ⟨⊥, inferInstance, fun F _ _ => Set.ext fun p => ?_⟩
    have : IsEmpty (Fin (0 + 0) × Fin (0 + 0)) := ⟨fun s => s.1.elim0⟩
    rw [mumfordTateIdeal_eq_vanishingIdeal (ξ := 0) fun z x => ⟨fun _ => Matrix.ext fun i => i.elim0, fun _ j => j.elim0⟩]
    constructor
    · intro hp σ h _ R _
      refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ hp)
      rintro _ ⟨q, hq, rfl⟩
      have h0 := hq 1 (one_mem _)
      rw [q.eq_C_of_isEmpty, MvPolynomial.aeval_C, map_eq_zero] at h0
      rw [q.eq_C_of_isEmpty, h0]
      simp
    · intro hp
      have h0 := hp (RingEquiv.refl ℂ) (fun _ _ => rfl) (fun _ _ => rfl) 0 fun _ j => j.elim0
      rw [p.eq_C_of_isEmpty, MvPolynomial.eval_C] at h0
      rw [p.eq_C_of_isEmpty, h0, map_zero]
      exact zero_mem _
  subst hg
  obtain ⟨Ω, j, t⟩ := exists_isUniformization A e rfl
  obtain ⟨κ, hκ, rfl⟩ := Sieg.exists_frame t.sg
  obtain ⟨U₀, t₀, u₀, N, hu₀, N0, hj⟩ := t.exp
  obtain ⟨k₁, d, d0, k₂⟩ := t.ker
  have H := holomorphic_of_isExp hu₀
  have mem := hu.mem
  rw [map_zero, ← map_zero u₀] at mem
  obtain ⟨M, hM⟩ : DifferentiableAt ℂ (fun z i => sectionValue (u₀ z).toSchemeHom U (s i)) 0 :=
    differentiableAt_pi.2 fun i => (H.hol U (s i) mem).2
  have fac := (isExp_lattice_conjugate_factor hu).2.2 _ u₀ M H hM
  obtain ⟨P, hP⟩ := t.sg.exists_continuousLinearEquiv_periodMap
  let L₀ := (M.toLinearMap.restrictScalars ℝ) ∘ₗ (N.mulVecLin.restrictScalars ℝ) ∘ₗ
    P.toLinearEquiv.toLinearMap ∘ₗ (spL _).toLinearMap
  have hL : ∀ x, u (L₀ x) = j (sp x) := fun x => by
    rw [hj, fac, ← hP]; rfl
  have h₁ : ∀ x, u (L₀ x) = 0 → ∀ a, ∃ m : ℤ, x a = m := fun x hx =>
    split_mem_realLattice_iff.1 (k₁ ((hL x).symm.trans hx))
  have inj : Function.Injective L₀ := (injective_iff_map_eq_zero _).2 fun x hx => by
    ext a
    by_contra n
    obtain ⟨m, hm⟩ := h₁ ((1 / (2 * x a)) • x) (by rw [map_smul, hx, smul_zero, map_zero]) a
    have n' : x a ≠ 0 := n
    have : (2 * m : ℤ) = 1 := by
      rw [Pi.smul_apply, smul_eq_mul] at hm
      field_simp at hm
      exact_mod_cast hm.symm
    omega
  let L := L₀.linearEquivOfInjective inj (by
    rw [← P.toLinearEquiv.finrank_eq, (spL _).finrank_eq])
  have Lx : ∀ x, L x = M (N *ᵥ (NormalizedPeriodMatrix (per (cx κ)) *ᵥ rc x)) := fun x => by
    rw [periodMatrix_eq_blockPeriodMatrix, periodMatrix_mulVec_ofReal_eq_periodPoint, ← hP]; rfl
  have hξ : ∀ x, L (FrameComplexStructure₅ κ *ᵥ x) = I • L x := fun x => by
    have : rc (FrameComplexStructure₅ κ *ᵥ x) = cx (FrameComplexStructure₅ κ) *ᵥ rc x := by
      ext i; simp [rc, cx, mulVec, dotProduct]
    rw [Lx, Lx, this, mulVec_mulVec _ (NormalizedPeriodMatrix _), periodMatrix_mul_complexStructure hκ, smul_mulVec, mulVec_smul, map_smul]
  obtain ⟨Q, rfl, hQ⟩ := exists_pt g0 hκ (conjugation_torsionPoint_eq_mulVec t)
  have := Q.fin
  obtain ⟨F₀, f0, hF₀⟩ := Pt.group (fun g y => y.tensorAll (facts g) (fun x => x.ratAll core)
    fun m k hk hs => special_pt (genus_pos_of_point y) hk hs) (fun _ y => y.htValue) Q Q.hasConj l
  refine ⟨Q.K ⊔ F₀, inferInstance, fun F hF le => Set.ext fun p => ?_⟩
  refine mumford_tate_ideal_comparison u hu.surj b L h₁ (G := fun σ => ∀ z ∈ K, σ (e z) = e z)
    (fun _ h => conjugation A h) Q.X (fun γ n n0 => ?_) hξ (le_sup_left.trans le)
    (hF₀ F hF (le_sup_right.trans le)) p
  · obtain ⟨V, ⟨h, hV⟩, hV'⟩ := hQ γ n n0
    refine ⟨V, ⟨h, fun m => ?_⟩, hV'⟩
    have e4 : ∀ m : Fin (varietyDimension A + varietyDimension A) → ℤ,
        (fun a => ((((4 : ℤ) • m) a : ℤ) : ℝ) / (4 * n : ℕ)) = fun a => (m a : ℝ) / n :=
      fun m => funext fun a => by
        simp only [Pi.smul_apply, smul_eq_mul]
        push_cast
        exact mul_div_mul_left _ _ (by norm_num)
    have := hV ((4 : ℤ) • m)
    rw [mulVec_smul, e4, e4, ← hL, ← hL] at this
    exact this

end MumfordTateTateForms
