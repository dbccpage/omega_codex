import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices

theorem split_of_basis {K U V W : Type} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (d0 : U →ₗ[K] V) (d1 : V →ₗ[K] W) (h01 : d1 ∘ₗ d0 = 0) {m : ℕ} (z : Fin m → V)
    (hz : ∀ j, d1 (z j) = 0) (hind : ∀ c : Fin m → K, ∑ j, c j • z j ∈ LinearMap.range d0 → c = 0)
    (hspan : ∀ v, d1 v = 0 → ∃ c : Fin m → K, v - ∑ j, c j • z j ∈ LinearMap.range d0) :
    ∃ (π : Fin m → V →ₗ[K] K) (σ : V →ₗ[K] U) (τ : W →ₗ[K] V), (∀ j, π j ∘ₗ d0 = 0) ∧
      (∀ j l, π j (z l) = if j = l then 1 else 0) ∧
      LinearMap.id = ∑ j, (π j).smulRight (z j) + d0 ∘ₗ σ + τ ∘ₗ d1 := by
  classical
  have hB : ∀ u, d1 (d0 u) = 0 := fun u => LinearMap.congr_fun h01 u
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective d1.rangeRestrict (LinearMap.range_rangeRestrict d1)
  obtain ⟨q, hq⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range d1).subtype (Submodule.ker_subtype _)
  let τ : W →ₗ[K] V := s ∘ₗ q
  have hτ : ∀ v, d1 (τ (d1 v)) = d1 v := by
    intro v
    have e1 : q (d1 v) = d1.rangeRestrict v := by
      have := LinearMap.congr_fun hq (d1.rangeRestrict v)
      simpa using this
    have e2 := LinearMap.congr_fun hs (q (d1 v))
    have e3 : d1 (s (q (d1 v))) = ((d1.rangeRestrict (s (q (d1 v))) : LinearMap.range d1) : W) := rfl
    simp only [τ, LinearMap.comp_apply]
    rw [e3]
    have e2' : d1.rangeRestrict (s (q (d1 v))) = q (d1 v) := e2
    rw [e2', e1]
    rfl
  obtain ⟨σ0, hσ0⟩ := LinearMap.exists_rightInverse_of_surjective d0.rangeRestrict (LinearMap.range_rangeRestrict d0)
  have hσ0' : ∀ b : LinearMap.range d0, d0 (σ0 b) = b := fun b => by
    have := congrArg Subtype.val (LinearMap.congr_fun hσ0 b)
    simpa using this
  let g : (Fin m → K) × LinearMap.range d0 →ₗ[K] V :=
    Fintype.linearCombination K z ∘ₗ LinearMap.fst K _ _ + (LinearMap.range d0).subtype ∘ₗ LinearMap.snd K _ _
  have hg : ∀ x, g x = ∑ j, x.1 j • z j + (x.2 : V) := fun x => by
    simp [g, Fintype.linearCombination_apply]
  have hgZ : ∀ x, g x ∈ LinearMap.ker d1 := by
    intro x
    obtain ⟨u, hu⟩ := x.2.2
    rw [LinearMap.mem_ker, hg, map_add, map_sum, ← hu, hB]
    simp [hz]
  let Φ : (Fin m → K) × LinearMap.range d0 →ₗ[K] LinearMap.ker d1 := LinearMap.codRestrict (LinearMap.ker d1) g hgZ
  have hΦ : ∀ x, (Φ x : V) = ∑ j, x.1 j • z j + (x.2 : V) := fun x => hg x
  have inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : ∑ j, x.1 j • z j + (x.2 : V) = 0 := by rw [← hΦ, hx]; rfl
    have h2 : ∑ j, x.1 j • z j ∈ LinearMap.range d0 := by
      rw [eq_neg_of_add_eq_zero_left h1]; exact Submodule.neg_mem _ x.2.2
    have h3 : x.1 = 0 := hind _ h2
    have h4 : (x.2 : V) = 0 := by simpa [h3] using h1
    exact Prod.ext h3 (Subtype.ext h4)
  have surj : Function.Surjective Φ := by
    intro w
    obtain ⟨c, hc⟩ := hspan w w.2
    refine ⟨(c, ⟨_, hc⟩), Subtype.ext ?_⟩
    rw [hΦ]
    simp
  let e := LinearEquiv.ofBijective Φ ⟨inj, surj⟩
  have hPm : ∀ v, v - τ (d1 v) ∈ LinearMap.ker d1 := fun v => by simp [hτ]
  let P : V →ₗ[K] LinearMap.ker d1 := LinearMap.codRestrict (LinearMap.ker d1) (LinearMap.id - τ ∘ₗ d1) hPm
  have hP : ∀ v, (P v : V) = v - τ (d1 v) := fun v => rfl
  have he : ∀ x, (e x : V) = ∑ j, x.1 j • z j + (x.2 : V) := fun x => hΦ x
  refine ⟨fun j => LinearMap.proj j ∘ₗ LinearMap.fst K _ _ ∘ₗ e.symm.toLinearMap ∘ₗ P,
    σ0 ∘ₗ LinearMap.snd K _ _ ∘ₗ e.symm.toLinearMap ∘ₗ P, τ, ?_, ?_, ?_⟩
  · intro j
    ext u
    have h1 : e.symm (P (d0 u)) = (0, d0.rangeRestrict u) := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [he, hP, hB, map_zero, sub_zero]
      simp
    simp [h1]
  · intro j l
    have h1 : e.symm (P (z l)) = (Pi.single l 1, 0) := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [he, hP, hz, map_zero, sub_zero]
      simp [Pi.single_apply]
    simp [h1, Pi.single_apply]
  · ext v
    have h1 := he (e.symm (P v))
    rw [LinearEquiv.apply_symm_apply, hP] at h1
    simp only [LinearMap.id_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_proj, Function.eval, LinearMap.fst_apply, LinearMap.snd_apply, hσ0']
    rw [← h1]
    abel

end ArtinAllFieldsProofs.ComplexesToMatrices
