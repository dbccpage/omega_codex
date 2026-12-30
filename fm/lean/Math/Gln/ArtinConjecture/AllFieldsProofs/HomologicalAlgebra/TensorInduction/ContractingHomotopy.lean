import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.Statement
import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.TensorInduction.TensorPowers

set_option autoImplicit false

namespace ArtinAllFieldsLemmas.TensorInducedFreeResolution

open Finsupp

variable {X : ℕ → Type}

theorem exists_lift {α β : Type} {M : Type} [AddCommGroup M] [Module ℤ M]
    (d : (β →₀ ℤ) →ₗ[ℤ] M) (f : (α →₀ ℤ) →ₗ[ℤ] M) (h : ∀ c, f c ∈ LinearMap.range d) :
    ∃ s : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ), ∀ c, d (s c) = f c := by
  choose v hv using fun a => h (single a 1)
  refine ⟨onB v, fun c => ?_⟩
  have : d ∘ₗ onB v = f := finsupp_linearMap_ext_single_one fun a => by simp [extendOnBasis_single, hv]
  exact LinearMap.congr_fun this c

variable {d : ∀ i : ℕ, (X (i + 1) →₀ ℤ) →ₗ[ℤ] (X i →₀ ℤ)} {ε : (X 0 →₀ ℤ) →ₗ[ℤ] ℤ}
  {u : X 0 →₀ ℤ}

theorem exists_contraction (hu : ε u = 1) (h0 : LinearMap.range (d 0) = LinearMap.ker ε)
    (h : ∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)) :
    ∃ s : ∀ i, (X i →₀ ℤ) →ₗ[ℤ] (X (i + 1) →₀ ℤ),
      (∀ c, d 0 (s 0 c) + ε c • u = c) ∧ ∀ i c, s i (d i c) + d (i + 1) (s (i + 1) c) = c := by
  let P : ∀ i, ((X i →₀ ℤ) →ₗ[ℤ] (X (i + 1) →₀ ℤ)) → Prop :=
    fun i s => ∀ c, d i (s (d i c)) = d i c
  have base : ∃ s, P 0 s ∧ ∀ c, d 0 (s c) + ε c • u = c := by
    obtain ⟨s, hs⟩ := exists_lift (d 0) (LinearMap.id - ε.smulRight u) fun c => by
      rw [h0, LinearMap.mem_ker]
      simp [hu]
    refine ⟨s, fun c => ?_, fun c => by simp [hs]⟩
    have : ε (d 0 c) = 0 := by
      rw [← LinearMap.mem_ker, ← h0]
      exact ⟨c, rfl⟩
    simp [hs, this]
  have step : ∀ i (s : {s // P i s}), ∃ t : {t // P (i + 1) t},
      ∀ c, s.1 (d i c) + d (i + 1) (t.1 c) = c := by
    rintro i ⟨s, hP⟩
    obtain ⟨t, ht⟩ := exists_lift (d (i + 1)) (LinearMap.id - s ∘ₗ d i) fun c => by
      rw [h i, LinearMap.mem_ker]
      simp [hP c]
    refine ⟨⟨t, fun c => ?_⟩, fun c => by simp [ht]⟩
    have : d i (d (i + 1) c) = 0 := by
      rw [← LinearMap.mem_ker, ← h i]
      exact ⟨c, rfl⟩
    simp [ht, this]
  obtain ⟨s0, hP0, hs0⟩ := base
  choose F hF using step
  let S : ∀ i, {s // P i s} := fun i => Nat.rec ⟨s0, hP0⟩ F i
  exact ⟨fun i => (S i).1, hs0, fun i c => hF i (S i) c⟩

noncomputable def jn (X : ℕ → Type) (i : ℕ) : (X i →₀ ℤ) →ₗ[ℤ] ((Σ i, X i) →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (Sigma.mk i)

theorem degreeInclusion_single (i : ℕ) (x : X i) : jn X i (single x 1) = single ⟨i, x⟩ 1 := by
  simp [jn]

noncomputable def sumDifferential (d : ∀ i : ℕ, (X (i + 1) →₀ ℤ) →ₗ[ℤ] (X i →₀ ℤ)) :
    ((Σ i, X i) →₀ ℤ) →ₗ[ℤ] ((Σ i, X i) →₀ ℤ) :=
  onB fun y => match y with
    | ⟨0, _⟩ => 0
    | ⟨n + 1, x⟩ => jn X n (d n (single x 1))

theorem gluedDifferential_degree_zero (c : X 0 →₀ ℤ) : sumDifferential d (jn X 0 c) = 0 := by
  have h : sumDifferential d ∘ₗ jn X 0 = 0 := finsupp_linearMap_ext_single_one fun x => by simp [degreeInclusion_single, sumDifferential, extendOnBasis_single]
  exact LinearMap.congr_fun h c

theorem gluedDifferential_inclusion_succ (n : ℕ) (c : X (n + 1) →₀ ℤ) : sumDifferential d (jn X (n + 1) c) = jn X n (d n c) := by
  have h : sumDifferential d ∘ₗ jn X (n + 1) = jn X n ∘ₗ d n :=
    finsupp_linearMap_ext_single_one fun x => by simp [degreeInclusion_single, sumDifferential, extendOnBasis_single]
  exact LinearMap.congr_fun h c

noncomputable def eY (ε : (X 0 →₀ ℤ) →ₗ[ℤ] ℤ) : ((Σ i, X i) →₀ ℤ) →ₗ[ℤ] ℤ :=
  onB fun y => match y with
    | ⟨0, x⟩ => ε (single x 1)
    | ⟨_ + 1, _⟩ => 0

theorem gluedAugmentation_degree_zero (c : X 0 →₀ ℤ) : eY ε (jn X 0 c) = ε c := by
  have h : eY ε ∘ₗ jn X 0 = ε := finsupp_linearMap_ext_single_one fun x => by simp [degreeInclusion_single, eY, extendOnBasis_single]
  exact LinearMap.congr_fun h c

theorem gluedAugmentation_inclusion_succ (n : ℕ) (c : X (n + 1) →₀ ℤ) : eY ε (jn X (n + 1) c) = 0 := by
  have h : eY ε ∘ₗ jn X (n + 1) = 0 := finsupp_linearMap_ext_single_one fun x => by simp [degreeInclusion_single, eY, extendOnBasis_single]
  exact LinearMap.congr_fun h c

noncomputable def hY (s : ∀ i, (X i →₀ ℤ) →ₗ[ℤ] (X (i + 1) →₀ ℤ)) :
    ((Σ i, X i) →₀ ℤ) →ₗ[ℤ] ((Σ i, X i) →₀ ℤ) :=
  onB fun y => jn X (y.1 + 1) (s y.1 (single y.2 1))

theorem gluedHomotopy_inclusion (s : ∀ i, (X i →₀ ℤ) →ₗ[ℤ] (X (i + 1) →₀ ℤ)) (i : ℕ) (c : X i →₀ ℤ) :
    hY s (jn X i c) = jn X (i + 1) (s i c) := by
  have h : hY s ∘ₗ jn X i = jn X (i + 1) ∘ₗ s i :=
    finsupp_linearMap_ext_single_one fun x => by simp [degreeInclusion_single, hY, extendOnBasis_single]
  exact LinearMap.congr_fun h c

theorem degreeSign_inclusion (i : ℕ) (c : X i →₀ ℤ) :
    degreeSign (fun y : Σ i, X i => y.1) (jn X i c) = (-1 : ℤ) ^ i • jn X i c := by
  have h : degreeSign (fun y : Σ i, X i => y.1) ∘ₗ jn X i = (-1 : ℤ) ^ i • jn X i :=
    finsupp_linearMap_ext_single_one fun x => by simp [degreeInclusion_single, degreeSign, extendOnBasis_single]
  exact LinearMap.congr_fun h c

noncomputable def glue (d : ∀ i : ℕ, (X (i + 1) →₀ ℤ) →ₗ[ℤ] (X i →₀ ℤ))
    (ε : (X 0 →₀ ℤ) →ₗ[ℤ] ℤ) (u : X 0 →₀ ℤ)
    (s : ∀ i, (X i →₀ ℤ) →ₗ[ℤ] (X (i + 1) →₀ ℤ))
    (hdd : ∀ i c, d i (d (i + 1) c) = 0) (hed : ∀ c, ε (d 0 c) = 0) (hu : ε u = 1)
    (hs0 : ∀ c, d 0 (s 0 c) + ε c • u = c)
    (hs : ∀ i c, s i (d i c) + d (i + 1) (s (i + 1) c) = c) : Cx (Σ i, X i) where
  deg y := y.1
  d := sumDifferential d
  h := hY s
  e := eY ε
  u := jn X 0 u
  dd c := by
    have h : sumDifferential d ∘ₗ sumDifferential d = 0 := finsupp_linearMap_ext_single_one fun y => by
      obtain ⟨i, x⟩ := y
      rw [← degreeInclusion_single]
      rcases i with _ | _ | i <;> simp [gluedDifferential_degree_zero, gluedDifferential_inclusion_succ, hdd]
    exact LinearMap.congr_fun h c
  ed c := by
    have h : eY ε ∘ₗ sumDifferential d = 0 := finsupp_linearMap_ext_single_one fun y => by
      obtain ⟨i, x⟩ := y
      rw [← degreeInclusion_single]
      rcases i with _ | _ | i <;> simp [gluedDifferential_degree_zero, gluedDifferential_inclusion_succ, gluedAugmentation_degree_zero, gluedAugmentation_inclusion_succ, hed]
    exact LinearMap.congr_fun h c
  eu := by rw [gluedAugmentation_degree_zero, hu]
  du := gluedDifferential_degree_zero u
  homotopy c := by
    have h : sumDifferential d ∘ₗ hY s + hY s ∘ₗ sumDifferential d + (eY ε).smulRight (jn X 0 u) = LinearMap.id :=
      finsupp_linearMap_ext_single_one fun y => by
        obtain ⟨i, x⟩ := y
        rw [← degreeInclusion_single]
        rcases i with _ | i
        · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
            gluedHomotopy_inclusion, gluedDifferential_inclusion_succ, gluedDifferential_degree_zero, map_zero, add_zero, gluedAugmentation_degree_zero, LinearMap.id_apply]
          rw [← map_smul, ← map_add, hs0]
        · simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smulRight_apply,
            gluedHomotopy_inclusion, gluedDifferential_inclusion_succ, gluedAugmentation_inclusion_succ, zero_smul, add_zero, LinearMap.id_apply]
          rw [← map_add, add_comm (d (i + 1) _) _, hs]
    exact LinearMap.congr_fun h c
  jd c := by
    have h : sumDifferential d ∘ₗ degreeSign (fun y : Σ i, X i => y.1) =
        -(degreeSign (fun y : Σ i, X i => y.1) ∘ₗ sumDifferential d) := finsupp_linearMap_ext_single_one fun y => by
      obtain ⟨i, x⟩ := y
      rw [← degreeInclusion_single]
      rcases i with _ | i <;>
        simp [degreeSign_inclusion, gluedDifferential_degree_zero, gluedDifferential_inclusion_succ, pow_succ, -zsmul_eq_mul]
    exact LinearMap.congr_fun h c
  jh c := by
    have h : hY s ∘ₗ degreeSign (fun y : Σ i, X i => y.1) =
        -(degreeSign (fun y : Σ i, X i => y.1) ∘ₗ hY s) := finsupp_linearMap_ext_single_one fun y => by
      obtain ⟨i, x⟩ := y
      rw [← degreeInclusion_single]
      simp [degreeSign_inclusion, gluedHomotopy_inclusion, pow_succ, -zsmul_eq_mul]
    exact LinearMap.congr_fun h c
  ju := by simp [degreeSign_inclusion]
  ej c := by
    have h : eY ε ∘ₗ degreeSign (fun y : Σ i, X i => y.1) = eY ε := finsupp_linearMap_ext_single_one fun y => by
      obtain ⟨i, x⟩ := y
      rw [← degreeInclusion_single]
      rcases i with _ | i <;> simp [degreeSign_inclusion, gluedAugmentation_degree_zero, gluedAugmentation_inclusion_succ]
    exact LinearMap.congr_fun h c
  d_deg y z hz := by
    classical
    obtain ⟨i, x⟩ := y
    rcases i with _ | i
    · rw [sumDifferential, extendOnBasis_single] at hz
      simp at hz
    · rw [sumDifferential, extendOnBasis_single] at hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hz)
      rfl
  e_deg y hy := by
    obtain ⟨i, x⟩ := y
    rcases i with _ | i
    · exact absurd rfl hy
    · simp [eY, extendOnBasis_single]

end ArtinAllFieldsLemmas.TensorInducedFreeResolution
