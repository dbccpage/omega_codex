import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private theorem exists_lap_eq_of_im_eq_zero (hD : Dirichlet) (hW : WeakLaws) (hT : Thom) (hE : Exact)
    (S : Surf) (ν : S.C → ℂ) (hν : S.IsSmoothEverywhere 1 1 ν) (h0 : S.int ν = 0) (hr : ∀ P, (ν P).im = 0) :
    ∃ u, S.IsSmoothEverywhere 0 0 u ∧ S.lap u = ν := by
  obtain ⟨a, ha, hda, horth⟩ := hD S ν hν h0 hr
  have hb : S.IsSmoothEverywhere 0 1 (fun P => conj (a P)) := fun P => (ha P).conj
  have hcl : S.IsClosedForm a (fun P => conj (a P)) := by
    refine ⟨ha, hb, ?_⟩
    funext P
    rw [Surf.del_conj, hda]
    exact (Complex.conj_eq_iff_im.mpr (hr P)).symm
  have hper : ∀ P J, S.Joins P P J → J a (fun P => conj (a P)) = 0 := by
    intro P J hJ
    obtain ⟨f, β, hw, hth⟩ := hT S P P J hJ
    rw [sub_self] at hw
    obtain ⟨hf, hf0, hβ⟩ := ((hW S).1 0 f β hw).2.2.1 rfl
    have hcl' := ((hW S).2 f hf hf0).2
    rw [← hβ] at hcl'
    have h1 := horth _ _ hcl'
    have h2 := hth a _ hcl
    have h3 : ((S.int fun R => β R * a R) - S.int fun R => S.del 0 f R / f R * conj (a R)) = 0 := by
      rw [sub_eq_zero, show (fun R => β R * a R) = fun R => a R * β R from funext fun R => mul_comm _ _, h1]
      congr 1
      funext R
      rw [Pi.div_apply, mul_comm]
    rw [h3] at h2
    exact (mul_eq_zero.mp h2.symm).resolve_left (by exact_mod_cast Real.pi_ne_zero)
  obtain ⟨u, hu, hdu, -⟩ := (hE S a _ hcl).1 hper
  refine ⟨u, hu, ?_⟩
  show S.delBar₂ 1 (S.del 0 u) = ν
  rw [hdu, hda]

private theorem poisson_of_dirichlet (hD : Dirichlet) (hW : WeakLaws) (hT : Thom) (hE : Exact)
    (S : Surf) : S.Poisson := by
  intro ν hν h0
  have hi : S.AreaIntegrable ν := Surf.areaIntegrable_of_surfaceContDiffAt fun P => (hν P).surfaceContDiffAt_of_smoothAt 0
  obtain ⟨u₁, hu₁, hl₁⟩ := exists_lap_eq_of_im_eq_zero hD hW hT hE S
    (fun Q => 2⁻¹ * (ν Q + conj (ν Q))) (fun P => ((hν P).add (hν P).conj).const_mul 2⁻¹)
    (by rw [Surf.int_const_mul, Surf.int_add hi hi.conj, Surf.int_conj, h0]; simp)
    (fun P => by simp [Complex.mul_im])
  obtain ⟨u₂, hu₂, hl₂⟩ := exists_lap_eq_of_im_eq_zero hD hW hT hE S
    (fun Q => (2⁻¹ * -I) * (ν Q + (-1) * conj (ν Q)))
    (fun P => ((hν P).add ((hν P).conj.const_mul (-1))).const_mul (2⁻¹ * -I))
    (by rw [Surf.int_const_mul, Surf.int_add hi (hi.conj.const_mul (-1)), Surf.int_const_mul,
      Surf.int_conj, h0]; simp)
    (fun P => by simp [Complex.mul_im, Complex.mul_re])
  refine ⟨fun Q => u₁ Q + I * u₂ Q, fun P => (hu₁ P).add ((hu₂ P).const_mul I), ?_⟩
  have hdel : S.del 0 (fun Q => u₁ Q + I * u₂ Q) = fun Q => S.del 0 u₁ Q + I * S.del 0 u₂ Q := by
    funext Q
    rw [Surf.del_add ((hu₁ Q).surfaceContDiffAt_of_smoothAt 1) (((hu₂ Q).const_mul I).surfaceContDiffAt_of_smoothAt 1), Surf.del_const_mul]
  funext P
  show S.delBar₂ 1 (S.del 0 (fun Q => u₁ Q + I * u₂ Q)) P = ν P
  rw [hdel, Surf.delBar_add ((hu₁ P).del.surfaceContDiffAt_of_smoothAt 1) (((hu₂ P).del.const_mul I).surfaceContDiffAt_of_smoothAt 1),
    Surf.delBar_const_mul]
  have e₁ : S.delBar₂ 1 (S.del 0 u₁) P = 2⁻¹ * (ν P + conj (ν P)) := congrFun hl₁ P
  have e₂ : S.delBar₂ 1 (S.del 0 u₂) P = (2⁻¹ * -I) * (ν P + (-1) * conj (ν P)) := congrFun hl₂ P
  rw [e₁, e₂]
  linear_combination (2⁻¹ * (conj (ν P) - ν P)) * Complex.I_sq

private theorem dbar_of_poisson [UptoEnergy] {S : Surf} (hP : S.Poisson) : S.Dbar := by
  intro β hβ horth
  obtain ⟨u, hu, hlu⟩ := hP (S.del 1 β) (fun P => (hβ P).del) (Surf.int_del fun P => (hβ P).surfaceContDiffAt_of_smoothAt 1)
  have hγ : ∀ P, S.SmoothAt 0 1 (fun Q => β Q + (-1) * S.delBar₂ 0 u Q) P :=
    fun P => (hβ P).add ((hu P).delBar_smoothAt.const_mul (-1))
  have hdγ : ∀ P, S.del 1 (fun Q => β Q + (-1) * S.delBar₂ 0 u Q) P = 0 := by
    intro P
    rw [Surf.del_add ((hβ P).surfaceContDiffAt_of_smoothAt 1) (((hu P).delBar_smoothAt.const_mul (-1)).surfaceContDiffAt_of_smoothAt 1), Surf.del_const_mul,
      Surf.del_delBar_eq_laplacian ((hu P).surfaceContDiffAt_of_smoothAt 2), hlu]
    ring
  have hdbγ : ∀ P, S.delBar₂ 1 (fun Q => conj (β Q + (-1) * S.delBar₂ 0 u Q)) P = 0 := by
    intro P
    rw [Surf.delBar_conj, hdγ P, map_zero]
  have hhol : ∀ P, S.HolAt 1 (fun Q => conj (β Q + (-1) * S.delBar₂ 0 u Q)) P := fun P =>
    Surf.holAt_of_delBar_eq_zero (((hγ P).conj).surfaceContDiffAt_of_smoothAt 1) (Filter.Eventually.of_forall hdbγ)
  have h1 := horth _ hhol
  have h2 := Surf.integral_mul_delBar (S := S) (p := 1) (a := fun Q => conj (β Q + (-1) * S.delBar₂ 0 u Q))
    (b := u) (fun P => ((hγ P).conj).surfaceContDiffAt_of_smoothAt 1) (fun P => (hu P).surfaceContDiffAt_of_smoothAt 1)
  simp only [sub_self, hdbγ, zero_mul, Surf.int_zero, neg_zero] at h2
  have hi1 : S.AreaIntegrable fun P => conj (β P + (-1) * S.delBar₂ 0 u P) * β P :=
    Surf.areaIntegrable_of_surfaceContDiffAt fun P => by simpa using (((hγ P).conj.mul (hβ P)).surfaceContDiffAt_of_smoothAt 0)
  have hi2 : S.AreaIntegrable fun P => conj (β P + (-1) * S.delBar₂ 0 u P) * S.delBar₂ 0 u P :=
    Surf.areaIntegrable_of_surfaceContDiffAt fun P => by simpa using (((hγ P).conj.mul (hu P).delBar_smoothAt).surfaceContDiffAt_of_smoothAt 0)
  have hn : S.nsq (fun Q => conj (β Q + (-1) * S.delBar₂ 0 u Q)) = 0 := by
    have e : (fun P => conj (β P + (-1) * S.delBar₂ 0 u P) * conj (conj (β P + (-1) * S.delBar₂ 0 u P))) =
        fun P => conj (β P + (-1) * S.delBar₂ 0 u P) * β P +
          (-1) * (conj (β P + (-1) * S.delBar₂ 0 u P) * S.delBar₂ 0 u P) := by
      funext P
      rw [Complex.conj_conj]
      ring
    rw [Surf.nsq, e, Surf.int_add hi1 (hi2.const_mul (-1)), Surf.int_const_mul, h1, h2]
    simp
  have hz := Surf.eq_zero_of_formNormSq_eq_zero (fun P => ((hγ P).conj).surfaceContDiffAt_of_smoothAt 0) hn
  refine ⟨u, hu, funext fun P => ?_⟩
  have hP0 : conj (β P + (-1) * S.delBar₂ 0 u P) = 0 := congrFun hz P
  rw [map_eq_zero] at hP0
  linear_combination -hP0

theorem Abel.solvable_proof [UptoEnergy] : Dirichlet → WeakLaws → Thom → Exact → Solvable := by
  intro hD hW hT hE S
  have hP := poisson_of_dirichlet hD hW hT hE S
  exact ⟨hP, dbar_of_poisson hP⟩

end AbcNumberFields.Torelli
