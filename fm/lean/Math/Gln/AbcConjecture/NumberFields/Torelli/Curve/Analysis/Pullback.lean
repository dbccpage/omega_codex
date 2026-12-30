import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped Topology ComplexConjugate

namespace SurfaceIsoTensorPullback

private lemma param_comp_loc {S S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) (P : S.C) :
    S'.Param (σ ∘ S.loc P) (chartAt ℂ P).target :=
  i.fwd _ _ (S.param_loc P)

private lemma pull_back {S S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) {ψ : ℂ → S.C}
    {U : Set ℂ} {p q : ℤ} {a' : S'.C → ℂ} (hψ : S.Param ψ U) {z : ℂ} (hz : z ∈ U) :
    S.pull p q (S.back S' σ p q a') ψ z = S'.pull p q a' (σ ∘ ψ) z := by
  obtain ⟨τ, hτa, hτz, -, hτe⟩ :=
    hψ.trans hz (S.param_loc (ψ z)) (S.pt_mem (ψ z)) (S.loc_pt (ψ z))
  have hmem : τ z ∈ (chartAt ℂ (ψ z)).target := hτz ▸ S.pt_mem (ψ z)
  have h1 : S.pull p q (S.back S' σ p q a') ψ z =
      S.pull p q (S.back S' σ p q a') (S.loc (ψ z) ∘ τ) z := (S.pull_congr hτe).eq_of_nhds
  have h2 : S'.pull p q a' (σ ∘ ψ) z = S'.pull p q a' ((σ ∘ S.loc (ψ z)) ∘ τ) z :=
    (S'.pull_congr (hτe.fun_comp σ)).eq_of_nhds
  rw [h1, h2, (S.param_loc _).pull_comp hτa.differentiableAt hmem,
    (param_comp_loc i _).pull_comp hτa.differentiableAt hmem, hτz]
  congr 2
  exact S.chartCoeff_center p q _ (ψ z)

private lemma chartCoeff_pullback {S S' : Surf} {σ : S.C ≃ₜ S'.C} (i : S.IsIso S' σ) (P : S.C) (p q : ℤ)
    (a' : S'.C → ℂ) :
    S.rd p q (S.back S' σ p q a') P =ᶠ[𝓝 (S.pt P)] S'.pull p q a' (σ ∘ S.loc P) :=
  Filter.eventually_of_mem ((chartAt ℂ P).open_target.mem_nhds (S.pt_mem P))
    fun _ hz => pull_back i (S.param_loc P) hz

private lemma comp_loc_pt {S S' : Surf} (σ : S.C ≃ₜ S'.C) (P : S.C) :
    (σ ∘ S.loc P) (S.pt P) = σ P := by
  simp [S.loc_pt]

private lemma contDiffAt_iff_of_eventuallyEq {f g : ℂ → ℂ} {x : ℂ} {n : WithTop ℕ∞}
    (e : f =ᶠ[𝓝 x] g) : ContDiffAt ℝ n f x ↔ ContDiffAt ℝ n g x :=
  ⟨fun h => h.congr_of_eventuallyEq e.symm, fun h => h.congr_of_eventuallyEq e⟩

end SurfaceIsoTensorPullback

open SurfaceIsoTensorPullback in
theorem surfaceIsoLemmas_holds : SurfaceIsoLemmasOf := by
  intro _
  refine
    { Surf_IsIso_symm := ?_, Surf_IsIso_pull_back := ?_, Surf_IsIso_back_back := ?_,
      Surf_IsIso_back_zero := ?_, Surf_IsIso_back_mul := ?_, Surf_IsIso_holAt_iff := ?_,
      Surf_IsIso_meromorphicAt_iff := ?_, Surf_IsIso_ord_eq := ?_, Surf_IsIso_contDiffAt_iff := ?_,
      Surf_IsIso_smoothAt_iff := ?_, Surf_IsIso_del_back := ?_, Surf_IsIso_delBar_pullback := ?_ }
  · intro S S' σ i
    exact ⟨fun ψ U h => i.inv ψ U h, fun ψ U h => by simpa using i.fwd ψ U h⟩
  · intro S ψ U p q S' σ i a' hψ z hz
    exact pull_back i hψ hz
  · intro S p q S' σ i a'
    funext Q
    have hψ : S.Param (σ.symm ∘ S'.loc Q) (chartAt ℂ Q).target := i.inv _ _ (S'.param_loc Q)
    have h := pull_back (p := p) (q := q) (a' := a') i hψ (S'.pt_mem Q)
    have hc : σ ∘ (σ.symm ∘ S'.loc Q) = S'.loc Q := by
      funext z
      simp
    rw [hc] at h
    exact h.trans (S'.chartCoeff_center p q a' Q)
  · intro S S' σ i a'
    funext P
    show S'.pull 0 0 a' (σ ∘ S.loc P) (S.pt P) = a' (σ P)
    rw [S'.pull_zero]
    exact congrArg a' (comp_loc_pt σ P)
  · intro S p q S' σ i a' b' p' q'
    funext P
    exact (param_comp_loc i P).pull_mul (S.pt_mem P)
  · intro S P p S' σ i a'
    have e := (param_comp_loc i P).holAt_iff (a := a') (p := p) (S.pt_mem P)
    rw [comp_loc_pt] at e
    rw [e]
    exact analyticAt_congr (chartCoeff_pullback i P p 0 a')
  · intro S P p S' σ i a'
    have e := (param_comp_loc i P).merAt_iff (a := a') (p := p) (S.pt_mem P)
    rw [comp_loc_pt] at e
    rw [e]
    show MeromorphicAt (S.rd p 0 (S.back S' σ p 0 a') P) (S.pt P) ↔ _
    have h := (chartCoeff_pullback i P p 0 a').filter_mono (nhdsWithin_le_nhds (s := {S.pt P}ᶜ))
    exact ⟨fun m => MeromorphicAt.congr m h, fun m => MeromorphicAt.congr m h.symm⟩
  · intro S P p S' σ i a'
    have e := (param_comp_loc i P).ord_eq (a := a') (p := p) (S.pt_mem P)
    rw [comp_loc_pt] at e
    rw [e]
    exact meromorphicOrderAt_congr ((chartCoeff_pullback i P p 0 a').filter_mono nhdsWithin_le_nhds)
  · intro S P p q S' σ i a' n
    have e := (param_comp_loc i P).surfaceContDiffAt_iff_contDiffAt_pull (a := a') (p := p) (q := q) (n := n) (S.pt_mem P)
    rw [comp_loc_pt] at e
    rw [e]
    exact contDiffAt_iff_of_eventuallyEq (chartCoeff_pullback i P p q a')
  · intro S P p q S' σ i a'
    have e := (param_comp_loc i P).smoothAt_iff (a := a') (p := p) (q := q) (S.pt_mem P)
    rw [comp_loc_pt] at e
    rw [e]
    exact eventually_congr ((Filter.EventuallyEq.eventuallyEq_nhds (chartCoeff_pullback i P p q a')).mono
      fun _ h => contDiffAt_iff_of_eventuallyEq h)
  · intro S q S' σ i a'
    funext P
    show dz (S.rd 0 q (S.back S' σ 0 q a') P) (S.pt P) =
      S'.pull 1 q (S'.del q a') (σ ∘ S.loc P) (S.pt P)
    rw [wirtingerDz_congr (chartCoeff_pullback i P 0 q a'), (param_comp_loc i P).pull_del (S.pt_mem P)]
  · intro S p S' σ i a'
    funext P
    show dzBar (S.rd p 0 (S.back S' σ p 0 a') P) (S.pt P) =
      S'.pull p 1 (S'.delBar₂ p a') (σ ∘ S.loc P) (S.pt P)
    rw [dzBar_congr (chartCoeff_pullback i P p 0 a'), (param_comp_loc i P).pull_delBar (S.pt_mem P)]

end AbcNumberFields.Torelli
