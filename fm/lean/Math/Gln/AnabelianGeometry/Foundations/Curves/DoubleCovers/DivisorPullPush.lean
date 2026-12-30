import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DoubleCovers.Fibers

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticCoverDivisor

open PadicSections.B QuadraticCoverFibre

variable {k C Y : Type} [Field k] [Field C] [Field Y] [Algebra k C] [Algebra k Y]
  [Algebra C Y] [IsScalarTower k C Y] [IsAlgClosed k] (hC : IsFunField k C) (hY : IsFunField k Y)

def divisorPullbackHom : HDiv k C →+ HDiv k Y :=
  AddMonoidHom.mk' (PullbackExistsPrincipal.pull hC hY doubleCoverInclusion) (VDegPull.pull_add hC hY doubleCoverInclusion)

def divisorPushforwardHom : HDiv k Y →+ HDiv k C :=
  Finsupp.mapDomain.addMonoidHom (VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion)

theorem pull_push (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (D : HDiv k Y) :
    divisorPullbackHom hC hY (divisorPushforwardHom hC hY D) = D + HDiv.push (tK τ) D := by
  have e : (divisorPullbackHom hC hY).comp (divisorPushforwardHom hC hY) = AddMonoidHom.id _ + HDiv.push (tK τ) := by
    apply Finsupp.addHom_ext
    intro W b
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.id_apply]
    change PullbackExistsPrincipal.pull hC hY doubleCoverInclusion (Finsupp.mapDomain _ (Finsupp.single W b)) =
      Finsupp.single W b + Finsupp.mapDomain _ (Finsupp.single W b)
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, VDegPull.pull_single,
      pull_pt hC hY h2 τ hτ W, smul_add, Finsupp.smul_single_one, Finsupp.smul_single_one]
  exact DFunLike.congr_fun e D

theorem pull_inj {D : HDiv k C} (h : divisorPullbackHom hC hY D = 0) : D = 0 := by
  ext V
  obtain ⟨W, rfl⟩ := VBelowMap.zP_surjective hC hY doubleCoverInclusion V
  have h1 := DFunLike.congr_fun h W
  change PullbackExistsPrincipal.pull hC hY doubleCoverInclusion D W = 0 at h1
  rw [pull_apply] at h1
  rcases mul_eq_zero.1 h1 with h3 | h3
  · exact absurd h3 (VDegPull.pullback_eP_pos hC hY doubleCoverInclusion W).ne'
  · simpa using h3

omit [IsAlgClosed k] in
theorem div_push (s : ConstantPreservingAut₃ k Y) {f : Y} {D : HDiv k Y} (hD : IsDivOf k Y f D) :
    IsDivOf k Y (s.σ f) (HDiv.push s D) := by
  intro W t ht
  obtain ⟨V, rfl⟩ : ∃ V, HPlace.push s V = W := ⟨_, HPlace.push_inv s W⟩
  rw [HDiv.push_apply, ← map_zpow₀, HPlace.push_eq_iff, map_zpow₀, map_zpow₀,
    RingEquiv.symm_apply_apply]
  exact hD V _ (IsUnif.of_push s V ht)

theorem div_uniq {L : Type} [Field L] [Algebra k L] (hL : IsFunField k L) {f : L}
    {D D' : HDiv k L} (hD : IsDivOf k L f D) (hD' : IsDivOf k L f D') : D = D' := by
  ext V
  rw [← PadicSections.K.ord_eq_of_isDivOf₂ hL hD V, ← PadicSections.K.ord_eq_of_isDivOf₂ hL hD' V]

omit [IsAlgClosed k] in
theorem div_mul {L : Type} [Field L] [Algebra k L] {f g : L} {D E : HDiv k L}
    (hD : IsDivOf k L f D) (hE : IsDivOf k L g E) :
    IsDivOf k L (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, hD V t ht, hE V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem pullH_mem_principal {D : HDiv k C} (hD : D ∈ Prin k C) : divisorPullbackHom hC hY D ∈ Prin k Y := by
  obtain ⟨f, hf, hfD⟩ := hD
  refine ⟨doubleCoverInclusion f, ?_, PullbackExistsPrincipal.isDivOf_pullback_principal hC hY doubleCoverInclusion f D _ hfD (PullbackExistsPrincipal.pull_spec hC hY doubleCoverInclusion D)⟩
  simpa using hf

theorem pushH_mem_principal (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) {D : HDiv k Y}
    (hD : D ∈ Prin k Y) : divisorPushforwardHom hC hY D ∈ Prin k C := by
  obtain ⟨h, hh, hhD⟩ := hD
  have hτh : τ h ≠ 0 := by simpa using hh
  have hN : τ (h * τ h) = h * τ h := by
    have := QuadraticCoverGalois.sq h2 τ hτ
    rw [map_mul, mul_comm]
    congr 1
    change (τ * τ) h = h
    rw [this]; rfl
  obtain ⟨c, hc⟩ := QuadraticCoverGalois.fixed_mem h2 τ hτ _ hN
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact mul_ne_zero hh hτh hc.symm
  obtain ⟨Dc, hDc⟩ := PadicSections.K.exists_isDivOf_of_ne_zero₃ hC hc0
  have h1 : IsDivOf k Y (h * τ h) (D + HDiv.push (tK τ) D) :=
    div_mul hhD (div_push (tK τ) hhD)
  have h2' : IsDivOf k Y (doubleCoverInclusion c) (divisorPullbackHom hC hY Dc) :=
    PullbackExistsPrincipal.isDivOf_pullback_principal hC hY doubleCoverInclusion c Dc _ hDc (PullbackExistsPrincipal.pull_spec hC hY doubleCoverInclusion Dc)
  have hzc : ((doubleCoverInclusion : C →ₐ[k] Y) c : Y) = h * τ h := hc
  rw [hzc] at h2'
  have e := div_uniq hY h2' h1
  rw [← pull_push hC hY h2 τ hτ D] at e
  have e2 : divisorPushforwardHom hC hY D = Dc := by
    have := pull_inj hC hY (D := divisorPushforwardHom hC hY D - Dc) (by rw [map_sub, ← e, sub_self])
    exact sub_eq_zero.1 this
  rw [e2]
  exact ⟨c, hc0, hDc⟩

end QuadraticCoverDivisor
end G
end PadicSections
