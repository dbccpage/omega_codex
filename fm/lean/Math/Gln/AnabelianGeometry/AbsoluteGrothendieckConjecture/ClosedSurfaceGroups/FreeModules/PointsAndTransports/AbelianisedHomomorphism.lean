import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeModules.Notation

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Pn
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def abModPowerKernel {X : Ctx p} (M : Mod X) (hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w)
    (k : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ M.V ∧ ∀ i, (p : ℤ_[p]) ^ k ∣ M.ab v i}
  mul_mem' := by
    rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
    refine ⟨M.V.mul_mem hv hw, fun i => ?_⟩
    rw [hadd v hv w hw]; exact dvd_add (hv' i) (hw' i)
  one_mem' := by
    refine ⟨M.V.one_mem, fun i => ?_⟩
    have h := congrFun (hadd 1 M.V.one_mem 1 M.V.one_mem) i
    rw [mul_one, Pi.add_apply] at h
    have : M.ab 1 i = 0 := by linear_combination -h
    rw [this]; exact dvd_zero _
  inv_mem' := by
    rintro v ⟨hv, hv'⟩
    refine ⟨M.V.inv_mem hv, fun i => ?_⟩
    have h1 := congrFun (hadd 1 M.V.one_mem 1 M.V.one_mem) i
    rw [mul_one, Pi.add_apply] at h1
    have h := congrFun (hadd v hv v⁻¹ (M.V.inv_mem hv)) i
    rw [mul_inv_cancel, Pi.add_apply] at h
    have : M.ab v⁻¹ i = -M.ab v i := by linear_combination -h - h1
    rw [this]; exact dvd_neg.mpr (hv' i)

theorem isOpen_abModPowerKernel {X : Ctx p} (M : Mod X) (hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w)
    (hVo : IsOpen (M.V : Set X.F)) (hc : ∀ i, ContinuousOn (fun y => M.ab y i) (M.V : Set X.F)) (k : ℕ) :
    IsOpen ((abModPowerKernel M hadd k : Subgroup X.F) : Set X.F) := by
  have : ((abModPowerKernel M hadd k : Subgroup X.F) : Set X.F) =
      ⋂ i, ((M.V : Set X.F) ∩ (fun y => M.ab y i) ⁻¹' {a : ℤ_[p] | (p : ℤ_[p]) ^ k ∣ a}) := by
    ext v
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, SetLike.mem_coe]
    constructor
    · rintro ⟨hv, hv'⟩ i; exact ⟨hv, hv' i⟩
    · intro h
      exact ⟨(h ⟨0, by omega⟩).1, fun i => (h i).2⟩
  rw [this]
  exact isOpen_iInter_of_finite fun i => (hc i).isOpen_inter_preimage hVo (isOpen_setOf_pow_dvd₃ k)

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Pn
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Pn
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem ab_comp_cocycle_isHom (hR : GaussFieldAbelConverse.RestrictionStatement) (X : Ctx p) (M : Mod X) (z : Pt M) (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) :
    z.G.IsContinuousHomOnOpenSubgroup (fun δ => M.ab (cc δ.1)) := by
  classical
  obtain ⟨hVo, -, act, c, up, U, hP, -⟩ := M.ex
  have hadd : ∀ v ∈ M.V, ∀ w ∈ M.V, M.ab (v * w) = M.ab v + M.ab w :=
    fun v hv w hw => funext fun i => (hP.2.2.1 i).2 v hv w hw
  have hcont : ∀ i, ContinuousOn (fun y => M.ab y i) (M.V : Set X.F) := fun i => (hP.2.2.1 i).1
  obtain ⟨-, -, -, -, hRr⟩ := hR p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hlift : ∀ δ : z.G.De, δ.1 x0 = x0 → δ.1 ∈ isometricAutFixing A.H := fun δ hx =>
    ⟨δ.2.1, fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a (A.H_le ha)⟩
  have hres1 : ∀ (δ : z.G.De) (hx : δ.1 x0 = x0), res ⟨δ.1, hlift δ hx⟩ = 1 := fun δ hx =>
    (hone _).2 fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a ha
  have hcc1 : cc 1 = 1 := by
    have h := hcoc 1 1 1 (by simp)
    simp only [mul_one, map_one, MulAut.one_apply, OneMemClass.coe_one] at h
    exact mul_eq_left.mp h.symm
  refine ⟨{x0}, fun s hs => ?_, fun σ τ hσ hτ => ?_, fun k => ?_⟩
  · rw [Finset.mem_singleton] at hs; subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
  · have hσx : σ.1 x0 = x0 := hσ x0 (Finset.mem_singleton_self _)
    have hτx : τ.1 x0 = x0 := hτ x0 (Finset.mem_singleton_self _)
    have h := hcoc ⟨σ.1, hlift σ hσx⟩ ⟨τ.1, hlift τ hτx⟩ 1 (by rw [hres1 σ hσx]; simp)
    have e : (σ * τ).1 = ((⟨σ.1, hlift σ hσx⟩ : isometricAutFixing A.H) * ⟨τ.1, hlift τ hτx⟩).1 := rfl
    show M.ab (cc (σ * τ).1) = M.ab (cc σ.1) + M.ab (cc τ.1)
    rw [e, h, map_one, MulAut.one_apply]
    exact hadd _ (hV ⟨σ.1, hlift σ hσx⟩) _ (hV ⟨τ.1, hlift τ hτx⟩)
  · obtain ⟨T', hT'alg, hT'⟩ := hfac (abModPowerKernel M hadd k) (isOpen_abModPowerKernel M hadd hVo hcont k)
    refine ⟨insert x0 T', fun s hs => ?_, fun σ hσ => ?_⟩
    · rcases Finset.mem_insert.mp hs with hs | hs
      · subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
      · obtain ⟨q, hq0, hq, hqs⟩ := hT'alg s hs
        exact isAlgebraicOverSubfield_trans_of_genOver hL ⟨q, hq0, fun n => A.H_le (hq n), hqs⟩
    · have hσx : σ.1 x0 = x0 := hσ x0 (Finset.mem_insert_self _ _)
      have h := hT' ⟨σ.1, hlift σ hσx⟩ 1 fun s hs => by
        rw [hσ s (Finset.mem_insert_of_mem hs)]; rfl
      simp only [OneMemClass.coe_one, hcc1] at h
      have hm : cc σ.1 ∈ abModPowerKernel M hadd k := by
        have h2 := QuotientGroup.eq.mp h
        rw [mul_one] at h2
        exact (Subgroup.inv_mem_iff _).mp h2
      exact hm.2

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Pn
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Pn
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem eta_of_twisted_coboundary_solution (hR : GaussFieldAbelConverse.RestrictionStatement) (hHy : EtaExistsUnique p) (hCL1 : ClassesOfPoint p) (X : Ctx p) (M : Mod X) (z : Pt M)
    (L : Subfield z.G.CC) (x0 : z.G.CC)
    (F : Polynomial z.G.CC) (hL : GaussFieldAbelConverse.GenOver z.G.FF L x0 F) (A : GaussFieldAbelConverse.GaussFieldArithmeticForm (z.G.ext hL))
    (res : isometricAutFixing A.H →* A.U) (cc : RingAut z.G.CC → X.F) (hres : GaussFieldAbelConverse.IsRes A res)
    (hV : ∀ σ : isometricAutFixing A.H, cc σ.1 ∈ M.V)
    (hcoc : ∀ (σ τ : isometricAutFixing A.H) (u : X.H0), (u : padicInertiaSubgroup p) = res σ → cc (σ * τ).1 = cc σ.1 * X.ρ u (cc τ.1))
    (hfac : ∀ W : Subgroup X.F, IsOpen (W : Set X.F) →
      factorsThroughFiniteQuotient A.H fun σ => (QuotientGroup.mk (cc σ.1) : X.F ⧸ W)) (x : z.G.CC)
    (hx : ∀ σ : isometricAutFixing A.H,
      z.G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 x - x = - z.β (M.ab (cc σ.1))) :
    z.eta x = - z.G.hy (fun δ => M.ab (cc δ.1)) := by
  classical
  have hG := ab_comp_cocycle_isHom hR X M z L x0 F hL A res cc hres hV hcoc hfac
  obtain ⟨-, hβc, hβl, -⟩ := hCL1 X M z
  obtain ⟨-, hlin2, hneg, -⟩ := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Ch.pointMap_padicInt_linear hβl
  obtain ⟨cβ, hcβ, hcβ'⟩ := hβc
  have hinj : ∀ a a' : M.B, z.β a = z.β a' → a = a' := by
    intro a a' h
    have h1 : z.β (a - a') = 0 := by rw [sub_eq_add_neg, hlin2, hneg, h, add_neg_cancel]
    have h2 := hcβ' (a - a')
    rw [h1, norm_zero] at h2
    have h3 : ‖a - a'‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - a')]) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  obtain ⟨-, -, -, -, hRr⟩ := hR p z.G.CC (z.G.ext hL) A
  have hone := (hRr res hres).2.1
  have hlift : ∀ δ : z.G.De, δ.1 x0 = x0 → δ.1 ∈ isometricAutFixing A.H := fun δ hx =>
    ⟨δ.2.1, fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a (A.H_le ha)⟩
  have hres1 : ∀ (δ : z.G.De) (hx : δ.1 x0 = x0), res ⟨δ.1, hlift δ hx⟩ = 1 := fun δ hx =>
    (hone _).2 fun a ha => ringAut_fixes_of_genOver hL δ.1 δ.2.2 hx a ha
  set κ : z.G.De → M.B := fun δ => M.ab (cc δ.1) with hκ
  obtain ⟨-, hH, -⟩ := hHy (M.d + 1) M.h z.G
  obtain ⟨-, -, -, hπc, -⟩ := hH κ hG
  obtain ⟨hGπ, hπ⟩ := hπc M.h (-LinearMap.id)
  obtain ⟨-, hgerm, -⟩ := hH _ hGπ
  have hEv : z.G.HoldsOnOpenGaussSubgroup (fun δ => z.P x δ = (fun σ => (-LinearMap.id : M.B →ₗ[ℤ_[p]] M.B) (κ σ)) δ) := by
    refine ⟨{x0}, fun s hs => ?_, fun δ hδ => ?_⟩
    · rw [Finset.mem_singleton] at hs; subst hs; exact isAlgebraicOverSubfield_generator_of_genOver hL
    · have hδx : δ.1 x0 = x0 := hδ x0 (Finset.mem_singleton_self _)
      have h := hx ⟨δ.1, hlift δ hδx⟩
      rw [hres1 δ hδx] at h
      simp only [OneMemClass.coe_one, chi, map_one, Units.val_one, one_mul] at h
      have hex : ∃ a, z.β a = δ.1 x - x := ⟨-κ δ, by rw [hneg, ← h]⟩
      have hs := Classical.epsilon_spec hex
      apply hinj
      change z.β (z.G.PP z.β x δ) = _
      rw [show z.G.PP z.β x δ = Classical.epsilon fun a => z.β a = δ.1 x - x from rfl, hs]
      simp only [LinearMap.neg_apply, LinearMap.id_apply]
      rw [hneg, ← h]
  obtain ⟨-, hhy⟩ := hgerm (z.P x) hEv
  unfold Pt.eta
  rw [hhy]
  funext i k
  rw [hπ i k]
  simp [Pi.single_apply]

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Pn
end

section

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Pn
open AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenSplittingMarkedGroup
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem beta_mem_gaussField_of_point {X : Ctx p} {M : Mod X} (z : Pt M) (a : M.B) : z.β a ∈ z.G.FF :=
  Subfield.sum_mem _ fun j _ => Subfield.mul_mem _ (theta_apply_mem_gaussField_FF z.G j) (solution_io_mem_FF z.G _)

theorem beta_eq_coboundary_of_eta_killed {X : Ctx p} {M : Mod X} (z : Pt M) (κ : z.G.De → M.B) (u : Fin M.h → z.G.CC)
    (σ : z.G.De)
    (hE : ∀ i, z.G.zp (κ σ i) - ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) = σ.1 (u i) - u i)
    (h0 : ∀ k, ∑ j, z.G.θ j * z.G.frm (z.c j) (fun i => z.G.hy κ i k) = 0) :
    z.β (κ σ) = σ.1 (∑ j, z.G.θ j * z.G.frm (z.c j) u) - ∑ j, z.G.θ j * z.G.frm (z.c j) u := by
  have hfix : ∀ a ∈ z.G.FF, σ.1 a = a := σ.2.2
  simp only [map_sum, map_mul, GF.frm, hfix _ (theta_apply_mem_gaussField_FF z.G _), hfix _ (solution_io_mem_FF z.G _)]
  have e1 : ∀ i, σ.1 (u i) = z.G.zp (κ σ i) - ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) + u i :=
    fun i => by rw [hE i]; ring
  simp only [e1]
  have key : ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) *
      ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) = 0 := by
    have : ∀ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) =
        ∑ k, z.G.θ k * z.G.zp (z.G.κ k σ) * (z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.hy κ i k) := by
      intro j
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.mul_sum]
    have := h0 k
    simp only [GF.frm] at this
    rw [this, mul_zero]
  have hβ : z.β (κ σ) = ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.zp (κ σ i) := by
    unfold Pt.β form
    simp only [map_sum, map_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    rfl
  rw [hβ]
  have hR : ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * (z.G.zp (κ σ i) -
        ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) + u i) -
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * u i =
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * z.G.zp (κ σ i) -
      ∑ j, z.G.θ j * ∑ i, z.G.io (z.c j i) * ∑ k, z.G.hy κ i k * z.G.θ k * z.G.zp (z.G.κ k σ) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hR, key, sub_zero]

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.W71.Pn
end
