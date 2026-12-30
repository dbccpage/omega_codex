import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.WeilDeligneDuality
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.UnramifiedTwist
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField IsDedekindDomain
open scoped Matrix
open LocalCorrespondence LocalCorrespondence.LF
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality

def extIso {x y : LF} (φ : x.K ≃+* y.K) (hφ : Continuous φ) : Ext x y where
  f := φ.toRingHom
  cont := hφ
  b := IsAlgClosure.equivOfEquiv x.Kb y.Kb φ
  comm a := IsAlgClosure.equivOfEquiv_algebraMap _ _ φ a

theorem extIso_deg {x y : LF} (φ : x.K ≃+* y.K) (hφ : Continuous φ) : (extIso φ hφ).deg = 1 := by
  letI := φ.toRingHom.toAlgebra
  let L : x.K ≃ₗ[x.K] y.K :=
    { φ with map_smul' := fun a b => map_mul φ a b }
  exact L.finrank_eq.symm.trans (Module.finrank_self _)

variable {x y : LF}

def pushforwardGaloisAut (e : Ext x y) (hs : Function.Surjective e.f) (g : x.Kb ≃ₐ[x.K] x.Kb) : y.Kb ≃ₐ[y.K] y.Kb :=
  AlgEquiv.ofRingEquiv (f := (e.b.symm.trans g.toRingEquiv).trans e.b) fun b => by
    obtain ⟨a, rfl⟩ := hs b
    show e.b (g (e.b.symm (algebraMap _ _ (e.f a)))) = _
    rw [← e.comm a, RingEquiv.symm_apply_apply, g.commutes, e.comm]

def pushforwardGaloisProdIntHom (e : Ext x y) (hs : Function.Surjective e.f) :
    (x.Kb ≃ₐ[x.K] x.Kb) × Multiplicative ℤ →* (y.Kb ≃ₐ[y.K] y.Kb) × Multiplicative ℤ where
  toFun w := (pushforwardGaloisAut e hs w.1, w.2)
  map_one' := Prod.ext (AlgEquiv.ext fun z => show e.b (e.b.symm z) = z from e.b.apply_symm_apply z) rfl
  map_mul' a b := Prod.ext (AlgEquiv.ext fun z =>
    show e.b (a.1 (b.1 (e.b.symm z))) = e.b (a.1 (e.b.symm (e.b (b.1 (e.b.symm z))))) by
      rw [RingEquiv.symm_apply_apply]) rfl

theorem push_mem (e : Ext x y) (hs : Function.Surjective e.f) (hq : x.q = y.q) (w : x.W) :
    pushforwardGaloisProdIntHom e hs w.1 ∈ y.W := by
  have : x.W ≤ y.W.comap (pushforwardGaloisProdIntHom e hs) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro g ⟨g2, gz⟩
    refine Subgroup.subset_closure ⟨g2, fun ζ m hm hz => ?_⟩
    show e.b (g.1 (e.b.symm ζ)) = _
    rw [gz (e.b.symm ζ) m hm (by rw [hq, ← map_pow, hz]), map_pow, RingEquiv.apply_symm_apply, hq]
  exact this w.2

theorem im_up (e : Ext x y) (hs : Function.Surjective e.f) (hq : x.q = y.q) (w : x.W) :
    ∃ w' : y.W, e.Im w' w ∧ deg w' = deg w :=
  ⟨⟨_, push_mem e hs hq w⟩, fun z => show e.b (w.1.1 z) = e.b (w.1.1 (e.b.symm (e.b z))) by
    rw [RingEquiv.symm_apply_apply], rfl⟩

def extInv (e : Ext x y) (φ : x.K ≃+* y.K) (h : ∀ a, e.f a = φ a) (hφ : Continuous φ.symm) : Ext y x where
  f := φ.symm.toRingHom
  cont := hφ
  b := e.b.symm
  comm a := by
    apply e.b.injective
    rw [RingEquiv.apply_symm_apply, e.comm]
    show _ = algebraMap _ _ (e.f (φ.symm a))
    rw [h, RingEquiv.apply_symm_apply]

theorem im_down (e : Ext x y) (φ : x.K ≃+* y.K) (h : ∀ a, e.f a = φ a) (hφ : Continuous φ.symm) (hq : x.q = y.q)
    (w' : y.W) : ∃ w : x.W, e.Im w' w ∧ deg w' = deg w := by
  obtain ⟨w, hw, hd⟩ := im_up (extInv e φ h hφ) φ.symm.surjective hq.symm w'
  refine ⟨w, fun z => ?_, hd.symm⟩
  have := hw (e.b z)
  change e.b.symm (w'.1.1 (e.b z)) = w.1.1 (e.b.symm (e.b z)) at this
  rw [RingEquiv.symm_apply_apply] at this
  rw [← this, RingEquiv.apply_symm_apply]

variable {n : ℕ}

theorem detOn_congr (A B : Mat n) (S : Submodule ℂ (Fin n → ℂ))
    (h : ∀ a ∈ S, A.mulVecLin a = B.mulVecLin a) : detOn A S = detOn B S := by
  unfold detOn
  by_cases hA : ∀ a ∈ S, A.mulVecLin a ∈ S
  · have hB : ∀ a ∈ S, B.mulVecLin a ∈ S := fun a ha => h a ha ▸ hA a ha
    rw [dif_pos hA, dif_pos hB]
    exact congrArg LinearMap.det (LinearMap.ext fun a => Subtype.ext (h a.1 a.2))
  · rw [dif_neg hA, dif_neg fun hB => hA fun a ha => (h a ha).symm ▸ hB a ha]

theorem eps_frob {x : LF} (V : WD x n) {ε : EpsilonFactorFunction} {Φ Φ' : x.W} (hd : deg Φ = deg Φ')
    (ψ : AddChar x.K Circle) (s : ℂ) : V.eps ε Φ ψ s = V.eps ε Φ' ψ s := by
  have h : ∀ a ∈ V.inv, ∀ t : ℂ, (t • V.ρ Φ).mulVecLin a = (t • V.ρ Φ').mulVecLin a := by
    intro a ha t
    have h0 : deg (Φ⁻¹ * Φ') = 0 := by
      show -deg Φ + deg Φ' = 0
      rw [hd]; ring
    simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
      Matrix.one_mulVec, sub_eq_zero] at ha
    show (t • V.ρ Φ) *ᵥ a = (t • V.ρ Φ') *ᵥ a
    have e : V.ρ Φ' *ᵥ a = V.ρ Φ *ᵥ a := by
      conv_lhs => rw [show Φ' = Φ * (Φ⁻¹ * Φ') by group, map_mul, ← Matrix.mulVec_mulVec, ha _ h0]
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, e]
  rw [WD.eps, WD.eps, detOn_congr _ _ V.inv fun a ha => h a ha _,
    detOn_congr _ _ V.inertiaInvariantsKerMonodromy fun a ha => h a (Submodule.mem_inf.1 ha).1 _]

end ArtinGaloisProofs.SplitTateLocalConstantDuality
