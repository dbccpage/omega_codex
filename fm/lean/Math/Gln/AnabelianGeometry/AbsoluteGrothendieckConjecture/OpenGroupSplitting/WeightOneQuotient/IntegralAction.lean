import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.Defs

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

def rationalMatrixOfIntegral {h : ℕ} (M : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (σ : padicInertiaSubgroup p) :
    Matrix (Fin h) (Fin h) ℚ_[p] :=
  (PadicInt.Coe.ringHom (p := p)).mapMatrix (M σ)

def cl_act {h : ℕ} (G : Subgroup (padicInertiaSubgroup p)) (hG : IsOpen (G : Set (padicInertiaSubgroup p)))
    (M : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]) (h1 : M 1 = 1)
    (hmul : ∀ σ ∈ G, ∀ τ ∈ G, M (σ * τ) = M σ * M τ) : OpenInertiaAction p h where
  G := G
  G_open := hG
  hom :=
    { toFun := fun σ => LinearEquiv.ofLinearMap (Matrix.toLin' (rationalMatrixOfIntegral p M σ))
        (Matrix.toLin' (rationalMatrixOfIntegral p M (σ : padicInertiaSubgroup p)⁻¹))
        (by
          rw [← Matrix.toLin'_mul, rationalMatrixOfIntegral, rationalMatrixOfIntegral, ← map_mul, ← hmul _ σ.2 _ (G.inv_mem σ.2),
            mul_inv_cancel, h1, map_one, Matrix.toLin'_one])
        (by
          rw [← Matrix.toLin'_mul, rationalMatrixOfIntegral, rationalMatrixOfIntegral, ← map_mul, ← hmul _ (G.inv_mem σ.2) _ σ.2,
            inv_mul_cancel, h1, map_one, Matrix.toLin'_one])
      map_one' := by
        refine LinearEquiv.ext fun a => ?_
        show Matrix.toLin' (rationalMatrixOfIntegral p M ((1 : G) : padicInertiaSubgroup p)) a = a
        rw [OneMemClass.coe_one, rationalMatrixOfIntegral, h1, map_one, Matrix.toLin'_one, LinearMap.id_apply]
      map_mul' := fun σ τ => by
        refine LinearEquiv.ext fun a => ?_
        show Matrix.toLin' (rationalMatrixOfIntegral p M ((σ * τ : G) : padicInertiaSubgroup p)) a =
          Matrix.toLin' (rationalMatrixOfIntegral p M σ) (Matrix.toLin' (rationalMatrixOfIntegral p M τ) a)
        rw [Subgroup.coe_mul, rationalMatrixOfIntegral, hmul _ σ.2 _ τ.2, map_mul, Matrix.toLin'_mul,
          LinearMap.comp_apply]
        rfl }

variable {p}

theorem cl_act_G {h : ℕ} {G : Subgroup (padicInertiaSubgroup p)} {hG : IsOpen (G : Set (padicInertiaSubgroup p))}
    {M : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {h1 : M 1 = 1}
    {hmul : ∀ σ ∈ G, ∀ τ ∈ G, M (σ * τ) = M σ * M τ} : (cl_act p G hG M h1 hmul).G = G := rfl

open Classical in
theorem cl_act_in {h : ℕ} {G : Subgroup (padicInertiaSubgroup p)} {hG : IsOpen (G : Set (padicInertiaSubgroup p))}
    {M : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {h1 : M 1 = 1}
    {hmul : ∀ σ ∈ G, ∀ τ ∈ G, M (σ * τ) = M σ * M τ} {σ : padicInertiaSubgroup p} (hσ : σ ∈ G)
    (a : padicRationalSpace p h) : cl_act p G hG M h1 hmul σ a = rationalMatrixOfIntegral p M σ *ᵥ a := by
  show (if hσ : σ ∈ G then (cl_act p G hG M h1 hmul).hom ⟨σ, hσ⟩ else 1) a = _
  rw [dif_pos hσ]
  exact Matrix.toLin'_apply _ a

open Classical in
theorem cl_act_out {h : ℕ} {G : Subgroup (padicInertiaSubgroup p)} {hG : IsOpen (G : Set (padicInertiaSubgroup p))}
    {M : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {h1 : M 1 = 1}
    {hmul : ∀ σ ∈ G, ∀ τ ∈ G, M (σ * τ) = M σ * M τ} {σ : padicInertiaSubgroup p} (hσ : σ ∉ G)
    (a : padicRationalSpace p h) : cl_act p G hG M h1 hmul σ a = a := by
  show (if hσ : σ ∈ G then (cl_act p G hG M h1 hmul).hom ⟨σ, hσ⟩ else 1) a = _
  rw [dif_neg hσ]
  rfl

theorem cl_act_int {h : ℕ} {G : Subgroup (padicInertiaSubgroup p)} {hG : IsOpen (G : Set (padicInertiaSubgroup p))}
    {M : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {h1 : M 1 = 1}
    {hmul : ∀ σ ∈ G, ∀ τ ∈ G, M (σ * τ) = M σ * M τ} {σ : padicInertiaSubgroup p} (hσ : σ ∈ G)
    (x : Fin h → ℤ_[p]) (i : Fin h) :
    cl_act p G hG M h1 hmul σ (fun k => (x k : ℚ_[p])) i = ((M σ *ᵥ x) i : ℚ_[p]) := by
  rw [cl_act_in hσ, rationalMatrixOfIntegral, RingHom.mapMatrix_apply]
  exact (RingHom.map_mulVec (PadicInt.Coe.ringHom (p := p)) (M σ) x i).symm

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
