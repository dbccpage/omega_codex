import Gln.ArtinConjecture.AllFieldsProofs.Statements.LocalEulerCharacteristic.FiniteExtensionCoefficients
set_option autoImplicit false

open ArtinSoluble.P PadicHodge
open ArtinGalois.TateEulerLimit
open scoped Matrix

namespace ArtinGaloisProofs.LimitEulerDescent
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Form
variable {H : Subgroup (Γ p)} {U : Type} [AddCommGroup U] [Module (Qp p) U] {ρ : Γ p → Module.End (Qp p) U}
  {d : ℕ} (bs : Module.Basis (Fin d) (Qp p) U) {E : IntermediateField ℚ_[p] (Qp p)}
  (hR : ArtinGalois.IwasawaControlTateDuality.RatRep H E bs ρ)

def rationalFormMatrix (g : Γ p) : Matrix (Fin d) (Fin d) E := by
  classical
  exact fun i j => if hg : g ∈ H then ⟨LinearMap.toMatrix bs bs (ρ g) i j, hR g hg i j⟩ else (1 : Matrix _ _ E) i j

include hR in
theorem rationalFormMatrix_map {g : Γ p} (hg : g ∈ H) :
    (rationalFormMatrix bs hR g).map (algebraMap E (Qp p)) = LinearMap.toMatrix bs bs (ρ g) := by
  ext i j; simp [rationalFormMatrix, hg]

def rationalFormRep (g : Γ p) : Module.End E (Fin d → E) := Matrix.toLin' (rationalFormMatrix bs hR g)

def iota : (Fin d → E) →+ U where
  toFun v := bs.equivFun.symm (fun i => (v i : Qp p))
  map_zero' := by simp
  map_add' v w := by rw [← map_add]; rfl

theorem matrix_eq_of_map_algebraMap_eq {M N : Matrix (Fin d) (Fin d) E}
    (h : M.map (algebraMap E (Qp p)) = N.map (algebraMap E (Qp p))) : M = N :=
  Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

theorem isRepF (hρ : IsRep H ρ) : IsRepF H (rationalFormRep bs hR) := by
  refine ⟨?_, fun a ha b hb => ?_, fun φ u => ?_⟩
  · have : rationalFormMatrix bs hR 1 = 1 := matrix_eq_of_map_algebraMap_eq (by
      rw [rationalFormMatrix_map bs hR H.one_mem, hρ.one, LinearMap.toMatrix_one, Matrix.map_one _ (map_zero _) (map_one _)])
    rw [rationalFormRep, this, Matrix.toLin'_one]; rfl
  · have : rationalFormMatrix bs hR (a * b) = rationalFormMatrix bs hR a * rationalFormMatrix bs hR b := matrix_eq_of_map_algebraMap_eq (by
      rw [rationalFormMatrix_map bs hR (H.mul_mem ha hb), Matrix.map_mul, rationalFormMatrix_map bs hR ha, rationalFormMatrix_map bs hR hb,
        hρ.mul a ha b hb, LinearMap.toMatrix_mul])
    rw [rationalFormRep, this, Matrix.toLin'_mul]; rfl
  · have hent : ∀ i j, ContinuousOn (fun g => rationalFormMatrix bs hR g i j) H := by
      intro i j
      rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
      refine (hρ.cont (bs.coord i) (bs j)).congr fun g hg => ?_
      simp [rationalFormMatrix, show g ∈ H from hg, LinearMap.toMatrix_apply]
    have e : ∀ g, φ (rationalFormRep bs hR g u) =
        ∑ i, (∑ j, rationalFormMatrix bs hR g i j * u j) * φ (fun k => if i = k then 1 else 0) := by
      intro g
      rw [LinearMap.pi_apply_eq_sum_univ φ]
      simp [rationalFormRep, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
    refine (continuousOn_finsetSum _ fun i _ =>
      (continuousOn_finsetSum _ fun j _ => (hent i j).mul continuousOn_const).mul continuousOn_const).congr
        fun g _ => e g

theorem isBC : IsBC p (E := E) (H := H) (rationalFormRep bs hR) ρ (iota bs) := by
  refine ⟨fun c v => ?_, ?_, fun g hg v => ?_⟩
  · simp only [iota, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [← map_smul]
    congr 1
  · have hb : ⇑(iota bs) ∘ ⇑(Pi.basisFun E (Fin d)) = ⇑bs := by
      funext i
      simp [iota, Pi.single_apply, Module.Basis.equivFun_symm_apply, apply_ite]
    refine ⟨d, Pi.basisFun E (Fin d), ?_, ?_⟩
    · rw [hb]; exact bs.linearIndependent
    · rw [hb]; exact bs.span_eq
  · apply bs.equivFun.injective
    have hw : ⇑(bs.repr (iota bs v)) = fun i => (v i : Qp p) := by
      have := bs.equivFun.apply_symm_apply (fun i => (v i : Qp p))
      rwa [Module.Basis.equivFun_apply] at this
    have e1 : bs.equivFun (ρ g (iota bs v)) = LinearMap.toMatrix bs bs (ρ g) *ᵥ (fun i => (v i : Qp p)) := by
      rw [Module.Basis.equivFun_apply, ← LinearMap.toMatrix_mulVec_repr bs bs (ρ g), hw]
    have e2 : bs.equivFun (iota bs (rationalFormRep bs hR g v)) = fun i => ((rationalFormMatrix bs hR g *ᵥ v) i : Qp p) := by
      simp only [iota, AddMonoidHom.coe_mk, ZeroHom.coe_mk, LinearEquiv.apply_symm_apply, rationalFormRep,
        Matrix.toLin'_apply]
    rw [e1, e2, ← rationalFormMatrix_map bs hR hg]
    funext i
    simp [Matrix.mulVec, dotProduct]
end Form

theorem baseChangeEuler_of_inv_of_h1 (hI : InvariantsBaseChangeDimension p) (hH1 : BaseChangeContinuousH1 p) : EulerCharacteristicBaseChange p := by
  intro hE H U _ _ _ ρ d bs E fd hH hρ hR
  have h3 := hE E H (Fin d → E) (rationalFormRep bs hR) fd hH (isRepF bs hR hρ)
  unfold EulerE at h3
  have h1 := hH1 E H (Fin d → E) U (rationalFormRep bs hR) ρ (iota bs) fd hH (isRepF bs hR hρ) hρ (isBC bs hR) h3.1
  have h2 := hI E H (Fin d → E) U (rationalFormRep bs hR) ρ (iota bs) fd hH (isRepF bs hR hρ) hρ (isBC bs hR)
  rw [h1, h2.1, h2.2, h3.2, Module.finrank_eq_card_basis bs, Module.finrank_fin_fun, Fintype.card_fin]

end
end ArtinGaloisProofs.LimitEulerDescent
