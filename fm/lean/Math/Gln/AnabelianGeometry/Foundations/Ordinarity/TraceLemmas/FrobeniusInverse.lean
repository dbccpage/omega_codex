import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem isAutActionOnForms_rightInverse {k F : Type u} [Field k] [Field F] [Algebra k F] {σ τ : ConstantPreservingAut₃ k F}
    {P Q : KaehlerDifferential k F →+ KaehlerDifferential k F} (hP : IsAutActionOnForms σ P) (hQ : IsAutActionOnForms τ Q)
    (hστ : ∀ f, σ.σ (τ.σ f) = f) : ∀ ω, P (Q ω) = ω := by
  let L : KaehlerDifferential k F →ₗ[F] KaehlerDifferential k F :=
    { toFun := fun ω => P (Q ω)
      map_add' := fun a b => by simp only [map_add]
      map_smul' := fun f ω => by
        simp only [RingHom.id_apply]
        rw [hQ.smul, hP.smul, hστ] }
  have hL : L = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    show P (Q (dd (k := k) x)) = dd (k := k) x
    rw [hQ.d, hP.d, hστ]
  intro ω
  exact LinearMap.congr_fun hL ω

theorem autActionOnForms_inverse (q : ℕ) : FormActionInverse.{u} q := by
  intro k F _ _ _ _ _ _ _ _ g _ _ _ _ σ P P' hP hP'
  exact isAutActionOnForms_rightInverse hP hP' (fun f => σ.σ.apply_symm_apply f)

end O
end PadicSections
