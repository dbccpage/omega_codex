import Gln.AnabelianGeometry.Foundations.Ordinarity.TraceFormula.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem isAutActionOnForms_apply_apply_of_inverse {k F : Type u} [Field k] [Field F] [Algebra k F] {σ τ : ConstantPreservingAut₃ k F}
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

theorem aut_commutes_cartier (q : ℕ) : AutCommutesCartier.{u} q := by
  intro k F _ _ _ _ _ hq _ hF g _ _ _ _ hC C hCa σ P P' hP hP' ω
  obtain ⟨-, -, -, hChar, hSpan, hFrob, -, -, -, -, -, -, -, -, -, -, -, hPlace, -, -, -, -⟩ := hC
  have hi : ∀ f, σ.σ (σ.inv.σ f) = f := fun f => σ.σ.apply_symm_apply f
  have inv2 : ∀ η, P' (P η) = η := isAutActionOnForms_apply_apply_of_inverse hP' hP (fun f => σ.σ.symm_apply_apply f)
  have hC' : IsCartier q (P.comp (C.comp P')) := by
    refine ⟨fun f η => ?_, fun f => ?_, fun f => ?_⟩
    · simp only [AddMonoidHom.comp_apply]
      rw [hP'.smul, map_pow, hCa.semi, hP.smul, hi]
    · simp only [AddMonoidHom.comp_apply]
      rw [hP'.d, hCa.exact, map_zero]
    · simp only [AddMonoidHom.comp_apply]
      rw [hP'.smul, hP'.d, map_pow, hCa.log, hP.d, hi]
  have q2 := hq.two_le
  have huniq : ∀ C1 C2 : KaehlerDifferential k F →+ KaehlerDifferential k F,
      IsCartier q C1 → IsCartier q C2 → ∀ η, C1 η = C2 η := by
    intro C1 C2 h1 h2 η
    obtain ⟨V, t, ht⟩ := hPlace k F hq hF
    obtain ⟨h, rfl⟩ := hSpan k F hq hF V t ht η
    obtain ⟨gg, rfl⟩ := hFrob k F hq hF V t ht h
    rw [hChar k F hq hF C1 h1 t gg ⟨q - 1, by omega⟩ rfl,
      hChar k F hq hF C2 h2 t gg ⟨q - 1, by omega⟩ rfl]
  calc P (C ω) = P (C (P' (P ω))) := by rw [inv2]
    _ = (P.comp (C.comp P')) (P ω) := rfl
    _ = C (P ω) := huniq _ _ hC' hCa (P ω)

end O
end PadicSections
