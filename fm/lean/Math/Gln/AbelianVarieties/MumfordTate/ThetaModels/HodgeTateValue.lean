import Gln.AbelianVarieties.MumfordTate.ThetaModels.PointTateTensors
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs
import Gln.AbelianVarieties.MumfordTate.ThetaModels.ThetaSystemSpans
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.InertiaEigenvalue
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.SpanningSystem

open Complex Matrix

namespace MumfordTateTateForms

variable {g : ℕ}

theorem Pt.htValue (z : Pt g) : HodgeTateValue z := by
  intro J _ _ l _ ι F hF c e he h
  have hn : g + g ≠ 0 := fun h0 => z.X.ψ_ne (by ext i; exact (Fin.cast h0 i).elim0)
  obtain ⟨K₁, nf₁, Θ, le₁, e1, e2, e3, e4, -⟩ := z.klein
  obtain ⟨K', nf, X, T, le, sp, im, law⟩ := Θ.exists_thetaSystem_spans hn
    (spans_normalisedThetaFunction z.sieg Θ (inv_ne_zero z.c_ne) e1 e2 e3 e4)
  let ρ : (ℂ ≃ₐ[K'] ℂ) → ℂ ≃ₐ[z.K] ℂ := fun γ =>
    AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, le (le₁ x.2)⟩
  have hr : ∀ N, N ≠ 0 → ∀ γ, X.r N γ = z.X.r N (ρ γ) := fun N hN γ => by
    obtain ⟨U, a, b⟩ := law γ N hN
    rw [← b, a (ρ γ) rfl]
  have hχ : ∀ N, N ≠ 0 → ∀ γ, X.χ N γ = z.X.χ N (ρ γ) := fun N hN γ => by
    have : NeZero N := ⟨hN⟩
    have pr : IsPrimitiveRoot (ee (1 / N)) N := by
      convert Complex.isPrimitiveRoot_exp N hN using 1
      rw [ee]; congr 1; push_cast; ring
    exact ZMod.val_injective N (pr.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      ((X.χ_spec N hN γ).symm.trans (z.X.χ_spec N hN (ρ γ))))
  have l0 : ∀ ν, l ^ ν ≠ 0 := fun ν => pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  obtain ⟨j, F', fin, hj⟩ := T.value sp im (fun N hN => by
      obtain ⟨F₁, a, b⟩ := z.cont N hN
      exact ⟨F₁, a, fun γ k => (hr N hN γ).trans (b _ k)⟩)
    (fun N hN γ => by rw [hr N hN, hχ N hN]; exact z.similitude hN _) ι F (c := fun γ => c (ρ γ)) he
    fun γ k R ⟨R₀, a, b⟩ => h (ρ γ) k R ⟨R₀, a, fun ν => (b ν).trans (hr _ (l0 ν) γ)⟩
  refine ⟨j, F' ⊔ K', inferInstance, fun γ k i => ?_⟩
  exact hj (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => k x ((le_sup_right : K' ≤ _) x.2))
    (fun x hx => k x ((le_sup_left : F' ≤ _) hx)) i

end MumfordTateTateForms
