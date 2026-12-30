import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.GroupsHermitianForms

open RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TranslatePullback

variable {n : ℕ} {H : Type} [Group H] (j : GL (Fin n) ℝ →* H)

def T (g : H) (Φ : H → ℂ) : GL (Fin n) ℝ → ℂ := fun h => Φ (g * j h)

theorem lie_T (X : Matrix (Fin n) (Fin n) ℝ) (g : H) (Φ : H → ℂ) :
    lie (MonoidHom.id (GL (Fin n) ℝ)) X (T j g Φ) = T j g (lie j X Φ) := by
  funext h
  simp only [lie, T, MonoidHom.id_apply, map_mul, mul_assoc]

theorem dE_translatePullback (a b : Fin n) (g : H) (Φ : H → ℂ) :
    elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℝ)) a b (T j g Φ) = T j g (elementaryLieDerivative j a b Φ) := by
  funext h
  simp only [elementaryLieDerivative, lie_T]
  rfl

theorem fold_T (u : ℂ) (σ : Equiv.Perm (Fin n)) (g : H) (Φ : H → ℂ) (L : List (Fin n)) :
    L.foldr (fun b f x => elementaryLieDerivative (MonoidHom.id (GL (Fin n) ℝ)) (σ b) b f x
        + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) (T j g Φ)
      = T j g (L.foldr (fun b f x => elementaryLieDerivative j (σ b) b f x
        + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) * f x else 0) Φ) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    rw [List.foldr_cons, List.foldr_cons, ih]
    funext h
    simp only [dE_translatePullback]
    rfl

theorem cap_T (u : ℂ) (g : H) (Φ : H → ℂ) (h : GL (Fin n) ℝ) :
    capelli (MonoidHom.id (GL (Fin n) ℝ)) u (T j g Φ) h = capelli j u Φ (g * j h) := by
  simp only [capelli, fold_T]
  rfl

theorem smoothAt_iff_forall_translate (Φ : H → ℂ) :
    SmoothAt j Φ ↔ ∀ g, SmoothAt (MonoidHom.id (GL (Fin n) ℝ)) (T j g Φ) := by
  constructor
  · intro hs g h0
    obtain ⟨Ψ, h1, h2⟩ := hs (g * j h0)
    exact ⟨Ψ, h1, fun h => by simpa [T, mul_assoc] using h2 h⟩
  · intro hs g
    obtain ⟨Ψ, h1, h2⟩ := hs g 1
    exact ⟨Ψ, h1, fun h => by simpa [T] using h2 h⟩

theorem main : GeneralLinearForms.ClassicalMaassForms.InfinitesimalCharacterAlongIff := by
  intro n H _ j Φ l
  constructor
  · rintro ⟨hc, hs, hk⟩ g
    exact ⟨hc, (smoothAt_iff_forall_translate j Φ).mp hs g, fun u h => by
      rw [show (fun h => Φ (g * j h)) = T j g Φ from rfl, cap_T, hk]; rfl⟩
  · intro hh
    refine ⟨(hh 1).1, (smoothAt_iff_forall_translate j Φ).mpr fun g => (hh g).2.1, fun u g => ?_⟩
    have := (hh g).2.2 u 1
    rw [show (fun h => Φ (g * j h)) = T j g Φ from rfl, cap_T] at this
    simpa [T] using this

end GeneralLinearForms.Proofs₂.TranslatePullback
