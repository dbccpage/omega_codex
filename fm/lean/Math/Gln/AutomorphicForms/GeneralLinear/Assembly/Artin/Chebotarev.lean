import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.InfinitePlaces

open Matrix

namespace GeneralLinearForms.LanglandsGroupStatements

theorem s_cheb : St_cheb := by
  intro X F r d ρ e σ m hm h ζ
  have := fun n => ArtinRepresentations₂.compactSpace (d := n)
  let γ : F.Z →ₜ* (∀ i, unitaryGroup (Fin (d i)) ℂ) × unitaryGroup (Fin e) ℂ :=
    ⟨(Pi.monoidHom fun i => (ρ i).toMonoidHom).prod σ.toMonoidHom, (continuous_pi fun i => (ρ i).continuous).prodMk σ.continuous⟩
  have all := F.dense _ γ {x | (x.2 ^ m).val.trace = ∑ i, (x.1 i ^ m).val.trace} (isClosed_eq (by fun_prop) (by fun_prop)) h (F.w (ζ / m))
  have e : F.w ζ = F.w (ζ / m) ^ m := by
    rw [← X.w_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne')]
  simp only [e, map_pow]
  exact all

end GeneralLinearForms.LanglandsGroupStatements
