import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.ExponentialComparison
open PadicHodge
namespace ArtinSoluble.C
open P

variable {p : ℕ} [Fact p.Prime] (z : Roots p) {H : Subgroup (Γ p)} {χ χ' : Γ p → (Qp p)ˣ} {s g : Γ p} {j : ℕ}
  {h h' c c' : Γ p → Qp p} {Ω Ω' : ℂ_[p]} {ι σ : Type} [Fintype ι] [Fintype σ] {π : Γ p → σ → ℤ_[p]}

theorem expStar_congr (e : χ =ᶠ[nhds 1] χ') (e' : h =ᶠ[nhds 1] h') : expStar z χ s h = expStar z χ' s h' := by
  unfold expStar IsExpStar
  rw [show P.wt χ s = P.wt χ' s from wtHom_congr (e.mono fun g e => by rw [e])]
  exact congrArg _ (funext fun v => propext (exists_congr fun j => and_congr_right' (exists₄_congr fun x u Ω a =>
    and_congr_right' (and_congr_right' (and_congr_right' (Filter.eventually_congr ((e.and e').mono fun g e => by rw [e.1, e.2])))))))

variable (hp : p ≠ 2) (hH : IsOpen (H : Set (Γ p)))
include hp hH

theorem expStar_one (hh : P.IsHom H h) : expStar z 1 s h = wtHom h s :=
  (DeRhamPeriods₂.star_eq (j := 0) (x := 1) (Ω := 1) (a := wtHom h s) z hH DeRhamPeriods₂.char_triv (by rw [wt_of_finOrder hH (by simp)]; simp) ⟨1, by simp, map_one _⟩ one_ne_zero
    (by rw [inv_one]; exact DeRhamPeriods₂.isPer_one.mod 1) (by simpa only [one_mul] using DeRhamPeriods₂.res_al_iff_hasWeight.2 (hh.hasWt hH s))).trans (div_one _)

variable (hχ : P.IsChar H χ)
include hχ

theorem isExpStar_iff (hw : P.wt χ s = -j) (hh : h ∈ P.Z1 H (P.ofChar χ)) {v : ℂ_[p]} :
    IsExpStar z χ s j h v ↔ expStar z χ s h = v := by
  rw [DeRhamPeriods₂.isStar_iff]
  refine ⟨fun ⟨x, Ω, a, l, n, e, i, r⟩ => by rw [DeRhamPeriods₂.star_eq z hH hχ hw l n i r, ← e, mul_div_cancel_right₀ _ n], fun e => ?_⟩
  obtain ⟨x, Ω, i, l, n, -⟩ := DeRhamPeriods₂.exists_dual_period z hH hχ hw
  obtain ⟨a, r, -⟩ := i.res hH hχ hh
  exact ⟨x, Ω, a, l, n, by rw [← e, DeRhamPeriods₂.star_eq z hH hχ hw l n (i.mod 1) r, div_mul_cancel₀ _ n], i.mod 1, r⟩

theorem expStar_linear (hw : P.wt χ s = -j) : ∃ (L : Module.Dual (Qp p) (Γ p → Qp p)) (Ω : ℂ_[p]), Ω ≠ 0 ∧
    (∀ h ∈ P.B1 H (P.ofChar χ), L h = 0) ∧ ∀ h ∈ P.Z1 H (P.ofChar χ), expStar z χ s h = L h / Ω := DeRhamPeriods₂.star_linear z hH hχ hw

theorem expStar_mul (hw : P.wt χ s = -j) (hh : h ∈ P.Z1 H (P.ofChar χ)) (hg : g ∈ H) :
    expStar z χ (s * g) h = expStar z χ s h / (χ g : Qp p) := DeRhamPeriods₂.star_mul z hH hχ hw hh hg

theorem kerExpStar_iff {f : ℕ} (f0 : 0 < f) (hf : P.IsExt f H) {τ : ZMod f} (hw : ∀ s, P.Over f s τ → ∃ j : ℕ, P.wt χ s = -j)
    (hh : h ∈ P.Z1 H (P.ofChar χ)) :
    KerExpStar H (P.ofChar χ) (P.idem p f τ) h ↔ ∀ s, P.Over f s τ → expStar z χ s h = 0 := DeRhamPeriods₂.star_ker z hH hχ f0 hf hw hh

end ArtinSoluble.C
