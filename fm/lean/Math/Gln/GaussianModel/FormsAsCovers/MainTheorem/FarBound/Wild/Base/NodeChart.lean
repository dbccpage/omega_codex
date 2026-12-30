import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.FreeModuleGrid
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LocalSkoda

noncomputable section

namespace FormsAsCovers.Summit.Far.Wild.Base

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Tiles Submodule
open scoped ENNReal

variable {P Q : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {ι : Q → P} {D E : P → ℝ}

namespace Pencils
variable (π : Pencils Y)

def degrees : Degrees (ConstantUltraPower Y) (Fn Y) where
  sec c := sec Y (c • π.A)
  const c a := sec_mono (nsmul_nonneg π.chart.2 c) (emb_mem_sec a)
  mul a b := add_nsmul π.A .. ▸ sec_mul a b
  copy g _ _ := sec_copy g

include π in
theorem vol_smul (c : IsConvex D) (n : ℕ) : X.vol (n • D) = n ^ 2 * X.vol D := by
  have e := Summit.Free.vol_smul X (π.convex 1 1) zero_le_two
  rw [show (2 : ℝ) • π.deg 1 1 = π.deg 2 2 by unfold deg; module, π.vol, π.vol] at e
  obtain rfl : d = 2 := pow_right_injective₀ (a := (2 : ℝ)) two_pos (by simp) (mul_right_cancel₀ π.pos.ne' (by push_cast at e; linarith))
  rw [← Nat.cast_smul_eq_nsmul ℝ, Summit.Free.vol_smul X c n.cast_nonneg]

theorem eventually_vol (c : IsConvex E) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, X.vol (θ • E + π.deg 1 1) ≤ π.area + ε :=
  (X.tendsto_vol c (π.convex 1 1)).eventually_le_const (by rw [π.vol]; simpa)

variable (ι) in
structure Over : Prop where
  poles (q) : π.A (ι q) ≤ 0
  off (p) : π.u p < 0 → π.v p < 0 → p ∈ Set.range ι

variable {π} (h : π.Over ι)
include h

namespace Over

theorem deg_le (t s) : π.deg t s ∘ ι ≤ 0 := fun q => let ⟨n, l⟩ := π.exists_le t s; (l _).trans (nsmul_nonpos (h.poles q) n)

theorem slow (q) : π.u (ι q) ≤ 0 := by simpa [posPart_def] using h.deg_le 1 0 q

theorem fast (q) : π.v (ι q) ≤ 0 := by simpa [posPart_def] using h.deg_le 0 1 q

abbrev wider (c : IsConvex D) (l : ∀ q, D (ι q) ≤ 0) : Pencils Y := { π with
  A := π.A ⊔ D
  chart := ⟨Divisors.sup_mem π.chart.1 c, le_sup_of_le_left π.chart.2⟩
  poles := π.poles.imp fun t k => k.trans (nsmul_le_nsmul_right le_sup_left t)
  node p a b := (h.off p a b).elim fun q e => e ▸ max_le (h.poles q) (l q) }

theorem over_wider (c : IsConvex D) (l) : (h.wider c l).Over ι := ⟨fun q => max_le (h.poles q) (l q), h.off⟩

theorem exists_wider {α : Type} (s : Finset α) {u : α → P → ℝ} {x : α → (Fn Y)ˣ} (m : ∀ i, IsMonomial Y (u i) (x i)) (l : ∀ i q, u i (ι q) ≤ 0) :
    ∃ (D : _) (c : IsConvex D) (l : _), ∀ i ∈ s, (x i).1 ∈ (h.wider c l).degrees.sec 1 :=
  ⟨∑ i ∈ s, (u i)⁺, sum_mem (S := (Summit.convex P).Convex) fun i _ => Fibres.Finer.convex_pos (m i).1,
    fun q => by rw [Finset.sum_apply]; exact Finset.sum_nonpos fun i _ => max_le (l i q) le_rfl, fun i k => sec_mono
      ((le_sup_of_le_right ((le_posPart _).trans (Finset.single_le_sum (f := fun i => (u i)⁺) (fun _ _ => posPart_nonneg _) k))).trans (one_nsmul _).ge) (m i).mem⟩

end Over
end Pencils
end FormsAsCovers.Summit.Far.Wild.Base
