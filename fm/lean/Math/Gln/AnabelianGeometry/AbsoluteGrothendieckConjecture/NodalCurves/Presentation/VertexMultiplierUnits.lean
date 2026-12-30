import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.Presentation.FlagFlows

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {n k : ℕ}

theorem ps_conn_prop (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) (S : Fin (G.r + 1) → Prop)
    (hS : ∀ e, S (G.vo e) ↔ S (G.vt e)) (v v' : Fin (G.r + 1)) (h : S v) : S v' := by
  classical
  have := hC (fun v _ => if S v then (1 : ZMod p) else 0) (fun v => IsLocallyConstant.const _)
    (fun _ _ _ _ => rfl) (fun e f => by simp only [hS e]) v' v 1 1
  simp only [h, if_true] at this
  by_contra hne
  rw [if_neg hne] at this
  exact zero_ne_one this

def ps_fz (w : Fin k ⊕ Fin n → ℤ_[p]) : GraphFlag k n → ℤ_[p]
  | Sum.inl (e, false) => w (Sum.inl e)
  | Sum.inl (e, true) => -w (Sum.inl e)
  | Sum.inr j => w (Sum.inr j)

theorem ps_mk_units (G : CuspidalGraphOfGroups F k n) (hC : G.Conn p) (hn : 1 ≤ n) (Λ : GraphFlag k n → ℤ_[p]ˣ) (μ : Fin n → ℤ_[p]ˣ)
    (h : ∀ ξ : GraphFlag k n → ℤ_[p], (∀ e, ξ (Sum.inl (e, true)) = -ξ (Sum.inl (e, false))) →
      (∀ v, ∑ b : {b : GraphFlag k n // G.vx b = v}, (Λ b.1 : ℤ_[p]) * ξ b.1 = 0) →
      ∑ j, (μ j : ℤ_[p]) * ξ (Sum.inr j) = 0) :
    ∃ m : Fin (G.r + 1) → ℤ_[p]ˣ, (∀ j, μ j = Λ (Sum.inr j) * m (G.vx (Sum.inr j))) ∧
      ∀ e, Λ (Sum.inl (e, false)) * m (G.vo e) = Λ (Sum.inl (e, true)) * m (G.vt e) := by
  classical
  let ι : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
  have hι : Function.Injective ι := IsFractionRing.injective ℤ_[p] ℚ_[p]
  let U : ℤ_[p]ˣ →* ℚ_[p] := ι.toMonoidHom.comp (Units.coeHom ℤ_[p])
  have hU : ∀ u, U u = ι u := fun _ => rfl
  have hUi : Function.Injective U := fun a b hab => Units.ext (hι hab)
  obtain ⟨m0, h1, h2⟩ := ps_mk_lin G (fun b => U (Λ b)) (fun j => U (μ j)) (by
    intro w hw
    obtain ⟨⟨c, hc⟩, hint⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) w
    choose ξ hξ using hint
    have hξ' : ∀ i, ι (ξ i) = ι c * w i := fun i => by
      rw [← Algebra.smul_def]; exact hξ i
    have hf : ∀ b : GraphFlag k n, ι (ps_fz ξ b) = ι c * edgeLegFlagValue b w := by
      rintro (⟨e, _ | _⟩ | j)
      · exact hξ' _
      · show ι (-ξ (Sum.inl e)) = ι c * -w (Sum.inl e)
        rw [map_neg, hξ', mul_neg]
      · exact hξ' _
    have h3 := congrArg ι (h (ps_fz ξ) (fun e => rfl) (fun v => hι (by
      have := congrFun hw v
      rw [ps_FR_apply] at this
      rw [map_sum, map_zero]
      calc _ = ∑ b : {b : GraphFlag k n // G.vx b = v}, ι c * (U (Λ b.1) * edgeLegFlagValue b.1 w) :=
            Finset.sum_congr rfl fun b _ => by rw [map_mul, hf, hU]; ring
        _ = 0 := by rw [← Finset.mul_sum, this, Pi.zero_apply, mul_zero])))
    rw [map_sum, map_zero] at h3
    have hc0 : ι c ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hc (hι (h0.trans (map_zero ι).symm))
    refine (mul_eq_zero.1 ?_).resolve_left hc0
    rw [← h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hf, hU]
    show _ = _ * (_ * w (Sum.inr j))
    ring)
  have hd : ∀ (a : ℤ_[p]ˣ) (u : ℤ_[p]ˣ) (y : ℚ_[p]), U a * y = U u → y = U (a⁻¹ * u) := by
    intro a u y hy
    rw [map_mul, ← hy, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  have hall : ∀ v, ∃ u, m0 v = U u := fun v =>
    ps_conn_prop G hC (fun v => ∃ u, m0 v = U u) (fun e =>
      ⟨fun ⟨u, hu⟩ => ⟨_, hd (Λ (Sum.inl (e, true))) (Λ (Sum.inl (e, false)) * u) _
          ((h2 e).symm.trans (by rw [map_mul, ← hu]))⟩,
        fun ⟨u, hu⟩ => ⟨_, hd (Λ (Sum.inl (e, false))) (Λ (Sum.inl (e, true)) * u) _
          ((h2 e).trans (by rw [map_mul, ← hu]))⟩⟩)
      (G.vx (Sum.inr ⟨0, hn⟩)) v ⟨_, hd _ _ _ (h1 ⟨0, hn⟩).symm⟩
  choose m hm using hall
  refine ⟨m, fun j => hUi ?_, fun e => hUi ?_⟩
  · rw [map_mul, ← hm]; exact h1 j
  · rw [map_mul, map_mul, ← hm, ← hm]; exact h2 e

end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Ps
