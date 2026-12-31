import Gln.GaussianModel.AllRanks.Line.Diagonal

noncomputable section
namespace Grand.Line
open GaussianFoundations Maass Filter Polynomial Finset
open RankTwoForms.Planes hiding Frame
open GaussianFoundations.Motives (Qbar)

variable {σ : Scale} {R : (σ → Qbar) → Prop} [PolyClosed R] {Q : Width σ} [Q.Linear] {k : Lin} [Ranked k] (𝒜 : RankTwoForms.Planes.Acts Q R k) {α : Type} {S S₁ S₂ : Finset α}
  {s : α → Qbar} {e a ψ : α → ℝ} {H H' : σ → Qbar[X]} {t t' : ℝ}

theorem image_quo (q : IsMonic R Q H t) (q' : IsMonic R Q H' t') : (𝒜.quo Unit H).image (𝒜.multiples Unit 1 fun i => H i * H' i) = 𝒜.multiples Unit (1 - t) H' := by
  have := q.nonneg; have := q'.nonneg
  obtain l | l := le_total 1 t
  · rw [𝒜.multiples_eq_bot (q.mul q') (by linarith), 𝒜.multiples_eq_bot q' (by linarith)]; simp
  refine eq_of_le_of_rk_le (fun _ h => ?_) ?_
  · obtain ⟨x, m, rfl⟩ := Lin.Map.mem_image.1 h
    rw [𝒜.mem_multiples_iff] at m ⊢
    exact ⟨𝒜.quo_mem_polys q (by linarith) (by simpa using m.1), (𝒜.oper_quo q'.rem q x).trans <| 𝒜.oper_eq_zero_of_rem (q'.rem.comp q.quo) (q.mul q')
      (.of_forall fun i p => by rw [mul_assoc, mul_divByMonic_cancel_left _ (q.monic i), self_mul_modByMonic (q'.monic i)]) m.2⟩
  have r := (𝒜.quo Unit H).rk_exact (X := 𝒜.multiples Unit 1 fun i => H i * H' i)
  have z : (𝒜.multiples Unit 1 fun i => H i * H' i) ⊓ (𝒜.quo Unit H).ker = ⊥ := bot_unique fun x m => by
    have := (𝒜.mem_multiples_iff.1 (𝒜.multiples_le_of_dvd (q.mul q') q le_rfl (by simp) m.1)).2
    simpa [this, show 𝒜.quo Unit H x = 0 by simpa using m.2, eq_comm] using 𝒜.rem_add_quo q x
  rw [z, rk_bot, zero_add] at r
  rw [r, 𝒜.rk_multiples_eq q', 𝒜.rk_multiples_eq (q.mul q')]; grind

theorem image_quo_model (p : ∀ t ∈ S, Powers R (s t)) (z : ∀ t, 0 ≤ e t) (z' : ∀ t, 0 ≤ a t) (sum : ∀ t, ψ t = e t + a t) (m : ∀ t, t ∈ S ↔ 0 < ψ t)
    (m₁ : ∀ t, t ∈ S₁ ↔ 0 < e t) (m₂ : ∀ t, t ∈ S₂ ↔ 0 < a t) : (𝒜.quo Unit (Q.equation S₁ s e)).image (𝒜.model 1 S s ψ) = 𝒜.model (1 - ∑ t ∈ S₁, e t) S₂ s a := by
  have l : S₁ ⊆ S := fun t => by grind
  have q : IsMonic R Q _ _ := .equation (fun t m => p t (l m)) fun t _ => z t
  have q' : IsMonic R Q _ _ := .equation p fun t _ => z' t
  rw [𝒜.model_support (S := S₂) (S' := S) (by grind), RankTwoForms.Planes.Acts.model, RankTwoForms.Planes.Acts.model, ← image_quo 𝒜 q q',
    𝒜.multiples_eq_of_dvd (.equation p (by grind)) (m' := fun i => Q.equation S₁ s e i * Q.equation S s a i) _ (.of_forall fun i => ?_)]
  · simpa only [sum, sum_add_distrib, sum_subset (f := e) l (by grind)] using q.mul q'
  rw [Width.equation, prod_subset l fun t _ n => by simp [Width.root, Q.len_of_nonpos (not_lt.1 (mt (m₁ t).2 n))], Width.equation, ← prod_mul_distrib]
  refine prod_dvd_prod_of_dvd _ _ fun t _ => ?_
  have := z t; have := z' t
  exact (pow_add ..).symm.dvd.trans (pow_dvd_pow _ (Nat.le_floor (by push_cast [Width.len]; grw [Nat.floor_le (by positivity), Nat.floor_le (by positivity), sum, add_mul])))

theorem model_le_kernel (p : ∀ t ∈ S, Powers R (s t)) {u} (m : u ∈ S) (z : 0 ≤ t) (l : t ≤ ψ u) : 𝒜.model 1 S s ψ ≤ 𝒜.kernel Unit 1 (s u) t :=
  𝒜.kernel_eq (κ := Unit) (p u m) z ▸ 𝒜.multiples_le_of_dvd (.model p ψ) (.root (p u m) z) le_rfl
    (.of_forall fun i => (pow_dvd_pow _ (Q.len_mono l i)).trans (dvd_prod_of_mem (fun t => Q.root (s t) (ψ t) i) m))

theorem polys_move {k : Lin} [Tensor k] {𝓜 : Ordinary R k} (F : 𝓜.Frame Q) (g t) : (F.move g).polys Unit t = perm g (F.polys Unit t) := by
  simpa using! F.map_model (S := (∅ : Finset Unit)) (s := 0) (ψ := 0) (w := t) (perm g).toHom

variable (σ) in
theorem exists_width (p : 0 < t) : ∃ (Q : Width σ) (_ : Q.Linear), Q.scale = t := by
  have r := (Width.N σ).ratio_ceil p.le
  have s := Short.of_ratio r
  exact ⟨⟨fun i => ⌈t * σ.N i⌉₊, fun i => Nat.ceil_pos.2 (mul_pos p ((Width.N σ).cast_pos i)), s.elim fun C => ((Scale.Poly.const C).mul .N).mono,
    tendsto_nat_ceil_atTop.comp (σ.tendsto_cast.const_mul_atTop p)⟩, ⟨s⟩, r.limUnder_eq⟩

end Grand.Line
