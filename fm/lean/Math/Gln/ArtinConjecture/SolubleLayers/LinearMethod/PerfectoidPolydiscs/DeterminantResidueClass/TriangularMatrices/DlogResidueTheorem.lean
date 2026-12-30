import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.TriangularMatrices.LowestCompactCohomology
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
variable {p : ℕ} [Fact p.Prime] {R ι : Type} [CommRing R] [Algebra ℂ_[p] R]
  {Z A : Set (Pt p R)} {φ ψ χ : AlexanderSpanierDeRhamCochain p R} {k : ℤ} {r ρ : ℝ} {a b : R} {x : Pt p R} {m n : ℕ} {c : ℂ_[p]}

theorem Coh.add_D (h : Coh Z A k φ ψ) (hχ : χ ∈ deRhamComplex.deg k) (β) (dβ : β ∈ deRhamComplex.deg (k - 1)) (reg : ∀ x ∈ Z, β ∈ deRhamComplex.reg x)
    (null : ∀ x ∈ Z, x ∉ A → gm x β = 0) (e : ∀ x ∈ Z, gm x χ = gm x φ + gm x (AlexanderSpanierDeRhamCochain.D β)) : Coh Z A k χ ψ := by
  obtain ⟨-, a, b, d, h, n⟩ := h
  exact ⟨hχ, a, b + β, add_mem d dβ, fun x hx => ⟨(h x hx).right, add_mem (h x hx).reg (reg x hx), (h x hx).closed,
    by simp [e x hx, (h x hx).eq, add_assoc]⟩, fun x hx m => by simp [n x hx m, null x hx m]⟩

theorem Coh.exactIn (h : Coh Z A k ψ ψ) (e : ExactIn Z A k (φ - ψ)) : Coh Z A k φ ψ := by
  obtain ⟨b, hb, n⟩ := e.prim
  exact h.add_D (by simpa using add_mem e.deg h.left) b hb.deg hb.reg (fun x hx m => gm_zero.2 (hb.null x hx m))
    fun x hx => eq_add_of_sub_eq' ((map_sub ..).symm.trans (gm_eq.2 (n x hx)))

theorem cohomologous_rim_radius (l : r ≤ ρ) (a : R) : Coh Z {x | x a ∈ Icc r ρ} 1 (AlexanderSpanierDeRhamCochain.radialCocycle r a) (AlexanderSpanierDeRhamCochain.radialCocycle ρ a) :=
  ((cohomologous_rim_self ρ a).mono (by simp +contextual [l])).exactIn (uIcc_of_le l ▸ Top.exactIn_rim_sub_rim a)
theorem top_rad (h : 0 < r) (l : r ≤ ρ) (a : R) : Coh Z {x | x a ∈ Icc r ρ} 2 (AlexanderSpanierDeRhamCochain.top r a) (AlexanderSpanierDeRhamCochain.top ρ a) :=
  ((coh_top (h.trans_le l) a).mono (by simp +contextual [l])).exactIn (uIcc_of_le l ▸ Top.top_radius a h (h.trans_le l))

theorem rim_mem_deg_one (r : ℝ) (a : R) : (AlexanderSpanierDeRhamCochain.radialCocycle r a : AlexanderSpanierDeRhamCochain p R) ∈ deRhamComplex.deg 1 := (cohomologous_rim_self (Z := ∅) r a).left
theorem deg_dlog (r : ℝ) (a : R) : (AlexanderSpanierDeRhamCochain.dlog r a : AlexanderSpanierDeRhamCochain p R) ∈ deRhamComplex.deg 1 := deg_mul (AlexanderSpanierDeRhamCochain.deg_fn _) (AlexanderSpanierDeRhamCochain.deg_D (AlexanderSpanierDeRhamCochain.deg_fn _))

theorem cohomologous_rim_mul_dlog (hr : 0 < r) (hρ : 0 < ρ) (m0 : m ≠ 0) (h : ∀ x ∈ Z, x b = ρ → r < x a ∧ x (a ^ m - c • b ^ n) < x (a ^ m)) :
    Coh Z {x | x b = ρ} 2 (AlexanderSpanierDeRhamCochain.radialCocycle ρ b * AlexanderSpanierDeRhamCochain.dlog r a) ((n / m : ℂ_[p]) • AlexanderSpanierDeRhamCochain.top ρ b) := by
  obtain ⟨F, hF⟩ := Top.dlog_near a b c m n hr (half_pos hρ)
  replace hF x hx (e : x b = ρ) := hF x (h x hx e).1 (by linarith) (h x hx e).2
  suffices Coh Z {x | x b = ρ} 2 ((m : ℂ_[p]) • (AlexanderSpanierDeRhamCochain.radialCocycle ρ b * AlexanderSpanierDeRhamCochain.dlog r a)) ((n : ℂ_[p]) • AlexanderSpanierDeRhamCochain.top ρ b) by
    simpa [smul_smul, m0, inv_mul_eq_div] using this.smul (m : ℂ_[p])⁻¹
  refine ((coh_top hρ b).smul n).add_D (deg_smul _ (deg_mul (rim_mem_deg_one ρ b) (deg_dlog r a))) (-(AlexanderSpanierDeRhamCochain.radialCocycle ρ b * AlexanderSpanierDeRhamCochain.fn F))
    (neg_mem (deg_mul (rim_mem_deg_one ρ b) (AlexanderSpanierDeRhamCochain.deg_fn F))) (fun x hx => neg_mem ?_) (fun x _ e => by simp [gm_rim_eq_zero e]) fun x hx => ?_ <;> by_cases e : x b = ρ
  · exact AlexanderSpanierDeRhamCochain.reg_mul ((AlexanderSpanierDeRhamCochain.cocycle_rim ρ b).reg x hx) (AlexanderSpanierDeRhamCochain.reg_fn (hF x hx e).1)
  · exact AlexanderSpanierDeRhamCochain.reg_of_null (AlexanderSpanierDeRhamCochain.null_mul (AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne e) _)
  all_goals rw [map_neg, AlexanderSpanierDeRhamCochain.D_mul (rim_mem_deg_one ρ b), show AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.radialCocycle ρ b : AlexanderSpanierDeRhamCochain p R) = 0 from AlexanderSpanierDeRhamCochain.D_D _]
  · simp [← gm_eq.2 (hF x hx e).2, mul_sub, AlexanderSpanierDeRhamCochain.top]
  · simp [gm_rim_eq_zero e, AlexanderSpanierDeRhamCochain.top]

def ins (ρ : ℝ) (b : R) : Pt p R → ℂ_[p] := {x : Pt p R | x b ≤ ρ}.indicator 1
theorem discIndicator_apply : ins ρ b x = if x b ≤ ρ then 1 else 0 := by simp [ins, indicator_apply]
theorem ins_eventually_const (h : x b ≠ ρ) : ∀ᶠ y in 𝓝 x, ins ρ b y = ins ρ b x := by
  obtain h | h := h.lt_or_gt
  · filter_upwards [((Pt.continuous_val b).tendsto x).eventually (ge_mem_nhds h)] with y k; simp [discIndicator_apply, k, h.le]
  · filter_upwards [((Pt.continuous_val b).tendsto x).eventually (lt_mem_nhds h)] with y k; simp [discIndicator_apply, k.not_ge, h.not_ge]

set_option maxHeartbeats 600000 in
theorem residue (hr : 0 < r) (hρ : 0 < ρ) (m0 : m ≠ 0) (h : ∀ x ∈ Z, x b = ρ → r < x a ∧ x (a ^ m - c • b ^ n) < x (a ^ m)) :
    Coh Z {x | x b ≤ ρ} 2 (AlexanderSpanierDeRhamCochain.step (ins ρ b) * AlexanderSpanierDeRhamCochain.top r a) ((n / m : ℂ_[p]) • AlexanderSpanierDeRhamCochain.top ρ b) := by
  have d ρ (b : R) : AlexanderSpanierDeRhamCochain.step (ins (p := p) ρ b) ∈ deRhamComplex.deg 0 := AlexanderSpanierDeRhamCochain.deg_ind _
  have D ρ (b : R) : AlexanderSpanierDeRhamCochain.D (AlexanderSpanierDeRhamCochain.step (ins (p := p) ρ b)) = AlexanderSpanierDeRhamCochain.radialCocycle ρ b := by rw [AlexanderSpanierDeRhamCochain.radialCocycle, AlexanderSpanierDeRhamCochain.ind, ins]
  have d' := sub_mem (d r a) (Coh.one (Z := Z)).left
  refine ((cohomologous_rim_mul_dlog (half_pos hr) hρ m0 fun x hx e => (h x hx e).imp_left (half_lt_self hr).trans).mono fun _ _ => le_of_eq).add_D
    (deg_mul (d ρ b) (coh_top (Z := Z) hr a).left) (AlexanderSpanierDeRhamCochain.step (ins ρ b) * ((AlexanderSpanierDeRhamCochain.step (ins r a) - 1) * AlexanderSpanierDeRhamCochain.dlog (r / 2) a))
    (deg_mul (d ρ b) (AlexanderSpanierDeRhamCochain.deg_mul d' (deg_dlog _ a))) (fun x _ => AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_step _) ?_) (fun x _ (e : ¬ x b ≤ ρ) => ?_) fun x hx => ?_
  · obtain l | l := lt_or_ge (x a) r
    · exact AlexanderSpanierDeRhamCochain.reg_of_null (gm_zero.1 (by simp [gm_step (ins_eventually_const l.ne), discIndicator_apply, l.le]))
    · rw [← map_one AlexanderSpanierDeRhamCochain.step, ← map_sub]
      exact AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_step _) (AlexanderSpanierDeRhamCochain.reg_mul (AlexanderSpanierDeRhamCochain.reg_inv ((half_lt_self hr).trans_le l)) (AlexanderSpanierDeRhamCochain.reg_D (AlexanderSpanierDeRhamCochain.reg_var a)))
  · simp [gm_step (ins_eventually_const (mt le_of_eq e)), discIndicator_apply, e]
  · rw [AlexanderSpanierDeRhamCochain.D_mul (d ρ b), AlexanderSpanierDeRhamCochain.D_mul d', map_sub, AlexanderSpanierDeRhamCochain.D_one, AlexanderSpanierDeRhamCochain.D_dlog, D, D, AlexanderSpanierDeRhamCochain.top]
    by_cases e : x b = ρ
    · simp [gm_step (ins_eventually_const (h x hx e).1.ne'), discIndicator_apply, (h x hx e).1.not_ge]
    · simp [gm_rim_eq_zero e]

theorem omega_smul_cohomologous (P : ι → Prop) [DecidablePred P] (l) (z : ι → R) (hr : 0 < r) (le : r ≤ ‖c‖⁻¹) :
    Coh Z {x | ∀ i ∈ l, x (z i) ∈ Icc r ‖c‖⁻¹} (topClassDegree P l) (om P l 1 fun i => c • z i) (om P l r z) := by
  have c0 := inv_pos.1 (hr.trans_le le)
  refine Coh.list (A := fun i => {x | x (z i) ∈ Icc r ‖c‖⁻¹}) (fun i => ?_) l
  have e : (AlexanderSpanierDeRhamCochain.radialCocycle 1 (c • z i) : AlexanderSpanierDeRhamCochain p R) = AlexanderSpanierDeRhamCochain.radialCocycle ‖c‖⁻¹ (z i) := by simp only [AlexanderSpanierDeRhamCochain.radialCocycle, Pt.smul, ← le_inv_mul_iff₀ c0, mul_one]
  split_ifs
  · rw [e]; exact (cohomologous_rim_radius le _).symm
  · have := cohomologous_rim_mul_dlog (Z := Z) (a := c • z i) (b := z i) (c := c) (n := 1) one_half_pos (inv_pos.2 c0) one_ne_zero
      fun x _ k => by norm_num [k, mul_inv_cancel₀ c0.ne']
    rw [Nat.cast_one, div_one, one_smul, ← e] at this
    exact (this.trans (top_rad hr le _).symm).mono fun x _ k => k.elim (fun k => ⟨le.trans (ge_of_eq k), le_of_eq k⟩) id
end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass.Tr
