import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Points
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Residues

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open MumfordTateTateForms.LG Family IsUltrametricDist

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y w : Fin n → ℂ} {Z : LevelRing.Lin n g} {u v : Fin g → ℂ} {ρ : ℝ}

theorem norm_sum_mul_lt_one {κ : Type} [Fintype κ] {c x : κ → ℂ_[p]} (hc : ∀ i, ‖c i‖ ≤ 1)
    (hx : ∀ i, ‖x i‖ < 1) : ‖∑ i, c i * x i‖ < 1 :=
  Finset.sum_induction _ (‖·‖ < 1) (fun _ _ h k => (norm_add_le_max _ _).trans_lt (max_lt h k))
    (by simp) fun i _ =>
      (norm_mul_le _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right (hc i) (norm_nonneg _) (hx i))

theorem norm_le_one_of_congruent {x x' : ℂ_[p]} (h : ‖x - x'‖ < 1) (h' : ‖x'‖ ≤ 1) : ‖x‖ ≤ 1 := by
  simpa using (norm_add_le_max _ _).trans (max_le h.le h')

theorem norm_div_sub_le_max {d x x' : ℂ_[p]} (hd : ‖d - 1‖ < 1) (h' : ‖x'‖ ≤ 1) :
    ‖x / d - x'‖ ≤ max ‖x - x'‖ ‖d - 1‖ := by
  have one : ‖d‖ = 1 := by
    simpa [hd.le] using norm_add_eq_max_of_norm_ne_norm (x := d - 1) (y := 1) (by simpa using hd.ne)
  rw [div_sub' (by rintro rfl; simp at one), norm_div, one, div_one,
    show x - d * x' = x - x' + (d - 1) * -x' by ring]
  exact (norm_add_le_max _ _).trans (max_le_max le_rfl
    (by simpa using mul_le_of_le_one_right (norm_nonneg _) h'))

section
variable {ι : ℂ →+* ℂ_[p]} (G : IsGoodFibre Φ ι r y Z)
include G

theorem norm_origin_le_one (i : Φ.ι) : ‖ι (Φ.θ i y 0)‖ ≤ 1 := by
  obtain ⟨l, -, fam⟩ := G.fam
  obtain ⟨c, _, h⟩ := fam.zero
  exact (h y G.integral.mem).1 i ▸ G.norm_le_one (c i).2

theorem ratio_origin (i : Φ.ι) : ratio Φ r y i 0 = Φ.θ i y 0 := by simp [ratio, G.form_zero]

theorem isFormal_origin : IsFormal Φ ι r y 0 := by simp [IsFormal, G.form_zero, ratio_origin G]

theorem formalPoint_origin : formalPoint Φ ι r y 0 = 0 :=
  funext fun _ => by simp [formalPoint, parameter, G.form_zero]

theorem isFormal_of_congruent (c : ℂ) (h : ∀ i, ‖ι (c * Φ.θ i y u) - ι (Φ.θ i y 0)‖ < 1) :
    IsFormal Φ ι r y u := by
  have unit : ‖ι (c * form Φ r y none u) - ι (form Φ r y none 0)‖ < 1 := by
    simpa [form, Finset.mul_sum, mul_sub, mul_left_comm] using
      norm_sum_mul_lt_one (fun i => G.norm_const_le_one (r none i)) h
  rw [G.form_zero, if_pos rfl, map_one] at unit
  have ne : c * form Φ r y none u ≠ 0 := fun e => by simp [e] at unit
  refine ⟨right_ne_zero_of_mul ne, fun i => ?_⟩
  rw [ratio, ← mul_div_mul_left _ _ (left_ne_zero_of_mul ne), map_sub, map_div₀]
  exact (norm_div_sub_le_max unit (norm_origin_le_one G i)).trans_lt (max_lt (h i) unit)

theorem isFormal_sub_of_congruent {a b : ℂ} {k : Φ.ι} (hk : a * Φ.θ k y u = 1)
    (hu : ∀ i, ‖ι (a * Φ.θ i y u)‖ ≤ 1) (hv : ∀ i, ‖ι (b * Φ.θ i y v) - ι (a * Φ.θ i y u)‖ < 1) :
    IsFormal Φ ι r y (u - v) := by
  obtain ⟨l, -, fam⟩ := G.fam
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ ‖ι (a ^ 4 * Φ.θ i y (u + u))‖ := by
    by_contra! small
    obtain ⟨c, hc⟩ := fam.null k
    have := norm_sum_mul_lt_one (fun i => G.norm_le_one (c i).2) small
    simp only [← map_mul, ← map_sum, mul_left_comm _ (a ^ 4), ← Finset.mul_sum,
      ← hc y G.integral.mem, ← mul_pow, hk] at this
    simp at this
  have ne : a ^ 4 * Φ.θ i y (u + u) ≠ 0 := fun e => by norm_num [e] at hi
  refine isFormal_of_congruent G (a ^ 2 * b ^ 2 * Φ.θ i y (u + v) / (a ^ 4 * Φ.θ i y (u + u)))
    fun j => ?_
  rw [← map_sub, div_mul_eq_mul_div, div_sub' ne, map_div₀, norm_div]
  refine (div_le_self (norm_nonneg _) hi).trans_lt ?_
  obtain ⟨c, hc⟩ := fam.add i j
  have small {x x' : ℂ_[p]} (h : ‖x‖ ≤ 1) (h' : ‖x'‖ < 1) : ‖x * x'‖ < 1 :=
    (norm_mul_le _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_right h (norm_nonneg _) h')
  refine lt_of_eq_of_lt (congrArg _ ?_) (norm_sum_mul_lt_one (fun s => G.norm_le_one (c s).2)
    fun s => small (hu s.1) <| small (hu s.2.1) <| (norm_add_le_max _ _).trans_lt <|
      max_lt (small (hu s.2.2.1) (hv s.2.2.2))
        (small (norm_le_one_of_congruent (hv s.2.2.2) (hu _)) (hv s.2.2.1)))
  rw [mul_assoc (a ^ 2 * _), mul_assoc (a ^ 4), ← sub_self u, hc y G.integral.mem,
    hc y G.integral.mem, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [map_sub, map_mul, map_pow]
  ring

end

variable {ι : ℂ ≃+* ℂ_[p]} {σ τ : ℂ ≃+* ℂ} (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z)
  (hσ : Count.IsLocal ι σ)
include G hσ

theorem isFormal_commutator (hτ : Count.IsLocal ι τ) {x : Fin g → ℂ} (hu : Takes Φ y y x u (σ * τ))
    (hv : Takes Φ y y x v (τ * σ)) : IsFormal Φ (ι : ℂ →+* ℂ_[p]) r y (u - v) := by
  obtain ⟨l, -, fam⟩ := G.fam
  obtain ⟨Θ, -, -, -, -, hθ⟩ := fam.klein y G.integral.mem
  obtain ⟨j, hj⟩ := hθ ▸ Θ.nz x
  have : Nonempty Φ.ι := ⟨j⟩
  obtain ⟨k, hk⟩ := Finite.exists_max fun i => ‖ι (Φ.θ i y x)‖
  have ne : Φ.θ k y x ≠ 0 := fun e => hj (by simpa [e] using hk j)
  have le (i) : ‖ι (Φ.θ i y x / Φ.θ k y x)‖ ≤ 1 := by
    simpa using div_le_one_of_le₀ (hk i) (norm_nonneg _)
  have scaled {σ τ u} : Takes Φ y y x u (σ * τ) →
      ∃ a, ∀ i, a * Φ.θ i y u = σ (τ (Φ.θ i y x / Φ.θ k y x)) := fun ⟨c, hc⟩ =>
    ⟨c / (σ * τ) (Φ.θ k y x), fun i => by rw [div_mul_eq_mul_div, ← hc, ← map_div₀]; rfl⟩
  obtain ⟨a, ha⟩ := scaled hu
  obtain ⟨b, hb⟩ := scaled hv
  refine isFormal_sub_of_congruent G (a := a) (b := b) (k := k) (by simp [ha, div_self ne])
    (fun i => ?_) fun i => ?_
  · rw [ha]
    exact ((hσ _).trans (hτ _)).trans_le (le i)
  · rw [ha, hb]
    exact norm_commutator_lt hτ hσ (le i)

variable (hρ : ρ < 1) (hr : ∀ j i, ‖ι (σ (r j i)) - ι (r j i)‖ ≤ ρ)
include hρ hr

theorem Takes.congruent (h : Takes Φ y w u v σ) (hu : IsFormal Φ (ι : ℂ →+* ℂ_[p]) r y u) :
    form Φ r w none v ≠ 0 ∧ (∀ i, ‖ι (ratio Φ r w i v) - ι (σ (ratio Φ r y i u))‖ ≤ ρ) ∧
      ∀ a, ‖ι (parameter Φ r w a v) - ι (σ (parameter Φ r y a u))‖ ≤ ρ := by
  have nonneg : 0 ≤ ρ := (norm_nonneg _).trans (hr none Φ.o)
  obtain ⟨c, hc⟩ : ∃ c, ∀ i, c * Φ.θ i w v = σ (ratio Φ r y i u) := h.elim fun c hc =>
    ⟨c / σ (form Φ r y none u), fun i => by rw [div_mul_eq_mul_div, ← hc, ← map_div₀, ratio]⟩
  have le (i) : ‖ι (σ (ratio Φ r y i u))‖ ≤ 1 :=
    (hσ _).trans_le (norm_le_one_of_congruent (by simpa using hu.2 i) (norm_origin_le_one G i))
  have sum (j) : form Φ r y j u / form Φ r y none u = ∑ i, r j i * ratio Φ r y i u := by
    simp only [ratio, ← mul_div_assoc, ← Finset.sum_div, form]
  have near (j) : ‖ι (c * form Φ r w j v) - ι (σ (form Φ r y j u / form Φ r y none u))‖ ≤ ρ := by
    rw [sum, form, Finset.mul_sum, norm_sub_rev]
    simp only [mul_left_comm c, hc, map_sum, map_mul, ← Finset.sum_sub_distrib, ← sub_mul]
    exact norm_sum_le_of_forall_le_of_nonneg nonneg fun i _ =>
      (norm_mul_le_of_le (hr j i) (le i)).trans_eq (mul_one ρ)
  have unit := near none
  rw [div_self hu.1, map_one, map_one] at unit
  have ne : c * form Φ r w none v ≠ 0 := fun e => hρ.not_ge (by simpa [e] using unit)
  have divide {x x'} (h : ‖ι (c * x) - x'‖ ≤ ρ) (h' : ‖x'‖ ≤ 1) :
      ‖ι (x / form Φ r w none v) - x'‖ ≤ ρ := by
    rw [← mul_div_mul_left _ _ (left_ne_zero_of_mul ne), map_div₀]
    exact (norm_div_sub_le_max (unit.trans_lt hρ) h').trans (max_le h unit)
  refine ⟨right_ne_zero_of_mul ne, fun i => divide (by simpa [hc]) (le i), fun a => divide (near _) ?_⟩
  simp only [parameter, sum, map_sum, map_mul]
  exact norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    (norm_mul_le_of_le ((hσ _).trans_le (G.norm_const_le_one _)) (le i)).trans_eq (mul_one 1)

theorem Takes.isFormal (G' : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r w Z) (h : Takes Φ y w u v σ)
    (h0 : Takes Φ y w 0 0 σ) (hu : IsFormal Φ (ι : ℂ →+* ℂ_[p]) r y u) :
    IsFormal Φ (ι : ℂ →+* ℂ_[p]) r w v := by
  obtain ⟨ne, near, -⟩ := h.congruent G hσ hρ hr hu
  refine ⟨ne, fun i => ?_⟩
  have origin := (h0.congruent G hσ hρ hr (isFormal_origin G)).2.1 i
  rw [ratio_origin G, ratio_origin G', norm_sub_rev] at origin
  rw [map_sub]
  refine norm_sub_lt_trans ((near i).trans_lt hρ) (norm_sub_lt_trans ?_ (origin.trans_lt hρ))
  rw [← map_sub, ← map_sub, hσ]
  exact hu.2 i

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
