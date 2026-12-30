import Gln.GaussianModel.AllRanks.Variety.SolvingEquations
import Gln.GaussianModel.AllRanks.Variety.NarrowDenominators
import Gln.GaussianModel.AllRanks.Toric.Chow

noncomputable section

namespace Grand.Variety

open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology
open scoped Pointwise

variable {K E ι κ : Type} [OpField K] [AddCommGroup E] {d : ℕ} {D D' : Val E → ℝ}

theorem le_half (p : IsPolytope D) {φ ψ : E} (h : ∀ G : Val E, G ψ ≤ D G + |G φ|) :
    (∀ G : Val E, G ψ ≤ D G + max (G φ) 0) ∨ ∀ G : Val E, G ψ ≤ D G + max (-G φ) 0 := by
  by_contra! n
  obtain ⟨⟨G, a⟩, G', b⟩ := n
  have u : 0 < -G φ := by have := h G; grind
  have v : 0 < G' φ := by have := h G'; grind
  have := h (G' φ • G + -G φ • G')
  grw [p.add_le, p.map_smul v.le, p.map_smul u.le] at this
  simp [mul_comm (G' φ) (G φ)] at this
  nlinarith [le_max_right (G φ) 0, le_max_right (-G' φ) 0]

theorem add_pow_add {R : Type*} [CommRing R] {x a b : R} (z : a * b = 0) : (x + a) ^ d + (x + b) ^ d = (x + (a + b)) ^ d + x ^ d := by
  induction d with
  | zero => simp
  | succ n i =>
    obtain ⟨u, h⟩ := sub_dvd_pow_sub_pow (x + a) x n
    obtain ⟨v, k⟩ := sub_dvd_pow_sub_pow (x + b) x n
    linear_combination (x + a + b) * i - b * h - a * k - (u + v) * z

variable [Module ℚ E]

namespace Pads

variable {X : Pads K E}

theorem Rk_space {v} (h : IsStable K late X.κ (X.pad D) v) : Rk (X.space D) ⊥ = .ofReal v := by
  rw [space_eq]
  refine IsStable.Rk_of (fun Λ p => ((h Λ p).comp tendsto_snd_pairFilter).congr fun q => ?_) (fun _ => X.κ_pos _) fun _ => (X.finite_pad ..).image _
  simpa using (excess_image_oddEmbedding (K := K) (X.finite_pad D q.2) finite_empty).symm

variable (X) in
theorem isPolytope_narrow (n : ℕ) : IsPolytope ((n : ℝ)⁻¹ • X.H) := by simpa using X.polytope.ratCast_smul (q := (n : ℚ)⁻¹) (by simp)

variable (X) in
theorem map_Γ (φ : E) (D) : (X.Γ D).map (X.act (X.unit φ)) = X.Γ fun G => D G + G φ :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun ξ m => X.Γ_mono (fun _ => (add_comm ..).le) (X.unit_mem (fun _ => le_rfl) D ξ m)) fun ξ m =>
    ⟨_, X.Γ_mono (fun _ => by simp) (X.unit_mem (φ := -φ) (fun _ => le_rfl) _ ξ m), by simp [← mul_smul, ← AddChar.map_add_eq_mul]⟩

theorem Axioms.Γ_sup (h : X.Axioms) (p : IsPolytope D) (φ : E) :
    X.Γ (fun G => D G + max (G φ) 0) ⊔ X.Γ (fun G => D G + max (-G φ) 0) = X.Γ fun G => D G + |G φ| := by
  refine (sup_le (X.Γ_mono fun G => by grind) (X.Γ_mono fun G => by grind)).antisymm ((X.saturated_Γ _).sup_of_field (h.fg_Γ _) (le_zero_iff.1 ?_))
  refine (ge_of_tendsto (((h.tendsto_Rk fun G => D G + max (G φ) 0).add (h.tendsto_Rk fun G => D G + max (-G φ) 0)).comp tendsto_inv_nat) ?_).trans (by simp)
  filter_upwards [eventually_gt_atTop 0] with n z
  refine (Rk.mono_left ((X.Γ_le_space (t := (n : ℝ)⁻¹) (D' := fun G => (D + (n : ℝ)⁻¹ • X.H) G + |G φ|) (by simpa) fun G => by dsimp; linarith).trans
    (le_trans ?_ (sup_le_sup (X.space_le_Γ _) (X.space_le_Γ _))))).trans (Rk.sup_sup ..)
  simp only [space_eq, Ambient.of, ← Ambient.lim_sup, ← Submodule.span_union, ← image_union, pad, ← union_mul]
  refine Ambient.lim_mono fun _ => Submodule.span_mono (image_mono (image_mono (mul_subset_mul_right (image_mono fun ψ m => ?_))))
  exact (le_half (p.add (X.isPolytope_narrow n)) m.2).imp (fun k => ⟨m.1, fun G => (k G).trans_eq (add_right_comm ..)⟩)
    fun k => ⟨m.1, fun G => (k G).trans_eq (add_right_comm ..)⟩

theorem Axioms.Γ_inf (h : X.Axioms) (p : IsPolytope D) {φ : E}
    (e : X.vol (fun G => D G + max (G φ) 0) + X.vol (fun G => D G + max (-G φ) 0) = X.vol (fun G => D G + |G φ|) + X.vol D) :
    X.Γ (fun G => D G + max (G φ) 0) ⊓ X.Γ (fun G => D G + max (-G φ) 0) = X.Γ D := by
  refine ((X.saturated_Γ D).eq_of_le (le_inf (X.Γ_mono fun G => by simp) (X.Γ_mono fun G => by simp)) bot_le ?_ (Rk_ne_top (h.fg_Γ D) _)).symm
  rw [← ENNReal.add_le_add_iff_left (Rk_ne_top (h.fg_Γ fun G => D G + |G φ|) ⊥)]
  nth_rw 1 [← h.Γ_sup p, Rk.sup_add_inf bot_le]
  simp only [h.Rk_Γ, ← ENNReal.ofReal_add (p := X.vol _) (q := X.vol _) ENNReal.toReal_nonneg ENNReal.toReal_nonneg, e, le_rfl]

end Pads

variable (X : Variety K E d) {s : X.Lim}

theorem fg_Γ (D) : (X.Γ D).FG := X.axioms.fg_Γ D

theorem Rk_Γ (D) : Rk (X.Γ D) ⊥ = .ofReal (X.vol D) := X.axioms.Rk_Γ D

theorem vol_pos : 0 < X.vol X.H := by
  obtain ⟨v, p, s⟩ := X.axioms.stable 1 one_pos
  have := (Pads.Rk_space s).ge.trans (Rk.mono_left (X.space_le_Γ _))
  simpa [X.Rk_Γ] using (ENNReal.ofReal_pos.2 p).trans_le this

theorem mk_mem_iff {s : ℕ → X.F} : UltraPower.mk late s ∈ X.𝒜 D ↔ Tendsto (fun n => {s n}) late (X.sections D) := X.axioms.mk_mem_iff

theorem copy_mem (g : 𝔖) (h : s ∈ X.𝒜 D) : g • s ∈ X.𝒜 D := X.axioms.copy_mem g h

theorem tendsto_tens : Tendsto (fun p => tens p.1 p.2) (X.sections D ×ˢ X.sections D') (X.sections (D + D')) := X.axioms.tendsto_tens

theorem tendsto_pad (D) : Tendsto (X.pad D) late (X.sections D) := X.axioms.tendsto_pad D

theorem exists_solution [Fintype ι] [Finite κ] {g : κ → ι → X.Lim} {a : κ → X.Lim} {D : ι → Val E → ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∀ ξ ∈ X.Γ ((n : ℝ)⁻¹ • X.H), ∃ η : ι → X.Amb, (∀ j, η j ∈ X.Γ (D j + (n : ℝ)⁻¹ • X.H)) ∧ ∀ k, ∑ j, g k j • η j = a k • ξ) :
    ∃ b : ι → X.Lim, (∀ j, b j ∈ X.𝒜 (D j)) ∧ ∀ k, ∑ j, g k j * b j = a k := X.axioms.exists_solution h

theorem exists_isUnit [Fintype ι] [Finite κ] {g : κ → ι → X.Lim} {p : ι → X.Lim} {D : ι → Val E → ℝ} {ξ : ι → X.Amb}
    (scalar : ∀ k j s, Commute (g k j) s) (scalar' : ∀ j s, Commute (p j) s) (m : ∀ j, ξ j ∈ X.Γ (D j)) (e : ∀ k, ∑ j, g k j • ξ j = 0)
    (n : ∑ j, p j • ξ j ≠ 0) : ∃ b : ι → X.Lim, (∀ j, b j ∈ X.𝒜 (D j)) ∧ (∀ k, ∑ j, g k j * b j = 0) ∧ IsUnit (∑ j, p j * b j) :=
  X.axioms.exists_isUnit scalar scalar' m e n

theorem eventually_move (D) {t ε : ℝ} (p : 0 < t) (q : 0 < ε) : ∀ᶠ N in X.sections D, ∃ σ ∈ X.𝒜 (t • X.H), IsUnit σ ∧ ∃ y : X.Lim, ‖y‖ ≤ ε ∧
    ∀ s ∈ N, ∃ β ∈ X.𝒜 (D + t • X.H), y ∣ ev (UltraPower.diag late s) * od σ - β := X.axioms.eventually_move D p q

theorem exists_ray (D) {U} (h : U ∈ X.sections 0) {δ : ℝ} (p : 0 < δ) : ∃ e C, ∀ᶠ N in X.sections D, ∃ μ ≥ 1, ∃ R : Ray K X.F e μ δ,
    R.prod ∈ U ∧ excess K (C * μ) (tens N R.prod) ∅ ≤ δ := X.axioms.exists_ray D h p

theorem vol_add {A B} (p : IsPolytope D) (a : IsPolytope A) (b : IsPolytope B) (z : ∀ G, A G = 0 ∨ B G = 0) :
    X.vol (D + A) + X.vol (D + B) = X.vol (D + (A + B)) + X.vol D := by
  have := congrArg (X.numbers.num · / d.factorial) (add_pow_add (d := d) (x := .of D) (Chow.of_mul_of_eq_zero z))
  have e {A} (a : IsPolytope A) := Chow.of_add p.toric a.toric ▸ X.vol_eq (p.add a)
  rw [X.vol_eq p, e a, e b, e (a.add b), Chow.of_add a.toric b.toric]
  simpa only [map_add, add_div] using this

theorem vol_affine (p : IsPolytope D) (φ : E) :
    X.vol (fun G => D G + max (G φ) 0) + X.vol (fun G => D G + max (-G φ) 0) = X.vol (fun G => D G + |G φ|) + X.vol D := by
  simpa only [Pi.add_def, max_zero_add_max_neg_zero_eq_abs_self] using
    X.vol_add (A := fun G => max (G φ) 0) (B := fun G => max (-G φ) 0) p (by fun_prop) (by fun_prop) (by grind)

theorem Γ_exact (p : IsPolytope D) (φ : E) :
    X.Γ (fun G => D G + max (G φ) 0) ⊓ X.Γ (fun G => D G + max (-G φ) 0) = X.Γ D ∧
    X.Γ (fun G => D G + max (G φ) 0) ⊔ X.Γ (fun G => D G + max (-G φ) 0) = X.Γ fun G => D G + |G φ| :=
  ⟨X.axioms.Γ_inf p (X.vol_affine p φ), X.axioms.Γ_sup p φ⟩

theorem 𝒜_exact (p : IsPolytope D) (φ : E) :
    X.𝒜 (fun G => D G + max (G φ) 0) ⊓ X.𝒜 (fun G => D G + max (-G φ) 0) = X.𝒜 D ∧
    X.𝒜 (fun G => D G + max (G φ) 0) ⊔ X.𝒜 (fun G => D G + max (-G φ) 0) = X.𝒜 fun G => D G + |G φ| := by
  have e (n : ℕ) := X.Γ_exact (p.add (X.isPolytope_narrow n)) φ
  have c (A B : Val E → ℝ) : (fun G => (D + B) G + A G) = (fun G => D G + A G) + B := funext fun _ => add_right_comm ..
  simp only [c] at e
  refine ⟨le_antisymm (fun s m => ?_) (le_inf (X.𝒜_mono fun G => by simp) (X.𝒜_mono fun G => by simp)),
    (sup_le (X.𝒜_mono fun G => by grind) (X.𝒜_mono fun G => by grind)).antisymm fun s m => ?_⟩
  · obtain ⟨b, m, e⟩ := X.exists_solution (ι := Unit) (κ := Unit) (g := 1) (a := fun _ => s) (D := fun _ => D) <| .of_forall fun n ξ i =>
      ⟨fun _ => s • ξ, fun _ => (e n).1.le ⟨m.1 _ ξ i, m.2 _ ξ i⟩, by simp⟩
    simpa [← e ()] using m ()
  obtain ⟨b, m, e⟩ := X.exists_solution (κ := Unit) (g := 1) (a := fun _ => s) (D := ![fun G => D G + max (G φ) 0, fun G => D G + max (-G φ) 0]) <|
    .of_forall fun n ξ i => let ⟨a, i, b, j, e⟩ := Submodule.mem_sup.1 ((e n).2.ge (m _ ξ i)); ⟨![a, b], Fin.forall_fin_two.2 ⟨i, j⟩, by simpa⟩
  exact AddSubgroup.mem_sup.2 ⟨_, m 0, _, m 1, by simpa using e ()⟩

end Grand.Variety
