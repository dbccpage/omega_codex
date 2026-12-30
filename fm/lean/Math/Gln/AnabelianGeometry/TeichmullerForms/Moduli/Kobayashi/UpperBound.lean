import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Kobayashi.Germs
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.NodalFibre

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
open Series Polynomial Covers Filter Metric DiscField

variable {G : Type} [Group G] [Fintype G] {n g m : ℕ} {A : Type} [CommRing A] {W : Cover G n A} {Δ : A[X]}
  {f : Series G n A}

theorem coord_mul_mem_pow (hm : m ≠ 0) (hf : f ∈ W.dualizing ^ m) : coord * f ∈ W.dualizing ^ m := by
  rw [← mul_pow_sub_one hm] at hf ⊢
  exact Submodule.mul_induction_on hf
    (fun a ha b hb => mul_assoc _ a b ▸ Submodule.mul_mem_mul (mul_dualizing W.coord_mem ha) hb)
    fun a b ha hb => mul_add _ a b ▸ add_mem ha hb

theorem mem_fractions_of_mem_pow (hf : f ∈ W.dualizing ^ m) : f ∈ W.fractions :=
  Submodule.pow_induction_on_left _ W.fractions.algebraMap_mem (fun _ _ => add_mem)
    (fun _ h _ => W.fractions.mul_mem (W.dualizing_le_fractions h)) hf

theorem pow_mem_differentials (hf : f ∈ W.differentials 2) (m : ℕ) : f ^ m ∈ W.differentials (2 * m) := by
  refine ⟨pow_mul W.dualizing 2 m ▸ Submodule.pow_mem_pow _ hf.1 m, ?_⟩
  induction m with
  | zero => simpa using poly_mem_degreeLE (G := G) (n := n) (1 : A[X])
  | succ m ih => exact pow_succ f m ▸ degreeLE_mono (by omega) (mul_mem_degreeLE ih hf.2)

variable [Algebra ℚ A]

theorem average_mem_pow (hf : f ∈ W.dualizing ^ m) : average f ∈ W.dualizing ^ m := by
  refine average_apply f ▸ Submodule.smul_mem _ _ (sum_mem fun γ _ => ?_)
  have := Submodule.mem_map_of_mem (f := (MulSemiringAction.toAlgHom A (Series G n A) γ).toLinearMap) hf
  rw [Submodule.map_pow] at this
  exact pow_le_pow_left' (Submodule.map_le_iff_le_comap.2 fun _ => smul_dualizing γ) m this

variable (hW : W.IsStable g Δ)
include hW

theorem exists_eq_add_mul (hm : 2 * (Fintype.card G * n) + 2 ≤ m) {r : functions W} (hr : r.1 ∈ W.differentials m) :
    ∃ τ : Fin 2 → functions W, r = τ 0 + abscissa W * τ 1 ∧
      ∀ k, (τ k).1 ∈ W.dualizing ^ m ∧ coord * (τ k).1 ∈ degreeLE G n A (-2 * m) := by
  obtain ⟨f, hf⟩ := isUnit_coord.dvd (a := r.1)
  obtain ⟨τ, hτ, e, he, rfl⟩ := Submodule.mem_sup.1 ((hW.dualizing_pow_sup hm).ge (Submodule.mem_top (x := f)))
  have h : r.1 = (average τ + average e) * coord := by
    rw [← map_add, ← average_mul _ smul_coord, mul_comm, ← hf, average_eq r.2.2]
  replace he : average e ∈ degreeLE G n A (-2 * m - (2 : ℕ)) := fun i j hj => by simp [average_apply, he _ j hj]
  replace hτ := average_mem_pow hτ
  let s : functions W := ⟨_, mem_fractions_of_mem_pow hτ, average_mem_invariants τ⟩
  refine ⟨![r - abscissa W * s, s], by simp,
    Fin.forall_fin_two.2 ⟨⟨Submodule.sub_mem _ hr.1 (coord_mul_mem_pow (by omega) hτ), ?_⟩, hτ, ?_⟩⟩
  · convert coord_pow_mul_mem_degreeLE.2 he using 1
    simp [h, s]; ring
  · convert Submodule.sub_mem _ hr.2 ((coord_pow_mul_mem_degreeLE (l := 1)).2 (degreeLE_mono (by omega) he)) using 1
    simp [h, s]; ring

variable {β : A} (hβ : C β ∈ Ideal.span {Δ, Δ.derivative})
include hβ

theorem hasValue_differential {t : A →+* ℂ} (h0 : t β ≠ 0) {ψ : functions W →+* DiscField}
    (hψ : ∀ a, ψ (algebraMap A _ a) = const (t a)) {r : functions W} (hr : r.1 ∈ W.differentials m) {z : ℂ}
    (hz : z ∈ ball 0 1) : ∃ c, (ψ r * DiscField.derivative (ψ (abscissa W)) ^ m).HasValue z c := by
  have H : IsVertical DiscField.derivative (stalk hz) ψ :=
    ⟨isGermRing_stalk hz, fun a => hψ a ▸ ⟨_, hasValue_const hz _⟩, fun a => hψ a ▸ derivative_const _⟩
  by_cases hx : ψ (abscissa W) ∈ stalk hz
  · exact H.mem_of_mem_dualizing_pow hβ hW.toIsAdmissible ⟨_, ⟨_, hasValue_const hz (t β)⁻¹⟩, by simp [hψ, h0]⟩ hx hr.1
  · exact H.mem_of_mem_degreeLE hx ⟨_, ((hasValue_or_inv _ hz).resolve_left hx).2⟩ hr.2

theorem exists_eventually_norm_le {I : Type} (l : Ultrafilter I) {t : I → A →+* ℂ} (h0 : ∀ i, t i β ≠ 0)
    (ht : ∀ a, ∃ b, ∀ᶠ i in l, ‖t i a‖ ≤ b) {ψ : I → functions W →+* DiscField}
    (hψ : ∀ i a, ψ i (algebraMap A _ a) = const (t i a)) {q : functions W} (hq : q.1 ∈ W.differentials 2) {c : I → ℂ}
    (hc : ∀ i, (series (ψ i q * DiscField.derivative (ψ i (abscissa W)) ^ 2)).coeff 0 = c i) (hc0 : ∀ i, c i ≠ 0)
    (k : ℕ) : ∃ b, ∀ᶠ i in l, ‖c i‖ ^ k * ‖t i β‖ ≤ b := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * (Fintype.card G * n) + 2 ≤ 2 * (m + 1) := ⟨Fintype.card G * n, le_rfl⟩
  obtain ⟨τ, e, hτ⟩ := exists_eq_add_mul hW hm (r := q ^ (m + 1)) (pow_mem_differentials hq _)
  let f (j : Fin 2 × Fin 2) (i) := ψ i (abscissa W ^ j.1.1 * τ j.2) * DiscField.derivative (ψ i (abscissa W)) ^ (2 * (m + 1))
  have hf (j i z) (hz : z ∈ ball 0 1) : (f j i).HasValue z ((f j i).value z) := by
    obtain ⟨j, k⟩ := j
    have := (hτ k).2
    rw [← pow_one coord, coord_pow_mul_mem_degreeLE] at this
    refine Classical.epsilon_spec (hasValue_differential hW hβ (h0 i) (hψ i) ⟨?_, coord_pow_mul_mem_degreeLE.2
      (degreeLE_mono (by omega) this)⟩ hz)
    fin_cases j <;> simp [(hτ k).1, coord_mul_mem_pow]
  replace hc (i) : c i ^ (m + 1) = (f (0, 0) i).value 0 + (f (1, 1) i).value 0 := by
    obtain ⟨d, hd⟩ := hasValue_differential hW hβ (h0 i) (hψ i) hq (mem_ball_self one_pos)
    rw [← hc, hd.coeff_zero]
    refine (hd.pow _).unique ?_
    rw [mul_pow, ← map_pow, e, ← pow_mul]
    convert (hf (0, 0) i 0 hd.1).add (hf (1, 1) i 0 hd.1) using 1
    simp [f, add_mul]
  obtain ⟨Z, L, hL, u, eu, hu, j, hj, hj'⟩ := exists_rescaling l (m := 2 * (m + 1)) (by omega) f hf fun i => by
    by_contra! h
    simpa [h, hc0] using hc i
  let Ψ := (Germ.coeRingHom (l : Filter I)).comp (RingHom.pi ψ)
  have hΨ (a) : Ψ (algebraMap A _ a) = constGerm l (t · a) := Germ.coe_eq.2 (.of_forall (hψ · a))
  have H : IsVertical Z.derivation Z.ring Ψ :=
    ⟨Z.isGermRing, fun a => hΨ a ▸ Z.constGerm_mem_ring.2 (ht a), fun a => hΨ a ▸ Z.derivation_constGerm _⟩
  have := H.pow_mul_mem_of_unit hβ hW (hτ j.2).1 (hτ j.2).2 (Z.derivation_constGerm L) (u := fun i => u (i, j.2))
    (fun _ => (eu _).trans (Germ.coe_eq.2 (.of_forall fun i => by simp [f]; ring))) (fun _ => hu _) hj hj' k
  rw [hΨ, ← map_pow, ← map_pow, ← map_mul, Z.constGerm_mem_ring] at this
  obtain ⟨b, hb⟩ := this
  refine ⟨2 ^ k * b, hb.mono fun i hi => ?_⟩
  have : ‖c i‖ ≤ 2 * ‖L i‖ ^ 2 := le_of_pow_le_pow_left₀ m.add_one_ne_zero (by positivity) <| by
    grw [← norm_pow, hc, norm_add_le, hL, hL, ← two_mul, mul_pow, ← pow_mul,
      ← le_self_pow₀ (one_le_two (α := ℝ)) m.add_one_ne_zero]
  grw [this, ← hi]
  simp [mul_pow, mul_assoc]

end MainClauses.AnabelianReciprocity.Forms.Moduli.Kobayashi
