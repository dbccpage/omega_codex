import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.InductiveInvariant
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TopTerm₂
open HE HR
open InductionInGroup InductiveInvariant
section T
variable {R : Type} [CommRing R] [Nontrivial R] {F F' : ℕ → R[X]} {n n' : ℤ} {t t' : R}
def Tq (F : ℕ → R[X]) (n : ℤ) (t : R) : Prop := ∃ P Q : R[X], (Q.coeff 0 = 1 ∧ ∀ k, X ^ k ∣ P * F k - Q) ∧ IsUnit P.leadingCoeff ∧
  IsUnit Q.leadingCoeff ∧ n = P.natDegree - Q.natDegree ∧ P.leadingCoeff = t * Q.leadingCoeff
theorem lm {P Q : R[X]} (hP : IsUnit P.leadingCoeff) (hQ : IsUnit Q.leadingCoeff) :
    (P * Q).leadingCoeff = P.leadingCoeff * Q.leadingCoeff ∧ (P * Q).natDegree = P.natDegree + Q.natDegree :=
  leadingCoeff_natDegree_mul_of_isUnit hP (leadingCoeff_ne_zero.1 hQ.ne_zero)
theorem tq (h1 : (F 1).coeff 0 = 1) (h : Tq F n t) :
    (Tq F n' t' → n' = n ∧ t' = t) ∧ IsUnit t ∧ (Tq F' n' t' ↔ Tq (fun k => F k * F' k) (n + n') (t * t')) := by
  obtain ⟨P, Q, ⟨a0, a⟩, uP, uQ, rfl, e⟩ := h
  refine ⟨?_, isUnit_of_mul_isUnit_left (e ▸ uP), ?_, ?_⟩
  · rintro ⟨P', Q', ⟨-, b⟩, uP', uQ', rfl, e'⟩
    have z : P * Q' = P' * Q := by
      rw [← sub_eq_zero]; ext k
      have : X ^ (k + 1) ∣ P * Q' - P' * Q := by
        convert dvd_sub ((a (k + 1)).mul_left P') ((b (k + 1)).mul_left P) using 1; ring
      exact X_pow_dvd_iff.1 this k (Nat.lt_succ_self k)
    have c := lm uP uQ'
    have c' := lm uP' uQ
    rw [z] at c
    refine ⟨by omega, (uQ.mul uQ').mul_right_cancel ?_⟩
    have := c.1.symm.trans c'.1
    rw [e, e'] at this
    linear_combination -this
  · rintro ⟨P', Q', ⟨b0, b⟩, uP', uQ', rfl, e'⟩
    have c := lm uP uP'
    have c' := lm uQ uQ'
    refine ⟨P * P', Q * Q', ⟨by rw [mul_coeff_zero, a0, b0, mul_one], fun k => ?_⟩, c.1 ▸ uP.mul uP', c'.1 ▸ uQ.mul uQ', by omega, ?_⟩
    · convert dvd_add ((a k).mul_left (P' * F' k)) ((b k).mul_left Q) using 1; ring
    · rw [c.1, c'.1, e, e']; ring
  · rintro ⟨P', Q', ⟨b0, b⟩, uP', uQ', en, e'⟩
    have c := lm uP' uQ
    have c' := lm uQ' uP
    have p0 := X_pow_dvd_iff.1 (a 1) 0 one_pos
    rw [coeff_sub, mul_coeff_zero, h1, a0, mul_one, sub_eq_zero] at p0
    refine ⟨P' * Q, Q' * P, ⟨by rw [mul_coeff_zero, p0, b0, mul_one], fun k => ?_⟩, c.1 ▸ uP'.mul uQ, c'.1 ▸ uQ'.mul uP, by omega, ?_⟩
    · convert dvd_sub ((b k).mul_left P) ((a k).mul_left (P' * F' k)) using 1; ring
    · rw [c.1, c'.1, e, e']; ring
end T
variable {Γ R : Type} [Group Γ] [CommRing R] {U : Subgroup Γ} {κ : Γ → R[X]}
theorem dvd_prod_sub_prod {ι : Type} (s : Finset ι) (a : R) (f g : ι → R) (h : ∀ i, a ∣ f i - g i) : a ∣ ∏ i ∈ s, f i - ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    convert dvd_add (ih.mul_left (f i)) ((h i).mul_left (∏ i ∈ s, g i)) using 1; ring
theorem X_pow_dvd_expand_sub_one {P : R[X]} (h : P.coeff 0 = 1) (d : ℕ) : X ^ d ∣ expand R d P - 1 := by
  have : X ∣ P - 1 := X_dvd_iff.2 (by simp [h])
  simpa using map_dvd (expand R d) this
theorem inducedFactor_coeff_zero [U.FiniteIndex] (h : ∀ a ∈ U, (κ a).coeff 0 = 1) (g : Γ) : (ig U κ g).coeff 0 = 1 := by
  obtain ⟨ι, _, y, m, rp, hm, -, e⟩ := exists_inducedFactor_eq_prod_expand U g
  rw [e, coeff_zero_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [coeff_expand (Nat.pos_of_ne_zero (hm i)), if_pos (dvd_zero _), Nat.zero_div]
  exact h _ ((rp.2.2 i _).1 dvd_rfl)
theorem ig_eq_ig_of_translate (hκ : ∀ a ∈ U, ∀ b ∈ U, κ (b * a * b⁻¹) = κ a) {g g' : Γ} (c : Γ)
    (h : ∀ (a b : Γ) (k : ℤ), ((c * a)⁻¹ * g' ^ k * (c * b) ∈ U ↔ a⁻¹ * g ^ k * b ∈ U) ∧
      (a⁻¹ * g ^ k * b ∈ U → κ ((c * a)⁻¹ * g' ^ k * (c * b)) = κ (a⁻¹ * g ^ k * b))) : ig U κ g' = ig U κ g := by
  have r := rp_orbit_out_minimalPeriod U g
  refine (finprod_expand_eq_of_orbit_representatives (rp_orbit_out_minimalPeriod U g') (y' := fun o : MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Γ ⧸ U) => c * o.out.out)
    (m' := fun o => Function.minimalPeriod (g • ·) o.out) ⟨fun x => ?_, fun i j k hk => r.2.1 i j k ((h _ _ _).1.1 hk), fun i k => ?_⟩ κ hκ).trans ?_
  · obtain ⟨i, k, hk⟩ := r.1 (c⁻¹ * x)
    exact ⟨i, k, by simpa only [mul_inv_cancel_left] using (h _ _ _).1.2 hk⟩
  · rw [r.2.2, ← zpow_natCast, ← zpow_natCast, (h _ _ _).1]
  · refine finprod_congr fun o => ?_
    have := (r.2.2 o _).1 dvd_rfl
    rw [← zpow_natCast] at this
    rw [← zpow_natCast, ← zpow_natCast, (h _ _ _).2 this]
theorem inducedFactor_conj (hκ : ∀ a ∈ U, ∀ b ∈ U, κ (b * a * b⁻¹) = κ a) (g c : Γ) : ig U κ (c * g * c⁻¹) = ig U κ g :=
  ig_eq_ig_of_translate hκ c fun a b k => by
    have : (c * a)⁻¹ * (c * g * c⁻¹) ^ k * (c * b) = a⁻¹ * g ^ k * b := by rw [conj_zpow]; group
    rw [this]; exact ⟨Iff.rfl, fun _ => rfl⟩
theorem inducedFactor_mul_of_invariant (hκ : ∀ a ∈ U, ∀ b ∈ U, κ (b * a * b⁻¹) = κ a) (g h : Γ)
    (hh : ∀ c, c * h * c⁻¹ ∈ U ∧ ∀ a ∈ U, κ (a * (c * h * c⁻¹)) = κ a) : ig U κ (g * h) = ig U κ g := by
  let M : Subgroup Γ :=
    { carrier := {x | x ∈ U ∧ ∀ a ∈ U, κ (a * x) = κ a}
      one_mem' := ⟨U.one_mem, by simp⟩
      mul_mem' := fun a b => ⟨U.mul_mem a.1 b.1, fun x hx => by rw [← mul_assoc, b.2 _ (U.mul_mem hx a.1), a.2 _ hx]⟩
      inv_mem' := fun a => ⟨U.inv_mem a.1, fun x hx => by rw [← a.2 _ (U.mul_mem hx (U.inv_mem a.1)), inv_mul_cancel_right]⟩ }
  have h1 : QuotientGroup.mk' M.normalCore h = 1 := (QuotientGroup.eq_one_iff h).2 hh
  refine ig_eq_ig_of_translate hκ 1 fun a b k => ?_
  have : QuotientGroup.mk' M.normalCore (a⁻¹ * g ^ k * b) = QuotientGroup.mk' M.normalCore ((1 * a)⁻¹ * (g * h) ^ k * (1 * b)) := by
    simp only [one_mul, map_mul, map_zpow, h1, mul_one]
  obtain ⟨x, hx, e⟩ := (QuotientGroup.mk'_eq_mk' _).1 this
  have hx := M.normalCore_le hx
  rw [← e]
  exact ⟨U.mul_mem_cancel_right hx.1, hx.2 _⟩

end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.TopTerm₂
