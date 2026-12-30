import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.IndependentForms

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.SO.U (FrattiniTowerStep t0_mem)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {V : Subgroup Y.Q} {X : Subgroup Y.Q → Subgroup Y.Q}
theorem sq_dvd_relIndex_Vn_one (o : IsOpen (V : Set Y.Q)) (xv : X V ≤ V) {l : Fin 2 → Y.Q → ℂ_[p]} (li : LinearIndependent ℂ_[p] l) (hl : ∀ j, IsZeroExtendedHom V (l j) ∧ ∀ y ∈ X V, l j y = 0) : p ^ 2 ∣ (FrattiniTowerStep X V 1).relIndex V := by
  by_contra hn
  have A : ∀ f f' : Y.Q → ZMod p, IsZeroExtendedHom V f → IsZeroExtendedHom V f' → (∀ b ∈ X V, f b = 0) → (∀ b ∈ X V, f' b = 0) → ∀ y ∈ V, ∀ z ∈ V, f y * f' z = f z * f' y := fun f f' a a' k k' y hy z hz =>
    by_contra fun ne => hn (sq_dvd_relIndex_of_independent_forms a a' (fun w hw => ⟨(t0_mem.1 hw).2 f a k, (t0_mem.1 hw).2 f' a' k'⟩) hy hz ne)
  have q : ∀ a : ℤ_[p], (p : ℤ_[p]) ∣ a ↔ PadicInt.toZMod a = 0 := fun a => by rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
  have rd : ∀ g : Y.Q → ℤ_[p], IsZeroExtendedHom V g → IsZeroExtendedHom V (PadicInt.toZMod ∘ g) := fun g h => ⟨continuous_padicInt_toZMod₄.comp h.1, fun y n => by simp [h.2.1 y n], fun y a z b => by simp [h.2.2 y a z b]⟩
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have dv : ∀ g : Y.Q → ℤ_[p], IsZeroExtendedHom V g → (∀ b ∈ X V, g b = 0) → (∀ y ∈ V, (p : ℤ_[p]) ∣ g y) → ∃ g₁, IsZeroExtendedHom V g₁ ∧ (∀ b ∈ X V, g₁ b = 0) ∧ ∀ y ∈ V, g y = p * g₁ y := fun g h k d => by
    obtain ⟨g₁, z, e⟩ := exists_isFixedAnnihilatedForm_div (u := 1) (σ := 1) (S := 0) (f := g) ⟨h, rfl, by simp⟩ le_rfl ⟨o, fun _ => Iff.rfl⟩ ⟨o, fun _ => Iff.rfl⟩ p0 d
    exact ⟨g₁, z.1, fun b hb => (mul_eq_zero.1 ((e b (xv hb)).symm.trans (k b hb))).resolve_left p0, e⟩
  have Bn : ∀ n : ℕ, ∀ g g' : Y.Q → ℤ_[p], IsZeroExtendedHom V g → IsZeroExtendedHom V g' → (∀ b ∈ X V, g b = 0) → (∀ b ∈ X V, g' b = 0) → ∀ y ∈ V, ∀ z ∈ V, (p : ℤ_[p]) ^ n ∣ g y * g' z - g z * g' y := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      intro g g' h h' k k' y hy z hz
      by_cases c : ∀ w ∈ V, (p : ℤ_[p]) ∣ g w
      · obtain ⟨g₁, h₁, k₁, e⟩ := dv g h k c
        obtain ⟨t, ht⟩ := ih g₁ g' h₁ h' k₁ k' y hy z hz
        exact ⟨t, by rw [e y hy, e z hz, pow_succ]; linear_combination (p : ℤ_[p]) * ht⟩
      · push Not at c
        obtain ⟨w, hw, nw⟩ := c
        obtain ⟨ν, hν⟩ : IsUnit (g w) := PadicInt.isUnit_iff.2 ((PadicInt.norm_le_one _).eq_of_not_lt fun lt => nw ((PadicInt.norm_lt_one_iff_dvd _).1 lt))
        have h'' := isForm_smul_sub_smul h' h 1 (g' w * (ν⁻¹ : ℤ_[p]ˣ))
        have ev : ∀ v, ((1 : ℤ_[p]) • g' - (g' w * (ν⁻¹ : ℤ_[p]ˣ)) • g) v = g' v - g' w * (ν⁻¹ : ℤ_[p]ˣ) * g v := fun v => by simp
        have u1 : (ν⁻¹ : ℤ_[p]ˣ) * g w = (1 : ℤ_[p]) := by rw [← hν]; simp
        obtain ⟨g₂, h₂, k₂, e⟩ := dv _ h'' (fun b hb => by rw [ev, k b hb, k' b hb]; simp) fun v hv => by
          have := A _ _ (rd g h) (rd g' h') (fun b hb => by simp [k b hb]) (fun b hb => by simp [k' b hb]) v hv w hw
          simp only [Function.comp, ← map_mul] at this
          obtain ⟨t, ht⟩ := (q (g w * g' v - g v * g' w)).2 (by rw [map_sub, this, sub_self])
          exact ⟨(ν⁻¹ : ℤ_[p]ˣ) * t, by rw [ev]; linear_combination (ν⁻¹ : ℤ_[p]ˣ) * ht - g' v * u1⟩
        obtain ⟨t, ht⟩ := ih g g₂ h h₂ k k₂ y hy z hz
        have e1 := e y hy
        have e2 := e z hz
        rw [ev] at e1 e2
        exact ⟨t, by rw [pow_succ]; linear_combination g y * e2 - g z * e1 + (p : ℤ_[p]) * ht⟩
  have D0 : ∀ g g' : Y.Q → ℤ_[p], IsZeroExtendedHom V g → IsZeroExtendedHom V g' → (∀ b ∈ X V, g b = 0) → (∀ b ∈ X V, g' b = 0) → ∀ y ∈ V, ∀ z ∈ V, g y * g' z = g z * g' y := fun g g' h h' k k' y hy z hz =>
    sub_eq_zero.1 (padicInt_eq_zero_of_forall_pow_dvd₅ fun n => Bn n g g' h h' k k' y hy z hz)
  have s2 : ∀ u ∈ Submodule.span ℂ_[p] {φ | ∃ g : Y.Q → ℤ_[p], IsZeroExtendedHom V g ∧ (∀ y ∈ X V, g y = 0) ∧ φ = zC p ∘ g}, ∀ u' ∈ Submodule.span ℂ_[p] {φ | ∃ g : Y.Q → ℤ_[p], IsZeroExtendedHom V g ∧ (∀ y ∈ X V, g y = 0) ∧ φ = zC p ∘ g},
      ∀ y ∈ V, ∀ z ∈ V, u y * u' z = u z * u' y := fun u hu u' hu' y hy z hz => by
    induction hu using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply, add_mul, ha, hb]
    | smul c a _ ha => simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ha]
    | mem u m =>
      obtain ⟨g, h, k, rfl⟩ := m
      induction hu' using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => simp only [Pi.add_apply, mul_add, ha, hb]
      | smul c a _ ha => simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ha]
      | mem u' m' =>
        obtain ⟨g', h', k', rfl⟩ := m'
        simpa using congrArg (zC p) (D0 g g' h h' k k' y hy z hz)
  have pr := s2 _ (mem_span_integral_forms_vanishing o (hl 0).1 (hl 0).2) _ (mem_span_integral_forms_vanishing o (hl 1).1 (hl 1).2)
  obtain ⟨z, hz⟩ := Function.ne_iff.1 (li.ne_zero 0)
  have zV : z ∈ V := by_contra fun n => hz ((hl 0).1.2.1 z n)
  refine hz (Fintype.linearIndependent_iff.1 li ![-l 1 z, l 0 z] (funext fun y => ?_) 1)
  by_cases hy : y ∈ V
  · simp [Fin.sum_univ_two]; linear_combination -pr y hy z zV
  · simp [Fin.sum_univ_two, (hl 0).1.2.1 y hy, (hl 1).1.2.1 y hy]
end ProPGrothendieck.SO.A.B
