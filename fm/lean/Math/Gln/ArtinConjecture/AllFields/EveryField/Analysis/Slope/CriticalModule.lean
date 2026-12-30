import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Slope.Classicality
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial TensorProduct
namespace ArtinAllFields.EF.An.SmallSlope
open ArtinSoluble.L ArtinSoluble.L.Loc Filter
variable {p N : ℕ} [Fact p.Prime] [NeZero N] {K : Type} [Field K] [NumberField K] (V : Places p K) (𝒱 : Weight N) (k : V.ι → ℤ) (hp : 2 < p)

theorem ici_one (hN : 2 ≤ N) : Finset.Ici (⟨1, hN⟩ : Fin N) = ({i | i ≠ 0} : Finset _) := by ext; simp [Fin.le_def, Nat.one_le_iff_ne_zero]

theorem coef_eq (e u) (a : Fin N) : coef V e (u, a) = ∏ i ∈ .Ici a, p ^ e * V.q u ^ i.rev.1 := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Fin.card_Ici, Finset.prod_pow_eq_pow_sum, coef, pow_mul, Nat.choose_two_right, ← Finset.sum_range_id]
  congr 2
  refine (Finset.sum_bij (fun i _ => i.rev.1) ?_ ?_ (fun b h => ⟨⟨N - 1 - b, by have := a.2; omega⟩, ?_⟩) fun _ _ => rfl).symm <;>
    simp only [Finset.mem_Ici, Finset.mem_range, Fin.le_def, Fin.val_rev, exists_prop] at * <;> intros <;> omega

theorem mod_baseChange {O R C : Type} [CommRing O] [CommRing R] [Algebra O R] [AddCommGroup C] [Module O C] {A : Module.End O C} (h : ∀ f, ∃ g, A f = f + p ^ 1 • g)
    {c : R} (d : (p : R) ∣ c - 1) (v) : ∃ y, (c • A.baseChange R) v = v + p • y := by
  obtain ⟨d, e⟩ := d
  induction v with
  | zero => exact ⟨0, by simp⟩
  | add _ _ a b => obtain ⟨a, e⟩ := a; obtain ⟨b, e'⟩ := b; exact ⟨a + b, by rw [map_add, e, e', smul_add]; abel⟩
  | tmul r f =>
    obtain ⟨g, h⟩ := h f
    refine ⟨d • r ⊗ₜ f + c • r ⊗ₜ g, ?_⟩
    rw [LinearMap.smul_apply, LinearMap.baseChange_tmul, h, pow_one, TensorProduct.tmul_add, TensorProduct.tmul_smul, sub_eq_iff_eq_add.1 e]; module

include hp

theorem nice_crit {R : Type} [CommRing R] (nil : IsNilpotent (p : R)) (j : ∀ u, NormalClosureIntegers (V.𝒦 u) →+* R) (w u) : Nice (V.crit 𝒱 k j w u) :=
  have g := V.good_crit 𝒱 k j hp nil w
  have ⟨b, _⟩ := LocalMonoidModule.exists_baseChange_critical_action 𝒱 (k u) (j u) w hp nil (V.s u) (.id R) rfl
  have ⟨_, B, _⟩ := b.bc
  ⟨g.act u, g.smooth u, .of_basis B⟩

section
variable {L : PField p} [FiniteDimensional ℚ_[p] L] [HasQuad L] (s : Bool) (k : ℤ)

theorem crit_mod : ∀ᶠ g in nhds 1, ∀ {R : Type} [CommRing R] (j : NormalClosureIntegers L →+* R) w v, ∃ y, (LocalMonoidModule.of (Crit.act s 𝒱) k j w).A g v = v + p • y := by
  have key (O : Type) [CommRing O] : ∃ (Q : Type) (_ : CommRing Q) (π : O →+* Q), IsNilpotent (p : Q) ∧ ∀ {R : Type} [CommRing R] (j : O →+* R) {c}, π c = 1 → (p : R) ∣ j c - 1 :=
    ⟨_, inferInstance, Ideal.Quotient.mk (.span {(p : O)}), ⟨1, (pow_one _).trans (Ideal.Quotient.mk_singleton_self (p : O))⟩, fun j c h => by
      simpa using map_dvd j ((Ideal.Quotient.eq_zero_iff_dvd (p : O) (c - 1)).1 (by simp [h]))⟩
  obtain ⟨Q, _, π, nil, H⟩ := key (NormalClosureIntegers L)
  obtain ⟨c, sm⟩ := Crit.smooth L s 𝒱 hp
  filter_upwards [LocalMonoidModule.near_eps (N := N) k π nil, basis_lev.mem (1 + c)] with g a m R _ j w
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  exact (mod_baseChange (sm 1 g m) (H j a) :)

theorem crit_rk {z : Lˣ} (hz : ‖z.val‖ ≤ (p : ℝ)⁻¹) (b : ℕ) : ∃ r, ∀ {R : Type} [CommRing R], IsNilpotent (p : R) → ∀ (j : NormalClosureIntegers L →+* R) w, HasRankLeModulo (p ^ b) r ((LocalMonoidModule.of (Crit.act s 𝒱) k j w).A (dg N 1 z)) := by
  obtain ⟨_, v, B⟩ := Crit.exists_basis L s 𝒱 hp
  obtain ⟨r, h⟩ := rk_baseChange (Crit.compact L s 𝒱 hp hz b) v
  refine ⟨r, fun {R _} nil j w => ?_⟩
  let _ := (Polynomial.eval₂RingHom j w).toAlgebra
  exact (h R (B R nil) (j (normUnitPart ((dg N 1 z).val.det ^ k))) :)
end

theorem cpt_crit {R : ℕ → Type} [∀ n, CommRing (R n)] (nil : ∀ n, IsNilpotent (p : R n)) (j : ∀ (i : Sh.StageIndex₂) u, NormalClosureIntegers (V.𝒦 u) →+* R i.1) (w : Sh.StageRingProduct R) :
    ∃ z, Cpt (fun i => V.crit 𝒱 k (j i) (w i)) 1 z := by
  choose z h using fun u => exists_pow_lt_of_lt_one (show 0 < (p : ℝ)⁻¹ by positivity) (((V.unif u).lt _).2 le_rfl)
  refine ⟨z, fun b u => ?_⟩
  obtain ⟨r, h⟩ := crit_rk 𝒱 hp (V.s u) (k u) (z := V.ϖ u ^ z u) (by rw [Units.val_pow_eq_pow_val, norm_pow]; exact (h u).le) b
  exact ⟨r, fun i => h (nil _) (j i u) (w i)⟩

end ArtinAllFields.EF.An.SmallSlope
