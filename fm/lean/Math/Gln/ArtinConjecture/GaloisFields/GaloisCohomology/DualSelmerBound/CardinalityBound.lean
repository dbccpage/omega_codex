import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.DualSelmerBound.Annihilation
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Sel
noncomputable section
namespace ArtinGaloisProofs.DualModuleBound

variable {p : ℕ} [Fact p.Prime]

theorem count (PF : ProjFacts) (L71 : LemmaB7_1) (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E)
    (r₀ : Rep p (OE S.E)) (hl0 : IsLift S.δ S.s S.F r₀)
    (hat : AtPt (Gal S.F) _ S.r' (x₀ : S.B.R →+* OE S.E) r₀) {ι : Type} (φ : ι → G) (hfull : S.Full φ)
    (c : ℕ) {m : ℕ} (hφc : ∀ i, φ i ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m))) (hm : 3 * S.ν + 1 + (c + 2 * S.ν + 1) ≤ m) :
    (BoundedDualSelmerCocycles S r₀ φ c m).ncard ≤
      Nat.card (TorsionMatrixModule S.E m) * (UnramifiedDualCocycles S.E S.δ r₀ S.F (c + 2 * S.ν + 1)).ncard := by
  set j := c + 2 * S.ν + 1 with hjdef
  have hj : j ≤ m := by omega
  haveI : Finite (IntegersModPrimePow₃ S.E m) := ArtinGaloisProofs.LiftingIterationStep.finite_integers_quotient_prime_pow S m
  haveI : NeZero (p ^ m) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  haveI : Finite (TorsionMatrixDual S.E m) := Finite.of_injective (fun f : TorsionMatrixDual S.E m => (f : TorsionMatrixModule S.E m → ZMod (p ^ m)))
    DFunLike.coe_injective
  haveI : Finite (UnramifiedDualCocycles S.E S.δ r₀ S.F j) := (T_fin S r₀ hl0 j).to_subtype
  let Y := BoundedDualSelmerCocycles S r₀ φ c m
  let P : TorsionMatrixDual S.E m → (G → TorsionMatrixDual S.E m) → Prop := fun U y =>
    ∀ g ∈ Gal S.F, ∀ x, ((p ^ j : ℕ) : ZMod (p ^ m)) * y g x = cob S.E S.δ r₀ m U g x
  have hkey : ∀ y ∈ Y, ∃ U, P U y := fun y hy => key PF L71 S x₀ r₀ hl0 hat φ hfull c hφc hm y hy
  let Uof : Y → TorsionMatrixDual S.E m := fun y => (hkey y.1 y.2).choose
  have hUof : ∀ y : Y, P (Uof y) y.1 := fun y => (hkey y.1 y.2).choose_spec
  let rep : TorsionMatrixDual S.E m → G → TorsionMatrixDual S.E m := fun U => if h : ∃ y ∈ Y, P U y then h.choose else 0
  have hrep : ∀ y : Y, rep (Uof y) ∈ Y ∧ P (Uof y) (rep (Uof y)) := fun y => by
    have h : ∃ y' ∈ Y, P (Uof y) y' := ⟨y.1, y.2, hUof y⟩
    simp only [rep, dif_pos h]
    exact h.choose_spec
  have htor : ∀ y : Y, ∀ g x, p ^ j • (y.1 - rep (Uof y)) g x = 0 := by
    intro y g x
    obtain ⟨hr1, hr2⟩ := hrep y
    by_cases hg : g ∈ Gal S.F
    · simp only [Pi.sub_apply, AddMonoidHom.sub_apply, nsmul_eq_mul]
      rw [mul_sub, hUof y g hg x, hr2 g hg x, sub_self]
    · simp only [Pi.sub_apply, out_zero S y.2.2.2.1 g hg, out_zero S hr1.2.2.1 g hg, sub_zero,
        AddMonoidHom.zero_apply, nsmul_zero]
  have hmemT : ∀ y : Y, down S.E hj (y.1 - rep (Uof y)) ∈ UnramifiedDualCocycles S.E S.δ r₀ S.F j := by
    intro y
    obtain ⟨hr1, -⟩ := hrep y
    have hz1 := dualCocycle_sub S.E y.2.1 hr1.1
    obtain ⟨hs, hi⟩ := smooth_and_eq_zero_on_inertia S r₀ hl0 y.2.1 y.2.2.1
    obtain ⟨hs', hi'⟩ := smooth_and_eq_zero_on_inertia S r₀ hl0 hr1.1 hr1.2.1
    obtain ⟨N, hN, hf⟩ := smooth_oneCochain_sub hs hs'
    refine ⟨dualCocycle_down S.E S.δ r₀ hj _ (htor y) _ hz1, ⟨N, hN, down_fac S.E hj _ (htor y) _ N hf⟩,
      fun P hP hp u hu => down_zero S.E hj _ (htor y) u ?_, fun g hg => down_zero S.E hj _ (htor y) g ?_⟩
    · simp only [Pi.sub_apply, hi P hP hp u hu, hi' P hP hp u hu, sub_zero]
    · simp only [Pi.sub_apply, out_zero S y.2.2.2.1 g hg, out_zero S hr1.2.2.1 g hg, sub_zero]
  let f : Y → TorsionMatrixDual S.E m × UnramifiedDualCocycles S.E S.δ r₀ S.F j := fun y => (Uof y, ⟨_, hmemT y⟩)
  have finj : Function.Injective f := by
    intro y y' e
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    apply Subtype.ext
    funext g
    have h1 := down_spec S.E hj _ (htor y) g
    have h2 := down_spec S.E hj _ (htor y') g
    have e3 := congrFun e2 g
    rw [e3, h2] at h1
    rw [e1] at h1
    simp only [Pi.sub_apply] at h1
    exact (sub_left_inj.1 h1).symm
  calc (BoundedDualSelmerCocycles S r₀ φ c m).ncard = Nat.card Y := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card (TorsionMatrixDual S.E m × UnramifiedDualCocycles S.E S.δ r₀ S.F j) := Nat.card_le_card_of_injective f finj
    _ = Nat.card (TorsionMatrixDual S.E m) * (UnramifiedDualCocycles S.E S.δ r₀ S.F j).ncard := by
        rw [Nat.card_prod, Nat.card_coe_set_eq]
    _ ≤ Nat.card (TorsionMatrixModule S.E m) * (UnramifiedDualCocycles S.E S.δ r₀ S.F j).ncard := Nat.mul_le_mul_right _ (card_D S.E m)

theorem bound (PF : ProjFacts) (L71 : LemmaB7_1) (S : NewtonLiftingData p) (x₀ : S.B.R →ₐ[OE S.E] OE S.E)
    (r₀ : Rep p (OE S.E)) (hl0 : IsLift S.δ S.s S.F r₀)
    (hat : AtPt (Gal S.F) _ S.r' (x₀ : S.B.R →+* OE S.E) r₀) (c : ℕ) :
    ∃ C : ℕ, ∀ (m : ℕ) (ι : Type) (φ : ι → G), (∀ i, φ i ∈ Gal (AutomorphyLiftingStatement.cyc (p ^ m))) → S.Full φ →
      (BoundedDualSelmerCocycles S r₀ φ c m).ncard ≤ C * Nat.card (TorsionMatrixModule S.E m) := by
  set M₀ := 3 * S.ν + 1 + (c + 2 * S.ν + 1)
  refine ⟨(UnramifiedDualCocycles S.E S.δ r₀ S.F (c + 2 * S.ν + 1)).ncard +
    ∑ m' ∈ Finset.range M₀, (UnramifiedDualCocycles S.E S.δ r₀ S.F m').ncard, fun m ι φ hφc hfull => ?_⟩
  haveI : Finite (IntegersModPrimePow₃ S.E m) := ArtinGaloisProofs.LiftingIterationStep.finite_integers_quotient_prime_pow S m
  have hX : 1 ≤ Nat.card (TorsionMatrixModule S.E m) := Nat.card_pos
  by_cases hm : M₀ ≤ m
  · calc (BoundedDualSelmerCocycles S r₀ φ c m).ncard ≤ Nat.card (TorsionMatrixModule S.E m) * (UnramifiedDualCocycles S.E S.δ r₀ S.F (c + 2 * S.ν + 1)).ncard :=
          count PF L71 S x₀ r₀ hl0 hat φ hfull c hφc hm
      _ ≤ _ := by
          rw [mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · have h1 : (BoundedDualSelmerCocycles S r₀ φ c m).ncard ≤ (UnramifiedDualCocycles S.E S.δ r₀ S.F m).ncard :=
      Set.ncard_le_ncard (y_sub_T S r₀ hl0 φ c m) (T_fin S r₀ hl0 m)
    have h2 : (UnramifiedDualCocycles S.E S.δ r₀ S.F m).ncard ≤ ∑ m' ∈ Finset.range M₀, (UnramifiedDualCocycles S.E S.δ r₀ S.F m').ncard :=
      Finset.single_le_sum (f := fun m' => (UnramifiedDualCocycles S.E S.δ r₀ S.F m').ncard) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))
    calc (BoundedDualSelmerCocycles S r₀ φ c m).ncard ≤ _ := h1.trans (h2.trans (Nat.le_add_left _ _))
      _ = _ * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hX

end ArtinGaloisProofs.DualModuleBound
