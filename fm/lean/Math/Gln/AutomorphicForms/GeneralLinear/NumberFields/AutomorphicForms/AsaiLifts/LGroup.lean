import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AsaiLifts.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.CharacterRestriction
import Gln.AutomorphicForms.GeneralLinear.Assembly.Lifts.UnitaryDiagonalisation

open Matrix Function
open SemidirectProduct (inl inr)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Twisted
open GeneralLinearForms.LanglandsGroupStatements
namespace WreathCycleRepresentatives

section
variable {Γ X : Type} [Group Γ] [Fintype X] [MulAction Γ X] (σ : Γ)

theorem it (k : ℕ) (y : X) : (σ • ·)^[k] y = σ ^ k • y := by rw [smul_iterate]

theorem pos (y : X) : 0 < minimalPeriod (σ • ·) y :=
  minimalPeriod_pos_of_mem_periodicPts ((MulAction.injective σ).mem_periodicPts y)

theorem fix (y : X) : σ ^ minimalPeriod (σ • ·) y • y = y := MulAction.pow_smul_eq_iff_minimalPeriod_dvd.2 dvd_rfl

theorem mod {y : X} {k l : ℕ} (h : σ ^ k • y = σ ^ l • y) : k % minimalPeriod (σ • ·) y = l % minimalPeriod (σ • ·) y := by
  refine iterate_injOn_Iio_minimalPeriod (f := (σ • ·)) (x := y) (Nat.mod_lt _ (pos σ y)) (Nat.mod_lt _ (pos σ y)) ?_
  simpa only [iterate_mod_minimalPeriod_eq, it] using h

theorem reps : ∃ T : Finset X, Reps (σ • ·) Set.univ T := by
  let s := MulAction.orbitRel (Subgroup.zpowers σ) X
  have rel : ∀ x y : X, (∃ k : ℕ, (σ • ·)^[k] y = x) ↔ s x y := fun x y => by
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨⟨σ ^ k, Subgroup.npow_mem_zpowers σ k⟩, (it σ k y).symm⟩
    · rintro ⟨⟨_, k, rfl⟩, rfl⟩
      refine ⟨(k % (minimalPeriod (σ • ·) y : ℤ)).toNat, ?_⟩
      rw [it, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pos σ y).ne')), MulAction.zpow_smul_mod_minimalPeriod]
      rfl
  refine ⟨Finset.univ.image fun x => (Quotient.mk s x).out, Set.subset_univ _, fun x _ => ⟨(Quotient.mk s x).out, ⟨by simp, (rel ..).2 (s.symm (Quotient.mk_out x))⟩, ?_⟩⟩
  rintro y ⟨hy, h⟩
  obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
  rw [Quotient.sound ((rel ..).1 h), Quotient.out_eq]

theorem maps {σ : Γ} {T : Finset X} (h : Reps (σ • ·) Set.univ T) : ∃ (ρ : X → X) (κ : X → ℕ), (∀ x, ρ x ∈ T ∧ σ ^ κ x • ρ x = x) ∧
    (∀ y ∈ T, ∀ k : ℕ, ρ (σ ^ k • y) = y) ∧ ∀ x, ρ (σ • x) = ρ x := by
  choose ρ h1 h2 using fun x => h.2 x trivial
  choose κ hκ using fun x => (h1 x).2
  have u : ∀ y ∈ T, ∀ k : ℕ, ρ (σ ^ k • y) = y := fun y hy k => (h2 _ y ⟨hy, k, it σ k y⟩).symm
  refine ⟨ρ, κ, fun x => ⟨(h1 x).1, (it ..).symm.trans (hκ x)⟩, u, fun x => ?_⟩
  rw [← u _ (h1 x).1 (κ x + 1), pow_succ', mul_smul, ← it, hκ]

theorem prod {T : Finset X} (h : Reps (σ • ·) Set.univ T) (M : Type) [CommMonoid M] (F : X → M) (hF : ∀ x, F (σ • x) = F x) :
    ∏ x, F x = ∏ y ∈ T, F y ^ minimalPeriod (σ • ·) y := by
  obtain ⟨ρ, κ, h1, h2, -⟩ := maps h
  have hk : ∀ (k : ℕ) x, F (σ ^ k • x) = F x := fun k x => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_smul, hF, ih]
  rw [← Finset.prod_fiberwise_of_maps_to (g := ρ) (fun x _ => (h1 x).1)]
  refine Finset.prod_congr rfl fun y hy => ?_
  have e : (Finset.univ.filter fun x => ρ x = y) = (Finset.range (minimalPeriod (σ • ·) y)).image fun k => σ ^ k • y := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro rfl
      exact ⟨_, Nat.mod_lt (κ x) (pos σ _), by rw [MulAction.pow_smul_mod_minimalPeriod, (h1 x).2]⟩
    · rintro ⟨k, -, rfl⟩
      exact h2 y hy k
  rw [e, Finset.prod_image]
  · simp [hk]
  · intro k a l b c
    simpa [Nat.mod_eq_of_lt (Finset.mem_range.1 a), Nat.mod_eq_of_lt (Finset.mem_range.1 b)] using mod σ c
end

variable {Γ : Type} [Group Γ] {ι : Type} {X : ι → Type} [∀ i, MulAction Γ (X i)] {n : ι → ℕ}

theorem ml (G H : CompactLGroup Γ X n) (i : ι) (x : X i) : (G * H).left i x = G.left i x * H.left i (G.right⁻¹ • x) := rfl
theorem pr (G : CompactLGroup Γ X n) (k : ℕ) : (G ^ k).right = G.right ^ k := map_pow SemidirectProduct.rightHom G k

theorem pow (G : CompactLGroup Γ X n) (i : ι) (x : X i) (k : ℕ) (h : G.right • x = x) : (G ^ k).left i x = G.left i x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih => rw [pow_succ', pow_succ', ml, inv_smul_eq_iff.2 h.symm, ih]

theorem flat (G : CompactLGroup Γ X n) (k : ℕ) (h : ∀ i (x : X i), G.left i (G.right • x) = G.left i x) : (G ^ k).left = G.left ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k ih =>
    funext i x
    rw [pow_succ', pow_succ', ml, ih]
    simp only [Pi.mul_apply, Pi.pow_apply]
    rw [← h i (G.right⁻¹ • x), smul_inv_smul]

def c (G : CompactLGroup Γ X n) {i : ι} (k : ℕ) (x : X i) : UnitaryMatrixGroup₂ (n i) := (G ^ k).left i (G.right ^ k • x)

theorem c_add (G : CompactLGroup Γ X n) {i : ι} (k l : ℕ) (x : X i) : c G (k + l) x = c G k (G.right ^ l • x) * c G l x := by
  simp only [c, pow_add, ml, pr, mul_smul, inv_smul_smul]

theorem move (G : CompactLGroup Γ X n) (i : ι) (x : X i) (k : ℕ) (h : G.right ^ k • x = x) : cycleEntryTrace G i (G.right • x) k = cycleEntryTrace G i x k := by
  have e := (c_add G k 1 x).symm.trans ((congrArg (c G · x) (add_comm k 1)).trans (c_add G 1 k x))
  have h' : G.right ^ k • G.right • x = G.right • x := by rw [smul_smul, ← pow_succ, pow_succ', mul_smul, h]
  rw [h, pow_one, ← eq_mul_inv_iff_mul_eq] at e
  generalize c G 1 x = u at e
  simp only [c, h, h'] at e
  rw [cycleEntryTrace, e, Submonoid.coe_mul, trace_mul_comm, ← Submonoid.coe_mul, inv_mul_cancel_left, cycleEntryTrace]

theorem conj [∀ i, Fintype (X i)] (G G' : CompactLGroup Γ X n) (e : G.right = G'.right)
    (h : ∀ i (x : X i) (k : ℕ), G.right ^ k • x = x → cycleEntryTrace G i x k = cycleEntryTrace G' i x k) : IsConj G G' := by
  have key : ∀ i, ∃ U : X i → UnitaryMatrixGroup₂ (n i), ∀ x, U (G.right • x) * c G 1 x = c G' 1 x * U x := fun i => by
    obtain ⟨T, hT⟩ := reps (X := X i) G.right
    obtain ⟨ρ, κ, h1, -, h2⟩ := maps hT
    have : ∀ y : X i, ∃ W, c G' (minimalPeriod (G.right • ·) y) y = W * c G (minimalPeriod (G.right • ·) y) y * W⁻¹ := fun y => by
      refine uni_conj _ _ (Local.Rules.ps_inj fun j => ?_)
      have f := fix G.right y
      rw [FunctorialLifts₂.ps, FunctorialLifts₂.ps, uni_pow, uni_pow, c, c, ← e, f, ← pow _ _ _ _ (by rw [pr, f]), ← pow _ _ _ _ (by rw [pr, ← e, f]), ← pow_mul, ← pow_mul]
      exact h i y _ (MulAction.pow_smul_eq_iff_minimalPeriod_dvd.2 (dvd_mul_right ..))
    choose W hW using this
    let H : X i → ℕ → UnitaryMatrixGroup₂ (n i) := fun y k => c G' k y * W y * (c G k y)⁻¹
    have per : ∀ y, Periodic (H y) (minimalPeriod (G.right • ·) y) := fun y k => by
      simp only [H, c_add, ← e, fix, hW]
      group
    refine ⟨fun x => H (ρ x) (κ x), fun x => ?_⟩
    have : H (ρ (G.right • x)) (κ (G.right • x)) = H (ρ x) (1 + κ x) := by
      have a := (h1 (G.right • x)).2
      rw [h2] at a ⊢
      rw [← (per _).map_mod_nat, ← (per _).map_mod_nat (1 + κ x), mod (l := 1 + κ x) G.right (a.trans _)]
      rw [pow_add, pow_one, mul_smul, (h1 x).2]
    simp only [this]
    simp only [H, c_add, ← e, (h1 x).2]
    group
  choose U hU using key
  refine isConj_iff.2 ⟨inl U, mul_inv_eq_iff_eq_mul.2 (SemidirectProduct.ext (funext₂ fun i x => ?_) (by simp [e]))⟩
  have := hU i (G.right⁻¹ • x)
  simp only [c, pow_one, ← e, smul_inv_smul] at this
  simpa [ml, ← e] using this
end WreathCycleRepresentatives

theorem wreathRulesAndCycleRepresentatives_holds : WreathRulesAndCycleRepresentatives :=
  ⟨fun _ _ _ _ _ _ _ => ⟨WreathCycleRepresentatives.pow, WreathCycleRepresentatives.move, WreathCycleRepresentatives.flat, WreathCycleRepresentatives.conj⟩, fun _ _ _ _ _ σ => ⟨WreathCycleRepresentatives.reps σ, fun _ h => WreathCycleRepresentatives.prod σ h⟩⟩

end GeneralLinearForms.Twisted
