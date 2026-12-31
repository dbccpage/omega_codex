import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.LeibnizRule.PolynomialTranslation
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open MvPolynomial

section
variable {G A : Type} [Group G] [AddCommGroup A]
theorem dif_comp_monoidHom (φ : G →* G) (l : List G) : ∀ k : G → A, dif l (fun z => k (φ z)) = dif (l.map φ) k := by
  induction l with
  | nil => intro k; simp [dif]
  | cons a l ih => intro k; simp only [dif, List.map_cons]; rw [← ih]; simp only [map_mul]
end

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem pol_transl [IsTopologicalGroup F] (V : Subgroup F) (hV : V.Normal) (j : ℕ) (f : F → ℂ_[p])
    (hf : f ∈ Pol p V j) (v : F) (hv : v ∈ V) : (fun y => f (v * y)) ∈ Pol p V j := by
  refine ⟨hf.1.comp (continuous_const.mul continuous_id), fun l hl hlen y => ?_⟩
  have e : (fun z => (fun y => f (v * y)) (z * y)) =
      fun z => (fun z' => f (z' * (v * y))) ((MulAut.conj v).toMonoidHom z) := by
    funext z; simp [MulAut.conj_apply, mul_assoc]
  rw [e]
  refine (dif_comp_monoidHom (MulAut.conj v).toMonoidHom l (fun z' => f (z' * (v * y)))).trans ?_
  refine hf.2 _ (fun u hu => ?_) (by simp [hlen]) _
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hu
  simpa [MulAut.conj_apply] using hV.conj_mem a (hl a ha) v

def monomialExtendByZero (V : Subgroup F) {R : ℕ} (x : Fin R → V → ℂ_[p]) (s : Fin R →₀ ℕ) : F → ℂ_[p] :=
  xt p V 1 (fun v => ∏ i, x i v ^ s i)

theorem monomialExtendByZero_mem (V : Subgroup F) {R : ℕ} (x : Fin R → V → ℂ_[p]) (s : Fin R →₀ ℕ) (u : F) (hu : u ∈ V) :
    monomialExtendByZero p V x s u = ∏ i, x i ⟨u, hu⟩ ^ s i := by
  have hu' : u * 1⁻¹ ∈ V := by simpa using hu
  simp only [monomialExtendByZero, xt, dif_pos hu']
  congr 1; funext i; congr 3; simp

theorem monomialExtendByZero_of_notMem (V : Subgroup F) {R : ℕ} (x : Fin R → V → ℂ_[p]) (s : Fin R →₀ ℕ) (u : F) (hu : u ∉ V) :
    monomialExtendByZero p V x s u = 0 := by
  have hu' : u * 1⁻¹ ∉ V := by simpa using hu
  simp only [monomialExtendByZero, xt, dif_neg hu']

theorem cyclotomicCharPow_natCast (σ : padicInertiaSubgroup p) (n : ℕ) : cyclotomicCharPow p σ (n : ℤ) = (cyclotomicCharPow p σ 1) ^ n := by
  simp [cyclotomicCharPow, zpow_natCast, Units.val_pow_eq_pow_val, map_pow]

theorem monomialExtendByZero_wt (V : Subgroup F) (H : Subgroup (padicInertiaSubgroup p)) {R : ℕ} (x : Fin R → V → ℂ_[p]) (w : Fin R → ℕ)
    (hH : H ≤ H0) (hK : actionPreservesSubgroup p ρ H V) (hx : ∀ i, w i ≤ 1 ∧ isCyclotomicEigenHom p ρ V H (w i : ℤ) (x i))
    (s : Fin R →₀ ℕ) : WtA p (ac p ρ) H ((exponentBidegree w s).2 : ℤ) (monomialExtendByZero p V x s) := by
  intro σ hσ y
  have h0 : σ ∈ H0 := hH hσ
  have hac : ac p ρ σ y = ρ ⟨σ, h0⟩ y := by simp [ac, h0]
  rw [hac]
  have hs : ∀ a : ℂ_[p], σ • a = MulSemiringAction.toRingHom (padicAbsGaloisGroup p) ℂ_[p] (σ : padicAbsGaloisGroup p) a :=
    fun _ => rfl
  by_cases hy : y ∈ V
  · have hy' : ρ ⟨σ, h0⟩ y ∈ V := (hK ⟨σ, h0⟩ hσ y).mpr hy
    rw [monomialExtendByZero_mem p V x s _ hy', monomialExtendByZero_mem p V x s _ hy]
    have e1 : ∀ i, x i ⟨ρ ⟨σ, h0⟩ y, hy'⟩ = cyclotomicCharPow p σ (w i : ℤ) * (σ • x i ⟨y, hy⟩) :=
      fun i => (hx i).2.2 ⟨σ, h0⟩ hσ ⟨y, hy⟩ hy'
    simp only [e1, mul_pow, Finset.prod_mul_distrib, cyclotomicCharPow_natCast]
    have e2 : ∀ i, ((cyclotomicCharPow p σ 1) ^ w i) ^ s i =
        (cyclotomicCharPow p σ 1) ^ (if w i = 0 then 0 else s i) := by
      intro i; rcases (by have := (hx i).1; omega : w i = 0 ∨ w i = 1) with h | h <;> simp [h]
    rw [Finset.prod_congr rfl fun i _ => e2 i, Finset.prod_pow_eq_pow_sum]
    simp only [hs, map_prod, map_pow]
    rfl
  · have hy' : ρ ⟨σ, h0⟩ y ∉ V := fun h => hy ((hK ⟨σ, h0⟩ hσ y).mp h)
    rw [monomialExtendByZero_of_notMem p V x s _ hy', monomialExtendByZero_of_notMem p V x s _ hy, hs, map_zero, mul_zero]
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
