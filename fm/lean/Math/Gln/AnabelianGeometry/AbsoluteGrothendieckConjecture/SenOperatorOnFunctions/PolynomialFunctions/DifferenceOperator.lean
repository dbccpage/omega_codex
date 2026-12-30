import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.MonomialDifferences
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.Differences
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

def poly_del (V : Subgroup F) (u : V) : (V → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) where
  toFun h := fun v => h (v * u) - h v
  map_add' a b := by funext v; simp only [Pi.add_apply]; ring
  map_smul' c a := by funext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem difference_mem_bidegreeProductSpan (V : Subgroup F) (D : Set (ℕ × ℕ)) {h : V → ℂ_[p]} (hh : h ∈ BidegreeProductSpan p ρ V D) (u : V) :
    (fun v => h (v * u) - h v) ∈ BidegreeProductSpan p ρ V {d' | ∃ d ∈ D, d' < d} := by
  have : BidegreeProductSpan p ρ V D ≤ (BidegreeProductSpan p ρ V {d' | ∃ d ∈ D, d' < d}).comap (poly_del p V u) := by
    refine Submodule.span_le.2 ?_
    rintro g ⟨d, hd, l0, l1, h0, h1, hl0, hl1, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine bidegreeProductSpan_mono p ρ V ?_ (poly_mon_diff p ρ V l0 l1 hl0 hl1 u)
    intro d' hd'; exact ⟨d, hd, (show (l0.length, l1.length) = d from Prod.ext h0 h1) ▸ hd'⟩
  exact this hh

def poly_cm (V : Subgroup F) : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {h | ∀ a b, h (a * b) = h (b * a)}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb a b => by simp only [Pi.add_apply, ha a b, hb a b]
  smul_mem' := fun c h hh a b => by simp only [Pi.smul_apply, hh a b]

theorem poly_list_cm (V : Subgroup F) (l : List (V → ℂ_[p])) (hl : ∀ φ ∈ l, ∀ a b, φ (a * b) = φ (b * a)) :
    ∀ a b, l.prod (a * b) = l.prod (b * a) := by
  induction l with
  | nil => intro a b; rfl
  | cons φ l ih =>
    intro a b
    simp only [List.prod_cons, Pi.mul_apply, hl φ (by simp) a b,
      ih (fun ψ h => hl ψ (List.mem_cons_of_mem _ h)) a b]

theorem poly_hom_cm (V : Subgroup F) {φ : V → ℂ_[p]} (h : isContinuousHomToCp p V φ) : ∀ a b, φ (a * b) = φ (b * a) := by
  intro a b; rw [h.2, h.2, add_comm]

theorem bidegreeProductSpan_apply_mul_comm (V : Subgroup F) (D : Set (ℕ × ℕ)) {h : V → ℂ_[p]} (hh : h ∈ BidegreeProductSpan p ρ V D) :
    ∀ a b, h (a * b) = h (b * a) := by
  have : BidegreeProductSpan p ρ V D ≤ poly_cm p V := by
    refine Submodule.span_le.2 ?_
    rintro g ⟨d, hd, l0, l1, h0, h1, hl0, hl1, rfl⟩ a b
    simp only [Pi.mul_apply,
      poly_list_cm p V l0 (fun φ h => poly_hom_cm p V (isHom_of_mem_Hw p ρ V (hl0 φ h))) a b,
      poly_list_cm p V l1 (fun φ h => poly_hom_cm p V (isHom_of_mem_Hw p ρ V (hl1 φ h))) a b]
  exact this hh

theorem translate_mem_bidegreeProductSpan (V : Subgroup F) (D : Set (ℕ × ℕ)) (hD : IsLowerSet D) {h : V → ℂ_[p]}
    (hh : h ∈ BidegreeProductSpan p ρ V D) (u : V) : (fun v => h (v * u)) ∈ BidegreeProductSpan p ρ V D := by
  have e : (fun v => h (v * u)) = h + (fun v => h (v * u) - h v) := by funext v; simp
  rw [e]
  refine add_mem hh (bidegreeProductSpan_mono p ρ V ?_ (difference_mem_bidegreeProductSpan p ρ V D hh u))
  rintro d' ⟨d, hd, hlt⟩; exact hD hlt.le hd

theorem poly_lt_sum {a b : ℕ × ℕ} (h : a < b) : a.1 + a.2 < b.1 + b.2 := by
  rw [Prod.lt_iff] at h; omega

theorem isLowerSet_totalDegreeBelow (j : ℕ) : IsLowerSet (TotalDegreeBelow j) := by
  intro a b hba ha; simp only [TotalDegreeBelow, Set.mem_setOf_eq] at ha ⊢; have := hba.1; have := hba.2; omega

theorem dif_eq_zero_of_mem_bidegreeProductSpan (V : Subgroup F) (j : ℕ) :
    ∀ h ∈ BidegreeProductSpan p ρ V (TotalDegreeBelow j), ∀ l : List V, l.length = j → dif l h = 0 := by
  induction j with
  | zero =>
    intro h hh l hl
    have e : BidegreeProductSpan p ρ V (TotalDegreeBelow 0) = ⊥ := by
      refine Submodule.span_eq_bot.2 ?_
      rintro g ⟨d, hd, -⟩; simp [TotalDegreeBelow] at hd
    rw [e, Submodule.mem_bot] at hh
    rw [List.length_eq_zero_iff.1 hl, hh]; rfl
  | succ j ih =>
    intro h hh l hl
    obtain _ | ⟨v, l⟩ := l
    · simp at hl
    · show dif l _ = 0
      refine ih _ ?_ l (by simpa using hl)
      have e : (fun y => h (v * y) - h y) = (fun y => h (y * v) - h y) := by
        funext y; rw [bidegreeProductSpan_apply_mul_comm p ρ V _ hh]
      rw [e]
      refine bidegreeProductSpan_mono p ρ V ?_ (difference_mem_bidegreeProductSpan p ρ V _ hh v)
      rintro d' ⟨d, hd, hlt⟩; simp only [TotalDegreeBelow, Set.mem_setOf_eq] at hd ⊢; have := poly_lt_sum hlt; omega

end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
