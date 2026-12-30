import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.PolynomialFunctions.DifferenceOperator
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem restrict_mem_Hw₃ {N V : Subgroup F} (hN : N ≤ V) {k : ℤ} {φ : V → ℂ_[p]} (h : φ ∈ HomsOfWeight₂ p ρ V k) :
    (fun v : N => φ ⟨v, hN v.2⟩) ∈ HomsOfWeight₂ p ρ N k := by
  obtain ⟨H, hH, hH0, ⟨hc, hm⟩, he⟩ := h
  refine ⟨H, hH, hH0, ⟨⟨hc.comp (continuous_subtype_val.subtype_mk fun v : N => hN v.2), ?_⟩, ?_⟩⟩
  · intro a b; exact hm ⟨a, hN a.2⟩ ⟨b, hN b.2⟩
  · intro σ hσ u hu; exact he σ hσ ⟨u, hN u.2⟩ (hN hu)

theorem poly_map_prod {N V : Subgroup F} (hN : N ≤ V) (l : List (V → ℂ_[p])) :
    (l.map (fun φ (v : N) => φ ⟨v, hN v.2⟩)).prod = fun v : N => l.prod ⟨v, hN v.2⟩ := by
  induction l with
  | nil => funext v; simp
  | cons φ l ih => funext v; simp [List.prod_cons, ih]

theorem poly_mon_restr {N V : Subgroup F} (hN : N ≤ V) (d : ℕ × ℕ) {h : V → ℂ_[p]} (hh : h ∈ Mon p ρ V d) :
    (fun v : N => h ⟨v, hN v.2⟩) ∈ Mon p ρ N d := by
  obtain ⟨l0, l1, h0, h1, hl0, hl1, rfl⟩ := hh
  refine ⟨l0.map (fun φ (v : N) => φ ⟨v, hN v.2⟩), l1.map (fun φ (v : N) => φ ⟨v, hN v.2⟩),
    by simp [h0], by simp [h1], ?_, ?_, ?_⟩
  · intro φ hφ; obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hφ; exact restrict_mem_Hw₃ p ρ hN (hl0 ψ hψ)
  · intro φ hφ; obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.1 hφ; exact restrict_mem_Hw₃ p ρ hN (hl1 ψ hψ)
  · rw [poly_map_prod p hN, poly_map_prod p hN]; rfl

theorem poly_list_cont (V : Subgroup F) (l : List (V → ℂ_[p])) (hl : ∀ φ ∈ l, Continuous φ) :
    Continuous l.prod := by
  induction l with
  | nil => exact continuous_const
  | cons φ l ih =>
    rw [List.prod_cons]
    exact (hl φ (by simp)).mul (ih fun ψ h => hl ψ (List.mem_cons_of_mem _ h))

def continuousFunctionSubmodule₃ (V : Subgroup F) : Submodule ℂ_[p] (V → ℂ_[p]) where
  carrier := {h | Continuous h}
  zero_mem' := continuous_const
  add_mem' := fun ha hb => ha.add hb
  smul_mem' := fun c _ hh => hh.const_smul c

theorem continuous_of_mem_bidegreeProductSpan (V : Subgroup F) (D : Set (ℕ × ℕ)) {h : V → ℂ_[p]} (hh : h ∈ BidegreeProductSpan p ρ V D) : Continuous h := by
  have : BidegreeProductSpan p ρ V D ≤ continuousFunctionSubmodule₃ p V := by
    refine Submodule.span_le.2 ?_
    rintro g ⟨d, hd, l0, l1, h0, h1, hl0, hl1, rfl⟩
    exact (poly_list_cont p V l0 fun φ h => (isHom_of_mem_Hw p ρ V (hl0 φ h)).1).mul
      (poly_list_cont p V l1 fun φ h => (isHom_of_mem_Hw p ρ V (hl1 φ h)).1)
  exact this hh

def bidegreeDifferenceSubmodule (V : Subgroup F) (D : Set (ℕ × ℕ)) : Submodule ℂ_[p] (F → ℂ_[p]) where
  carrier := BidegreeFunctionals p ρ V D
  zero_mem' := by
    refine ⟨continuous_const, rfl, fun y => ?_⟩
    have e : dy p V (0 : F → ℂ_[p]) y = 0 := by funext v; simp [dy]
    rw [e]; exact zero_mem _
  add_mem' := by
    intro a b ha hb
    refine ⟨ha.1.add hb.1, by simp [ha.2.1, hb.2.1], fun y => ?_⟩
    have e : dy p V (a + b) y = dy p V a y + dy p V b y := by funext v; simp only [dy, Pi.add_apply]; ring
    rw [e]; exact add_mem (ha.2.2 y) (hb.2.2 y)
  smul_mem' := by
    intro c a ha
    refine ⟨ha.1.const_smul c, by simp [ha.2.1], fun y => ?_⟩
    have e : dy p V (c • a) y = c • dy p V a y := by
      funext v; simp only [dy, Pi.smul_apply, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ _ (ha.2.2 y)

end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.PolynomialFunctionDifferences
