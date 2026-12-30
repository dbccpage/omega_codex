import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseNiceness.GeneralPolynomialGrowth
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConverseNiceness.Defs
set_option autoImplicit false
open Complex NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConversePolynomialBound
open CompletedLFunctionTheory.RealGammaFactors

def pR : SymmetricPowerDeduction.RI × ℝ → Multiset (ℂ × ℝ)
  | (.inl c, x) => {((x : ℂ) + c.2 * I, (c.1.toNat : ℝ))}
  | (.inr c, x) => {((x : ℂ) + c.2 * I, ((c.1 : ℕ) : ℝ) / 2), ((x : ℂ) + c.2 * I, ((c.1 : ℕ) : ℝ) / 2 + 1)}
def complexGammaShifts (a : ℤ × ℂ) : Multiset (ℂ × ℝ) := {(a.2, (a.1.natAbs : ℝ) / 2), (a.2, (a.1.natAbs : ℝ) / 2 + 1)}
section
variable {k : CharactersWithLocalConditions.Fld} [NumberField k]
def pW (φ : TotallyRealAndCMFunctoriality.Fam k) (w : InfinitePlace k) : Multiset (ℂ × ℝ) :=
  if h : w.IsReal then (φ.re ⟨w, h⟩).bind pR
  else (φ.co ⟨w, InfinitePlace.not_isReal_iff_isComplex.1 h⟩).bind complexGammaShifts
def pI (φ : TotallyRealAndCMFunctoriality.Fam k) : Multiset (ℂ × ℝ) := ∑ w, pW φ w

theorem realShifts_eq_map (a : SymmetricPowerDeduction.RI × ℝ) : xR a = (pR a).map fun p => p.1 + (p.2 : ℂ) := by
  obtain ⟨c | c, x⟩ := a
  · simp [xR, pR]
  · simp only [xR, pR, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    push_cast
    ring_nf
theorem xR_dual (a : SymmetricPowerDeduction.RI × ℝ) : xR (SymmetricPowerDeduction.RI.dual a.1, -a.2) = (pR a).map fun p => -p.1 + (p.2 : ℂ) := by
  obtain ⟨c | c, x⟩ := a
  · simp only [xR, pR, SymmetricPowerDeduction.RI.dual, Sum.map_inl, Multiset.map_singleton]
    push_cast
    ring_nf
  · simp only [xR, pR, SymmetricPowerDeduction.RI.dual, Sum.map_inr, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    push_cast
    ring_nf
theorem xC_eq_map_pC (a : ℤ × ℂ) : xC a = (complexGammaShifts a).map fun p => p.1 + (p.2 : ℂ) := by
  simp only [xC, complexGammaShifts, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
  push_cast
  ring_nf
theorem xC_dual (a : ℤ × ℂ) : xC (-a.1, -a.2) = (complexGammaShifts a).map fun p => -p.1 + (p.2 : ℂ) := by
  simp only [xC, complexGammaShifts, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Int.natAbs_neg]
  push_cast
  ring_nf

theorem map_sum_infinitePlace (f : ℂ × ℝ → ℂ) (g : InfinitePlace k → Multiset (ℂ × ℝ)) :
    (∑ w, g w).map f = ∑ w, (g w).map f := by
  have := map_sum (Multiset.mapAddMonoidHom f) g Finset.univ
  simpa only [Multiset.mapAddMonoidHom_apply] using this

theorem xI_eq (φ : TotallyRealAndCMFunctoriality.Fam k) : xI φ = (pI φ).map fun p => p.1 + (p.2 : ℂ) := by
  rw [xI, pI, map_sum_infinitePlace]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [placeGammaShifts, pW]
  split
  · rw [Multiset.map_bind]
    exact Multiset.bind_congr fun a _ => realShifts_eq_map a
  · rw [Multiset.map_bind]
    exact Multiset.bind_congr fun a _ => xC_eq_map_pC a

theorem xI_dual (φ : TotallyRealAndCMFunctoriality.Fam k) : xI (CompletedLFunctionTheory.dualF φ) = (pI φ).map fun p => -p.1 + (p.2 : ℂ) := by
  rw [xI, pI, map_sum_infinitePlace]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [placeGammaShifts, pW]
  split
  · rw [Multiset.map_bind]
    show ((φ.re _).map fun a : SymmetricPowerDeduction.RI × ℝ => (SymmetricPowerDeduction.RI.dual a.1, -a.2)).bind xR = _
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun a _ => xR_dual a
  · rw [Multiset.map_bind]
    show ((φ.co _).map fun a => (-a.1, -a.2)).bind xC = _
    rw [Multiset.bind_map]
    exact Multiset.bind_congr fun a _ => xC_dual a

theorem infiniteShifts_bound {φ : TotallyRealAndCMFunctoriality.Fam k} (h : CompletedLFunctionTheory.HasBoundedInfiniteExponents φ 1) : ∀ p ∈ pI φ, |p.1.re| < 1 ∧ 0 ≤ p.2 := by
  obtain ⟨h1, h2⟩ := (exp_iff φ 1).1 h
  intro p hp
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hp
  rw [pW] at hw
  split at hw
  · obtain ⟨⟨c | c, x⟩, ha, hp⟩ := Multiset.mem_bind.1 hw
    · have := h1 _ _ ha
      simp [pR] at hp
      subst hp
      simp at this ⊢
      exact this
    · have := h1 _ _ ha
      simp [pR] at hp
      rcases hp with rfl | rfl <;> simp at this ⊢ <;> refine ⟨this, by positivity⟩
  · obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 hw
    have := h2 _ _ ha
    simp [complexGammaShifts] at hp
    rcases hp with rfl | rfl <;> exact ⟨this, by positivity⟩
end
end ArtinGaloisProofs.ConversePolynomialBound
