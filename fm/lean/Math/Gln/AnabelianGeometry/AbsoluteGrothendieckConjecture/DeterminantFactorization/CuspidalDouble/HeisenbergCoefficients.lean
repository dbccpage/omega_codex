import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CuspidalDouble.CosetSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg
namespace AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspWreathProduct
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

def heisenbergMiddleHom {W : Subgroup D} {l : D → ℤ_[p]} (hl : IsHom p W l) (k : ℕ) : W →* heisenbergZModPow₂ p k where
  toFun w := ⟨0, PadicInt.toZModPow k (l w), 0⟩
  map_one' := by ext <;> simp [isHom_map_one₂ p hl]
  map_mul' w w' := by ext <;> simp [hl.2 _ w.2 _ w'.2]

theorem isLocallyConstant_heisenbergMiddleHom {W : Subgroup D} {l : D → ℤ_[p]} (hl : IsHom p W l) (k : ℕ) :
    IsLocallyConstant (heisenbergMiddleHom p hl k) :=
  (red_lc p hl k).comp (fun m => (⟨0, Multiplicative.toAdd m, 0⟩ : heisenbergZModPow₂ p k))

def retractionPullbackHom {W : Subgroup D} {U : Subgroup F} (r : D →* F) (hWr : ∀ w ∈ W, r w ∈ U) {P : Type}
    [Group P] (Θ : U →* P) : W →* P :=
  Θ.comp ((r.comp W.subtype).codRestrict U (fun w => hWr w w.2))

theorem retractionPullbackHom_apply {W : Subgroup D} {U : Subgroup F} (r : D →* F) (hWr : ∀ w ∈ W, r w ∈ U)
    {P : Type} [Group P] (Θ : U →* P) (w : W) : retractionPullbackHom r hWr Θ w = Θ ⟨r w, hWr w w.2⟩ := rfl

theorem isLocallyConstant_retractionPullbackHom {W : Subgroup D} {U : Subgroup F} {r : D →* F} (hr : Continuous r)
    (hWr : ∀ w ∈ W, r w ∈ U) {P : Type} [Group P] {Θ : U →* P} (hΘ : IsLocallyConstant Θ) :
    IsLocallyConstant (retractionPullbackHom r hWr Θ) :=
  hΘ.comp_continuous ((hr.comp continuous_subtype_val).subtype_mk _)

variable {P : Type} [Group P] (i : F →* D) (W : Subgroup D)

open Classical in
def splicedCocycle (ψ η : W →* P) (f : F) (q : D ⧸ W) : P :=
  if q ∈ imageCosets i W then inducedActionCocycle W (imageCosetSection i W) (imageCosetSection_coe i W) ψ (i f) q
  else inducedActionCocycle W (imageCosetSection i W) (imageCosetSection_coe i W) η (i f) q

theorem splicedCocycle_one (ψ η : W →* P) (q : D ⧸ W) : splicedCocycle i W ψ η 1 q = 1 := by
  unfold splicedCocycle; rw [map_one]; split_ifs <;> exact inducedActionCocycle_one _ _ _ _ _

theorem splicedCocycle_mul (ψ η : W →* P) (f f' : F) (q : D ⧸ W) :
    splicedCocycle i W ψ η (f * f') q = splicedCocycle i W ψ η f (i f' • q) * splicedCocycle i W ψ η f' q := by
  unfold splicedCocycle
  rw [map_mul]
  by_cases h : q ∈ imageCosets i W
  · rw [if_pos h, if_pos ((smul_mem_imageCosets_iff i W f' q).mpr h), if_pos h, inducedActionCocycle_mul]
  · rw [if_neg h, if_neg (fun h' => h ((smul_mem_imageCosets_iff i W f' q).mp h')), if_neg h, inducedActionCocycle_mul]

def splicedMonomialHom (ψ η : W →* P) : F →* monomialPermSubgroup D (D ⧸ W) P :=
  monomialHomOfCocycle i (splicedCocycle i W ψ η) (splicedCocycle_one i W ψ η) (splicedCocycle_mul i W ψ η)

theorem splicedMonomialHom_apply (ψ η : W →* P) (f : F) : splicedMonomialHom i W ψ η f = monomialPermMk (i f) (splicedCocycle i W ψ η f) := rfl

theorem continuous_splicedMonomialHom (hi : Continuous i) (hWo : IsOpen (W : Set D)) [Finite (D ⧸ W)] (ψ η : W →* P)
    (hψ : IsLocallyConstant ψ) (hη : IsLocallyConstant η) : Continuous (splicedMonomialHom i W ψ η) := by
  let Eψ := inducedMonomialHom W (imageCosetSection i W) (imageCosetSection_coe i W) ψ
  let Eη := inducedMonomialHom W (imageCosetSection i W) (imageCosetSection_coe i W) η
  have h1 : Continuous (fun f => Eψ (i f)) := (inducedMonomialHom_cont W _ _ hWo ψ hψ).comp hi
  have h2 : Continuous (fun f => Eη (i f)) := (inducedMonomialHom_cont W _ _ hWo η hη).comp hi
  have hS : IsOpen {f : F | Eψ (i f) = 1 ∧ Eη (i f) = 1} :=
    ((isOpen_discrete {1}).preimage h1).inter ((isOpen_discrete {1}).preimage h2)
  have hfix : ∀ (E : monomialPermSubgroup D (D ⧸ W) P) (z : D) (c : D ⧸ W → P), E = monomialPermMk z c → E = 1 →
      ∀ q, z • q = q ∧ c q = 1 := by
    intro E z c hE h1 q
    have := congrArg (fun w : monomialPermSubgroup D (D ⧸ W) P => (w : Equiv.Perm ((D ⧸ W) × P)) (q, 1)) h1
    simp only [hE, monomialPermMk_apply, mul_one] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one, nhds_discrete (monomialPermSubgroup D (D ⧸ W) P), Filter.tendsto_pure]
  refine Filter.eventually_of_mem (hS.mem_nhds ⟨by simp [Eψ], by simp [Eη]⟩) (fun f hf => ?_)
  apply Subtype.ext; ext1 ⟨q, a⟩
  obtain ⟨e1, e2⟩ := hfix _ _ _ (inducedMonomialHom_eq_monomialPermMk W _ _ ψ (i f)) hf.1 q
  obtain ⟨-, e3⟩ := hfix _ _ _ (inducedMonomialHom_eq_monomialPermMk W _ _ η (i f)) hf.2 q
  show ((monomialPermMk (i f) (splicedCocycle i W ψ η f) : monomialPermSubgroup D (D ⧸ W) P) : Equiv.Perm _) (q, a) = (q, a)
  rw [monomialPermMk_apply, e1]
  unfold splicedCocycle
  split_ifs <;> simp [e2, e3]
end

end
end AbsoluteGrothendieck.DeterminantFactorization.CuspidalDouble
