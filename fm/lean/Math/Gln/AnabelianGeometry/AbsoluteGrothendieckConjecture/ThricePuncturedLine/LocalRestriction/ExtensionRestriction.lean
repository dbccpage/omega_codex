import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.LocalRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.NormalisedAutomorphisms.AdicPowers

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂ Gam prG)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.GenusZeroProLGluing (IsPadicPower₂ IsMarkedExtension₂ chi)
noncomputable section
variable (l : ℕ) [Fact l.Prime]

theorem padicCyclotomicChar_eq_of_restrict (ι : Kb ℚ →+* Qb l) (σ : AbsGaloisGroup₂ ℚ) (τ : padicAbsGaloisGroup l) (h : ∀ z : Kb ℚ, ι (σ z) = τ (ι z)) :
    padicCyclotomicChar τ = chi l ℚ σ := by
  have hp : l.Prime := Fact.out
  have : NeZero (l : ℚ) := ⟨by exact_mod_cast hp.ne_zero⟩
  have hE : ∀ i : ℕ, HasEnoughRootsOfUnity (Kb ℚ) (l ^ i) := fun i =>
    AlgebraicClosure.hasEnoughRootsOfUnity_pow ℚ l i
  apply Units.ext
  refine PadicInt.ext_of_toZModPow.mp fun n => ?_
  have : NeZero (l ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := (hE n).prim
  have h1 : σ ζ = ζ ^ (PadicInt.toZModPow n (chi l ℚ σ : ℤ_[l])).val :=
    cyclotomicCharacter.spec l (MulSemiringAction.toRingAut (AbsGaloisGroup₂ ℚ) (Kb ℚ) σ) ζ hζ.pow_eq_one
  have hζ2 : IsPrimitiveRoot (ι ζ) (l ^ n) := hζ.map_of_injective ι.injective
  have h2 := padicCyclotomicChar_bar n (ι ζ) hζ2.pow_eq_one τ
  rw [← h, h1, map_pow] at h2
  exact (ZMod.val_injective _ (hζ2.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) h2)).symm

omit [Fact l.Prime] in
theorem exists_galois_restrict_of_ringEquiv {k L : Type} [Field k] [Field L] (ι : Kb k →+* L) (τ : L ≃+* L)
    (h : ∀ c : k, τ (ι (algebraMap k (Kb k) c)) = ι (algebraMap k (Kb k) c)) :
    ∃ σ : AbsGaloisGroup₂ k, ∀ z : Kb k, ι (σ z) = τ (ι z) := by
  let : Algebra (Kb k) L := ι.toAlgebra
  let : Algebra k L := (ι.comp (algebraMap k (Kb k))).toAlgebra
  have : IsScalarTower k (Kb k) L := IsScalarTower.of_algebraMap_eq' rfl
  let φ : L ≃ₐ[k] L := AlgEquiv.ofRingEquiv (f := τ) h
  exact ⟨φ.restrictNormal (Kb k), fun z => AlgEquiv.restrictNormal_commutes φ (Kb k) z⟩

theorem exists_galois_restrict_padic (ι : Kb ℚ →+* Qb l) (τ : padicAbsGaloisGroup l) : ∃ σ : AbsGaloisGroup₂ ℚ, ∀ z : Kb ℚ, ι (σ z) = τ (ι z) :=
  exists_galois_restrict_of_ringEquiv ι τ.toRingEquiv fun c => by simp

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ ℚ}

theorem isClosed_localRestrictionGroup (hc : Continuous pr) (ι : Kb ℚ →+* Qb l) : IsClosed (Gam pr l ι : Set (E × padicAbsGaloisGroup l)) := by
  have h : (Gam pr l ι : Set (E × padicAbsGaloisGroup l)) =
      ⋂ z : Kb ℚ, {g : E × padicAbsGaloisGroup l | (ι (pr g.1 z) = g.2 (ι z)) = True} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, eq_iff_iff, iff_true]
    rfl
  rw [h]
  exact isClosed_iInter fun z => (((AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover.gm_lc z).comp_continuous (hc.comp continuous_fst)).comp₂
    ((AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover.gm_lc (ι z)).comp_continuous continuous_snd) (fun a b => ι a = b)).isClosed_fiber True

theorem exists_mem_localRestrictionGroup (hs : Function.Surjective pr) (ι : Kb ℚ →+* Qb l) (τ : padicAbsGaloisGroup l) :
    ∃ e : E, (e, τ) ∈ Gam pr l ι := by
  obtain ⟨σ, hσ⟩ := exists_galois_restrict_padic l ι τ
  obtain ⟨e, rfl⟩ := hs σ
  exact ⟨e, hσ⟩

theorem conj_marking_eq_padicCyclotomicChar_pow [T2Space E] {n : ℕ} {x : Fin n → pr.ker} (hM : IsMarkedExtension₂ l (chi l ℚ) pr x) (ι : Kb ℚ →+* Qb l) (c : Fin n) :
    ∃ u : Multiplicative ℤ_[l] →* pr.ker, Continuous u ∧ u (Multiplicative.ofAdd 1) = x c ∧
      ∀ (e : E) (τ : padicAbsGaloisGroup l), (e, τ) ∈ Gam pr l ι → ∃ t : pr.ker, MulAut.conjNormal e (x c) =
        t * u (Multiplicative.ofAdd ((padicCyclotomicChar τ : ℤ_[l]ˣ) : ℤ_[l])) * t⁻¹ := by
  obtain ⟨g, u, hu, hu1, -⟩ := hM.2.2 1 c
  refine ⟨u, hu, hu1, fun e τ h => ?_⟩
  obtain ⟨g, hg⟩ := hM.2.2 e c
  have h1 := AbsoluteGrothendieck.GenusZeroProLGluing.eq_one_parameter_of_pw hg u hu hu1
  rw [padicCyclotomicChar_eq_of_restrict l ι (pr e) τ h, ← h1]
  exact ⟨g⁻¹, by group⟩

end
end AbsoluteGrothendieck.ThricePuncturedLine
