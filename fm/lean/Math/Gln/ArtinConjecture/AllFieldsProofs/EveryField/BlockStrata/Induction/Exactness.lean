import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.ExponentAdditivity
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.InStages
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem UK_add_of_shortExact {R : Type} [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] {X : Side p K} {B : Blk N M K} {S : Set (Pl K)}
    {δ : Fin N → (Af K)ˣ →* Rˣ} {A₁ A : Set (Pos K)} {I₀ : Pos K} {k : ℕ} {u : Kˣ}
    (hS : IsChar p S δ) (hd : UnipotentRadicalHypotheses X B S A₁ A I₀ k) {J : Subgroup (GA K M)} (hJ : IsCompactOpenSubgroupAt B.V J) {W₁ W W₂ : Rep.{0} R J}
    (i : W₁ ⟶ W) (q : W ⟶ W₂) (hi : Function.Injective i.hom) (hq : Function.Surjective q.hom)
    (hex : LinearMap.range i.hom.toLinearMap = LinearMap.ker q.hom.toLinearMap) (hW : IsSmoothRep W) {n e₁ e₂ : ℕ}
    {z : par (EndAndLeviPositions.stp N K k)}
    (h₁ : UnipotentOnCycles X B S δ A₁ A I₀ k u n e₁ z ((compactInductionFunctor R B.V J).obj W₁))
    (h₂ : UnipotentOnCycles X B S δ A₁ A I₀ k u n e₂ z ((compactInductionFunctor R B.V J).obj W₂)) :
    UnipotentOnCycles X B S δ A₁ A I₀ k u n (e₁ + e₂) z ((compactInductionFunctor R B.V J).obj W) := by
  have ker (w : W) : q.hom w = 0 ↔ ∃ w₁, i.hom w₁ = w := by
    have := SetLike.ext_iff.1 hex w
    simpa [LinearMap.mem_range] using this.symm
  refine LeviFactorOperator.killsBy_psi X B S δ A₁ A k hS ((compactInductionFunctor R B.V J).map i) ((compactInductionFunctor R B.V J).map q) ?_ ?_ ?_ ?_ ?_ z h₁ h₂
  · exact ArtinAllFields.EF.Sh.isSmoothRep_ind _ _
  · exact ArtinAllFields.EF.Sh.isSmoothRep_ind _ _
  · exact fun F G h => Subtype.ext (funext fun g => hi (congrFun (congrArg Subtype.val h) g))
  · exact LeviFactorOperator.compactInd_map_surjective hJ q hW hq
  · refine fun F => ⟨fun h => ?_, ?_⟩
    · choose g hg using fun x => (ker (F.1 x)).1 (congrFun (congrArg Subtype.val h) x)
      obtain ⟨a, c, C, k, e⟩ := F.2
      refine ⟨⟨g, fun d hd x => hi ?_, c.mono fun y hy x => hi ?_, C, k, fun y hy => hi ?_⟩, Subtype.ext (funext hg)⟩
      · rw [map_smul, Rep.hom_comm_apply, hg, hg]
        exact a d hd x
      · rw [hg, hg]
        exact hy x
      · rw [map_zero, hg]
        exact e y hy
    · rintro ⟨G, rfl⟩
      exact Subtype.ext (funext fun x => (ker _).2 ⟨G.1 x, rfl⟩)

theorem compactInd_in_stages {R : Type} [CommRing R] {T : Set (Pl K)} {J J' : Subgroup (GA K M)} (le : J' ≤ J)
    (hJ : IsCompactOpenSubgroupAt T J) (hJ' : IsCompactOpenSubgroupAt T J') (W₀ : Type) [AddCommGroup W₀] [Module R W₀] :
    Nonempty ((compactInductionFunctor R T J).obj (perm J J' W₀) ≅ (compactInductionFunctor R T J').obj (Rep.trivial R J' W₀)) :=
  LeviFactorOperator.stage (permRep J J' W₀) le hJ hJ' fun _ _ _ => rfl

end ArtinAllFieldsProofs.StrataBlockAnnihilation
