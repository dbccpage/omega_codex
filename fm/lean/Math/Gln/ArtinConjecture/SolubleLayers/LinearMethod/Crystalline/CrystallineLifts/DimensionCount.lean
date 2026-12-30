import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.CrystallineCharacters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts.TatePairingAnnihilator
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Blocks.Characters
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.TwistWeights
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Crys.CrystallineLifts
open PadicHodge (Qp)
open Blk.BlockBundleRank (EulerCharacteristicDuality.cyclotomicCharacterHom₂)
variable {p : ℕ} [hp : Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν} {χ : ν → S.H S.v →ₜ* (Qp p)ˣ} {i j : ν}
  (hχ : ∀ j g, S.ψ₀ (S.v, j) g = algebraMap (Qp p) C (χ j g))
include hχ

theorem seed_type (j) : HasType (χ j) fun σ => S.wt (S.v, j) (side σ) := fun u h => (algebraMap (Qp p) C).injective <|
  (hχ j _).symm.trans ((congrArg (IsJet.r (C := C)) (S.crys (S.v, j) u h)).trans (AlgHom.commutes _ _))

theorem seed_generic (ne : i ≠ j) (a : ℤ) : ((χ i / χ j) (art _ (Blk.BlockBundleRank.P _)) : Qp p) ≠ p ^ a := fun h =>
  S.generic S.v i j ne (Blk.BlockBundleRank.P _) rfl 1 a one_ne_zero <| by
    rw [← map_natCast (algebraMap (Qp p) C), ← map_zpow₀, ← h, div_val, map_div₀, ← hχ, ← hχ, pow_one, div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv, div_eq_mul_inv]; rfl

theorem seed_pos (hi : i ∉ S.up) (hj : j ∈ S.up) (x : S.H S.v → Qp p) (c : Continuous x) (m : ∀ g h, x (g * h) = χ i g * x h + x g * χ j h) : x ∈ (fund χ).ExponentialImage i j := by
  have gen := seed_generic hχ (ne_of_mem_of_not_mem hj hi).symm
  obtain ⟨y, li, h⟩ := exists_exps S.odd ((seed_type hχ i).div (seed_type hχ j)) gen .univ fun σ _ => by have := S.big j hj i hi (side σ); simp; omega
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun l => (h l).1) (ann_le (C := C) (α := χ i) (β := χ j) (χ := fun g => EulerCharacteristicDuality.cyclotomicCharacterHom₂ _ C g / algebraMap (Qp p) C (χ i g))
    (k := Empty.elim) (b := art _ (Blk.BlockBundleRank.P _)) (by simp) (fun e => ?_) nofun linearIndependent_empty_type (fun l => ⟨(h l).2.1, (h l).2.2, nofun⟩) li
    (by simp) ⟨c, m, nofun⟩)
  obtain ⟨a, k⟩ : ∃ a : ℤ, padicCyclotomicCharacter₆ (art (S.K S.v) (Blk.BlockBundleRank.P _)).1 = p ^ a := ⟨_, by
    rw [padicCyclotomicCharacter₆, cyclotomicCharacter_artinMap, Blk.BlockBundleRank.P_val, ← map_natCast (algebraMap ℚ_[p] (S.K S.v)), Algebra.norm_algebraMap, ← zpow_natCast, ← zpow_add₀ (mod_cast hp.out.ne_zero)]⟩
  rw [show EulerCharacteristicDuality.cyclotomicCharacterHom₂ _ C _ = algebraMap (Qp p) C (algebraMap _ _ (padicCyclotomicCharacter₆ (art (S.K S.v) (Blk.BlockBundleRank.P _)).1)) from rfl, ← map_div₀, ← map_mul, map_eq_one_iff _ (RingHom.injective _),
    k, map_zpow₀, map_natCast, div_mul, ← div_val] at e
  exact gen a (eq_of_div_eq_one e).symm

theorem seed_ann {B : S.Blocks} (laws : B.Laws) {ξ} (sp : S.Special i ξ) (j) : ∃ (n : ℕ) (k : Fin n → S.H S.v → C),
    (∀ l, (j = i ∨ j ∉ S.up) ∧ k l ∈ S.Z₀ (S.v, j) ξ ∨ ∃ (P : BallNeighbourhood ξ) (w : _), P.Sec (B.hi (S.v, j)) w ∧ k l = red C (w ξ)) ∧
    letI N := ann (χ i) (χ j) (fun g => (ξ (S.π S.v g) : C)) k
    (j ∈ S.up → (fund χ).ExponentialImage i j ≤ N → N ≤ (fund χ).ExponentialImage i j) ∧ (j ∉ S.up → N ≤ Qp p ∙ fun g => (χ i g : Qp p) - χ j g) := by
  have eps (g) : EulerCharacteristicDuality.cyclotomicCharacterHom₂ _ C g = ξ (S.π S.v g) * algebraMap (Qp p) C (χ i g) := by rw [← hχ, sp.eq, S.eps_eq]; rfl
  have hb : ξ (S.π S.v (S.base _)) * algebraMap (Qp p) C (χ j (S.base _)) ≠ 1 := fun e => S.base_ne ξ sp.clean (S.v, j) <| by
    rw [← hχ] at e; exact (congrArg IsOfFinOrder e).mpr .one
  have Z {k} : k ∈ S.Z₀ (S.v, j) ξ ↔ Continuous k ∧ k (S.base _) = 0 ∧ ∀ g h, k (g * h) = k g + ξ (S.π S.v g) * algebraMap (Qp p) C (χ j g) * k h := by
    simp only [← hχ]; rfl
  by_cases! c : j = i ∨ j ∉ S.up
  · obtain ⟨κ, e⟩ : ∃ κ : S.H S.v →ₜ* C, ∀ g, κ g = ξ (S.π S.v g) * algebraMap (Qp p) C (χ j g) :=
      ⟨⟨⟨⟨fun g => ξ (S.π S.v g) * algebraMap (Qp p) C (χ j g), by simp⟩, fun _ _ => by simp; ring⟩, by change Continuous fun _ => _ * _; fun_prop⟩, fun _ => rfl⟩
    obtain ⟨n, k, le, li, h⟩ := exists_cocycles κ (S.base _)
    simp only [e] at h
    refine ⟨n, k, fun l => .inl ⟨c, Z.2 (h l)⟩, fun m _ => ?_, fun m => ?_⟩
    · rw [if_pos (by ext; rw [e, eps, c.neg_resolve_right m])] at le
      exact (ann_le eps hb h li (y := Empty.elim) nofun linearIndependent_empty_type (by simpa using le)).trans (Submodule.span_le.2 (Set.range_subset_iff.2 nofun))
    rw [← Set.range_const (ι := Unit)]
    refine ann_le eps hb h li (fun _ => ⟨by fun_prop, fun _ _ => by simp; ring, fun l => ⟨-k l, (h l).1.neg, fun _ _ => by simp [(h l).2.2]; ring⟩⟩)
      (linearIndependent_unique_iff.2 fun e => seed_generic hχ (ne_of_mem_of_not_mem sp.up m) 0 ?_) (by simp; omega)
    rw [div_val, sub_eq_zero.1 (congrFun e _)]; simp
  obtain ⟨P⟩ : Nonempty (BallNeighbourhood ξ) := inferInstance
  obtain ⟨w, g, sec, d⟩ := laws.rank i ξ sp j c.2 c.1 P
  obtain ⟨s, -, o⟩ := S.opposite i sp.up j c.2 c.1
  obtain ⟨y, li, h⟩ := exists_exps S.odd ((seed_type hχ i).div (seed_type hχ j)) (seed_generic hχ c.1.symm) (cmType _ !s) fun σ m => by
    simp [(Finset.mem_filter.1 m).2]; omega
  refine ⟨_, fun l => red C (w l ξ), fun l => .inr ⟨P, _, sec l, rfl⟩, fun _ le => ?_, absurd c.2⟩
  exact (ann_le eps hb (fun l => Z.1 (Site.red_mem (B.hi_le _ _ (P.self (sec l).mem)))) (Fintype.linearIndependent_iff.2 fun a e l => by simpa [P.self d] using congrFun e (g l))
    (fun l => le (h l).1) li (by simp [S.degree, CrystallineBlocks.card_cmType]; omega)).trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun l => (h l).1))

end ArtinSoluble.L.Crys.CrystallineLifts
