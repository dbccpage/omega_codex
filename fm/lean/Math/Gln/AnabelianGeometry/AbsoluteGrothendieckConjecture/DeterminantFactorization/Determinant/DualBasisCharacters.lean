import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.HomomorphismsFromGenerators
namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]

theorem continuous_and_map_mul_of_isHom_top {l : F → ℤ_[p]} (hl : IsHom p ⊤ l) :
    Continuous l ∧ ∀ x y, l (x * y) = l x + l y := by
  refine ⟨?_, fun x y => hl.2 x (Subgroup.mem_top _) y (Subgroup.mem_top _)⟩
  have := hl.1
  rw [Subgroup.coe_top] at this
  exact continuousOn_univ.mp this

theorem exists_dual_basis_isHom_top {d : ℕ} {b : Fin d → (⊤ : Subgroup F)} (hb : IsFreeProPBasis p ⊤ d b) :
    ∃ δ : Fin d → F → ℤ_[p], (∀ i, IsHom p ⊤ (δ i)) ∧
      (∀ i j, δ i (b j) = if j = i then 1 else 0) ∧
      ∀ l : F → ℤ_[p], IsHom p ⊤ l → ∀ z : F, l z = ∑ i, δ i z * l (b i) := by
  classical
  choose f hf using fun i : Fin d => AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.existsUnique_continuousPadicAddHom_of_freeBasis hb (Pi.single i 1)
  refine ⟨fun i z => f i ⟨z, Subgroup.mem_top z⟩, fun i => ⟨?_, fun x _ y _ => (hf i).1.1.2 ⟨x, Subgroup.mem_top x⟩ ⟨y, Subgroup.mem_top y⟩⟩,
    fun i j => ?_, fun l hl z => ?_⟩
  · exact ((hf i).1.1.1.comp (Continuous.subtype_mk continuous_id _)).continuousOn
  · have := (hf i).1.2 j
    rw [Pi.single_apply] at this
    exact this
  · obtain ⟨hlc, hla⟩ := continuous_and_map_mul_of_isHom_top hl
    have hg : IsContinuousPadicAddHom p (fun v : (⊤ : Subgroup F) => ∑ i, l (b i) * f i v) := by
      refine ⟨continuous_finset_sum _ fun i _ => continuous_const.mul (hf i).1.1.1, fun x y => ?_⟩
      simp only [(hf _).1.1.2 x y, mul_add, Finset.sum_add_distrib]
    have hl' : IsContinuousPadicAddHom p (fun v : (⊤ : Subgroup F) => l v) :=
      ⟨hlc.comp continuous_subtype_val, fun x y => hla _ _⟩
    obtain ⟨F0, -, hu⟩ := AbsoluteGrothendieck.FreeProPHodgeTateWeights.RootsOfUnityAffineGroup₂.existsUnique_continuousPadicAddHom_of_freeBasis hb (fun j => l (b j))
    have e1 := hu _ ⟨hl', fun j => rfl⟩
    have e2 := hu _ ⟨hg, fun j => by simp [(hf _).1.2, Pi.single_apply]⟩
    have := congrFun (e1.trans e2.symm) ⟨z, Subgroup.mem_top z⟩
    simpa [mul_comm] using this

theorem coord_dual {d n : ℕ} {b : Fin d → (⊤ : Subgroup F)} {δ : Fin d → F → ℤ_[p]}
    (hδ : ∀ i, IsHom p ⊤ (δ i)) (hδb : ∀ i j, δ i (b j) = if j = i then 1 else 0) {x : Fin n → F}
    {xv : Fin n → Fin d → ℤ_[p]} (hC : Coord p b x xv) (c : Fin n) (i : Fin d) : δ i (x c) = xv c i := by
  rw [hC (δ i) (hδ i) c]
  simp [hδb]

theorem exists_pPowerOrderChar_basis_values {d : ℕ} {b : Fin d → (⊤ : Subgroup F)} (δ : Fin d → F → ℤ_[p])
    (hδ : ∀ i, IsHom p ⊤ (δ i)) (hδb : ∀ i j, δ i (b j) = if j = i then 1 else 0) (n : ℕ) (hn : 0 < n)
    (ξ : Fin d → ℂ_[p]) (hξ : ∀ i, ξ i ^ p ^ n = 1) :
    ∃ ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ, IsPPowerOrderChar p ⊤ ψ ∧ (∀ k, (ψ (b k) : ℂ_[p]) = ξ k) ∧
      ∀ z : F, (ψ ⟨z, Subgroup.mem_top z⟩ : ℂ_[p]) = ∏ i, ξ i ^ (PadicInt.toZModPow n (δ i z)).val := by
  classical
  have hN : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  let u : Fin d → ℂ_[p]ˣ := fun i => Units.ofPowEqOne (ξ i) (p ^ n) (hξ i) hN.out
  have hu : ∀ i, u i ^ p ^ n = 1 := fun i => Units.ext (by simp [u, hξ i])
  have hδa : ∀ i x y, δ i (x * y) = δ i x + δ i y := fun i x y =>
    (hδ i).2 x (Subgroup.mem_top _) y (Subgroup.mem_top _)
  have hδ1 : ∀ i, δ i 1 = 0 := fun i => by
    have := hδa i 1 1
    rw [mul_one] at this
    linear_combination -this
  let ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ :=
    { toFun := fun v => ∏ i, u i ^ (PadicInt.toZModPow n (δ i v)).val
      map_one' := by
        simp only [OneMemClass.coe_one, hδ1, map_zero, ZMod.val_zero, pow_zero, Finset.prod_const_one]
      map_mul' := fun v w => by
        simp only [Subgroup.coe_mul, hδa, map_add]
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [ZMod.val_add, ← pow_eq_pow_mod _ (hu i), pow_add] }
  have hψv : ∀ v, ψ v = ∏ i, u i ^ (PadicInt.toZModPow n (δ i v)).val := fun v => rfl
  refine ⟨ψ, ⟨?_, n, fun v => ?_⟩, fun k => ?_, fun z => ?_⟩
  · have e : ⇑ψ = ∏ i, fun v : (⊤ : Subgroup F) => u i ^ (PadicInt.toZModPow n (δ i v)).val := by
      funext v
      rw [hψv, Finset.prod_apply]
    rw [e]
    refine Finset.prod_induction _ IsLocallyConstant (fun a b ha hb => ha.mul hb)
      (IsLocallyConstant.const 1) fun i _ => ?_
    have hc : Continuous fun v : (⊤ : Subgroup F) => δ i v :=
      (continuous_and_map_mul_of_isHom_top (hδ i)).1.comp continuous_subtype_val
    exact ((AbsoluteGrothendieck.SecondMomentDistributions.MM.isLocallyConstant_toZModPow₄ p n).comp_continuous hc).comp (fun z => u i ^ z.val)
  · rw [hψv, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← pow_mul, mul_comm, pow_mul, hu i, one_pow]
  · rw [hψv, Units.coe_prod, Finset.prod_eq_single k]
    · simp [hδb, u, ZMod.val_one]
    · intro i _ hik
      simp [hδb, Ne.symm hik]
    · intro h
      exact absurd (Finset.mem_univ k) h
  · rw [hψv, Units.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_pow_eq_pow_val, Units.val_ofPowEqOne]
end

end
end AbsoluteGrothendieck.DeterminantFactorization.De
