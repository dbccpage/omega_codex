import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.Statements

namespace AbsoluteGrothendieck.SecondMomentModules.T1
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem continuousPadicHoms_map_mul {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (lam : ContinuousPadicHoms p N)
    (x y : N) : (lam : N → ℚ_[p]) (x * y) = (lam : N → ℚ_[p]) x + (lam : N → ℚ_[p]) y :=
  lam.2.2 x y

theorem continuousPadicHoms_continuous {F : Type} [Group F] [TopologicalSpace F] (N : Subgroup F) (lam : ContinuousPadicHoms p N) :
    Continuous (lam : N → ℚ_[p]) :=
  lam.2.1

theorem map_one_eq_zero_of_map_mul_eq_add₃ {G : Type} [Group G] (f : G → ℚ_[p]) (hf : ∀ x y, f (x * y) = f x + f y) :
    f 1 = 0 := by
  have := hf 1 1
  rw [one_mul] at this
  simpa using this

theorem map_pow_eq_mul_of_map_mul_eq_add {G : Type} [Group G] (f : G → ℚ_[p]) (hf : ∀ x y, f (x * y) = f x + f y)
    (x : G) (n : ℕ) : f (x ^ n) = n * f x := by
  induction n with
  | zero => simp [map_one_eq_zero_of_map_mul_eq_add₃ p f hf]
  | succ n ih => rw [pow_succ, hf, ih]; push_cast; ring

theorem transfer_eq_pow_index_of_conj_invariant {G A : Type} [Group G] [CommGroup A] (H : Subgroup G) [hH : H.Normal]
    [H.FiniteIndex] (ϕ : H →* A) (hϕ : ∀ (g : G) (x y : H), (y : G) = g * x * g⁻¹ → ϕ y = ϕ x)
    (x : H) : ϕ.transfer (x : G) = ϕ x ^ H.index := by
  classical
  letI := H.fintypeQuotientOfFiniteIndex
  let T : H.LeftTransversal := default
  rw [MonoidHom.transfer_def ϕ T]
  dsimp only [Subgroup.leftTransversals.diff]
  have hfix : ∀ q : G ⧸ H, ((x : G))⁻¹ • q = q := by
    intro q
    induction q using QuotientGroup.induction_on with
    | H a =>
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, QuotientGroup.eq]
      have := hH.conj_mem (x : G) x.2 a⁻¹
      simpa [mul_assoc] using this
  rw [Finset.prod_eq_pow_card (b := ϕ x)]
  · rw [Finset.card_univ, Subgroup.index, Nat.card_eq_fintype_card]
  · intro q _
    apply hϕ ((T.2.leftQuotientEquiv q : G))⁻¹
    simp only
    rw [Subgroup.smul_apply_eq_smul_apply_inv_smul, hfix, smul_eq_mul]
    group

section Group
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]

theorem finite_quotient_subgroupOf_of_isOpen₂ (N N' : Subgroup F) (hN : IsOpen (N : Set F))
    (hN' : IsOpen (N' : Set F)) : Finite (N ⧸ N'.subgroupOf N) := by
  have hK : IsOpen ((N'.subgroupOf N : Subgroup N) : Set N) := by
    rw [Subgroup.coe_subgroupOf]
    exact hN'.preimage continuous_subtype_val
  exact Subgroup.quotient_finite_of_isOpen' N (N'.subgroupOf N) hN hK

end Group

theorem restrictInjectiveOntoInvariants_holds : restrictInjectiveOntoInvariants p := by
  classical
  intro F _ _ _ _ _ _ N N' h hN hN' hnorm
  have : Finite (N ⧸ N'.subgroupOf N) := finite_quotient_subgroupOf_of_isOpen₂ N N' hN hN'
  have : (N'.subgroupOf N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (N'.subgroupOf N).Normal := hnorm.subgroupOf N
  have hk0 : (N'.subgroupOf N).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hk : ((N'.subgroupOf N).index : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hk0
  refine ⟨fun lam hlam => ?_, fun lam' hinv => ?_⟩
  · apply Subtype.ext
    funext y
    have hy : y ^ (N'.subgroupOf N).index ∈ N'.subgroupOf N := Subgroup.pow_index_mem _ y
    have h0 : (lam : N → ℚ_[p]) (y ^ (N'.subgroupOf N).index) = 0 :=
      hlam ⟨_, Subgroup.mem_subgroupOf.1 hy⟩
    rw [map_pow_eq_mul_of_map_mul_eq_add p _ (continuousPadicHoms_map_mul p N lam) y] at h0
    have : (lam : N → ℚ_[p]) y = 0 := by
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd h1 hk
      · exact h1
    simpa using this
  · have memK : ∀ z : N, z ∈ N'.subgroupOf N ↔ (z : F) ∈ N' := fun z => Subgroup.mem_subgroupOf
    let ϕ : N'.subgroupOf N →* Multiplicative ℚ_[p] :=
      { toFun := fun z =>
          Multiplicative.ofAdd ((lam' : N' → ℚ_[p]) ⟨((z : N) : F), (memK _).1 z.2⟩)
        map_one' := by
          show Multiplicative.ofAdd ((lam' : N' → ℚ_[p]) 1) = 1
          rw [map_one_eq_zero_of_map_mul_eq_add₃ p _ (continuousPadicHoms_map_mul p N' lam')]
          rfl
        map_mul' := fun a b => by
          show Multiplicative.ofAdd ((lam' : N' → ℚ_[p])
            (⟨_, (memK _).1 a.2⟩ * ⟨_, (memK _).1 b.2⟩)) = _
          rw [continuousPadicHoms_map_mul]
          rfl }
    have hϕ : ∀ (g : N) (x y : N'.subgroupOf N), (y : N) = g * x * g⁻¹ → ϕ y = ϕ x := by
      intro g x y hxy
      show Multiplicative.ofAdd _ = Multiplicative.ofAdd _
      congr 1
      apply hinv (g : F) g.2
      have := congrArg Subtype.val hxy
      simpa using this
    have hkey : ∀ z : N'.subgroupOf N,
        ϕ.transfer (z : N) = ϕ z ^ (N'.subgroupOf N).index :=
      transfer_eq_pow_index_of_conj_invariant (N'.subgroupOf N) ϕ hϕ
    let ℓ : F → ℚ_[p] := fun z => if hz : z ∈ N' then (lam' : N' → ℚ_[p]) ⟨z, hz⟩ else 0
    have hℓ : ContinuousOn ℓ (N' : Set F) := by
      rw [continuousOn_iff_continuous_restrict]
      refine (continuousPadicHoms_continuous p N' lam').congr fun z => ?_
      simp [ℓ, z.2]
    have hτ : Continuous ϕ.transfer := by
      apply continuous_of_continuousAt_one
      have hopen : IsOpen {y : N | (y : F) ∈ N'} := hN'.preimage continuous_subtype_val
      have hev : (fun y : N => ϕ.transfer y) =ᶠ[nhds 1] fun y =>
          Multiplicative.ofAdd (((N'.subgroupOf N).index : ℚ_[p]) * ℓ (y : F)) := by
        filter_upwards [hopen.mem_nhds (show ((1 : N) : F) ∈ N' from N'.one_mem)] with y hy
        refine (hkey ⟨y, (memK y).2 hy⟩).trans ?_
        show (Multiplicative.ofAdd ((lam' : N' → ℚ_[p]) ⟨(y : F), _⟩)) ^ (N'.subgroupOf N).index = _
        rw [← ofAdd_nsmul, nsmul_eq_mul]
        simp [ℓ, hy]
      have hc : ContinuousAt (fun y : N =>
          Multiplicative.ofAdd (((N'.subgroupOf N).index : ℚ_[p]) * ℓ (y : F))) 1 := by
        have h1 : ContinuousAt ℓ ((1 : N) : F) := hℓ.continuousAt (hN'.mem_nhds N'.one_mem)
        have h2 : ContinuousAt (fun y : N => ℓ (y : F)) 1 :=
          h1.comp continuous_subtype_val.continuousAt
        exact continuous_ofAdd.continuousAt.comp (continuousAt_const.mul h2)
      exact hc.congr_of_eventuallyEq hev
    let lamFun : N → ℚ_[p] := fun y =>
      ((N'.subgroupOf N).index : ℚ_[p])⁻¹ * Multiplicative.toAdd (ϕ.transfer y)
    have hcont : Continuous lamFun := continuous_const.mul (continuous_toAdd.comp hτ)
    have hadd : ∀ x y, lamFun (x * y) = lamFun x + lamFun y := by
      intro x y
      simp only [lamFun, map_mul, toAdd_mul]
      ring
    refine ⟨⟨lamFun, hcont, hadd⟩, fun x => ?_⟩
    show ((N'.subgroupOf N).index : ℚ_[p])⁻¹ *
      Multiplicative.toAdd (ϕ.transfer (Subgroup.inclusion h x)) = _
    rw [show ϕ.transfer (Subgroup.inclusion h x) = _ from hkey ⟨Subgroup.inclusion h x, (memK _).2 x.2⟩]
    show ((N'.subgroupOf N).index : ℚ_[p])⁻¹ * Multiplicative.toAdd
      ((Multiplicative.ofAdd ((lam' : N' → ℚ_[p]) ⟨_, (memK _).1
        (((memK _).2 x.2 : Subgroup.inclusion h x ∈ N'.subgroupOf N))⟩)) ^
          (N'.subgroupOf N).index) = _
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    rfl

end
end AbsoluteGrothendieck.SecondMomentModules.T1
