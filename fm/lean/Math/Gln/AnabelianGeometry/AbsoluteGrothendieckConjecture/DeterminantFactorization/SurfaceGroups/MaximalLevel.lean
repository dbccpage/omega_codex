import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.WeightOneHomomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.SurfaceGroups.CommutatorNotProcyclic

namespace AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem gr_many_zero (Z : Set F) (N U : Subgroup F) : AbsoluteGrothendieck.DeterminantFactorization.Many p ρ Z N U 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun _ _ => funext fun i => i.elim0⟩

def homZeroSubgroup (U1 : Subgroup F) (f : U1 → ℂ_[p]) (hf : isContinuousHomToCp p U1 f) : Subgroup F where
  carrier := {x | ∃ h : x ∈ U1, f ⟨x, h⟩ = 0}
  mul_mem' := by
    rintro a b ⟨ha, ha0⟩ ⟨hb, hb0⟩
    refine ⟨U1.mul_mem ha hb, ?_⟩
    have := hf.2 ⟨a, ha⟩ ⟨b, hb⟩
    rw [ha0, hb0, add_zero] at this
    exact this
  one_mem' := ⟨U1.one_mem, gr_hom_one p hf⟩
  inv_mem' := by
    rintro a ⟨ha, ha0⟩
    refine ⟨U1.inv_mem ha, ?_⟩
    have := gr_hom_inv p hf ⟨a, ha⟩
    rw [ha0, neg_zero] at this
    exact this

theorem isClosed_homZeroSubgroup {U1 : Subgroup F} (hU1c : IsClosed (U1 : Set F)) (f : U1 → ℂ_[p])
    (hf : isContinuousHomToCp p U1 f) : IsClosed (homZeroSubgroup p U1 f hf : Set F) := by
  have h := hU1c.isClosedEmbedding_subtypeVal.isClosedMap _ ((isClosed_singleton (x := (0 : ℂ_[p]))).preimage hf.1)
  convert h using 1
  ext x
  constructor
  · rintro ⟨hx, hx0⟩
    exact ⟨⟨x, hx⟩, hx0, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩

theorem gr_kl (hP : ProP p F) {Z : Set F} {N U1 U : Subgroup F} (hNc : IsClosed (N : Set F))
    (hU1c : IsClosed (U1 : Set F)) {m : ℕ} (hm : AbsoluteGrothendieck.DeterminantFactorization.Many p ρ Z N U1 m)
    (hmax : ¬ AbsoluteGrothendieck.DeterminantFactorization.Many p ρ Z N U (m + 1)) (hUo : IsOpen (U : Set F)) (hUn : U.Normal)
    (hUU1 : U ≤ U1) (φ : U → ℂ_[p]) (hφ : φ ∈ HomsOfWeight₂ p ρ U 1) (hφZ : ∀ u : U, (u : F) ∈ Z → φ u = 0)
    (u : U) (hu : (u : F) ∈ (⁅N ⊓ U1, N ⊓ U1⁆ : Subgroup F).topologicalClosure) : φ u = 0 := by
  obtain ⟨ψ1, hψ1, hind1⟩ := hm
  let ψ : Fin m → U → ℂ_[p] := fun i v => ψ1 i ⟨v, hUU1 v.2⟩
  have hψ : ∀ i, ψ i ∈ HomsOfWeight₂ p ρ U 1 ∧ ∀ v : U, (v : F) ∈ Z → ψ i v = 0 :=
    fun i => ⟨restrict_mem_weightHom p ρ hUU1 (hψ1 i).1, fun v hv => (hψ1 i).2 _ hv⟩
  have hhom : ∀ i, isContinuousHomToCp p U1 (ψ1 i) := fun i => by
    obtain ⟨H, -, -, hE⟩ := (hψ1 i).1
    exact hE.1
  have hind : ∀ r : Fin m → ℂ_[p], (∀ v : U, (v : F) ∈ N → ∑ i, r i * ψ i v = 0) → r = 0 := by
    intro r hr
    apply hind1 r
    have hS : isContinuousHomToCp p U1 (fun v => ∑ i, r i * ψ1 i v) := by
      refine ⟨continuous_finset_sum _ (fun i _ => continuous_const.mul (hhom i).1), fun v w => ?_⟩
      simp only [(hhom _).2, mul_add, Finset.sum_add_distrib]
    exact gr_fin_vanish p hP hUo hUn hUU1 N hS hr
  by_cases hout : ∀ s : Fin m → ℂ_[p], ∃ v : U, (v : F) ∈ N ∧ φ v ≠ ∑ i, s i * ψ i v
  · exact absurd (gr_many_snoc p ρ ψ hψ hind φ hφ hφZ hout) hmax
  push Not at hout
  obtain ⟨s, hs⟩ := hout
  have hMc : IsClosed ((N ⊓ U1 : Subgroup F) : Set F) := by
    rw [Subgroup.coe_inf]
    exact hNc.inter hU1c
  have huM : (u : F) ∈ N ⊓ U1 := Subgroup.topologicalClosure_minimal _ (gr_comm_le _) hMc hu
  rw [hs u huM.1]
  apply Finset.sum_eq_zero
  intro i _
  have hK := isClosed_homZeroSubgroup p hU1c (ψ1 i) (hhom i)
  have hle : (⁅N ⊓ U1, N ⊓ U1⁆ : Subgroup F) ≤ homZeroSubgroup p U1 (ψ1 i) (hhom i) := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    rw [commutatorElement_def]
    have hc : x * y * x⁻¹ * y⁻¹ ∈ U1 :=
      U1.mul_mem (U1.mul_mem (U1.mul_mem hx.2 hy.2) (U1.inv_mem hx.2)) (U1.inv_mem hy.2)
    refine ⟨hc, ?_⟩
    have e : (⟨x * y * x⁻¹ * y⁻¹, hc⟩ : U1) =
        (⟨x, hx.2⟩ : U1) * ⟨y, hy.2⟩ * (⟨x, hx.2⟩ : U1)⁻¹ * (⟨y, hy.2⟩ : U1)⁻¹ := rfl
    rw [e, (hhom i).2, (hhom i).2, (hhom i).2, gr_hom_inv p (hhom i), gr_hom_inv p (hhom i)]
    ring
  obtain ⟨hmem, h0⟩ := Subgroup.topologicalClosure_minimal _ hle hK hu
  have h1 : ψ1 i ⟨u, hUU1 u.2⟩ = 0 := h0
  show s i * ψ1 i ⟨u, hUU1 u.2⟩ = 0
  rw [h1, mul_zero]
end

end
end AbsoluteGrothendieck.DeterminantFactorization.ProPSurfaceGroups
