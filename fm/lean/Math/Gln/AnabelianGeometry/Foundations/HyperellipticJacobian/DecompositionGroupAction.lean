import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.ArithmeticStage.LimitHypotheses

set_option linter.unusedSectionVars false

namespace PadicSections
namespace J

open B

section Res
variable (k : Type) [Field k] (S : Finset ℕ) (F : Type) [Group F]
  (α : AbsGaloisGroup k →* MulAut F) (c : ℕ → AbsGaloisGroup k → F) (Y : Type) (pt : ℕ → Y)

def HasResidueActionAt {q : ℕ} [Fact q.Prime] (j : AlgebraicClosure k →+* PadicAlgCl q) : Prop :=
  ∃ (X : Type) (ρ : F →* Equiv.Perm X) (θ : AbsGaloisGroup k → Equiv.Perm X) (xb : X) (x : ℕ → X),
    (∀ (f : F) (z : X), ρ f z = z → f = 1) ∧
    (∀ g ∈ PlaceDecompositionGroup₃ j, ∀ f, θ g * ρ f = ρ (α g f) * θ g) ∧
    (∀ g ∈ PlaceDecompositionGroup₃ j, θ g xb = xb) ∧
    (∀ i, ∀ g ∈ PlaceDecompositionGroup₃ j, ρ (c i g) (θ g (x i)) = x i) ∧
    (∀ g ∈ PlaceDecompositionGroup₃ j, ActsAsResiduePower 1 j g → ∃ f, θ g = ρ f) ∧
    ∃ (R : Type) (_ : Finite R) (red : Y → R), ∀ i i', red (pt i) = red (pt i') →
      ∃ f, x i' = ρ f (x i)

def HasResidueActionOutside : Prop :=
  ∀ (q : ℕ) (_ : Fact q.Prime) (j : AlgebraicClosure k →+* PadicAlgCl q), q ∉ S →
    HasResidueActionAt k F α c Y pt j

end Res

section Top
variable (k : Type) [Field k] (F : Type) [Group F] [TopologicalSpace F]
  (α : AbsGaloisGroup k →* MulAut F) (c : ℕ → AbsGaloisGroup k → F)

def TowerTopologicalGroup : Prop :=
  ∃ (P : Type) (_ : Group P) (_ : TopologicalSpace P) (_ : IsTopologicalGroup P) (ι : F →* P)
    (sb : AbsGaloisGroup k → P) (s : ℕ → AbsGaloisGroup k → P),
    Topology.IsInducing ι ∧ CompactSpace F ∧ Continuous sb ∧ (∀ i, Continuous (s i)) ∧
    (∀ γ f, ι (α γ f) = sb γ * ι f * (sb γ)⁻¹) ∧ (∀ i γ, ι (c i γ) = s i γ * (sb γ)⁻¹)

end Top

section Glue
variable {k : Type} [Field k] {S : Finset ℕ} {F : Type} [Group F] [TopologicalSpace F]
  {α : AbsGaloisGroup k →* MulAut F} {c : ℕ → AbsGaloisGroup k → F}

theorem quadraticRootsNoRelationOffAntidiagonal_inv_max {q : ℕ} [Fact q.Prime] (j : AlgebraicClosure k →+* PadicAlgCl q)
    {σ : AbsGaloisGroup k} (hσ : σ ∈ PlaceDecompositionGroup₃ j) {a : AlgebraicClosure k} (ha : ‖j a‖ < 1) :
    ‖j (σ⁻¹ a)‖ < 1 := by
  by_contra hn
  rw [not_lt] at hn
  have hu : σ⁻¹ a ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at hn; exact absurd hn (by norm_num)
  have h1 : ‖j (σ⁻¹ a)⁻¹‖ ≤ 1 := by
    rw [map_inv₀, norm_inv]; exact inv_le_one_of_one_le₀ hn
  have h2 := hσ _ h1
  have hs : σ (σ⁻¹ a) = a := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have e : σ (σ⁻¹ a)⁻¹ = a⁻¹ := by rw [map_inv₀, hs]
  rw [e, map_inv₀, norm_inv] at h2
  have ha0 : a ≠ 0 := by intro h0; apply hu; rw [h0, map_zero]
  have hp : 0 < ‖j a‖ := norm_pos_iff.mpr ((map_ne_zero j).mpr ha0)
  have := (one_lt_inv₀ hp).mpr ha
  linarith

theorem quadraticRootsNoRelationOffAntidiagonal_fac_of_unr (hU : UnrStage k S F α c) (hc : ∀ i, IsCocycle α (c i)) :
    GoodReductionOutside₂ k S F α c := by
  intro q hq j hqS σ hσ σ' _ hs
  set τ : AbsGaloisGroup k := σ⁻¹ * σ' with hτdef
  have hτ : ActsAsResiduePower 1 j τ := by
    intro a ha
    have h0 : σ⁻¹ (σ a) = a := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have e : τ a - a ^ 1 = σ⁻¹ (σ' a - σ a) := by
      rw [map_sub, pow_one, hτdef, AlgEquiv.mul_apply, h0]
    rw [e]
    apply quadraticRootsNoRelationOffAntidiagonal_inv_max j hσ
    rw [← norm_neg, ← map_neg, neg_sub]
    exact hs a ha
  obtain ⟨h1, h2⟩ := hU τ ⟨q, hq, j, hqS, hτ⟩
  have e : σ' = σ * τ := by rw [hτdef, mul_inv_cancel_left]
  refine ⟨by rw [e, map_mul, h1, mul_one], fun i => ?_⟩
  rw [e, hc i σ τ, h2 i, map_one, mul_one]

theorem quadraticRootsNoRelationOffAntidiagonal_unr_of_res {Y : Type} {pt : ℕ → Y} (h : HasResidueActionOutside k S F α c Y pt) :
    UnrStage k S F α c := by
  intro σ hσ
  obtain ⟨q, hq, j, hqS, hpw⟩ := hσ
  have hd : σ ∈ PlaceDecompositionGroup₃ j := mem_placeDecompositionGroup_of_actsAsResiduePower j 1 σ hpw
  obtain ⟨X, ρ, θ, xb, x, hfree, hcomp, hxb, hx, hin, -⟩ := h q hq j hqS
  obtain ⟨f0, hf0⟩ := hin σ hd hpw
  have hf1 : f0 = 1 := hfree f0 xb (by rw [← hf0]; exact hxb σ hd)
  have hθ : θ σ = 1 := by rw [hf0, hf1, map_one]
  have hinj : ∀ a b : F, ρ a = ρ b → a = b := by
    intro a b e
    have h3 : a⁻¹ * b = 1 := hfree _ xb (by
      rw [map_mul, map_inv, e, inv_mul_cancel, Equiv.Perm.one_apply])
    exact inv_mul_eq_one.mp h3
  refine ⟨MulEquiv.ext fun f => ?_, fun i => ?_⟩
  · have e := hcomp σ hd f
    rw [hθ, one_mul, mul_one] at e
    rw [MulAut.one_apply]; exact (hinj _ _ e).symm
  · have e := hx i σ hd
    rw [hθ, Equiv.Perm.one_apply] at e
    exact hfree _ _ e

theorem quadraticRootsNoRelationOffAntidiagonal_red_of_res {Y : Type} {pt : ℕ → Y} (h : HasResidueActionOutside k S F α c Y pt) :
    PointSpecialisationOutside k S F α c Y pt := by
  intro q hq j hqS
  obtain ⟨X, ρ, θ, xb, x, hfree, hcomp, -, hx, -, R, hR, red, hred⟩ := h q hq j hqS
  refine ⟨R, hR, red, fun i i' e => ?_⟩
  obtain ⟨f, hf⟩ := hred i i' e
  refine ⟨f⁻¹, fun g hg => ?_⟩
  have hρ : ∀ (a : F) (z : X), ρ a⁻¹ (ρ a z) = z := fun a z => by
    rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
  have h1 := hx i g hg
  have h2 := hx i' g hg
  have h3 : θ g (ρ f (x i)) = ρ (α g f) (θ g (x i)) := by
    rw [← Equiv.Perm.mul_apply, hcomp g hg f, Equiv.Perm.mul_apply]
  have h4 : ρ (f * c i g * α g f⁻¹) (θ g (x i')) = x i' := by
    rw [hf, h3, map_inv (α g) f, map_mul, map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hρ, h1]
  have h5 : (f * c i g * α g f⁻¹)⁻¹ * c i' g = 1 := by
    apply hfree _ (θ g (x i'))
    rw [map_mul, map_inv ρ, Equiv.Perm.mul_apply, h2, Equiv.Perm.inv_eq_iff_eq]
    exact h4.symm
  rw [inv_inv]
  exact (inv_mul_eq_one.mp h5).symm

theorem quadraticRootsNoRelationOffAntidiagonal_cont_of_top (h : TowerTopologicalGroup k F α c) : ContStage k F α c := by
  obtain ⟨P, _, _, _, ι, sb, s, hι, _, hsb, hs, hα, hc⟩ := h
  have hιc := hι.continuous
  intro V _ hV
  obtain ⟨O, hO, hOV⟩ := hι.isOpen_iff.mp hV
  have hmem : ∀ z : F, z ∈ V ↔ ι z ∈ O := fun z => by rw [← SetLike.mem_coe, ← hOV]; exact Iff.rfl
  refine ⟨?_, fun i => ?_⟩
  · have hcont : Continuous
        (fun p : AbsGaloisGroup k × F => (ι p.2)⁻¹ * (sb p.1 * ι p.2 * (sb p.1)⁻¹)) := by
      fun_prop
    rw [isOpen_iff_eventually]
    intro γ0 hγ0
    have key : ∀ y ∈ (Set.univ : Set F), ∀ᶠ z : AbsGaloisGroup k × F in nhds (γ0, y),
        (ι z.2)⁻¹ * (sb z.1 * ι z.2 * (sb z.1)⁻¹) ∈ O := by
      intro y _
      have hy := (hmem _).mp (hγ0 y)
      rw [map_mul, map_inv, hα] at hy
      exact hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hy)
    filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (P := fun (a : AbsGaloisGroup k) (b : F) => (ι b)⁻¹ * (sb a * ι b * (sb a)⁻¹) ∈ O) key] with γ hγ
    intro f
    rw [hmem, map_mul, map_inv, hα]
    exact hγ f (Set.mem_univ f)
  · have e : {γ : AbsGaloisGroup k | c i γ ∈ V} = (fun γ => s i γ * (sb γ)⁻¹) ⁻¹' O := by
      ext γ; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmem, hc]
    rw [e]
    exact hO.preimage (by have := hs i; fun_prop)

theorem quadraticRootsNoRelationOffAntidiagonal_stages (p : ℕ) {Y : Type} {pt : ℕ → Y} (hc : ∀ i, IsCocycle α (c i))
    (hR : HasResidueActionOutside k S F α c Y pt) (hT : TowerTopologicalGroup k F α c) (hK : KummerConjSectionsAbelJacobiDivisible p k F α c) :
    UnrStage k S F α c ∧ ContStage k F α c ∧ SpecStage k S F α c Y pt ∧ KummerTwistedSectionsFinitelyManyPoints k F α c ∧
      GoodReductionOutside₂ k S F α c :=
  ⟨quadraticRootsNoRelationOffAntidiagonal_unr_of_res hR, quadraticRootsNoRelationOffAntidiagonal_cont_of_top hT, specStage_of_pointSpecialisationOutside Y pt (quadraticRootsNoRelationOffAntidiagonal_red_of_res hR),
    kummer_twistedSectionsFinitelyManyPoints_of_abelJacobiDivisible p hK, quadraticRootsNoRelationOffAntidiagonal_fac_of_unr (quadraticRootsNoRelationOffAntidiagonal_unr_of_res hR) hc⟩

end Glue

end J
end PadicSections
