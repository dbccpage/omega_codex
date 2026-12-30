import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Weights

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem glued_conj_cusp_eq_cyclotomic_power {Γ : Subgroup (padicAbsGaloisGroup p)} {B E : Type} [Group B] [TopologicalSpace B] [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E] (pr : B →* Γ) (π : E →* Γ) (i : pr.ker →* π.ker) (J : B →* E)
    (hs : Function.Surjective pr) (hi : Continuous i) (hJ : ∀ γ, π (J γ) = pr γ) (hJi : ∀ d : pr.ker, J d = i d)
    {m : ℕ} (z : Fin m → pr.ker) (hM : CrossedProductExtension.IsMarkedExtension p pr z) (j : Fin m) (x : π.ker) (hx : IsConj (i (z j)) x) :
    ∃ u : Multiplicative ℤ_[p] →* π.ker, Continuous u ∧ u (Multiplicative.ofAdd 1) = x ∧
    ∀ e : E, ∃ t : π.ker, e * (x : E) * e⁻¹ =
      ((t * u (Multiplicative.ofAdd ((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ : π.ker) : E) := by
  obtain ⟨f, rfl⟩ := isConj_iff.1 hx
  obtain ⟨u, hu, hu1, h⟩ := hM j
  refine ⟨(MulAut.conj f).toMonoidHom.comp (i.comp u),
    (continuous_const.mul (hi.comp hu)).mul continuous_const, ?_, fun e => ?_⟩
  · show f * i (u _) * f⁻¹ = _
    rw [hu1]
  obtain ⟨γ, hγ⟩ := hs (π e)
  obtain ⟨t, ht⟩ := h γ
  have hk : e * f * (J γ)⁻¹ * i t * (f : E)⁻¹ ∈ π.ker := by
    have h1 : π f = 1 := f.2
    have h2 : π (i t) = 1 := (i t).2
    rw [MonoidHom.mem_ker]
    simp only [map_mul, map_inv, h1, h2, hJ, hγ]
    group
  refine ⟨⟨_, hk⟩, ?_⟩
  have h3 := congrArg J ht
  rw [hJi, map_mul, map_mul, map_inv, hJi, hγ, map_mul, map_mul, map_inv] at h3
  show e * ((f : E) * i (z j) * (f : E)⁻¹) * e⁻¹ = (e * f * (J γ)⁻¹ * i t * (f : E)⁻¹) * ((f : E) * i (u _) * (f : E)⁻¹) *
    (e * f * (J γ)⁻¹ * i t * (f : E)⁻¹)⁻¹
  have h4 : ((i (z j) : π.ker) : E) = (J γ)⁻¹ * (J γ * i (z j) * (J γ)⁻¹) * J γ := by group
  rw [h4, h3, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem marked_open_subgroup_action {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F) (hp : p ≠ 2)
    (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hP : ProP p F) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (hM : MarkSys p α β x) (hA : isJointlyContinuousAction p H0 F ρ) (hMk : Marked p ρ x) (V : Subgroup F) (hV : IsOpen (V : Set F))
    {n' : ℕ} (y : Fin n' → V) (hC : CuspsOf x V y) :
    ∃ H1 : Subgroup (padicInertiaSubgroup p), IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ actionPreservesSubgroup p ρ H1 V ∧
      ∀ (H2 : Subgroup (padicInertiaSubgroup p)) (h20 : H2 ≤ H0), H2 ≤ H1 → ∀ ρ1 : H2 →* MulAut V,
        (∀ (σ : H2) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h20 σ.2⟩ v) → Marked p ρ1 y := by
  have : Finite (F ⧸ V) := V.quotient_finite_of_isOpen hV
  have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen (V.normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _ (V.normalCore_isClosed (V.isClosed_of_isOpen hV))
  have hNn : V.normalCore.Normal := Subgroup.normalCore_normal V
  have hNV : V.normalCore ≤ V := V.normalCore_le
  choose e he he1 _ using id hMk
  obtain ⟨H1, hH1o, h10, hL⟩ := CuspGroups₂.cuspConjugatorsInNormalSubgroup_of_markSys p ρ (SurfaceGroupDouble.dbl_main p) hp hH0 hP hM hA hMk e he he1 V.normalCore hNn hNo
  refine ⟨H1, hH1o, fun σ hσ u => ?_, fun H2 h20 h21 ρ1 hρ1 j => ?_⟩
  · have hm := hNV ((hL σ hσ).1 u)
    exact ⟨fun h => V.inv_mem_iff.1 ((V.mul_mem_cancel_right h).1 hm),
      fun h => (V.mul_mem_cancel_left (V.inv_mem h)).1 hm⟩
  obtain ⟨c, t, hct⟩ := hC.1 j
  have hy1 : (y j : F) ∈ Cyc (t * e c (Multiplicative.ofAdd 1) * t⁻¹) := by
    rw [he1]
    exact (hct ▸ CuspGroups₂.grp_self (y j : F) : (y j : F) ∈ Cyc (t * x c * t⁻¹) ⊓ V).1
  obtain ⟨a, ha⟩ := CuspWeights.cyc_range p (e c) (he c) t _ hy1
  let f : Multiplicative ℤ_[p] →* F :=
    ((MulAut.conj t).toMonoidHom.comp (e c)).comp (CuspGroups₂.padicMulHom p a)
  have hfc : Continuous f :=
    ((continuous_const.mul ((he c).comp (CuspGroups₂.padicMulHom_cont p a))).mul continuous_const)
  have hfv : ∀ b : ℤ_[p], f (Multiplicative.ofAdd b) = t * e c (Multiplicative.ofAdd (a * b)) * t⁻¹ := by
    intro b
    show t * e c (CuspGroups₂.padicMulHom p a (Multiplicative.ofAdd b)) * t⁻¹ = _
    rw [CuspGroups₂.padicMulHom_apply₂, toAdd_ofAdd]
  have hf1 : f (Multiplicative.ofAdd 1) = (y j : F) := by rw [hfv, mul_one, ha]
  have hfV : ∀ b, f b ∈ V := by
    intro b
    have h1 := CuspGroups₂.padicInt_hom_mem_cyc p f hfc b
    rw [hf1, hct] at h1
    exact h1.2
  refine ⟨f.codRestrict V hfV, Continuous.subtype_mk hfc _, Subtype.ext hf1, fun σ => ?_⟩
  obtain ⟨hz, hs⟩ := hL ⟨σ, h20 σ.2⟩ (h21 σ.2)
  obtain ⟨s, hsN, hs⟩ := hs c
  have hw : ρ ⟨σ, h20 σ.2⟩ t * s * t⁻¹ ∈ V := by
    have h1 : ρ ⟨σ, h20 σ.2⟩ t * s * t⁻¹ = t * (t⁻¹ * ρ ⟨σ, h20 σ.2⟩ t * s) * t⁻¹ := by group
    rw [h1]
    exact hNV (hNn.conj_mem _ (V.normalCore.mul_mem (hz t) hsN) t)
  refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
  rw [hρ1]
  show ρ ⟨σ, h20 σ.2⟩ (y j : F) = (ρ ⟨σ, h20 σ.2⟩ t * s * t⁻¹) *
    f (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))) * (ρ ⟨σ, h20 σ.2⟩ t * s * t⁻¹)⁻¹
  rw [hfv, ha, map_mul, map_mul, map_inv, hs, mul_comm a]
  group

end
end AbsoluteGrothendieck.NodalDataConverse
