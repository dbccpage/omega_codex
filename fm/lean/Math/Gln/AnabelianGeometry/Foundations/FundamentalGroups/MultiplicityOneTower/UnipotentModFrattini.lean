import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MultiplicityOneTower.SuccessorLevel

noncomputable section
open Pointwise
namespace PadicSections
namespace G
namespace NextLevelUnipotent
open B FrattiniFrame MultiplicityOne₂ KernelFrattiniClosed

section gen
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem zk_frattini_normal (l : ℕ) (z : E) : (zk (FrattiniFrame.frattiniSeries₂ E l 1) z).Normal := by
  constructor
  rintro x ⟨k, hk⟩ g
  refine ⟨k, ?_⟩
  have e1 : (z ^ k)⁻¹ * (g * x * g⁻¹) = ((z ^ k)⁻¹ * x) * (x⁻¹ * g * x⁻¹⁻¹ * g⁻¹) := by group
  rw [e1]
  exact Subgroup.mul_mem _ hk (comm_mem l x⁻¹ g)

theorem fix_closure (l : ℕ) (r : E →* E) (hr : Continuous r) (z : E)
    (hz : z⁻¹ * r z ∈ FrattiniFrame.frattiniSeries₂ E l 1) :
    ∀ u ∈ (Subgroup.zpowers z).topologicalClosure, u⁻¹ * r u ∈ FrattiniFrame.frattiniSeries₂ E l 1 := by
  let T : Subgroup E :=
    { carrier := {u | u⁻¹ * r u ∈ FrattiniFrame.frattiniSeries₂ E l 1}
      one_mem' := by simp
      mul_mem' := by
        intro u v hu hv
        have e1 : (u * v)⁻¹ * r (u * v) = v⁻¹ * (u⁻¹ * r u) * v⁻¹⁻¹ * (v⁻¹ * r v) := by
          rw [map_mul]; group
        show (u * v)⁻¹ * r (u * v) ∈ FrattiniFrame.frattiniSeries₂ E l 1
        rw [e1]
        exact Subgroup.mul_mem _ (Subgroup.Normal.conj_mem inferInstance _ hu _) hv
      inv_mem' := by
        intro u hu
        have e1 : u⁻¹⁻¹ * r u⁻¹ = u * (u⁻¹ * r u)⁻¹ * u⁻¹ := by rw [map_inv]; group
        show u⁻¹⁻¹ * r u⁻¹ ∈ FrattiniFrame.frattiniSeries₂ E l 1
        rw [e1]
        exact Subgroup.Normal.conj_mem inferInstance _ (Subgroup.inv_mem _ hu) _ }
  have hT : IsClosed (T : Set E) :=
    (isClosed_frattini_one l).preimage (continuous_inv.mul hr)
  have hle : (Subgroup.zpowers z).topologicalClosure ≤ T := by
    apply Subgroup.topologicalClosure_minimal _ _ hT
    rw [Subgroup.zpowers_le]
    exact hz
  exact fun u hu => hle hu

end gen

namespace FrattiniQuotientAction
variable {l n : ℕ} [Fact l.Prime] {I : Type} {C : I → Cv l} {Qm G : Type} [Group Qm] [Group G]
  [TopologicalSpace G] {V : FramedCuspidalLevel C n Qm G} {X : VirtualCurveGroupData l} {e0 : X.DD}
variable (J : NextLevelData.In V X e0)

instance cK : CompactSpace J.π₁.ker := J.groupEquivNextLevelKernel.toHomeomorph.compactSpace

theorem lpos : 0 < l := (Fact.out : l.Prime).pos

def ψ₀ : J.π₁.ker →* V.π.ker :=
  J.ιF.comp ((X.mark e0).toMulEquiv.toMonoidHom.comp
    ((QuotientGroup.mk' (sdJ (X.full e0).D)).comp J.groupEquivNextLevelKernel.symm.toMulEquiv.toMonoidHom))

theorem ψ₀_apply (x : J.π₁.ker) : (ψ₀ J) x = J.ιF (X.mark e0 (sdPi _ (J.groupEquivNextLevelKernel.symm x))) := rfl

theorem ψ₀_cont : Continuous (ψ₀ J) := by
  apply continuous_induced_rng.2
  exact J.ι.continuous.comp (continuous_subtype_val.comp ((X.mark e0).continuous.comp
    (QuotientGroup.continuous_mk.comp J.groupEquivNextLevelKernel.symm.continuous)))

theorem ψ₀_surj : Function.Surjective (ψ₀ J) := by
  intro w
  obtain ⟨z, hz⟩ := ContinuousMulEquiv.surjective J.ι (w : V.E)
  have hzF : z ∈ X.F := (J.hF z).2 (by rw [hz]; exact w.2)
  obtain ⟨g, hg⟩ := (X.mark e0).surjective ⟨z, hzF⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
  refine ⟨J.groupEquivNextLevelKernel x, ?_⟩
  apply Subtype.ext
  rw [ψ₀_apply, NextLevelData.In.ιF_val, ContinuousMulEquiv.symm_apply_apply]
  show J.ι ((X.mark e0 (x : DatumQuotientGroup (X.full e0).D) : X.F) : X.E) = w
  rw [hg]; exact hz

theorem sdJ_le (D : SdDatum l) : sdJ D ≤ zk (FrattiniFrame.frattiniSeries₂ D.E l 1) D.de := by
  have := zk_frattini_normal l D.de
  apply Subgroup.topologicalClosure_minimal _ _ (isClosed_zk_of_pow_mem _ (isClosed_frattini_one l) D.de l lpos (pow_mem l _))
  apply Subgroup.normalClosure_le_normal
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact ⟨1, by simp⟩

abbrev d₁ : J.π₁.ker := J.groupEquivNextLevelKernel (X.full e0).D.de

theorem mem_zk_frattini_of_map_mem_frattini (x : J.π₁.ker) (hx : (ψ₀ J) x ∈ FrattiniFrame.frattiniSeries₂ V.π.ker l 1) :
    x ∈ zk (FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1) (d₁ J) := by
  obtain ⟨φ, hφ, hφx⟩ := frattini_one_le_map l (ψ₀ J) (ψ₀_cont J) (ψ₀_surj J) hx
  have h1 : (ψ₀ J) (φ⁻¹ * x) = 1 := by rw [map_mul, map_inv, hφx, inv_mul_cancel]
  have h2 : sdPi (X.full e0).D (J.groupEquivNextLevelKernel.symm (φ⁻¹ * x)) = 1 := by
    rw [ψ₀_apply] at h1
    have h3 : X.mark e0 (sdPi _ (J.groupEquivNextLevelKernel.symm (φ⁻¹ * x))) = 1 := by
      apply Subtype.ext
      apply J.ι.injective
      have := congrArg Subtype.val h1
      rw [NextLevelData.In.ιF_val] at this
      rw [this]; simp
    have := congrArg (X.mark e0).symm h3
    simpa using this
  have h4 : J.groupEquivNextLevelKernel.symm (φ⁻¹ * x) ∈ sdJ (X.full e0).D := (QuotientGroup.eq_one_iff _).1 h2
  obtain ⟨k, hk⟩ := sdJ_le _ h4
  have h5 := (map_mem_frattini_one_iff l J.groupEquivNextLevelKernel _).2 hk
  rw [map_mul, map_inv, map_zpow, ContinuousMulEquiv.apply_symm_apply] at h5
  have h6 : φ⁻¹ * x ∈ zk (FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1) (d₁ J) := ⟨k, h5⟩
  have h7 : x = φ * (φ⁻¹ * x) := by group
  rw [h7]
  exact Subgroup.mul_mem _ (le_zpowersExtension _ _ hφ) h6


theorem conjNormal_mem_frattini (e : J.E') (φ : J.π₁.ker) (hφ : φ ∈ FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1) :
    MulAut.conjNormal e φ ∈ FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1 := by
  have hc : Continuous (fun x : J.π₁.ker => MulAut.conjNormal e x) := by
    apply continuous_induced_rng.2
    show Continuous (fun x : J.π₁.ker => ((MulAut.conjNormal e x : J.π₁.ker) : J.E'))
    simp only [MulAut.conjNormal_apply]
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  exact frattini_one_le_comap l (MulAut.conjNormal e).toMonoidHom hc hφ

def NewCuspStabilizerModFrattini : Subgroup J.E' where
  carrier := {e | (d₁ J)⁻¹ * MulAut.conjNormal e (d₁ J) ∈ FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1}
  one_mem' := by simp
  mul_mem' := by
    intro u v hu hv
    have e1 : (d₁ J)⁻¹ * MulAut.conjNormal (u * v) (d₁ J) =
        ((d₁ J)⁻¹ * MulAut.conjNormal u (d₁ J)) * MulAut.conjNormal u ((d₁ J)⁻¹ * MulAut.conjNormal v (d₁ J)) := by
      rw [map_mul, MulAut.mul_apply, map_mul, map_inv]; group
    show (d₁ J)⁻¹ * MulAut.conjNormal (u * v) (d₁ J) ∈ FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1
    rw [e1]
    exact Subgroup.mul_mem _ hu (conjNormal_mem_frattini J u _ hv)
  inv_mem' := by
    intro u hu
    have e1 : (d₁ J)⁻¹ * MulAut.conjNormal u⁻¹ (d₁ J) =
        (MulAut.conjNormal u⁻¹ ((d₁ J)⁻¹ * MulAut.conjNormal u (d₁ J)))⁻¹ := by
      apply Subtype.ext
      simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    show (d₁ J)⁻¹ * MulAut.conjNormal u⁻¹ (d₁ J) ∈ FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1
    rw [e1]
    exact Subgroup.inv_mem _ (conjNormal_mem_frattini J _ _ hu)

theorem Hs_closed : IsClosed (NewCuspStabilizerModFrattini J : Set J.E') := by
  have hc : Continuous (fun e : J.E' => (d₁ J)⁻¹ * MulAut.conjNormal e (d₁ J)) := by
    apply continuous_induced_rng.2
    show Continuous (fun e : J.E' => (((d₁ J)⁻¹ * MulAut.conjNormal e (d₁ J) : J.π₁.ker) : J.E'))
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    exact continuous_const.mul ((continuous_id.mul continuous_const).mul continuous_inv)
  exact (isClosed_frattini_one l).preimage hc

theorem ker_le_Hs (f : J.E') (hf : f ∈ J.π₁.ker) : f ∈ NewCuspStabilizerModFrattini J := by
  show (d₁ J)⁻¹ * MulAut.conjNormal f (d₁ J) ∈ FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1
  have e1 : (d₁ J)⁻¹ * MulAut.conjNormal f (d₁ J) = (d₁ J)⁻¹ * ⟨f, hf⟩ * (d₁ J)⁻¹⁻¹ * (⟨f, hf⟩ : J.π₁.ker)⁻¹ := by
    apply Subtype.ext
    simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv]
    group
  rw [e1]
  exact comm_mem l _ _

theorem rho_fix (d : X.DD) : (X.full d).D.de⁻¹ * (X.full d).rho 1 1 (X.full d).D.de ∈ FrattiniFrame.frattiniSeries₂ (X.full d).D.E l 1 := by
  obtain ⟨j, -, hj⟩ := (X.full d).push.2.2.2.1 1 1
  rw [hj, pow_one]
  have hq := (X.full d).push.1
  set q := (X.full d).q
  set z := (X.full d).D.de
  have hqe : z ^ q = z * (z ^ l) ^ (q / l) := by
    conv_lhs => rw [← Nat.mod_add_div q l, hq]
    rw [pow_add, pow_one, pow_mul]
  have e1 : z⁻¹ * (j * z ^ q * j⁻¹) = (z ^ l) ^ (q / l) * ((z ^ q)⁻¹ * j * (z ^ q)⁻¹⁻¹ * j⁻¹) := by
    rw [inv_inv]
    calc z⁻¹ * (j * z ^ q * j⁻¹) = (z⁻¹ * z ^ q) * ((z ^ q)⁻¹ * j * z ^ q * j⁻¹) := by group
      _ = _ := by rw [hqe]; group
  rw [e1]
  exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (pow_mem l z) _) (comm_mem l _ _)

theorem data_Hs (d : X.DD) : ∃ e' ∈ NewCuspStabilizerModFrattini J, J.π' e' = X.dE d := by
  obtain ⟨alp, -, hmap, e', he1, -, he3⟩ := J.h9 d
  refine ⟨e', ?_, he1⟩
  have hde : (X.full e0).D.de ∈ generatorClosedSubgroup (X.full e0).D none :=
    Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)
  rw [← hmap] at hde
  obtain ⟨u, hu, hue⟩ := hde
  have hu' : alp.symm (X.full e0).D.de = u := by
    rw [← hue]; exact alp.symm_apply_apply u
  have hf := fix_closure l ((X.full d).rho 1 1).toMulEquiv.toMonoidHom ((X.full d).rho 1 1).continuous _
    (rho_fix d) u hu
  have hf2 := (map_mem_frattini_one_iff l alp _).2 hf
  have hf3 := (map_mem_frattini_one_iff l J.groupEquivNextLevelKernel _).2 hf2
  show (d₁ J)⁻¹ * MulAut.conjNormal e' (d₁ J) ∈ FrattiniFrame.frattiniSeries₂ J.π₁.ker l 1
  have e1 : (d₁ J)⁻¹ * MulAut.conjNormal e' (d₁ J) =
      J.groupEquivNextLevelKernel (alp (u⁻¹ * ((X.full d).rho 1 1).toMulEquiv.toMonoidHom u)) := by
    apply Subtype.ext
    have h3 := he3 (X.full e0).D.de
    rw [hu'] at h3
    have hue' : alp u = (X.full e0).D.de := hue
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply,
      NextLevelData.In.coe_kernel_equiv_apply, hue']
    rw [← h3]
    rfl
  rw [e1]
  exact hf3

theorem fixes_all (e : J.E') : e ∈ NewCuspStabilizerModFrattini J := by
  have hcl : IsClosed (J.π₁ '' (NewCuspStabilizerModFrattini J : Set J.E')) :=
    ((Hs_closed J).isCompact.image (NextLevelData.In.π₁_cont J)).isClosed
  have hdense : closure (Set.range fun d => J.ι (X.dE d)) = Set.univ := by
    rw [Set.range_comp' J.ι X.dE]
    apply Set.eq_univ_of_univ_subset
    calc Set.univ = J.ι '' closure (Set.range X.dE) := by
          rw [X.dense, Set.image_univ_of_surjective (ContinuousMulEquiv.surjective J.ι)]
      _ ⊆ closure (J.ι '' Set.range X.dE) := image_closure_subset_closure_image J.ι.continuous
  have hsub : Set.range (fun d => J.ι (X.dE d)) ⊆ J.π₁ '' (NewCuspStabilizerModFrattini J : Set J.E') := by
    rintro _ ⟨d, rfl⟩
    obtain ⟨e', he', he⟩ := data_Hs J d
    exact ⟨e', he', by rw [NextLevelData.In.π₁_apply, he]⟩
  have hall : J.π₁ e ∈ J.π₁ '' (NewCuspStabilizerModFrattini J : Set J.E') := by
    have := closure_minimal hsub hcl
    rw [hdense] at this
    exact this (Set.mem_univ _)
  obtain ⟨h, hh, hhe⟩ := hall
  have hk : h⁻¹ * e ∈ J.π₁.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hhe, inv_mul_cancel]
  have : e = h * (h⁻¹ * e) := by group
  rw [this]
  exact Subgroup.mul_mem _ hh (ker_le_Hs J _ hk)

end FrattiniQuotientAction
end NextLevelUnipotent
end G
end PadicSections
