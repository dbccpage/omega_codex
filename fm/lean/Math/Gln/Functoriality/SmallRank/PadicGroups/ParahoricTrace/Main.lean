import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.ConstantTermOfSlice
import Gln.Functoriality.SmallRank.GaloisRepresentations.UnitaryGroups.Semisimplification
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace Cg

theorem fd_of {Γ : Type} [Group Γ] {Δ K' : Subgroup Γ} {P : Submodule ℂ (Γ → ℂ)}
    (hP : ∀ f ∈ P, ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x) (X : Finset Γ)
    (hX : ∀ x, ∃ γ ∈ Δ, ∃ a ∈ X, ∃ b ∈ K', x = γ * a * b) : FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K' (rt Γ)) := by
  let f : ↥(P ⊓ subgroupFixedVectors K' (rt Γ)) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun g x => (g : Γ → ℂ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective f fun g g' e => Subtype.ext (funext fun x => ?_)
  obtain ⟨γ, hγ, y, hy, b, hb, rfl⟩ := hX x
  have h1 : ∀ g : ↥(P ⊓ subgroupFixedVectors K' (rt Γ)), (g : Γ → ℂ) (γ * y * b) = (g : Γ → ℂ) y := fun g => by
    have := congrFun (Hk.mem_subgroupFixedVectors₂.1 g.2.2 b hb) (γ * y)
    rw [← hP _ g.2.1 γ hγ y]
    exact this
  rw [h1, h1]
  exact congrFun e ⟨y, hy⟩
section gen
variable {Γ H : Type} [Group Γ] [Group H] {p : Γ →* H} {a : H →* Γ} {K₁ : Subgroup Γ} {K₀ : Subgroup H}
  {L : Subgroup p.ker}

theorem union_st {T1 T2 : Finset (p.ker ⧸ L)} (h1 : ∀ k ∈ L, ∀ μ ∈ T1, k • μ ∈ T1)
    (h2 : ∀ k ∈ L, ∀ μ ∈ T2, k • μ ∈ T2) : ∀ k ∈ L, ∀ μ ∈ T1 ∪ T2, k • μ ∈ T1 ∪ T2 := fun k hk μ hμ => by
  rcases Finset.mem_union.1 hμ with h | h
  · exact Finset.mem_union_left _ (h1 k hk μ h)
  · exact Finset.mem_union_right _ (h2 k hk μ h)

def sl2 (a : H →* Γ) (L : Subgroup p.ker) (b b' : Γ → ℤ) (μ : p.ker ⧸ L) : (H → ℤ) × (H → ℤ) :=
  (fun h => b (a h * μ.out), fun h => b' (a h * μ.out))

theorem sl2_inv (S : LocalHeckeLift.Sp p a K₁ K₀) (hL : ∀ l : p.ker, (l : Γ) ∈ K₁ ↔ l ∈ L) {K₂ : Subgroup Γ} {K₃ : Subgroup H}
    (S' : LocalHeckeLift.Sp p a K₂ K₃) (hL' : ∀ l : p.ker, (l : Γ) ∈ K₂ ↔ l ∈ L) {b b' : Γ → ℤ}
    (hb : ∀ k ∈ K₁, ∀ g, b (k * g) = b g ∧ b (g * k) = b g) (hb' : ∀ k ∈ K₂, ∀ g, b' (k * g) = b' g ∧ b' (g * k) = b' g) :
    ∀ k ∈ L, ∀ μ, sl2 a L b b' (k • μ) = sl2 a L b b' μ := fun k hk μ =>
  Prod.ext (funext fun h => slice_smul S hL hb hk μ h) (funext fun h => slice_smul S' hL' hb' hk μ h)
end gen
end Cg

namespace ParahoricTrace₂
open Cg

set_option maxHeartbeats 1000000 in
theorem glue : StSoft → L1 → L2 → L3 → ParahoricToSphericalLevelPos := by
  intro hSoft h1 h2 h3 k E₀ _ _ B _ _ _ _ _ N _ C S K w ψ P Dd φ r u c F hyp hKo hKc hsp hG hP hDd hφ hr hu hF
  obtain ⟨hTG, -, hinc, hcz, hKs⟩ := hSoft k E₀ B N C S hyp
  have hq : (((qw w : ℚ) ^ r)⁻¹) ≠ 0 := inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (UnitarySimilitudeShimura.D.residueCard_ne_zero₆ w)))
  obtain ⟨hw, c0, -, hc0z, hc0u⟩ := hcz w _ hsp hq
  have hcz' : c ∈ Subgroup.center (UnitarySimilitudeGroupType B C) := (hc0u c hu.1) ▸ hc0z
  obtain ⟨a, hI, hac, hpc, hcomm⟩ := hinc w ψ hw
  let J : B1.Inc (C := C) ψ := ⟨a, hI, hcomm, hw⟩
  have Sd0 : IsCommutingSplitting (cwG ψ) a := ⟨fun g => (hI g).2, hcomm⟩
  have SK : LocalHeckeLift.Sp (cwG ψ) a K (KOs w N) := LocalHeckeLift.splitting_of_goodAt₂ hG hI hcomm
  have hKeq : K = SplitProductSubgroup Sd0 (KOs w N) K := eq_splitProductSubgroup Sd0 SK
  have hKP : LineStabiliser K ψ = SplitProductSubgroup Sd0 (KPw w N) K := parahoricLevel_eq_splitProductSubgroup J hG
  have SP : LocalHeckeLift.Sp (cwG ψ) a (LineStabiliser K ψ) (KPw w N) := hKP ▸ Sp_Km Sd0 _ _
  have hPi : UnitarySimilitudeShimura.D.IsIrreducibleSmoothSubrep (UnitarySimilitudeGroupType B C) P :=
    ⟨fun f hf => let ⟨K', h1, h2⟩ := hP.1 f hf; ⟨K', h1, h2.1⟩, hP.2.1, hP.2.2.1, hP.2.2.2⟩
  have hPl : ∀ f ∈ P, ∀ γ ∈ Del B C, ∀ x, f (γ * x) = f x := fun f hf =>
    let ⟨_, _, h2⟩ := hP.1 f hf; h2.2
  have hfd : ∀ K' : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K' : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K' : Set (UnitarySimilitudeGroupType B C)) →
      FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K' (rt (UnitarySimilitudeGroupType B C))) := fun K' ho hc =>
    let ⟨X, hX⟩ := (hKs K' ho hc).1; fd_of hPl X hX
  have hPs := hP.2.2.1
  set ρV := kernelFixedVectorsRep Sd0 K hPs
  have hA : Adm w N ρV := adm Sd0 hpc hac hKo hKc SK hPi hfd
  set F' : UnitarySimilitudeGroupType B C → ℤ := fun g => F (c * g)
  have hF'0 : HFn (LineStabiliser K ψ) F' := heckeFunction_central_mul₂ J hF.hF hcz'
  have hF'P : HFn (SplitProductSubgroup Sd0 (KPw w N) K) F' := hKP ▸ hF'0
  have hφK : HFn (SplitProductSubgroup Sd0 (KOs w N) K) φ := hKeq ▸ hφ
  obtain ⟨T1, hT1, hT1s⟩ := exists_finite_stable_slice_support (Sp_Km Sd0 _ _) (coe_mem_Km_iff Sd0 _ _) hφK.1 hφK.2
  obtain ⟨T2, hT2, hT2s⟩ := exists_finite_stable_slice_support (Sp_Km Sd0 _ _) (coe_mem_Km_iff Sd0 _ _) hF'P.1 hF'P.2
  set T₀ := T1 ∪ T2
  have hT₀s := union_st hT1s hT2s
  have hTφ : ∀ μ ∉ T₀, ∀ h, φ (a h * μ.out) = 0 := fun μ hμ => hT1 μ fun h => hμ (Finset.mem_union_left _ h)
  have hTF : ∀ μ ∉ T₀, ∀ h, F' (a h * μ.out) = 0 := fun μ hμ => hT2 μ fun h => hμ (Finset.mem_union_right _ h)
  set X := sl2 a (K.subgroupOf (cwG ψ).ker) φ F'
  have hX := sl2_inv (Sp_Km Sd0 _ _) (coe_mem_Km_iff Sd0 _ _) (Sp_Km Sd0 _ _) (coe_mem_Km_iff Sd0 _ _) hφK.1 hF'P.1
  obtain ⟨I, hIdef⟩ : ∃ I, I = T₀.image X := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : Module.End ℂ (KernelLevelFixedVectors (cwG ψ) K P), ∀ x, (Cc x : UnitarySimilitudeGroupType B C → ℂ) = rt (UnitarySimilitudeGroupType B C) c x :=
    ⟨(rt (UnitarySimilitudeGroupType B C) c).restrict (rightTranslate_center_mem_fixed (p := cwG ψ) (K := K) hPs hcz'), fun x => rfl⟩
  have hCcc : ∀ g, Cc * ρV g = ρV g * Cc := fun g => LinearMap.ext fun f => Subtype.ext (by
    show (Cc (ρV g f) : UnitarySimilitudeGroupType B C → ℂ) = rt (UnitarySimilitudeGroupType B C) (a g) (Cc f : UnitarySimilitudeGroupType B C → ℂ)
    rw [hCc, hCc]
    show rt (UnitarySimilitudeGroupType B C) c (rt (UnitarySimilitudeGroupType B C) (a g) f) = rt (UnitarySimilitudeGroupType B C) (a g) (rt (UnitarySimilitudeGroupType B C) c f)
    rw [← Module.End.mul_apply, ← map_mul, ← (Subgroup.mem_center_iff.1 hcz' (a g)), map_mul, Module.End.mul_apply])
  obtain ⟨aO, haO⟩ : ∃ aO : (GLw w N → ℤ) × (GLw w N → ℤ) → Module.End ℂ (KernelLevelFixedVectors (cwG ψ) K P),
      ∀ i, aO i = Aop (p := cwG ψ) (K := K) hPs T₀ hT₀s X hX i * Cc := ⟨_, fun i => rfl⟩
  have ha : ∀ i ∈ I, ∀ g, aO i * ρV g = ρV g * aO i := fun i _ g => by
    rw [haO, mul_assoc, hCcc, ← mul_assoc, Aop_comm Sd0 hPs T₀ hT₀s X hX i g, mul_assoc]
  obtain ⟨T, hTdef⟩ : ∃ T : UnitarySimilitudeGroupType B C → ℤ, T = conv K φ (upW K ψ Dd) := ⟨_, rfl⟩
  rw [← hTdef] at hF
  have hupw : upW K ψ Dd = LocalHeckeLift.up (cwG ψ) a K Dd := LocalHeckeLift.localLift_eq_lift hI Dd
  have hTs : ∀ (l : UnitarySimilitudeGroupType B C), cwG ψ l = 1 → (fun g => T (a g * l)) = conv (KOs w N) (fun h => φ (a h * l)) Dd :=
    fun l hl => funext fun g => by rw [hTdef, hupw]; exact SK.conv_up_r hDd.hf hφ hl g
  have hTK : HFn K T := by rw [hTdef, hupw]; exact Hk.conv_heckeFunction hφ (SK.heckeFunction_lift hDd.hf)
  have hΨ : ∀ i ∈ I, HFn (KOs w N) i.1 := fun i hi => by
    rw [hIdef] at hi
    obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hi
    exact SK.heckeFunction_slice hφ μ.out.2
  have hGe : ∀ i ∈ I, IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (conv (KOs w N) i.1 Dd) (m.1 * (cwG ψ u.1)⁻¹)) i.2 := by
    intro i hi
    rw [hIdef] at hi
    obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hi
    have e := ext_slice J SK SP (fun g k hk => (hTK.1 k hk g).2) hu hcz' hF μ.out.2
    rw [hTs _ μ.out.2] at e
    exact e
  have uW : IsDiagFirstEntryValuation w N r (cwG ψ u.1) := isDiagFirstEntryValuation_of J hu
  have hKK : ∀ g ∈ K, g ∈ SplitProductSubgroup Sd0 (KOs w N) K := fun g hg => by rw [← hKeq]; exact hg
  have hKK' : ∀ g ∈ SplitProductSubgroup Sd0 (KOs w N) K, g ∈ K := fun g hg => by rw [← hKeq] at hg; exact hg
  have hstab : ∀ (J' : Subgroup (GLw w N)) (G' : (GLw w N → ℤ) × (GLw w N → ℤ) → GLw w N → ℤ),
      (∀ i ∈ I, ∀ a' ∈ J', ∀ g, G' i (a' * g) = G' i g ∧ G' i (g * a') = G' i g) →
      ∀ x ∈ subgroupFixedVectors J' ρV, (∑ i ∈ I, hk J' ρV (G' i) * aO i) x ∈ subgroupFixedVectors J' ρV := by
    intro J' G' hG' x hx
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i hi => by
      rw [Module.End.mul_apply]; exact hk_mem_fixK_of_biinvariant (hG' i hi) (fix_of_comm (ha i hi) hx)
  have hLHS : trOn (P ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt (UnitarySimilitudeGroupType B C))) (hk (LineStabiliser K ψ) (rt (UnitarySimilitudeGroupType B C)) F) =
      trOn (subgroupFixedVectors (KPw w N) ρV) (∑ i ∈ I, hk (KPw w N) ρV i.2 * aO i) := by
    have hFK : HFn (SplitProductSubgroup Sd0 (KPw w N) K) F := hKP ▸ hF.hF
    rw [hKP, ← map_fixedVectors_kernelLevel Sd0 (K := K) hPs (KPw w N)]
    refine trOn_map _ (KernelLevelFixedVectors (cwG ψ) K P).injective_subtype _
      (hstab _ Prod.snd fun i hi => (hGe i hi).hF.1) fun x hx => ?_
    have hxK := (mem_fixedVectors_kernelLevel_iff Sd0 hPs x).1 hx
    have hcx : (Cc x : UnitarySimilitudeGroupType B C → ℂ) ∈ subgroupFixedVectors (SplitProductSubgroup Sd0 (KPw w N) K) (rt (UnitarySimilitudeGroupType B C)) :=
      (mem_fixedVectors_kernelLevel_iff Sd0 hPs (Cc x)).1 (fix_of_comm hCcc hx)
    have e2 := hk_Km_eq_sum_image Sd0 hPs hF'P T₀ hTF hT₀s X hX Prod.snd (fun μ _ h => rfl)
      (fun μ _ => ((Sp_Km Sd0 _ _).heckeFunction_slice hF'P μ.out.2).2) (Cc x) hcx
    rw [hCc x] at e2
    refine (hk_eq_hk_central_translate hFK hcz' hxK).trans (e2.trans ?_)
    rw [hIdef, LinearMap.sum_apply, Submodule.subtype_apply]
    congr 1
    refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun i _ => ?_
    rw [Module.End.mul_apply, haO, Module.End.mul_apply]
  have hRHS : trOn (P ⊓ subgroupFixedVectors K (rt (UnitarySimilitudeGroupType B C))) (hk K (rt (UnitarySimilitudeGroupType B C)) T * rt (UnitarySimilitudeGroupType B C) c) =
      trOn (subgroupFixedVectors (KOs w N) ρV) (∑ i ∈ I, hk (KOs w N) ρV (conv (KOs w N) i.1 Dd) * aO i) := by
    have e1 : P ⊓ subgroupFixedVectors K (rt (UnitarySimilitudeGroupType B C)) = (subgroupFixedVectors (KOs w N) ρV).map (KernelLevelFixedVectors (cwG ψ) K P).subtype := by
      have := map_fixedVectors_kernelLevel Sd0 (K := K) hPs (KOs w N)
      rw [← hKeq] at this
      exact this.symm
    rw [e1]
    refine trOn_map _ (KernelLevelFixedVectors (cwG ψ) K P).injective_subtype _
      (hstab _ (fun i => conv (KOs w N) i.1 Dd) fun i hi => (Hk.conv_heckeFunction (hΨ i hi) hDd.hf).1) fun x hx => ?_
    have hcx : (Cc x : UnitarySimilitudeGroupType B C → ℂ) ∈ subgroupFixedVectors (SplitProductSubgroup Sd0 (KOs w N) K) (rt (UnitarySimilitudeGroupType B C)) :=
      (mem_fixedVectors_kernelLevel_iff Sd0 hPs (Cc x)).1 (fix_of_comm hCcc hx)
    have hTK' : HFn (SplitProductSubgroup Sd0 (KOs w N) K) T := hKeq ▸ hTK
    have hTT : ∀ μ ∉ T₀, ∀ h, T (a h * μ.out) = 0 := fun μ hμ h => by
      rw [show T (a h * μ.out) = conv (KOs w N) (fun h => φ (a h * μ.out)) Dd h from congrFun (hTs _ μ.out.2) h]
      have : (fun h => φ (a h * μ.out)) = 0 := funext fun h => hTφ μ hμ h
      rw [this]; simp [conv]
    have e2 := hk_Km_eq_sum_image Sd0 hPs hTK' T₀ hTT hT₀s X hX (fun i => conv (KOs w N) i.1 Dd)
      (fun μ _ h => congrFun (hTs _ μ.out.2) h) (fun μ _ => (Hk.conv_heckeFunction (SK.heckeFunction_slice hφ μ.out.2) hDd.hf).2) (Cc x) hcx
    rw [← hKeq, hCc x] at e2
    rw [Submodule.subtype_apply, Module.End.mul_apply]
    refine e2.trans ?_
    rw [hIdef, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun i _ => ?_
    rw [Module.End.mul_apply, haO, Module.End.mul_apply]
  have hY0 : P ⊓ subgroupFixedVectors K (rt (UnitarySimilitudeGroupType B C)) = ⊥ → subgroupFixedVectors (KOs w N) ρV = ⊥ := fun h0 => eq_bot_iff.2 fun x hx => by
    have : (x : UnitarySimilitudeGroupType B C → ℂ) ∈ P ⊓ subgroupFixedVectors K (rt (UnitarySimilitudeGroupType B C)) :=
      ⟨x.2.1, Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 ((mem_fixedVectors_kernelLevel_iff Sd0 hPs x).1 hx) g (hKK g hg)⟩
    rw [h0, Submodule.mem_bot] at this
    exact (Submodule.mem_bot ℂ).2 (Subtype.ext this)
  have hNS : P ⊓ subgroupFixedVectors K (rt (UnitarySimilitudeGroupType B C)) = ⊥ →
      trOn (P ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt (UnitarySimilitudeGroupType B C))) (hk (LineStabiliser K ψ) (rt (UnitarySimilitudeGroupType B C)) F) = 0 := fun h0 => by
    rw [hLHS]
    exact trace_sum_heckeAction_eq_zero_of_nonspherical h3 hA (hY0 h0) hDd hr uW I Prod.fst Prod.snd aO hΨ hGe ha
  rw [hTdef] at hRHS
  refine ⟨hNS, fun a' y α hI' hyP hy0 hE => ?_⟩
  have ha' : a' = a := MonoidHom.ext fun g => LocalHeckeLift.isLocalAtPlace_ext ψ (hI' g).1 (hI g).1 (by rw [(hI' g).2, (hI g).2])
  rw [ha'] at hE
  by_cases h0 : P ⊓ subgroupFixedVectors K (rt (UnitarySimilitudeGroupType B C)) = ⊥
  · rw [hNS h0, h0, UnitarySimilitudeShimura.D.trOn_zero' (fun x hx => by rw [(Submodule.mem_bot ℂ).1 hx, map_zero]), mul_zero]
  obtain ⟨y', hy', hy'0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨K₁, hK₁o, hyK₁⟩ := hPi.1 y hyP
  have hK'o : IsOpen (SplitProductSubgroup Sd0 (KOs w N) (K ⊓ K₁) : Set (UnitarySimilitudeGroupType B C)) := isOpen_splitProductSubgroup Sd0 hpc hac kos_open (hKo.inter hK₁o)
  have hK'c : IsCompact (SplitProductSubgroup Sd0 (KOs w N) (K ⊓ K₁) : Set (UnitarySimilitudeGroupType B C)) :=
    isCompact_splitProductSubgroup Sd0 hpc hac hKc SK kos_open le_rfl (hKo.inter hK₁o) inf_le_left
  have hK'K : SplitProductSubgroup Sd0 (KOs w N) (K ⊓ K₁) ≤ K := splitProductSubgroup_le Sd0 SK le_rfl inf_le_left
  have hyK' : y ∈ P ⊓ subgroupFixedVectors (SplitProductSubgroup Sd0 (KOs w N) (K ⊓ K₁)) (rt (UnitarySimilitudeGroupType B C)) :=
    ⟨hyP, (mem_fixedVectors_splitProductSubgroup Sd0).2 ⟨hE.1, Hk.mem_subgroupFixedVectors₂.2 fun l hl => Hk.mem_subgroupFixedVectors₂.1 hyK₁ l hl.1.2⟩⟩
  obtain ⟨t, ht, polarization_condition⟩ := eig_move hK'o hK'c (Sp_Km Sd0 _ _) hK'K hPi (hfd _ hK'o hK'c) hyK' hy0 hE hy'
  have hy'Q : y' ∈ KernelLevelFixedVectors (cwG ψ) K P := ⟨hy'.1, Hk.mem_subgroupFixedVectors₂.2 fun l hl => Hk.mem_subgroupFixedVectors₂.1 hy'.2 l hl.1⟩
  have hE' : EigV w N ρV ⟨y', hy'Q⟩ α := by
    refine ⟨(mem_fixedVectors_kernelLevel_iff Sd0 hPs _).2 (Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 hy'.2 g (hKK' g hg)), t,
      fun j hj => Subtype.ext ?_, polarization_condition⟩
    refine (coe_heckeOperator_resRep _ _ (rt_comp_mem_Qs Sd0 hPs) _ (LocalHeckeLift.heckeFunction_heckeIndicator j).2 _).trans ?_
    rw [Submodule.coe_smul]
    exact ht j hj
  have hy''0 : (⟨y', hy'Q⟩ : KernelLevelFixedVectors (cwG ψ) K P) ≠ 0 := fun e => hy'0 (congrArg Subtype.val e)
  have hgen := gen_loc ρV (orb_top Sd0 hpc hac hKo hKc SK hPi h0)
  have hsc : ∀ T', HFn (KOs w N) T' → ∃ s : ℂ, ∀ x ∈ subgroupFixedVectors (KOs w N) ρV, hk (KOs w N) ρV T' x = s • x := by
    intro T' hT'
    obtain ⟨s, hs⟩ := schur hKo hKc SK hPi (hfd K hKo hKc) hT'
    refine ⟨s, fun x hx => Subtype.ext ?_⟩
    refine (coe_heckeOperator_resRep _ _ (rt_comp_mem_Qs Sd0 hPs) _ hT'.2 _).trans ?_
    rw [Submodule.coe_smul]
    exact hs x ⟨x.2.1, Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 ((mem_fixedVectors_kernelLevel_iff Sd0 hPs x).1 hx) g (hKK g hg)⟩
  rw [hLHS, hRHS]
  exact core_S h1 h2 hA hDd hr uW I Prod.fst Prod.snd aO hΨ hGe ha hgen hsc hy''0 hE'
end ParahoricTrace₂
end UnitarySimilitudeShimura
