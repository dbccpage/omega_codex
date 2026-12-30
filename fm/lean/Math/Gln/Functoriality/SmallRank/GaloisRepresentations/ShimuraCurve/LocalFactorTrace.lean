import Gln.Functoriality.SmallRank.GaloisRepresentations.ShimuraCurve.Statements
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.Main
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.LeviDoubleCosets
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.MiddleLattice
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.ParahoricCells
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.MaximumPrinciple
import Gln.Functoriality.SmallRank.Adeles.UnitarySimilitudeGroup.LevelDecomposition
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ParahoricTrace₂ UnitarySimilitudeShimura.Cg
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation

theorem heckeFunction_comp_mul_central {Γ : Type} [Group Γ] {K' : Subgroup Γ} {F : Γ → ℤ} (hF : HFn K' F) {c : Γ}
    (hcz : c ∈ Subgroup.center Γ) : HFn K' fun g => F (c * g) := by
  have hc : ∀ g, g * c = c * g := fun g => Subgroup.mem_center_iff.1 hcz g
  refine ⟨fun x hx g => ⟨?_, ?_⟩, ?_⟩
  · show F (c * (x * g)) = F (c * g)
    rw [← mul_assoc, ← hc, mul_assoc, (hF.1 x hx _).1]
  · show F (c * (g * x)) = F (c * g)
    rw [← mul_assoc, (hF.1 x hx _).2]
  · refine (hF.2.preimage (MulAction.injective c).injOn).subset fun δ hδ => ?_
    show F (c • δ).out ≠ 0
    rw [Hk.smul_out, LocalHeckeLift.out_r (fun g x hx => (hF.1 x hx g).2)]
    exact hδ

set_option maxHeartbeats 1000000 in
theorem casselmanTraceAbstractGroup_of_lemmas : L1 → L2 → L3 → LocalFactorGroupProperty := by
  intro h1 h2 h3 Γ _ _ _ E _ _ w N _ p a S K P D φ F r u c hpc hac hKo hKc SK hPi hfd hD hφ hr uW hcz' hc1 hF hF2
  have hKeq : K = SplitProductSubgroup S (KOs w N) K := eq_splitProductSubgroup S SK
  have hPs := hPi.2.2.1
  set ρV := kernelFixedVectorsRep S K hPs
  have hA : Adm w N ρV := adm S hpc hac hKo hKc SK hPi hfd
  set F' : Γ → ℤ := fun g => F (c * g)
  have hF'P : HFn (SplitProductSubgroup S (KPw w N) K) F' := heckeFunction_comp_mul_central hF hcz'
  have hφK : HFn (SplitProductSubgroup S (KOs w N) K) φ := hKeq ▸ hφ
  obtain ⟨T1, hT1, hT1s⟩ := exists_finite_stable_slice_support (Sp_Km S _ _) (coe_mem_Km_iff S _ _) hφK.1 hφK.2
  obtain ⟨T2, hT2, hT2s⟩ := exists_finite_stable_slice_support (Sp_Km S _ _) (coe_mem_Km_iff S _ _) hF'P.1 hF'P.2
  set T₀ := T1 ∪ T2
  have hT₀s := union_st hT1s hT2s
  have hTφ : ∀ μ ∉ T₀, ∀ h, φ (a h * μ.out) = 0 := fun μ hμ => hT1 μ fun h => hμ (Finset.mem_union_left _ h)
  have hTF : ∀ μ ∉ T₀, ∀ h, F' (a h * μ.out) = 0 := fun μ hμ => hT2 μ fun h => hμ (Finset.mem_union_right _ h)
  set X := sl2 a (K.subgroupOf p.ker) φ F'
  have hX := sl2_inv (Sp_Km S _ _) (coe_mem_Km_iff S _ _) (Sp_Km S _ _) (coe_mem_Km_iff S _ _) hφK.1 hF'P.1
  obtain ⟨I, hIdef⟩ : ∃ I, I = T₀.image X := ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc : Module.End ℂ (KernelLevelFixedVectors p K P), ∀ x, (Cc x : Γ → ℂ) = rt Γ c x :=
    ⟨(rt Γ c).restrict (rightTranslate_center_mem_fixed (p := p) (K := K) hPs hcz'), fun x => rfl⟩
  have hCcc : ∀ g, Cc * ρV g = ρV g * Cc := fun g => LinearMap.ext fun f => Subtype.ext (by
    show (Cc (ρV g f) : Γ → ℂ) = rt Γ (a g) (Cc f : Γ → ℂ)
    rw [hCc, hCc]
    show rt Γ c (rt Γ (a g) f) = rt Γ (a g) (rt Γ c f)
    rw [← Module.End.mul_apply, ← map_mul, ← (Subgroup.mem_center_iff.1 hcz' (a g)), map_mul, Module.End.mul_apply])
  obtain ⟨aO, haO⟩ : ∃ aO : (GLw w N → ℤ) × (GLw w N → ℤ) → Module.End ℂ (KernelLevelFixedVectors p K P),
      ∀ i, aO i = Aop (p := p) (K := K) hPs T₀ hT₀s X hX i * Cc := ⟨_, fun i => rfl⟩
  have ha : ∀ i ∈ I, ∀ g, aO i * ρV g = ρV g * aO i := fun i _ g => by
    rw [haO, mul_assoc, hCcc, ← mul_assoc, Aop_comm S hPs T₀ hT₀s X hX i g, mul_assoc]
  obtain ⟨T, hTdef⟩ : ∃ T : Γ → ℤ, T = conv K φ (LocalHeckeLift.up p a K D) := ⟨_, rfl⟩
  have hTs : ∀ (l : Γ), p l = 1 → (fun g => T (a g * l)) = conv (KOs w N) (fun h => φ (a h * l)) D :=
    fun l hl => funext fun g => by rw [hTdef]; exact SK.conv_up_r hD.hf hφ hl g
  have hTK : HFn K T := by rw [hTdef]; exact Hk.conv_heckeFunction hφ (SK.heckeFunction_lift hD.hf)
  have hΨ : ∀ i ∈ I, HFn (KOs w N) i.1 := fun i hi => by
    rw [hIdef] at hi
    obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hi
    exact SK.heckeFunction_slice hφ μ.out.2
  have hGe : ∀ i ∈ I, IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (conv (KOs w N) i.1 D) (m.1 * u⁻¹)) i.2 := by
    intro i hi
    rw [hIdef] at hi
    obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hi
    exact hF2 _ μ.out.2
  have hKK : ∀ g ∈ K, g ∈ SplitProductSubgroup S (KOs w N) K := fun g hg => by rw [← hKeq]; exact hg
  have hKK' : ∀ g ∈ SplitProductSubgroup S (KOs w N) K, g ∈ K := fun g hg => by rw [← hKeq] at hg; exact hg
  have hstab : ∀ (J' : Subgroup (GLw w N)) (G' : (GLw w N → ℤ) × (GLw w N → ℤ) → GLw w N → ℤ),
      (∀ i ∈ I, ∀ a' ∈ J', ∀ g, G' i (a' * g) = G' i g ∧ G' i (g * a') = G' i g) →
      ∀ x ∈ subgroupFixedVectors J' ρV, (∑ i ∈ I, hk J' ρV (G' i) * aO i) x ∈ subgroupFixedVectors J' ρV := by
    intro J' G' hG' x hx
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i hi => by
      rw [Module.End.mul_apply]; exact hk_mem_fixK_of_biinvariant (hG' i hi) (fix_of_comm (ha i hi) hx)
  have hLHS : trOn (P ⊓ subgroupFixedVectors (SplitProductSubgroup S (KPw w N) K) (rt Γ)) (hk (SplitProductSubgroup S (KPw w N) K) (rt Γ) F) =
      trOn (subgroupFixedVectors (KPw w N) ρV) (∑ i ∈ I, hk (KPw w N) ρV i.2 * aO i) := by
    have hFK : HFn (SplitProductSubgroup S (KPw w N) K) F := hF
    rw [← map_fixedVectors_kernelLevel S (K := K) hPs (KPw w N)]
    refine trOn_map _ (KernelLevelFixedVectors p K P).injective_subtype _
      (hstab _ Prod.snd fun i hi => (hGe i hi).hF.1) fun x hx => ?_
    have hxK := (mem_fixedVectors_kernelLevel_iff S hPs x).1 hx
    have hcx : (Cc x : Γ → ℂ) ∈ subgroupFixedVectors (SplitProductSubgroup S (KPw w N) K) (rt Γ) :=
      (mem_fixedVectors_kernelLevel_iff S hPs (Cc x)).1 (fix_of_comm hCcc hx)
    have e2 := hk_Km_eq_sum_image S hPs hF'P T₀ hTF hT₀s X hX Prod.snd (fun μ _ h => rfl)
      (fun μ _ => ((Sp_Km S _ _).heckeFunction_slice hF'P μ.out.2).2) (Cc x) hcx
    rw [hCc x] at e2
    refine (hk_eq_hk_central_translate hFK hcz' hxK).trans (e2.trans ?_)
    rw [hIdef, LinearMap.sum_apply, Submodule.subtype_apply]
    congr 1
    refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun i _ => ?_
    rw [Module.End.mul_apply, haO, Module.End.mul_apply]
  have hRHS : trOn (P ⊓ subgroupFixedVectors K (rt Γ)) (hk K (rt Γ) T * rt Γ c) =
      trOn (subgroupFixedVectors (KOs w N) ρV) (∑ i ∈ I, hk (KOs w N) ρV (conv (KOs w N) i.1 D) * aO i) := by
    have e1 : P ⊓ subgroupFixedVectors K (rt Γ) = (subgroupFixedVectors (KOs w N) ρV).map (KernelLevelFixedVectors p K P).subtype := by
      have := map_fixedVectors_kernelLevel S (K := K) hPs (KOs w N)
      rw [← hKeq] at this
      exact this.symm
    rw [e1]
    refine trOn_map _ (KernelLevelFixedVectors p K P).injective_subtype _
      (hstab _ (fun i => conv (KOs w N) i.1 D) fun i hi => (Hk.conv_heckeFunction (hΨ i hi) hD.hf).1) fun x hx => ?_
    have hcx : (Cc x : Γ → ℂ) ∈ subgroupFixedVectors (SplitProductSubgroup S (KOs w N) K) (rt Γ) :=
      (mem_fixedVectors_kernelLevel_iff S hPs (Cc x)).1 (fix_of_comm hCcc hx)
    have hTK' : HFn (SplitProductSubgroup S (KOs w N) K) T := hKeq ▸ hTK
    have hTT : ∀ μ ∉ T₀, ∀ h, T (a h * μ.out) = 0 := fun μ hμ h => by
      rw [show T (a h * μ.out) = conv (KOs w N) (fun h => φ (a h * μ.out)) D h from congrFun (hTs _ μ.out.2) h]
      have : (fun h => φ (a h * μ.out)) = 0 := funext fun h => hTφ μ hμ h
      rw [this]; simp [conv]
    have e2 := hk_Km_eq_sum_image S hPs hTK' T₀ hTT hT₀s X hX (fun i => conv (KOs w N) i.1 D)
      (fun μ _ h => congrFun (hTs _ μ.out.2) h) (fun μ _ => (Hk.conv_heckeFunction (SK.heckeFunction_slice hφ μ.out.2) hD.hf).2) (Cc x) hcx
    rw [← hKeq, hCc x] at e2
    rw [Submodule.subtype_apply, Module.End.mul_apply]
    refine e2.trans ?_
    rw [hIdef, LinearMap.sum_apply]
    congr 1
    refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun i _ => ?_
    rw [Module.End.mul_apply, haO, Module.End.mul_apply]
  have hY0 : P ⊓ subgroupFixedVectors K (rt Γ) = ⊥ → subgroupFixedVectors (KOs w N) ρV = ⊥ := fun h0 => eq_bot_iff.2 fun x hx => by
    have : (x : Γ → ℂ) ∈ P ⊓ subgroupFixedVectors K (rt Γ) :=
      ⟨x.2.1, Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 ((mem_fixedVectors_kernelLevel_iff S hPs x).1 hx) g (hKK g hg)⟩
    rw [h0, Submodule.mem_bot] at this
    exact (Submodule.mem_bot ℂ).2 (Subtype.ext this)
  have hNS : P ⊓ subgroupFixedVectors K (rt Γ) = ⊥ →
      trOn (P ⊓ subgroupFixedVectors (SplitProductSubgroup S (KPw w N) K) (rt Γ)) (hk (SplitProductSubgroup S (KPw w N) K) (rt Γ) F) = 0 := fun h0 => by
    rw [hLHS]
    exact trace_sum_heckeAction_eq_zero_of_nonspherical h3 hA (hY0 h0) hD hr uW I Prod.fst Prod.snd aO hΨ hGe ha
  rw [hTdef] at hRHS
  refine ⟨hNS, fun y α hyP hy0 hE => ?_⟩
  by_cases h0 : P ⊓ subgroupFixedVectors K (rt Γ) = ⊥
  · rw [hNS h0, h0, UnitarySimilitudeShimura.D.trOn_zero' (fun x hx => by rw [(Submodule.mem_bot ℂ).1 hx, map_zero]), mul_zero]
  obtain ⟨y', hy', hy'0⟩ := (Submodule.ne_bot_iff _).1 h0
  obtain ⟨K₁, hK₁o, hyK₁⟩ := hPi.1 y hyP
  have hK'o : IsOpen (SplitProductSubgroup S (KOs w N) (K ⊓ K₁) : Set Γ) := isOpen_splitProductSubgroup S hpc hac kos_open (hKo.inter hK₁o)
  have hK'c : IsCompact (SplitProductSubgroup S (KOs w N) (K ⊓ K₁) : Set Γ) :=
    isCompact_splitProductSubgroup S hpc hac hKc SK kos_open le_rfl (hKo.inter hK₁o) inf_le_left
  have hK'K : SplitProductSubgroup S (KOs w N) (K ⊓ K₁) ≤ K := splitProductSubgroup_le S SK le_rfl inf_le_left
  have hyK' : y ∈ P ⊓ subgroupFixedVectors (SplitProductSubgroup S (KOs w N) (K ⊓ K₁)) (rt Γ) :=
    ⟨hyP, (mem_fixedVectors_splitProductSubgroup S).2 ⟨hE.1, Hk.mem_subgroupFixedVectors₂.2 fun l hl => Hk.mem_subgroupFixedVectors₂.1 hyK₁ l hl.1.2⟩⟩
  obtain ⟨t, ht, polarization_condition⟩ := eig_move hK'o hK'c (Sp_Km S _ _) hK'K hPi (hfd _ hK'o hK'c) hyK' hy0 hE hy'
  have hy'Q : y' ∈ KernelLevelFixedVectors p K P := ⟨hy'.1, Hk.mem_subgroupFixedVectors₂.2 fun l hl => Hk.mem_subgroupFixedVectors₂.1 hy'.2 l hl.1⟩
  have hE' : EigV w N ρV ⟨y', hy'Q⟩ α := by
    refine ⟨(mem_fixedVectors_kernelLevel_iff S hPs _).2 (Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 hy'.2 g (hKK' g hg)), t,
      fun j hj => Subtype.ext ?_, polarization_condition⟩
    refine (coe_heckeOperator_resRep _ _ (rt_comp_mem_Qs S hPs) _ (LocalHeckeLift.heckeFunction_heckeIndicator j).2 _).trans ?_
    rw [Submodule.coe_smul]
    exact ht j hj
  have hy''0 : (⟨y', hy'Q⟩ : KernelLevelFixedVectors p K P) ≠ 0 := fun e => hy'0 (congrArg Subtype.val e)
  have hgen := gen_loc ρV (orb_top S hpc hac hKo hKc SK hPi h0)
  have hsc : ∀ T', HFn (KOs w N) T' → ∃ s : ℂ, ∀ x ∈ subgroupFixedVectors (KOs w N) ρV, hk (KOs w N) ρV T' x = s • x := by
    intro T' hT'
    obtain ⟨s, hs⟩ := schur hKo hKc SK hPi (hfd K hKo hKc) hT'
    refine ⟨s, fun x hx => Subtype.ext ?_⟩
    refine (coe_heckeOperator_resRep _ _ (rt_comp_mem_Qs S hPs) _ hT'.2 _).trans ?_
    rw [Submodule.coe_smul]
    exact hs x ⟨x.2.1, Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 ((mem_fixedVectors_kernelLevel_iff S hPs x).1 hx) g (hKK g hg)⟩
  rw [hLHS, hRHS]
  exact core_S h1 h2 hA hD hr uW I Prod.fst Prod.snd aO hΨ hGe ha hgen hsc hy''0 hE'

theorem cnA : LocalFactorGroupProperty := casselmanTraceAbstractGroup_of_lemmas l1 l2' (l3' l1)
end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ParahoricTrace₂ UnitarySimilitudeShimura.Cg
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation

def tn {H A : Type} (φ : H → ℤ) (ψ : A → ℤ) (g : H × A) : ℤ := φ g.1 * ψ g.2

section prod
variable {H A : Type} [Group H] [Group A] {K₁ : Subgroup H} {K₂ : Subgroup A}

def pj (K₁ : Subgroup H) (K₂ : Subgroup A) (d : (H ⧸ K₁) × (A ⧸ K₂)) : (H × A) ⧸ (K₁.prod K₂) :=
  ((d.1.out, d.2.out) : H × A)

theorem prodCosetMap_injective : Function.Injective (pj K₁ K₂) := fun d e h => by
  have h' := QuotientGroup.eq.1 h
  rw [Subgroup.mem_prod] at h'
  refine Prod.ext ?_ ?_
  · rw [← QuotientGroup.out_eq' d.1, ← QuotientGroup.out_eq' e.1]
    exact QuotientGroup.eq.2 h'.1
  · rw [← QuotientGroup.out_eq' d.2, ← QuotientGroup.out_eq' e.2]
    exact QuotientGroup.eq.2 h'.2

theorem prodCosetMap_mk_out (δ : (H × A) ⧸ (K₁.prod K₂)) :
    pj K₁ K₂ (((δ.out.1 : H) : H ⧸ K₁), ((δ.out.2 : A) : A ⧸ K₂)) = δ := by
  obtain ⟨k₁, h₁, e₁⟩ := UnitarySimilitudeShimura.CC.out_mk (K := K₁) δ.out.1
  obtain ⟨k₂, h₂, e₂⟩ := UnitarySimilitudeShimura.CC.out_mk (K := K₂) δ.out.2
  show (((Quotient.out ((δ.out.1 : H) : H ⧸ K₁), Quotient.out ((δ.out.2 : A) : A ⧸ K₂)) : H × A) : (H × A) ⧸ _) = δ
  erw [e₁, e₂]
  rw [← QuotientGroup.out_eq' δ]
  refine QuotientGroup.eq.2 ?_
  rw [QuotientGroup.out_eq', Subgroup.mem_prod]
  simpa [mul_assoc] using And.intro (inv_mem h₁) (inv_mem h₂)

theorem tensorFunction_biinvariant {φ : H → ℤ} {ψ : A → ℤ} (hφ : HFn K₁ φ) (hψ : HFn K₂ ψ) (k : H × A) (hk : k ∈ K₁.prod K₂) (g : H × A) :
    tn φ ψ (k * g) = tn φ ψ g ∧ tn φ ψ (g * k) = tn φ ψ g := by
  rw [Subgroup.mem_prod] at hk
  exact ⟨by simp only [tn, Prod.fst_mul, Prod.snd_mul, (hφ.1 _ hk.1 _).1, (hψ.1 _ hk.2 _).1],
    by simp only [tn, Prod.fst_mul, Prod.snd_mul, (hφ.1 _ hk.1 _).2, (hψ.1 _ hk.2 _).2]⟩

theorem mem_image_prod_support_of_tensorFunction_ne_zero {φ : H → ℤ} {ψ : A → ℤ} (hφ : HFn K₁ φ) (hψ : HFn K₂ ψ) (δ : (H × A) ⧸ (K₁.prod K₂))
    (h : tn φ ψ δ.out ≠ 0) : δ ∈ (Hk.sup hφ ×ˢ Hk.sup hψ).image (pj K₁ K₂) := by
  have h1 : φ δ.out.1 ≠ 0 := fun e => h (by simp [tn, e])
  have h2 : ψ δ.out.2 ≠ 0 := fun e => h (by simp [tn, e])
  refine Finset.mem_image.2 ⟨_, Finset.mem_product.2 ⟨(Hk.mem_sup hφ).2 ?_, (Hk.mem_sup hψ).2 ?_⟩, prodCosetMap_mk_out δ⟩
  · rwa [show φ _ = φ δ.out.1 from LocalHeckeLift.out_r (fun g k hk => (hφ.1 k hk g).2) δ.out.1]
  · rwa [show ψ _ = ψ δ.out.2 from LocalHeckeLift.out_r (fun g k hk => (hψ.1 k hk g).2) δ.out.2]

theorem hfn_prod_tn {φ : H → ℤ} {ψ : A → ℤ} (hφ : HFn K₁ φ) (hψ : HFn K₂ ψ) : HFn (K₁.prod K₂) (tn φ ψ) :=
  ⟨tensorFunction_biinvariant hφ hψ, Set.Finite.subset (Finset.finite_toSet _) fun δ h => mem_image_prod_support_of_tensorFunction_ne_zero hφ hψ δ h⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem hk_prod_tn_apply (ρ : H × A →* Module.End ℂ V) {φ : H → ℤ} {ψ : A → ℤ} (hφ : HFn K₁ φ) (hψ : HFn K₂ ψ) {x : V}
    (hx : x ∈ subgroupFixedVectors (K₁.prod K₂) ρ) :
    hk (K₁.prod K₂) ρ (tn φ ψ) x =
      hk K₁ (ρ.comp (MonoidHom.inl H A)) φ (hk K₂ (ρ.comp (MonoidHom.inr H A)) ψ x) := by
  have hA1 : ∀ δ ∉ Hk.sup hφ, φ δ.out = 0 := fun δ h => by by_contra h'; exact h ((Hk.mem_sup hφ).2 h')
  have hA2 : ∀ δ ∉ Hk.sup hψ, ψ δ.out = 0 := fun δ h => by by_contra h'; exact h ((Hk.mem_sup hψ).2 h')
  rw [Hk.hk_apply_eq_sum_of_support_subset _ _ (fun δ h => by by_contra e; exact h (mem_image_prod_support_of_tensorFunction_ne_zero hφ hψ δ e)) x,
    Finset.sum_image fun _ _ _ _ e => prodCosetMap_injective e, Finset.sum_product, Hk.hk_apply_eq_sum_of_support_subset φ _ hA1, Hk.hk_apply_eq_sum_of_support_subset ψ _ hA2]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  obtain ⟨k, hk, e⟩ := UnitarySimilitudeShimura.CC.out_mk (K := K₁.prod K₂) ((d₁.out, d₂.out) : H × A)
  have e' : (pj K₁ K₂ (d₁, d₂)).out = (d₁.out, d₂.out) * k := e
  rw [e', (tensorFunction_biinvariant hφ hψ k hk _).2, Hk.fix_mul hx _ hk, map_zsmul, smul_smul]
  have : ρ ((d₁.out, d₂.out) : H × A) x = ρ ((MonoidHom.inl H A) d₁.out) (ρ ((MonoidHom.inr H A) d₂.out) x) := by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  rw [this]
  rfl

theorem hk_inr_mem_fixK_prod (ρ : H × A →* Module.End ℂ V) {ψ : A → ℤ} (hψ : HFn K₂ ψ) {x : V}
    (hx : x ∈ subgroupFixedVectors (K₁.prod K₂) ρ) : hk K₂ (ρ.comp (MonoidHom.inr H A)) ψ x ∈ subgroupFixedVectors (K₁.prod K₂) ρ := by
  have hx2 : x ∈ subgroupFixedVectors K₂ (ρ.comp (MonoidHom.inr H A)) :=
    Hk.mem_subgroupFixedVectors₂.2 fun b hb => Hk.mem_subgroupFixedVectors₂.1 hx _ (Subgroup.mem_prod.2 ⟨one_mem _, hb⟩)
  have hy := Hk.heckeOperator_mem_fixedVectors₃ hψ hx2
  refine Hk.mem_subgroupFixedVectors₂.2 fun k hk => ?_
  rw [Subgroup.mem_prod] at hk
  have e : k = MonoidHom.inr H A k.2 * MonoidHom.inl H A k.1 := by ext <;> simp
  rw [e, map_mul, Module.End.mul_apply]
  have hc := commute_hk_of_commute_rep (K := K₂) (ρ.comp (MonoidHom.inr H A)) ψ (c := ρ (MonoidHom.inl H A k.1)) fun g => by
    show _ * ρ (MonoidHom.inr H A g) = ρ (MonoidHom.inr H A g) * _
    rw [← map_mul, ← map_mul]; congr 1; ext <;> simp
  have h3 := LinearMap.congr_fun hc x
  simp only [Module.End.mul_apply] at h3
  rw [h3, Hk.mem_subgroupFixedVectors₂.1 hx (MonoidHom.inl H A k.1) (Subgroup.mem_prod.2 ⟨hk.1, one_mem _⟩)]
  exact Hk.mem_subgroupFixedVectors₂.1 hy _ hk.2
end prod

section nw
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem nw_eq_pow_add_pow (b c : ℂ) : ∀ r : ℕ, nw (b + c) (b * c) r = b ^ r + c ^ r ∧
    nw (b + c) (b * c) (r + 1) = b ^ (r + 1) + c ^ (r + 1)
  | 0 => by simp [nw]; norm_num
  | r + 1 => by
    obtain ⟨h1, h2⟩ := nw_eq_pow_add_pow b c r
    refine ⟨h2, ?_⟩
    rw [show nw (b + c) (b * c) (r + 1 + 1) = (b + c) * nw (b + c) (b * c) (r + 1) - b * c * nw (b + c) (b * c) r from rfl,
      h1, h2]
    ring

theorem nw_apply_on_subspace (S N : Module.End ℂ V) (M : Submodule ℂ V) (s n : ℂ) (hS : ∀ x ∈ M, S x = s • x)
    (hN : ∀ x ∈ M, N x = n • x) : ∀ r : ℕ, (∀ x ∈ M, nw S N r x = nw s n r • x) ∧
      ∀ x ∈ M, nw S N (r + 1) x = nw s n (r + 1) • x
  | 0 => ⟨fun x _ => by
      show (2 : Module.End ℂ V) x = (2 : ℂ) • x
      rw [two_smul, show (2 : Module.End ℂ V) = 1 + 1 from one_add_one_eq_two.symm]; rfl, hS⟩
  | r + 1 => by
    obtain ⟨h1, h2⟩ := nw_apply_on_subspace S N M s n hS hN r
    refine ⟨h2, fun x hx => ?_⟩
    show (S * nw S N (r + 1) - N * nw S N r) x = (s * nw s n (r + 1) - n * nw s n r) • x
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h1 x hx, h2 x hx, map_smul, map_smul,
      hS x hx, hN x hx, sub_smul, mul_smul, mul_smul, smul_comm s, smul_comm n]
end nw

section hkc
variable {Γ : Type} [Group Γ] {V : Type} [AddCommGroup V] [Module ℂ V]

theorem hkc_eq_sum_smul_hk {ι : Type} (I : Finset ι) (cf : ι → ℂ) (K : Subgroup Γ) (ρ : Γ →* Module.End ℂ V) (b : ι → Γ → ℤ)
    (hb : ∀ i ∈ I, HFn K (b i)) (f : Γ → ℂ) (hf : ∀ g, f g = ∑ i ∈ I, cf i * (b i g : ℂ)) :
    complexHeckeOperator K ρ f = ∑ i ∈ I, cf i • hk K ρ (b i) := by
  have h1 : ∀ i ∈ I, (Function.support fun δ : Γ ⧸ K => (cf i * (b i δ.out : ℂ)) • ρ δ.out).Finite := fun i hi =>
    (hb i hi).2.subset fun δ h e => h (by simp [show b i δ.out = 0 from e])
  unfold complexHeckeOperator
  simp_rw [hf, Finset.sum_smul]
  rw [finsum_sum_comm _ _ h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h2 : (Function.support fun δ : Γ ⧸ K => b i δ.out • ρ δ.out).Finite :=
    (hb i hi).2.subset fun δ h e => h (by simp [show b i δ.out = 0 from e])
  unfold hk
  rw [smul_finsum' _ h2]
  refine finsum_congr fun δ => ?_
  rw [mul_smul, Int.cast_smul_eq_zsmul]
end hkc

theorem cen_sc {Γ : Type} [Group Γ] [TopologicalSpace Γ] {P M : Submodule ℂ (Γ → ℂ)} (hP : UnitarySimilitudeShimura.D.IsIrreducibleSmoothSubrep Γ P) {c : Γ}
    (hc : c ∈ Subgroup.center Γ) (hMP : M ≤ P) (hM : M ≠ ⊥) [FiniteDimensional ℂ M] (hs : ∀ f ∈ M, rt Γ c f ∈ M) :
    ∃ z : ℂ, ∀ f ∈ P, rt Γ c f = z • f := by
  have : Nontrivial M := Submodule.nontrivial_iff_ne_bot.2 hM
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue ((rt Γ c).restrict hs)
  obtain ⟨y, hy⟩ := hz.exists_hasEigenvector
  have h : rt Γ c (y : Γ → ℂ) = z • (y : Γ → ℂ) := congrArg Subtype.val hy.apply_eq_smul
  have h0 : (y : Γ → ℂ) ≠ 0 := fun e => hy.2 (Subtype.ext e)
  refine ⟨z, ?_⟩
  let W : Submodule ℂ (Γ → ℂ) := P ⊓ LinearMap.ker (rt Γ c - z • 1)
  have hmem : ∀ x, x ∈ W ↔ x ∈ P ∧ rt Γ c x = z • x := fun x => by
    simp [W, Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero]
  have hinv : ∀ g, ∀ f ∈ W, rt Γ g f ∈ W := fun g f hf => by
    rw [hmem] at hf ⊢
    refine ⟨hP.2.2.1 g f hf.1, ?_⟩
    have e : rt Γ c * rt Γ g = rt Γ g * rt Γ c := by
      rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.1 hc g).symm]
    have := LinearMap.congr_fun e f
    simp only [Module.End.mul_apply] at this
    rw [this, hf.2, map_smul]
  rcases hP.2.2.2 W inf_le_left hinv with e | e
  · exfalso
    have : (y : Γ → ℂ) ∈ W := (hmem y).2 ⟨hMP y.2, h⟩
    rw [e] at this
    exact h0 ((Submodule.mem_bot ℂ).1 this)
  · intro f hf
    rw [← e] at hf
    exact ((hmem f).1 hf).2

end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ParahoricTrace₂ UnitarySimilitudeShimura.Cg
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation

section
variable {H A : Type} [Group H] [Group A] {E : Type} [Field E] [NumberField E] {w : Pl E}
  {p : H →* GLw w 2} {a : GLw w 2 →* H} {KH : Subgroup H} {K' : Subgroup A}

variable (A) in
abbrev pG (p : H →* GLw w 2) : H × A →* GLw w 2 := p.comp (MonoidHom.fst H A)
variable (A) in
abbrev aG (a : GLw w 2 →* H) : GLw w 2 →* H × A := (MonoidHom.inl H A).comp a

theorem sdG (S : IsCommutingSplitting p a) : IsCommutingSplitting (pG A p) (aG A a) :=
  ⟨fun g => by simp [S.pa], fun g δ h => by
    have h' : p δ.1 = 1 := h
    have e := (S.comm g δ.1 h').eq
    refine Prod.ext ?_ ?_
    · simpa using e
    · simp⟩

theorem spG (SK : LocalHeckeLift.Sp p a KH (KOs w 2)) : LocalHeckeLift.Sp (pG A p) (aG A a) (KH.prod K') (KOs w 2) where
  pa g := by simp [SK.pa]
  comm g δ h := by
    have h' : p δ.1 = 1 := h
    have e := (SK.comm g δ.1 h').eq
    refine Prod.ext ?_ ?_
    · simpa using e
    · simp
  aK g hg := Subgroup.mem_prod.2 ⟨SK.aK g hg, one_mem _⟩
  pK δ h := SK.pK _ (Subgroup.mem_prod.1 h).1

theorem modifiedLevel_prod (S : IsCommutingSplitting p a) (J : Subgroup (GLw w 2)) :
    SplitProductSubgroup (sdG (A := A) S) J (KH.prod K') = (SplitProductSubgroup S J KH).prod K' := by
  ext δ
  have e : rest (pG A p) (aG A a) δ = (rest p a δ.1, δ.2) :=
    Prod.ext (by simp [rest]) (by simp [rest])
  constructor
  · rintro ⟨h1, h2⟩
    rw [e, Subgroup.mem_prod] at h2
    exact Subgroup.mem_prod.2 ⟨⟨h1, h2.1⟩, h2.2⟩
  · intro h
    obtain ⟨⟨h1, h2⟩, h3⟩ := Subgroup.mem_prod.1 h
    exact ⟨h1, by rw [e]; exact Subgroup.mem_prod.2 ⟨h2, h3⟩⟩

theorem ext_zero {N : ℕ} [NeZero N] (D : GLw w N → ℤ) (u : GLw w N) :
    IsParahoricExtensionOfLeviFunction w N (fun m => ctW w N (conv (KOs w N) (fun _ => 0) D) (m.1 * u⁻¹)) fun _ => 0 := by
  have e : (fun m : Mw w N => ctW w N (conv (KOs w N) (fun _ => 0) D) (m.1 * u⁻¹)) = fun _ => 0 := by
    funext m
    simp [ctW, conv]
  rw [e]
  exact ⟨⟨fun _ _ _ => ⟨rfl, rfl⟩, by simp⟩, fun _ h => absurd rfl h, ⟨fun _ _ _ => ⟨rfl, rfl⟩, by simp⟩,
    fun _ _ => rfl, fun _ h => absurd rfl h⟩

theorem inl_cen {c : H} (hc : c ∈ Subgroup.center H) : MonoidHom.inl H A c ∈ Subgroup.center (H × A) :=
  Subgroup.mem_center_iff.2 fun g => Prod.ext (by simpa using Subgroup.mem_center_iff.1 hc g.1) (by simp)

theorem eq_scalarUniformizer_of_val_eq {ϖ : GLw w 2} (h : ϖ.val = Matrix.scalar _ (SymplecticTransfer.unif w : Ew E w)) : ϖ = HilbertGaloisRepresentation.IsRamificationPair.zu w :=
  Units.ext (by
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [HilbertGaloisRepresentation.IsRamificationPair.zu])

theorem quad_roots (q t₁ t₂ : ℂ) (t : ℕ → ℂ) (n : ℕ) (hq : (n : ℂ) = q) (h0 : t 0 = 1) (h1 : t 1 = t₁) (h2 : t 2 = t₂) :
    ∃ α : Fin 2 → ℂ, hpoly 2 n t = ∏ i, (X - C (α i)) ∧ α 0 + α 1 = t₁ ∧ α 0 * α 1 = q * t₂ := by
  have e : hpoly 2 n t = X ^ 2 + C (-t₁) * X + C (q * t₂) := by
    simp only [hpoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ← C_mul_X_pow_eq_monomial]
    simp [h0, h1, h2, hq]
  obtain ⟨α, hα⟩ := UnitarySimilitudeShimura.D.exists_roots (N := 2) (hpoly 2 n t) (by rw [e]; monicity!) (by rw [e]; compute_degree!)
  refine ⟨α, hα, ?_⟩
  rw [e, Fin.prod_univ_two] at hα
  have e0 := congrArg (eval 0) hα
  have e1 := congrArg (eval 1) hα
  simp at e0 e1
  exact ⟨by linear_combination e1 - e0, by linear_combination -e0⟩
end
section main
variable {H A : Type} [Group H] [Group A] [TopologicalSpace H] [TopologicalSpace A] [IsTopologicalGroup H]
  [IsTopologicalGroup A] {E : Type} [Field E] [NumberField E] {w : Pl E} {p : H →* GLw w 2} {a : GLw w 2 →* H}

variable (H A) in
abbrev ρL : H →* Module.End ℂ (H × A → ℂ) := (rt _).comp (MonoidHom.inl H A)
variable (H A) in
abbrev ρR : A →* Module.End ℂ (H × A → ℂ) := (rt _).comp (MonoidHom.inr H A)

variable (A) in
def Sop (a : GLw w 2 →* H) (c : H) (ϖ : GLw w 2) : Module.End ℂ (H × A → ℂ) :=
  hk (KOs w 2) ((ρL H A).comp a) (HeckeIndicator₂ w 2 1) * ρL H A (c * (a ϖ)⁻¹)
variable (A) in
def Nop (a : GLw w 2 →* H) (c : H) (ϖ : GLw w 2) : Module.End ℂ (H × A → ℂ) :=
  (qw w : ℂ) • ρL H A (c ^ 2 * (a ϖ)⁻¹)

theorem nw_apply_eq_power_sum_smul {K : Subgroup (H × A)} (hKo : IsOpen (K : Set (H × A))) (hKc : IsCompact (K : Set (H × A)))
    (SK : LocalHeckeLift.Sp (pG A p) (aG A a) K (KOs w 2)) {P : Submodule ℂ (H × A → ℂ)} (hP : UnitarySimilitudeShimura.D.IsIrreducibleSmoothSubrep (H × A) P)
    (hfd : FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K (rt (H × A)))) (hne : P ⊓ subgroupFixedVectors K (rt (H × A)) ≠ ⊥) {c : H}
    (hc : c ∈ Subgroup.center H) {ϖ : GLw w 2} (hϖ : ϖ.val = Matrix.scalar _ (SymplecticTransfer.unif w : Ew E w)) (r : ℕ) :
    ∃ (y : H × A → ℂ) (α : Fin 2 → ℂ) (z : ℂ), y ∈ P ∧ y ≠ 0 ∧ EigV w 2 ((rt _).comp (aG A a)) y α ∧
      (∀ k : ℕ, ∀ f ∈ P, rt _ (MonoidHom.inl H A (c ^ k)) f = z ^ k • f) ∧
      ∀ x ∈ P ⊓ subgroupFixedVectors K (rt (H × A)), nw (Sop A a c ϖ) (Nop A a c ϖ) r x =
        (z ^ r * ∑ i, ((qw w : ℂ) ^ (2 - 1) / α i) ^ r) • x := by
  set M := P ⊓ subgroupFixedVectors K (rt (H × A)) with hM
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨t₁, ht₁⟩ := schur hKo hKc SK hP hfd (LocalHeckeLift.heckeFunction_heckeIndicator 1)
  obtain ⟨t₂, ht₂⟩ := schur hKo hKc SK hP hfd (LocalHeckeLift.heckeFunction_heckeIndicator 2)
  have hfix : ∀ x ∈ M, x ∈ subgroupFixedVectors (KOs w 2) ((rt (H × A)).comp (aG A a)) := fun x hx =>
    Hk.mem_subgroupFixedVectors₂.2 fun g hg => Hk.mem_subgroupFixedVectors₂.1 hx.2 _ (SK.aK g hg)
  have h2 : ∀ x ∈ M, rt (H × A) (aG A a ϖ) x = t₂ • x := fun x hx => by
    rw [← ht₂ x hx, HilbertGaloisRepresentation.IsRamificationPair.hecke_T_two_eq_apply_zu (hfix x hx), eq_scalarUniformizer_of_val_eq hϖ]; rfl
  have hi : ∀ x ∈ M, x = t₂ • rt (H × A) (aG A a ϖ⁻¹) x := fun x hx => by
    rw [← map_smul, ← h2 x hx, ← Module.End.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]; rfl
  have ht0 : t₂ ≠ 0 := fun e => hy0 (by rw [hi y hy, e, zero_smul])
  have h3 : ∀ x ∈ M, rt (H × A) (aG A a ϖ⁻¹) x = t₂⁻¹ • x := fun x hx => by
    conv_rhs => rw [hi x hx]
    rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
  have hst : ∀ f ∈ M, rt (H × A) (MonoidHom.inl H A c) f ∈ M := fun f hf =>
    ⟨hP.2.2.1 _ _ hf.1, Hk.mem_subgroupFixedVectors₂.2 fun l hl => by
      rw [← Module.End.mul_apply, ← map_mul, (Subgroup.mem_center_iff.1 (inl_cen hc) l), map_mul,
        Module.End.mul_apply, Hk.mem_subgroupFixedVectors₂.1 hf.2 l hl]⟩
  have := hfd
  obtain ⟨z, hz⟩ := cen_sc hP (inl_cen hc) (M := M) inf_le_left hne hst
  have hzk : ∀ k : ℕ, ∀ f ∈ P, rt (H × A) (MonoidHom.inl H A (c ^ k)) f = z ^ k • f := by
    intro k
    induction k with
    | zero => intro f _; rw [pow_zero, map_one, map_one, pow_zero, one_smul]; rfl
    | succ k ih =>
      intro f hf
      rw [pow_succ, map_mul, map_mul, Module.End.mul_apply, hz f hf, map_smul, ih f hf, smul_smul, pow_succ, mul_comm]
  have hck : ∀ k : ℕ, ∀ x ∈ M, ρL H A (c ^ k * (a ϖ)⁻¹) x = (z ^ k * t₂⁻¹) • x := fun k x hx => by
    show rt (H × A) (MonoidHom.inl H A (c ^ k * (a ϖ)⁻¹)) x = _
    rw [map_mul, map_mul, Module.End.mul_apply, show MonoidHom.inl H A (a ϖ)⁻¹ = aG A a ϖ⁻¹ by simp [map_inv],
      h3 x hx, map_smul, hzk k x hx.1, smul_smul, mul_comm]
  have hS : ∀ x ∈ M, Sop A a c ϖ x = (t₁ * (z * t₂⁻¹)) • x := fun x hx => by
    have e := hck 1 x hx
    rw [pow_one, pow_one] at e
    show hk (KOs w 2) ((ρL H A).comp a) (HeckeIndicator₂ w 2 1) (ρL H A (c * (a ϖ)⁻¹) x) = _
    rw [e, map_smul]
    show (z * t₂⁻¹) • hk (KOs w 2) ((rt (H × A)).comp (aG A a)) (HeckeIndicator₂ w 2 1) x = _
    rw [ht₁ x hx, smul_smul, mul_comm]
  have hN : ∀ x ∈ M, Nop A a c ϖ x = ((qw w : ℂ) * (z ^ 2 * t₂⁻¹)) • x := fun x hx => by
    show (qw w : ℂ) • ρL H A (c ^ 2 * (a ϖ)⁻¹) x = _
    rw [hck 2 x hx, smul_smul]
  obtain ⟨α, hα, hs, hp⟩ := quad_roots (qw w : ℂ) t₁ t₂ (fun j => if j = 0 then 1 else if j = 1 then t₁ else t₂)
    (qw w) rfl (by simp) (by simp) (by simp)
  refine ⟨y, α, z, hy.1, hy0, ⟨hfix y hy, _, fun j hj => ?_, hα⟩, hzk, fun x hx => ?_⟩
  · interval_cases j
    · simpa using UnitarySimilitudeShimura.D.hk_Tj_zero_apply_of_fixed (hfix y hy)
    · simpa using ht₁ y hy
    · simpa using ht₂ y hy
  · have hq0 : (qw w : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (UnitarySimilitudeShimura.D.residueCard_ne_zero₆ w)
    have hm0 : α 0 * α 1 ≠ 0 := by rw [hp]; exact mul_ne_zero hq0 ht0
    have h00 : α 0 ≠ 0 := left_ne_zero_of_mul hm0
    have h01 : α 1 ≠ 0 := right_ne_zero_of_mul hm0
    have ht : t₂ = α 0 * α 1 / (qw w : ℂ) := by rw [hp]; field_simp
    have e1 : t₁ * (z * t₂⁻¹) = z * ((qw w : ℂ) / α 0) + z * ((qw w : ℂ) / α 1) := by
      rw [ht, ← hs]; field_simp; ring
    have e2 : (qw w : ℂ) * (z ^ 2 * t₂⁻¹) = z * ((qw w : ℂ) / α 0) * (z * ((qw w : ℂ) / α 1)) := by
      rw [ht]; field_simp
    rw [(nw_apply_on_subspace _ _ M _ _ hS hN r).1 x hx, e1, e2, (nw_eq_pow_add_pow _ _ r).1, Fin.sum_univ_two, mul_pow, mul_pow]
    norm_num
    rw [mul_add]

set_option maxHeartbeats 1000000 in
theorem onP (S : IsCommutingSplitting p a) (hp : Continuous p) (ha : Continuous a) {KH : Subgroup H} {K' : Subgroup A}
    (hKo : IsOpen (KH.prod K' : Set (H × A))) (hKc : IsCompact (KH.prod K' : Set (H × A)))
    (SK : LocalHeckeLift.Sp p a KH (KOs w 2)) {P : Submodule ℂ (H × A → ℂ)} (hP : UnitarySimilitudeShimura.D.IsIrreducibleSmoothSubrep (H × A) P)
    (hfd : ∀ K₁ : Subgroup (H × A), IsOpen (K₁ : Set (H × A)) → IsCompact (K₁ : Set (H × A)) →
      FiniteDimensional ℂ ↥(P ⊓ subgroupFixedVectors K₁ (rt (H × A))))
    {D : GLw w 2 → ℤ} {φ F : H → ℤ} {ψ : A → ℤ} {r : ℕ} {u ϖ : GLw w 2} {c : H} (hD : IsResultantHeckeFunction w 2 D) (hφ : HFn KH φ)
    (hψ : HFn K' ψ) (h01 : ∀ g, ψ g = 0 ∨ ψ g = 1) (hr : 0 < r) (hu : IsDiagFirstEntryValuation w 2 r u) (hc : c ∈ Subgroup.center H)
    (hc1 : p c = 1) (hϖ : ϖ.val = Matrix.scalar _ (SymplecticTransfer.unif w : Ew E w)) (hF : HFn (SplitProductSubgroup S (KPw w 2) KH) F)
    (hext : ∀ l, p l = 1 → IsParahoricExtensionOfLeviFunction w 2 (fun m => ctW w 2 (conv (KOs w 2) (fun g => φ (a g * l)) D) (m.1 * u⁻¹))
      fun h => F (c ^ r * (a h * l))) :
    (∀ x ∈ P ⊓ subgroupFixedVectors (KH.prod K') (rt _), (hk KH (ρL H A) (conv KH φ (LocalHeckeLift.up p a KH D)) * hk K' (ρR H A) ψ *
      nw (Sop A a c ϖ) (Nop A a c ϖ) r) x ∈ P ⊓ subgroupFixedVectors (KH.prod K') (rt _)) ∧
    trOn (P ⊓ subgroupFixedVectors ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt _)) (hk ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt _) (tn F ψ)) =
      trOn (P ⊓ subgroupFixedVectors (KH.prod K') (rt _)) (hk KH (ρL H A) (conv KH φ (LocalHeckeLift.up p a KH D)) * hk K' (ρR H A) ψ *
        nw (Sop A a c ϖ) (Nop A a c ϖ) r) := by
  have SG := spG (A := A) (K' := K') SK
  have hφb := hfn_prod_tn hφ hψ
  have hFb : HFn (SplitProductSubgroup (sdG S) (KPw w 2) (KH.prod K')) (tn F ψ) := by rw [modifiedLevel_prod S]; exact hfn_prod_tn hF hψ
  have hE : ∀ l, pG A p l = 1 → IsParahoricExtensionOfLeviFunction w 2 (fun m => ctW w 2 (conv (KOs w 2) (fun g => tn φ ψ (aG A a g * l)) D)
      (m.1 * u⁻¹)) fun h => tn F ψ (MonoidHom.inl H A (c ^ r) * (aG A a h * l)) := fun l hl => by
    rcases h01 l.2 with e | e
    · have e1 : (fun g => tn φ ψ (aG A a g * l)) = fun _ => 0 := funext fun g => by simp [tn, e]
      have e2 : (fun h => tn F ψ (MonoidHom.inl H A (c ^ r) * (aG A a h * l))) = fun _ => 0 :=
        funext fun g => by simp [tn, e]
      rw [e1, e2]
      exact ext_zero D u
    · have e1 : (fun g => tn φ ψ (aG A a g * l)) = fun g => φ (a g * l.1) := funext fun g => by simp [tn, e]
      have e2 : (fun h => tn F ψ (MonoidHom.inl H A (c ^ r) * (aG A a h * l))) = fun h => F (c ^ r * (a h * l.1)) :=
        funext fun g => by simp [tn, e]
      rw [e1, e2]
      exact hext l.1 hl
  have hx := cnA (H × A) E w 2 (pG A p) (aG A a) (sdG S) (KH.prod K') P D (tn φ ψ) (tn F ψ) r u
    (MonoidHom.inl H A (c ^ r)) (hp.comp continuous_fst) (ha.prodMk continuous_const) hKo hKc SG hP hfd hD hφb hr hu
    (inl_cen (pow_mem hc r)) (by simp [hc1]) hFb hE
  rw [modifiedLevel_prod S] at hx
  set M := P ⊓ subgroupFixedVectors (KH.prod K') (rt (H × A)) with hM
  by_cases h0 : M = ⊥
  · refine ⟨fun x hx' => ?_, ?_⟩
    · rw [h0] at hx' ⊢
      rw [(Submodule.mem_bot ℂ).1 hx', map_zero]
      exact Submodule.zero_mem _
    · rw [hx.1 h0, h0, UnitarySimilitudeShimura.D.trOn_zero' fun x hx => by rw [(Submodule.mem_bot ℂ).1 hx, map_zero]]
  obtain ⟨y, α, z, hyP, hy0, hE', hzk, hnw⟩ := nw_apply_eq_power_sum_smul hKo hKc SG hP (hfd _ hKo hKc) h0 hc hϖ r
  obtain ⟨d, hd⟩ := schur hKo hKc SG hP (hfd _ hKo hKc) hD.hf
  have hfG := Hk.conv_heckeFunction hφb (SG.heckeFunction_lift hD.hf)
  have hG : ∀ x ∈ M, hk (KH.prod K') (rt _) (conv (KH.prod K') (tn φ ψ) (LocalHeckeLift.up (pG A p) (aG A a) (KH.prod K') D)) x =
      d • hk KH (ρL H A) φ (hk K' (ρR H A) ψ x) := fun x hx' => by
    rw [Hk.heckeOperator_conv hφb (SG.heckeFunction_lift hD.hf) hx'.2, SG.heckeOperator_lift_eq hD.hf hx'.2, hd x hx', map_smul, hk_prod_tn_apply _ hφ hψ hx'.2]
  have hT1 : ∀ x ∈ M, hk KH (ρL H A) (conv KH φ (LocalHeckeLift.up p a KH D)) (hk K' (ρR H A) ψ x) =
      d • hk KH (ρL H A) φ (hk K' (ρR H A) ψ x) := fun x hx' => by
    have hy : hk K' (ρR H A) ψ x ∈ M := ⟨UnitarySimilitudeShimura.D.hk_mem hψ (fun g f hf => hP.2.2.1 _ f hf) hx'.1, hk_inr_mem_fixK_prod _ hψ hx'.2⟩
    have hyH : hk K' (ρR H A) ψ x ∈ subgroupFixedVectors KH (ρL H A) :=
      Hk.mem_subgroupFixedVectors₂.2 fun k hk => Hk.mem_subgroupFixedVectors₂.1 hy.2 _ (Subgroup.mem_prod.2 ⟨hk, one_mem _⟩)
    rw [Hk.heckeOperator_conv hφ (SK.heckeFunction_lift hD.hf) hyH, SK.heckeOperator_lift_eq hD.hf hyH,
      show hk (KOs w 2) ((ρL H A).comp a) D _ = d • _ from hd _ hy, map_smul]
  have hGst : ∀ x ∈ M, hk (KH.prod K') (rt _) (conv (KH.prod K') (tn φ ψ)
      (LocalHeckeLift.up (pG A p) (aG A a) (KH.prod K') D)) x ∈ M := fun x hx' =>
    ⟨UnitarySimilitudeShimura.D.hk_mem hfG hP.2.2.1 hx'.1, Hk.heckeOperator_mem_fixedVectors₃ hfG hx'.2⟩
  have hTx : ∀ x ∈ M, (hk KH (ρL H A) (conv KH φ (LocalHeckeLift.up p a KH D)) * hk K' (ρR H A) ψ *
      nw (Sop A a c ϖ) (Nop A a c ϖ) r) x = ((z ^ r * ∑ i, ((qw w : ℂ) ^ (2 - 1) / α i) ^ r) •
        hk (KH.prod K') (rt _) (conv (KH.prod K') (tn φ ψ) (LocalHeckeLift.up (pG A p) (aG A a) (KH.prod K') D))) x :=
    fun x hx' => by
    show hk KH (ρL H A) (conv KH φ (LocalHeckeLift.up p a KH D)) (hk K' (ρR H A) ψ (nw (Sop A a c ϖ) (Nop A a c ϖ) r x)) = _
    rw [hnw x hx', map_smul, map_smul, hT1 x hx', LinearMap.smul_apply, hG x hx']
  refine ⟨fun x hx' => by rw [hTx x hx']; exact M.smul_mem _ (hGst x hx'), ?_⟩
  rw [hx.2 y α hyP hy0 hE', UnitarySimilitudeShimura.D.trOn_mul_scalar hGst (fun x hx' => hzk r x hx'.1), trOn_congr hTx, trOn_smul hGst]
  ring
end main

end HilbertGaloisRepresentation
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial
open UnitarySimilitudeShimura UnitarySimilitudeShimura.ParahoricTrace₂ UnitarySimilitudeShimura.Cg
set_option linter.unusedSectionVars false
noncomputable section
namespace HilbertGaloisRepresentation

theorem trOn_fs {V ι : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} (I : Finset ι) (cf : ι → ℂ)
    (f : ι → Module.End ℂ V) (h : ∀ i ∈ I, ∀ x ∈ U, f i x ∈ U) :
    trOn U (∑ i ∈ I, cf i • f i) = ∑ i ∈ I, cf i * trOn U (f i) := by
  rw [trOn_finset_sum _ _ fun i hi x hx => U.smul_mem _ (h i hi x hx)]
  exact Finset.sum_congr rfl fun i hi => trOn_smul (h i hi) _

theorem lvl {A : Type} [Group A] {K' : Subgroup A} {f' : A → ℂ} (hf' : IsComplexHeckeFunction K' f') :
    ∃ (I : Finset ℂ) (ps : ℂ → A → ℤ), (∀ v ∈ I, HFn K' (ps v)) ∧ (∀ v g, ps v g = 0 ∨ ps v g = 1) ∧
      ∀ g, f' g = ∑ v ∈ I, v * (ps v g : ℂ) := by
  refine ⟨hf'.2.toFinset.image fun δ => f' δ.out, fun v g => if f' g = v then 1 else 0, fun v hv => ?_,
    fun v g => ?_, fun g => ?_⟩
  · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨fun k hk g => ?_, hf'.2.subset fun ε hε e => ?_⟩
    · simp only [(hf'.1 k hk g).1, (hf'.1 k hk g).2, and_self]
    · have h1 : f' ε.out = f' δ.out := by
        by_contra h
        exact hε (if_neg h)
      exact (hf'.2.mem_toFinset.1 hδ) (h1.symm.trans e)
  · by_cases h : f' g = v <;> simp [h]
  · have hI0 : ∀ v ∈ hf'.2.toFinset.image (fun δ => f' δ.out), v ≠ 0 := fun v hv => by
      obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.1 hv
      exact hf'.2.mem_toFinset.1 hδ
    by_cases h0 : f' g = 0
    · rw [h0]
      refine (Finset.sum_eq_zero fun v hv => ?_).symm
      beta_reduce
      rw [if_neg fun e : f' g = v => hI0 v hv (by rw [← e, h0])]
      simp
    · have hm : f' g ∈ hf'.2.toFinset.image (fun δ => f' δ.out) := by
        have e := LocalHeckeLift.out_r (K := K') (G := f') (fun g k hk => (hf'.1 k hk g).2) g
        exact Finset.mem_image.2 ⟨(g : A ⧸ K'), hf'.2.mem_toFinset.2 (by
          show f' (g : A ⧸ K').out ≠ 0
          rwa [e]), e⟩
      rw [Finset.sum_eq_single_of_mem _ hm fun v _ hv => by
        beta_reduce
        rw [if_neg fun e : f' g = v => hv e.symm]
        simp]
      simp

set_option maxHeartbeats 1000000 in
theorem cnB : ParahoricSphericalComparison := by
  intro H A' _ _ _ _ _ _ Δ' E _ _ w p a S KH K' D φ F f' r u ϖ c hp ha hKHo hKHc hK'o hK'c SK hfin hD hφ hf' hr hu hcz
    hc1 hϖ hF hext ρ
  have hKo : IsOpen (KH.prod K' : Set (H × A')) := by rw [Subgroup.coe_prod]; exact hKHo.prod hK'o
  have hKc : IsCompact (KH.prod K' : Set (H × A')) := by rw [Subgroup.coe_prod]; exact hKHc.prod hK'c
  have hLo : IsOpen ((SplitProductSubgroup S (KPw w 2) KH).prod K' : Set (H × A')) := by
    rw [Subgroup.coe_prod]; exact (isOpen_splitProductSubgroup S hp ha UnitarySimilitudeShimura.Cg.parahoric_open hKHo).prod hK'o
  have hLc : IsCompact ((SplitProductSubgroup S (KPw w 2) KH).prod K' : Set (H × A')) := by
    rw [Subgroup.coe_prod]; exact (isCompact_splitProductSubgroup S hp ha hKHc SK UnitarySimilitudeShimura.Cg.parahoric_open ParahoricTrace₂.localParahoric_le_integral hKHo le_rfl).prod hK'c
  have hle : (SplitProductSubgroup S (KPw w 2) KH).prod K' ≤ KH.prod K' := Subgroup.prod_mono (splitProductSubgroup_le S SK ParahoricTrace₂.localParahoric_le_integral le_rfl) le_rfl
  obtain ⟨n, Pj, hC, hind, hAL, hAK⟩ := UnitarySimilitudeShimura.AdelicSimilitudeGroup.dec_top (Δ := Δ') (fun L ho hc => (hfin L ho hc).f1)
    (fun L ho hc => (hfin L ho hc).f2) hKo hKc hle hLo
  have hPi : ∀ j, UnitarySimilitudeShimura.D.IsIrreducibleSmoothSubrep (H × A') (Pj j) := fun j =>
    ⟨fun f hf => let ⟨K₁, h1, h2⟩ := (hC j).1 f hf; ⟨K₁, h1.1, h2.1⟩, (hC j).2.1, (hC j).2.2.1, (hC j).2.2.2⟩
  have hPl : ∀ j, ∀ f ∈ Pj j, ∀ γ ∈ Δ', ∀ x, f (γ * x) = f x := fun j f hf =>
    let ⟨_, _, h2⟩ := (hC j).1 f hf; h2.2
  have hfd : ∀ j, ∀ K₁ : Subgroup (H × A'), IsOpen (K₁ : Set (H × A')) → IsCompact (K₁ : Set (H × A')) →
      FiniteDimensional ℂ ↥(Pj j ⊓ subgroupFixedVectors K₁ (rt (H × A'))) := fun j K₁ ho hc =>
    let ⟨X, hX⟩ := (hfin K₁ ho hc).f1; fd_of (hPl j) X hX
  obtain ⟨I, ps, hps, h01, hdec⟩ := lvl hf'
  have e1 : complexHeckeOperator ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt _) (fun g => (F g.1 : ℂ) * f' g.2) =
      ∑ v ∈ I, v • hk ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt _) (tn F (ps v)) :=
    hkc_eq_sum_smul_hk I (fun v => v) _ _ _ (fun v hv => hfn_prod_tn hF (hps v hv)) _ fun g => by
      rw [hdec g.2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [tn]
      push_cast
      ring
  have e2 : complexHeckeOperator K' (ρR H A') f' = ∑ v ∈ I, v • hk K' (ρR H A') (ps v) :=
    hkc_eq_sum_smul_hk I (fun v => v) _ _ _ hps _ hdec
  have e3 : hk KH (ρL H A') (conv KH φ (LocalHeckeLift.up p a KH D)) * complexHeckeOperator K' (ρR H A') f' * nw (Sop A' a c ϖ) (Nop A' a c ϖ) r =
      ∑ v ∈ I, v • (hk KH (ρL H A') (conv KH φ (LocalHeckeLift.up p a KH D)) * hk K' (ρR H A') (ps v) *
        nw (Sop A' a c ϖ) (Nop A' a c ϖ) r) := by
    rw [e2, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by rw [mul_smul_comm, smul_mul_assoc]
  have hO := fun j v (hv : v ∈ I) => onP S hp ha hKo hKc SK (hPi j) (hfd j) hD hφ (hps v hv) (h01 v) hr hu hcz hc1 hϖ
    hF hext
  have : ∀ j, FiniteDimensional ℂ ↥(Pj j ⊓ subgroupFixedVectors ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt (H × A'))) := fun j =>
    hfd j _ hLo hLc
  have : ∀ j, FiniteDimensional ℂ ↥(Pj j ⊓ subgroupFixedVectors (KH.prod K') (rt (H × A'))) := fun j => hfd j _ hKo hKc
  have hLst : ∀ j, ∀ v ∈ I, ∀ x ∈ Pj j ⊓ subgroupFixedVectors ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt (H × A')),
      hk ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt _) (tn F (ps v)) x ∈
        Pj j ⊓ subgroupFixedVectors ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt (H × A')) := fun j v hv x hx =>
    ⟨UnitarySimilitudeShimura.D.hk_mem (hfn_prod_tn hF (hps v hv)) (hPi j).2.2.1 hx.1, Hk.heckeOperator_mem_fixedVectors₃ (hfn_prod_tn hF (hps v hv)) hx.2⟩
  show trOn (DoubleCosetFunctions ((SplitProductSubgroup S (KPw w 2) KH).prod K') Δ') (complexHeckeOperator ((SplitProductSubgroup S (KPw w 2) KH).prod K') (rt _)
      fun g => (F g.1 : ℂ) * f' g.2) = trOn (DoubleCosetFunctions (KH.prod K') Δ') (hk KH (ρL H A') (conv KH φ (LocalHeckeLift.up p a KH D)) *
        complexHeckeOperator K' (ρR H A') f' * nw (Sop A' a c ϖ) (Nop A' a c ϖ) r)
  rw [hAL, hAK, e1, e3, UnitarySimilitudeShimura.D.trOn_iSup _ (hind.mono fun j => inf_le_left) fun j x hx => ?_,
    UnitarySimilitudeShimura.D.trOn_iSup _ (hind.mono fun j => inf_le_left) fun j x hx => ?_]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [trOn_fs _ _ _ (hLst j), trOn_fs _ _ _ fun v hv => (hO j v hv).1]
    exact Finset.sum_congr rfl fun v hv => by rw [(hO j v hv).2]
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ ((hO j v hv).1 x hx)
  · rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun v hv => Submodule.smul_mem _ _ (hLst j v hv x hx)

end HilbertGaloisRepresentation
end
end
