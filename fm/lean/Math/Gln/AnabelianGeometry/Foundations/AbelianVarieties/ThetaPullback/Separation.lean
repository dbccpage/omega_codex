import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Defs

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section Aux

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem mem_sections_of_mem_span_of_closed (T : ThetaVarietyData K Ω) (L : IntermediateField K Ω) (n : ℕ) (A : T.M)
    (h0 : 0 ∈ T.Sec L n A) (hadd : ∀ f f', f ∈ T.Sec L n A → f' ∈ T.Sec L n A → f + f' ∈ T.Sec L n A)
    (hsm : ∀ a ∈ L, ∀ f ∈ T.Sec L n A, (a : Ω) • f ∈ T.Sec L n A) :
    ∀ f ∈ Submodule.span L (T.Sec L n A), f ∈ T.Sec L n A := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul a x _ hx =>
    exact (show (a : Ω) • x = a • x from rfl) ▸ hsm (a : Ω) a.2 x hx

theorem sum_smul_apply_intermediateField {ι : Type} [Fintype ι] (L : IntermediateField K Ω) {M : Type}
    (F : ι → M → Ω) (co : ι → L) (Y : M) :
    (∑ i, co i • F i) Y = ∑ i, (co i : Ω) * F i Y := by
  rw [Finset.sum_apply]
  rfl

end Aux

theorem thetaSectionsSeparateJacobian_holds (hS3 : S3) (hPs : ThetaFunctionFourthStatement) (hS0d : S0d) (hDv : Dv) (hC0 : C0) : ThetaSectionsSeparateJacobian := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT m hm hpm ι _ c hcov
  have hm2 : 2 ≤ m := by simp at hm; omega
  obtain ⟨hk0, -, -, -⟩ := hC0 p K k Ω hp hU
  obtain ⟨-, hfin, -⟩ := hDv p K k Ω hp hU h T hT m hpm
  letI : Fintype (T.TorsionQuotient m) := @Fintype.ofFinite _ hfin
  have hFx0 : T.IsFixedOverSubfield (k0 K k Ω) (0 : T.M) := fun τ _ => smul_zero τ
  have hn2 : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow two_ne_zero m)
  obtain ⟨hd0, hdadd, hdsm⟩ := hS0d p K k Ω hp hU h T hT (k0 K k Ω) hk0 (m ^ 2) 0 hn2 hFx0
  have hsub := mem_sections_of_mem_span_of_closed T (k0 K k Ω) (m ^ 2) 0 hd0 hdadd hdsm
  have hS3' : ∀ b : T.TorsionQuotient m → T.M,
      (∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x) →
      (∀ x, T.IsFixedOverSubfield (k0 K k Ω) (b x)) →
      Submodule.span (k0 K k Ω) (Set.range fun x => NormalizedThetaTranslate T m (b x)) =
        Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) (m ^ 2) 0) := by
    intro b hb hbF
    have := (hS3 p K k Ω hp hU h T hT (k0 K k Ω) hk0 m 0 hm2 hpm hFx0 b hb hbF).2
    have e : (fun x => NormalizedThetaTranslate T m (b x)) =
        fun x X => T.ϑ (m • X + 0 + b x) / T.χx (m • b x) X := by
      funext x X; simp [NormalizedThetaTranslate]
    have e2 : m • (0 : T.M) = 0 := smul_zero m
    rw [e2] at this
    rw [e]; exact this
  have hcl : ∀ i, ∃ x : T.TorsionQuotient m, ∃ hb : c i ∈ T.TorsionPreimageSubgroup m,
      (QuotientAddGroup.mk (⟨c i, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x := fun i => ⟨_, (hcov.1 i).1, rfl⟩
  have hg : ∀ x : T.TorsionQuotient m, ∃ i, ∃ hb : c i ∈ T.TorsionPreimageSubgroup m,
      (QuotientAddGroup.mk (⟨c i, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x := by
    intro x
    obtain ⟨i, hi⟩ := hcov.2 (Quotient.out x : T.TorsionPreimageSubgroup m) (Quotient.out x).2
    refine ⟨i, (hcov.1 i).1, ?_⟩
    refine Eq.trans ?_ (Quotient.out_eq x)
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    simpa [neg_add_eq_sub] using hi
  choose g hgT hgE using hg
  have hbase := hS3' (fun x => c (g x)) (fun x => ⟨hgT x, hgE x⟩) (fun x => (hcov.1 _).2)
  obtain ⟨N, ψ, hψS, hψnz, hψsep⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  have hψsp : ∀ j, ∃ co : T.TorsionQuotient m → k0 K k Ω, ∀ Y, ψ j Y = ∑ x, (co x : Ω) * NormalizedThetaTranslate T m (c (g x)) Y := by
    intro j
    have hmem : ψ j ∈ Submodule.span (k0 K k Ω) (Set.range fun x => NormalizedThetaTranslate T m (c (g x))) := by
      rw [hbase]; exact Submodule.subset_span (hψS j)
    obtain ⟨co, hco⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
    refine ⟨co, fun Y => ?_⟩
    rw [← hco, sum_smul_apply_intermediateField]
  choose co hco using hψsp
  refine ⟨fun i₀ => ?_, fun X => ?_, fun X Y a hXY => ?_⟩
  ·
    set x₀ : T.TorsionQuotient m := QuotientAddGroup.mk (⟨c i₀, (hcov.1 i₀).1⟩ : T.TorsionPreimageSubgroup m) with hx₀
    let b : T.TorsionQuotient m → T.M := fun x => if x = x₀ then c i₀ else c (g x)
    have hb : ∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        refine ⟨by simp [b]; exact (hcov.1 i₀).1, ?_⟩
        simp [b]
        exact hx₀.symm
      · refine ⟨by simp [b, hx]; exact hgT x, ?_⟩
        simp only [b, hx, if_false]
        exact hgE x
    have hbF : ∀ x, T.IsFixedOverSubfield (k0 K k Ω) (b x) := by
      intro x; by_cases hx : x = x₀
      · simp [b, hx]; exact (hcov.1 i₀).2
      · simp [b, hx]; exact (hcov.1 _).2
    have hsp := hS3' b hb hbF
    have hmem : NormalizedThetaTranslate T m (b x₀) ∈ Submodule.span (k0 K k Ω) (T.Sec (k0 K k Ω) (m ^ 2) 0) := by
      rw [← hsp]; exact Submodule.subset_span ⟨x₀, rfl⟩
    have e : b x₀ = c i₀ := by simp [b]
    rw [e] at hmem
    exact hsub _ hmem
  · obtain ⟨j, hj⟩ := hψnz X
    by_contra hcon
    push Not at hcon
    apply hj
    rw [hco j X]
    exact Finset.sum_eq_zero fun x _ => by rw [hcon (g x), mul_zero]
  · refine hψsep X Y a fun j => ?_
    rw [hco j X, hco j Y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hXY (g x)]; ring

end PadicSections.G.Mv
