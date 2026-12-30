import Gln.AnabelianGeometry.Foundations.Curves.WeilDifferentials.CanonicalDegree

noncomputable section
namespace PadicSections
namespace G
open B PadicSections.K
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_extension_of_weilDifferential {g : ℤ} (hH : WeilDifferentialHypotheses k F g) (ω : Module.Dual k (RepartitionSpace k F)) (D₁ : HDiv k F)
    (hω : ω ∈ WeilDifferentialsOfDivisor D₁) (hω0 : ω ≠ 0) :
    ∃ (K0 : HDiv k F) (om : (HPlace k F → F) →ₗ[k] k),
      (∀ (a : HPlace k F → F) (ha : a ∈ RepartitionSpace k F), om a = ω ⟨a, ha⟩) ∧ FunctionFieldLFunctionRoots.WeilDifferentialData k F g K0 om := by
  have h3 := weilDifferentialDimFormula_of_hypotheses hH
  obtain ⟨K0, hK⟩ := exists_mem_weilDifferentialsOfDivisor_iff_le hH ω D₁ hω hω0
  have hs := exists_mem_riemannRochSpace_eq_repartitionDualSmul hH ω K0 hω0 hK
  have hωK : ω ∈ WeilDifferentialsOfDivisor K0 := (hK K0).2 le_rfl
  let p : Submodule k (HPlace k F → F) := (RepartitionSpace k F).restrictScalars k
  let ω' : p →ₗ[k] k :=
    { toFun := fun x => ω ⟨x.1, x.2⟩
      map_add' := fun x y => by rw [← map_add]; rfl
      map_smul' := fun c x => by rw [RingHom.id_apply, ← map_smul]; rfl }
  obtain ⟨om, hom⟩ := LinearMap.exists_extend ω'
  have hoa : ∀ (a : HPlace k F → F) (ha : a ∈ RepartitionSpace k F), om a = ω ⟨a, ha⟩ := fun a ha => by
    exact LinearMap.congr_fun hom ⟨a, ha⟩
  have hrk := finrank_weilDifferentialsOfDivisor_eq ω K0 hω0 hK hs
  have hdeg0 : HDiv.deg (0 : HDiv k F) = 0 := map_zero (degHom k F)
  refine ⟨K0, om, hoa, hH.2.2.2.2.2, ?_, hH.1, hH.2.1, ?_, ?_, ?_, ?_⟩
  · have e1 := (h3 0).2
    have e2 := (h3 K0).2
    rw [hrk, sub_zero] at e1
    rw [hrk, sub_self] at e2
    rw [hdeg0] at e1
    omega
  · intro f
    rw [hoa _ (diagonal_mem_repartitions f)]
    exact hωK _ (Or.inr ⟨f, rfl⟩)
  · intro D
    constructor
    · intro h
      apply (hK D).1
      intro a ha
      rcases ha with ha | ⟨f, hf⟩
      · rw [← hoa a.1 a.2]; exact h _ ha
      · exact hωK a (Or.inr ⟨f, hf⟩)
    · intro hle a ha
      rw [hoa a (mem_repartitions_of_mem_adeleSpace₂ ha)]
      exact (hK D).2 hle _ (Or.inl ha)
  · intro D ξ hξ
    constructor
    · rintro ⟨f, hf⟩ a ha
      have hμ : RepartitionDualSmul a ω ∈ WeilDifferentialsOfDivisor D := by
        have := weilDifferential_smul_mem.{0} k F K0 (K0 - D) a ω ha hωK
        rwa [sub_sub_cancel] at this
      rw [hoa _ ((RepartitionSpace k F).smul_mem a hξ)]
      have e : (⟨a • ξ, (RepartitionSpace k F).smul_mem a hξ⟩ : RepartitionSpace k F) = a • ⟨ξ, hξ⟩ := rfl
      rw [e, ← repartitionDualSmul_apply]
      have e2 : (⟨ξ, hξ⟩ : RepartitionSpace k F) = ⟨ξ - PrincipalRepartition k f, mem_repartitions_of_mem_adeleSpace₂ hf⟩ +
          ⟨PrincipalRepartition k f, diagonal_mem_repartitions f⟩ := Subtype.ext (by simp)
      rw [e2, map_add, hμ _ (Or.inl hf), hμ _ (Or.inr ⟨f, rfl⟩), add_zero]
    · intro h
      by_contra hno
      have hnW : (⟨ξ, hξ⟩ : RepartitionSpace k F) ∉
          (RrA D ⊔ LinearMap.range (DiagonalRepartitionMap k F)).comap (RepartitionInclusion k F) := by
        intro hm
        obtain ⟨x, hx, y, ⟨f, rfl⟩, hxy⟩ := Submodule.mem_sup.1 (Submodule.mem_comap.1 hm)
        apply hno
        refine ⟨f, ?_⟩
        have : ξ - PrincipalRepartition k f = x := by
          rw [← sub_eq_zero]
          have e : ξ = x + PrincipalRepartition k f := hxy.symm
          rw [e]; abel
        rw [this]; exact hx
      obtain ⟨μ, hμ0, hμW⟩ := Submodule.exists_le_ker_of_notMem hnW
      have hμ : μ ∈ WeilDifferentialsOfDivisor D := by
        rw [weilDifferentialsOfDivisor_eq_annihilator]
        exact fun a ha => LinearMap.mem_ker.1 (hμW (Submodule.mem_comap.2 ha))
      obtain ⟨a, ha, rfl⟩ := hs D μ hμ
      apply hμ0
      rw [repartitionDualSmul_apply]
      have e : a • (⟨ξ, hξ⟩ : RepartitionSpace k F) = ⟨a • ξ, (RepartitionSpace k F).smul_mem a hξ⟩ := rfl
      rw [e, ← hoa]
      exact h a ha
  · intro D
    have e := (h3 D).2
    rw [hrk] at e
    omega

end G
end PadicSections
