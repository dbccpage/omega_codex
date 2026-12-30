import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionExactness.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace P1

theorem inducesProfiniteTopology_of_isComplement (hs : CofinalInvariantSequence) : ∀ (K G : Type) [Group K] [Group G] (f : K →* G),
    Function.Injective f → Group.FG K → f.range.Normal →
    (∃ C : Subgroup G, f.range.IsComplement' C) → InducesProfiniteTopology K G f := by
  intro K G _ _ f hf hfg hn ⟨C, hC⟩ H _ hH
  obtain ⟨Hn, hfin, hinv, hcof⟩ := hs K hfg
  obtain ⟨n, hnH⟩ := hcof H hH
  set N := Hn n with hN
  have : N.FiniteIndex := (hfin n).1
  have hnorm : (N.map f).Normal := by
    constructor
    intro x hx g
    obtain ⟨y, hy, rfl⟩ := hx
    let ψ : K →* f.range :=
      ((MulAut.conj g).toMonoidHom.comp f).codRestrict f.range
        (fun k => hn.conj_mem _ (MonoidHom.mem_range.mpr ⟨k, rfl⟩) g)
    let φ : K →* K := (MonoidHom.ofInjective hf).symm.toMonoidHom.comp ψ
    have hφ : ∀ k, f (φ k) = g * f k * g⁻¹ := by
      intro k
      have h1 : (MonoidHom.ofInjective hf) (φ k) = ψ k := by
        simp [φ]
      have h2 := congrArg Subtype.val h1
      rw [MonoidHom.ofInjective_apply] at h2
      rw [h2]
      simp [ψ]
    refine ⟨φ y, hinv φ n ⟨y, hy, rfl⟩, ?_⟩
    exact hφ y
  let M : Subgroup G := N.map f ⊔ C
  refine ⟨M, ?_, ?_⟩
  ·
    have hle : N ≤ M.comap f := fun k hk => Subgroup.mem_sup_left ⟨k, hk, rfl⟩
    have : (M.comap f).FiniteIndex := Subgroup.finiteIndex_of_le hle
    let F : K ⧸ M.comap f → G ⧸ M := Quotient.map' f (by
      intro a b h
      rw [QuotientGroup.leftRel_apply] at h ⊢
      simpa using h)
    have hF : Function.Surjective F := by
      intro q
      induction q using QuotientGroup.induction_on with
      | H g =>
        obtain ⟨⟨⟨a, ha⟩, ⟨c, hc⟩⟩, hac⟩ := hC.2 g
        obtain ⟨k, rfl⟩ := ha
        refine ⟨(k : K ⧸ M.comap f), ?_⟩
        show ((f k : G) : G ⧸ M) = (g : G ⧸ M)
        rw [QuotientGroup.eq]
        simp only at hac
        rw [← hac]
        simpa using Subgroup.mem_sup_right hc
    have : Finite (G ⧸ M) := Finite.of_surjective F hF
    exact Subgroup.finiteIndex_of_finite_quotient
  · intro k hk
    apply hnH
    have hk' : f k ∈ N.map f ⊔ C := hk
    rw [Subgroup.mem_sup_of_normal_left] at hk'
    obtain ⟨y, ⟨m, hm, rfl⟩, c, hc, hyc⟩ := hk'
    have hcr : c ∈ f.range := ⟨m⁻¹ * k, by rw [map_mul, map_inv, ← hyc]; group⟩
    have hc1 : c = 1 := Subgroup.disjoint_def.mp hC.disjoint hcr hc
    rw [hc1, mul_one] at hyc
    rw [← hf hyc]
    exact hm

end P1
end PadicSections.GrothendieckTeichmullerTheory
