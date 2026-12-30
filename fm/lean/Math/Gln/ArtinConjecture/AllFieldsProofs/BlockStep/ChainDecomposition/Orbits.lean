import Gln.ArtinConjecture.AllFields.Chains.Orbits
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.CoefficientDirectSum
open ArtinAllFields.Ch Function
variable {R Γ I A V : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V] {Φ : Sys R Γ I A}

def Cls (Φ : Sys R Γ I A) (Z₀ : List I → Submodule R A) : Submodule R Φ.Ch :=
  .span R {x | ∃ s, ∃ a ∈ Φ.sub s, a ∈ Z₀ s ∧ Φ.of s a = x}

abbrev OrbitRepresentativeSimplex (T : Set (List I)) (n : ℤ) : Type := {s : List I // s ∈ T ∧ (s.length : ℤ) = n + 1}

theorem exists_omega (v : Φ.Valid) {T : Set (List I)} (ne : [] ∉ T) (hT : ∀ s, s ≠ [] → ∃! γ, List.map (Φ.act γ) s ∈ T) (n : ℤ)
    (Z₀ : List I → Submodule R A) (act : ∀ γ s, ∀ a ∈ Z₀ s, Φ.ρ γ a ∈ Z₀ (s.map (Φ.act γ)))
    (J : OrbitRepresentativeSimplex T n → Type) (θ : ∀ s, (J s →₀ V) →ₗ[R] A) (mem : ∀ s w, θ s w ∈ Φ.sub s.1 ∧ θ s w ∈ Z₀ s.1)
    (inj : ∀ s w, θ s w ∈ Φ.null s.1 → w = 0)
    (surj : ∀ s, ∀ a ∈ Φ.sub s.1, a ∈ Z₀ s.1 → ∃ w, a - θ s w ∈ Φ.null s.1) :
    ∃ Ω : ((Σ s, J s) →₀ V) →ₗ[R] Φ.Ch, (∀ s i w, Ω (.single ⟨s, i⟩ w) = Φ.of s.1 (θ s (.single i w))) ∧
      Injective Ω ∧ ∀ x, x ∈ LinearMap.range Ω ↔ x ∈ DifferentialGrading.X n ∧ x ∈ Cls Φ Z₀ := by
  let κ (s : OrbitRepresentativeSimplex T n) : (J s →₀ V) →ₗ[R] Φ.Ch := (Φ.isCo_of.lin s.1).lm ∘ₗ (θ s).codRestrict _ fun w => (mem s w).1
  let Ω : ((Σ s, J s) →₀ V) →ₗ[R] Φ.Ch := Finsupp.lsum R fun i => κ i.1 ∘ₗ Finsupp.lsingle i.2
  have single (s i w) : Ω (.single ⟨s, i⟩ w) = Φ.of s.1 (θ s (.single i w)) := Finsupp.lsum_single ..
  have put (s) (w : J s →₀ V) : Ω (w.mapDomain (Sigma.mk s)) = Φ.of s.1 (θ s w) := by
    suffices Ω ∘ₗ Finsupp.lmapDomain V R (Sigma.mk s) = κ s from LinearMap.congr_fun this w
    refine Finsupp.lhom_ext fun i w => ?_
    rw [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, single]; rfl
  clear_value Ω
  refine ⟨Ω, single, (injective_iff_map_eq_zero Ω).2 fun z e => Finsupp.ext fun ⟨s, i⟩ => ?_, fun x => ⟨?_, fun h => ?_⟩⟩
  · have ns := ne_of_mem_of_not_mem s.2.1 ne
    obtain ⟨k, k₁, k₂⟩ := v.exists_coef ns
    let P : ((Σ s, J s) →₀ V) →ₗ[R] J s →₀ V := Finsupp.lcomapDomain (Sigma.mk s) sigma_mk_injective
    have : k ∘ₗ Ω = (Φ.null s.1).mkQ ∘ₗ θ s ∘ₗ P := by
      refine Finsupp.lhom_ext fun ⟨t, j⟩ w => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, single]
      by_cases h : t = s
      · subst h
        rw [k₁ _ (mem t _).1]
        refine congrArg _ (congrArg (θ t) ?_)
        ext a; simp [P, Finsupp.lcomapDomain, Finsupp.single_apply]
      · rw [k₂ _ _ fun γ g => h ?_, show P (.single ⟨t, j⟩ w) = 0 by ext a; simp [P, Finsupp.lcomapDomain, h], map_zero, map_zero]
        obtain rfl : γ = 1 := (hT t.1 (ne_of_mem_of_not_mem t.2.1 ne)).unique (g ▸ s.2.1) (by simpa [v.list_one] using t.2.1)
        exact Subtype.ext (by rwa [v.list_one] at g)
    have := LinearMap.congr_fun this z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, e, map_zero, eq_comm, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at this
    simpa [P, Finsupp.lcomapDomain] using DFunLike.congr_fun (inj s _ this) i
  · rintro ⟨z, rfl⟩
    induction z using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact ⟨add_mem ha.1 hb.1, add_mem ha.2 hb.2⟩
    | single i w =>
      obtain ⟨s, i⟩ := i
      rw [single]
      exact ⟨Sys.of_mem s.2.2, Submodule.subset_span ⟨_, _, (mem s _).1, (mem s _).2, rfl⟩⟩
  · let u : ℤ → R := fun i => if i = n then 1 else 0
    have e : Φ.scale u x = x := by simp [Sys.scale_apply u h.1, u]
    rw [← e]
    suffices Cls Φ Z₀ ≤ (LinearMap.range Ω).comap (Φ.scale u) from this h.2
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, a, m, m₀, rfl⟩
    by_cases ns : s = []
    · simp [ns]
    show Φ.scale u (Φ.of s a) ∈ LinearMap.range Ω
    obtain ⟨γ, t, -⟩ := hT s ns
    rw [← v.of_act γ m]
    by_cases l : (s.length : ℤ) = n + 1
    · rw [Sys.scale_apply u (Sys.of_mem (n := n) (by simp [l]))]
      obtain ⟨w, hw⟩ := surj ⟨_, t, by simp [l]⟩ _ (v.sub_act γ s a m) (act γ s a m₀)
      refine Submodule.smul_mem _ _ ⟨_, (put _ w).trans ?_⟩
      have m' := v.sub_act γ s a m
      have := (Φ.isCo_of.lin _).lm.map_sub ⟨_, m'⟩ ⟨_, (mem ⟨_, t, by simp [l]⟩ w).1⟩
      exact (sub_eq_zero.1 (this.symm.trans (Sys.of_null hw))).symm
    · rw [Sys.scale_apply u (Sys.of_mem (n := (s.length : ℤ) - 1) (by simp)), show u ((s.length : ℤ) - 1) = 0 from if_neg (by omega), zero_smul]
      exact zero_mem _

end ArtinAllFieldsProofs.CoefficientDirectSum
