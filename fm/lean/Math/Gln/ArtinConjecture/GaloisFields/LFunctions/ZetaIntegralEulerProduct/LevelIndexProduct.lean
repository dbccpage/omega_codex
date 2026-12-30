import Gln.ArtinConjecture.GaloisFields.LFunctions.ZetaIntegralEulerProduct.Lemmas
set_option autoImplicit false
open NumberField Matrix Filter MeasureTheory ArtinSoluble ArtinSoluble.Z Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EulerProductReduction
open ArtinGalois.Z ArtinGalois.HeckeEigenStandardLevel

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem exists_adele (s : Finset (RamanujanSelberg.Pl K)) (h : ∀ w : RamanujanSelberg.Pl K, GL (Fin N) (w.adicCompletion K)) :
    ∃ u : FiniteAdelicGeneralLinear₂ K N, ∀ w, cpt w u = if w ∈ s then h w else 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun w => by simp⟩
  | insert a s ha ih =>
    obtain ⟨u, hu⟩ := ih
    refine ⟨finitePlaceInclusion₂ a (h a) * u, fun w => ?_⟩
    rw [map_mul, hu]
    by_cases hw : w = a
    · subst hw; rw [component_localInclusion_same, if_neg ha, if_pos (Finset.mem_insert_self _ _), mul_one]
    · rw [component_localInclusion_ne hw, one_mul]
      simp [Finset.mem_insert, hw]

theorem relIndex_prod {X : Setup K N} (Λ : Lvl X) :
    X.U.relIndex Λ.U₀ = ∏ w ∈ Λ.S, (Λ.J w).relIndex (Λ.J₀ w) := by
  have hcpt₀ : ∀ u : Λ.U₀, ∀ w, cpt w (u : FiniteAdelicGeneralLinear₂ K N) ∈ Λ.J₀ w := fun u w => (Λ.mem₀ _).1 u.2 w
  let Q := ∀ w : Λ.S, Λ.J₀ w.1 ⧸ (Λ.J w.1).subgroupOf (Λ.J₀ w.1)
  let F₀ : Λ.U₀ → Q := fun u w => QuotientGroup.mk ⟨cpt w.1 (u : FiniteAdelicGeneralLinear₂ K N), hcpt₀ u w.1⟩
  have hF₀ : ∀ u u' : Λ.U₀, u⁻¹ * u' ∈ X.U.subgroupOf Λ.U₀ → F₀ u = F₀ u' := by
    intro u u' huu
    funext w
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_subgroupOf] at huu ⊢
    have := (Λ.mem _).1 huu w.1
    simpa [map_mul, map_inv] using this
  let F : Λ.U₀ ⧸ X.U.subgroupOf Λ.U₀ → Q :=
    Quotient.lift F₀ (fun u u' huu => hF₀ u u' (QuotientGroup.leftRel_apply.1 huu))
  have hFmk : ∀ u : Λ.U₀, F (QuotientGroup.mk u) = F₀ u := fun _ => rfl
  have hinj : Function.Injective F := by
    intro q q' hq
    induction q using QuotientGroup.induction_on with | H u => ?_
    induction q' using QuotientGroup.induction_on with | H u' => ?_
    rw [hFmk, hFmk] at hq
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_subgroupOf]
    refine (Λ.mem _).2 fun w => ?_
    by_cases hw : w ∈ Λ.S
    · have := congrFun hq ⟨w, hw⟩
      have h2 := QuotientGroup.eq.1 this
      rw [Subgroup.mem_subgroupOf] at h2
      simpa [map_mul, map_inv] using h2
    · have hJ := Λ.max w hw
      have : cpt w ((u⁻¹ * u' : Λ.U₀) : FiniteAdelicGeneralLinear₂ K N) ∈ Λ.J₀ w := hcpt₀ _ w
      rw [hJ]; exact (Λ.le w).2 this
  have hsurj : Function.Surjective F := by
    intro q
    obtain ⟨u, hu⟩ := exists_adele (N := N) Λ.S
      (fun w => if hw : w ∈ Λ.S then ((q ⟨w, hw⟩).out : GL (Fin N) (w.adicCompletion K)) else 1)
    have hu₀ : u ∈ Λ.U₀ := (Λ.mem₀ _).2 fun w => by
      rw [hu w]
      split_ifs with hw
      · exact ((q ⟨w, hw⟩).out).2
      · exact one_mem _
    refine ⟨QuotientGroup.mk ⟨u, hu₀⟩, ?_⟩
    rw [hFmk]
    funext w
    have hc : cpt w.1 u = ((q w).out : GL (Fin N) (w.1.adicCompletion K)) := by
      rw [hu w.1, if_pos w.2, dif_pos w.2]
    show QuotientGroup.mk ⟨cpt w.1 u, _⟩ = q w
    conv_rhs => rw [← QuotientGroup.out_eq' (q w)]
    congr 1
    exact Subtype.ext hc
  rw [Subgroup.relIndex, Subgroup.index, Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩), Nat.card_pi,
    ← Finset.prod_coe_sort Λ.S]
  rfl

end ArtinGaloisProofs.EulerProductReduction
