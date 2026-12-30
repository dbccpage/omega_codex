import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.TraceCommutation.MonomialMatrices
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.TraceMapHeckeCommute
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44
variable {x : LocalCorrespondence.LF} {n : ℕ} {B : Type} [CommRing B]
variable {i : ℕ} {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) (hi : i ≤ n) (hq : (x.q : B) = 1) (hF : ParahoricHeckeRestrictionBijective)

def IsOrb (i : ℕ) (a : Fin n → ℤ) (S : Finset (Fin n → ℤ)) : Prop :=
  ∀ e, e ∈ S ↔ ∃ σ : Equiv.Perm (Fin n), PreservesBlocks₂ i σ ∧ e = fun c => a (σ c)

include hϖ in
theorem orb_step {a : Fin n → ℤ} {S : Finset (Fin n → ℤ)} (hS : IsOrb i a S) {y u u' : G x n}
    (h : ∃ e σ, y = te ϖ e * pm σ ∧ PreservesBlocks₂ i σ ∧ e ∈ S) (hu : Mono ϖ u) (hu' : Mono ϖ u') (huJ : u ∈ J1g i)
    (hu'J : u' ∈ J1g i) : ∃ e σ, u' * y * u = te ϖ e * pm σ ∧ PreservesBlocks₂ i σ ∧ e ∈ S := by
  obtain ⟨e, σ, rfl, hσ, he⟩ := h
  obtain ⟨eu, τ, rfl⟩ := mono_cases hu
  obtain ⟨eu', τ', rfl⟩ := mono_cases hu'
  obtain ⟨rfl, hτ⟩ := (torusElement_mul_permMatrix_mem_parahoric_iff hϖ).1 huJ
  obtain ⟨rfl, hτ'⟩ := (torusElement_mul_permMatrix_mem_parahoric_iff hϖ).1 hu'J
  refine ⟨fun c => e (τ'.symm c), τ' * σ * τ, ?_, preservesBlocks_mul (preservesBlocks_mul hτ' hσ) hτ, ?_⟩
  · rw [torusElement_zero, one_mul, one_mul, ← permMatrix_mul₄, ← permMatrix_mul₄, ← mul_assoc, ← mul_assoc, ← mul_assoc, pm_mul_te_eq_te_mul_pm]
  · obtain ⟨ρ, hρ, rfl⟩ := (hS e).1 he
    exact (hS _).2 ⟨ρ * τ'⁻¹, preservesBlocks_mul hρ (preservesBlocks_inv hϖ hτ'), rfl⟩

include hϖ hi hq hF in
theorem res_ind {a : Fin n → ℤ} {S : Finset (Fin n → ℤ)} (hS : IsOrb i a S) :
    Res i ϖ (ind (J1g i) B (te ϖ a)) S := by
  have hb := biInv_ind (B := B) (J1g (x := x) (n := n) i) (te ϖ a)
  refine ⟨hb, finiteSupport_doubleCosetIndicator (parahoricSubgroup_le i) (isOpen_parahoricSubgroup i) _, fun e σ => ?_⟩
  by_cases hs : PreservesBlocks₂ i σ ∧ e ∈ S
  · rw [if_pos hs]
    obtain ⟨ρ, hρ, he⟩ := (hS e).1 hs.2
    refine if_pos ⟨(pm ρ)⁻¹, (J1g i).inv_mem ((permMatrix_level_criterion hϖ).2 hρ), pm ρ * pm σ,
      (J1g i).mul_mem ((permMatrix_level_criterion hϖ).2 hρ) ((permMatrix_level_criterion hϖ).2 hs.1), ?_⟩
    rw [← mul_assoc, mul_assoc (pm ρ)⁻¹]
    conv_rhs => rw [← mul_one (te ϖ a), ← pm_one, mul_assoc (te ϖ a), permMatrix_mul₄, permMatrix_inv_mul_torusElement_mul_permMatrix ϖ a, mul_assoc, permMatrix_mul₄]
    rw [he]
    congr 2
    simp
  · rw [if_neg hs]
    by_contra hne
    obtain ⟨u, hu, u', hu', hy⟩ := mul_ind_ne hne
    let P : G x n → Prop := fun y => ∃ e σ, y = te ϖ e * pm σ ∧ PreservesBlocks₂ i σ ∧ e ∈ S
    obtain ⟨f, hf, -, hfv⟩ := ((hF x n i ϖ hϖ hi B hq).1 _ (Or.inr rfl) _ (Or.inr rfl)).2
      (fun y => if P y then (1 : B) else 0) (fun y v v' _ hv hv' hvJ hv'J => by
        refine if_congr ⟨fun h => ?_, fun h => orb_step hϖ hS h hv hv' hvJ hv'J⟩ rfl rfl
        have := orb_step hϖ hS h (Mono.inv hv) (Mono.inv hv') ((J1g i).inv_mem hvJ) ((J1g i).inv_mem hv'J)
        rwa [show v'⁻¹ * (v' * y * v) * v⁻¹ = y by group] at this)
      ((S.image fun b => cls i ϖ b).finite_toSet.subset fun h hh => by
        have hP : P ((h.out : MonomialSubgroup (x := x) (n := n) ϖ) : G x n) := by
          by_contra hn
          exact hh (if_neg hn)
        obtain ⟨e', σ', he', hσ', hm⟩ := hP
        refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨e', hm, cls_out ?_⟩)
        rw [he', inv_mul_cancel_left]
        exact (permMatrix_level_criterion hϖ).2 hσ')
    have h1 : P (te ϖ a) := ⟨a, 1, by rw [pm_one, mul_one], preservesBlocks_one i, (hS a).2 ⟨1, preservesBlocks_one i, rfl⟩⟩
    have h2 : f (te ϖ e * pm σ) = f (te ϖ a) := by rw [hy]; exact hf _ u' hu' u hu
    rw [hfv _ (monomial_torusElement_mul_permMatrix ϖ e σ), hfv _ (monomial_torusElement₂ ϖ a), if_pos h1, if_neg] at h2
    · exact hne (by rw [← mul_one (ind _ B _ _), ← h2, mul_zero])
    · rintro ⟨e', σ', h', hσ', hm⟩
      obtain ⟨rfl, rfl⟩ := torusElement_mul_permMatrix_inj hϖ h'
      exact hs ⟨hσ', hm⟩

include hϖ in
theorem res_one : Res (B := B) i ϖ (fun g => if g ∈ J1g i then 1 else 0) ({0} : Finset (Fin n → ℤ)) := by
  refine ⟨fun g j hj j' hj' => ?_, ?_, fun e σ => ?_⟩
  · refine if_congr ?_ rfl rfl
    rw [Subgroup.mul_mem_cancel_right _ hj, Subgroup.mul_mem_cancel_left _ hj']
  · refine (Set.finite_singleton (QuotientGroup.mk 1)).subset fun h hh => ?_
    have hk : (Quotient.out h : G x n) ∈ J1g (x := x) (n := n) i := by
      by_contra hne
      exact hh (if_neg hne)
    rw [Set.mem_singleton_iff, ← QuotientGroup.out_eq' h, QuotientGroup.eq, mul_one]
    exact (J1g i).inv_mem hk
  · refine if_congr ?_ rfl rfl
    rw [torusElement_mul_permMatrix_mem_parahoric_iff hϖ, Finset.mem_singleton, and_comm]

include hϖ hi hq hF in
theorem res_conv {f g : G x n → B} {S T U : Finset (Fin n → ℤ)} (hf : Res i ϖ f S) (hg : Res i ϖ g T)
    (hinj : ∀ a ∈ S, ∀ a' ∈ S, ∀ b ∈ T, ∀ b' ∈ T, a + b = a' + b' → a = a')
    (hU : ∀ e, e ∈ U ↔ ∃ a ∈ S, ∃ b ∈ T, e = a + b) : Res i ϖ (conv (J1g i) f g) U := by
  refine ⟨biInv_conv hf.1 hg.1, finiteSupport_convolution hf.2.1 hg.2.1 hg.1, fun e σ => ?_⟩
  rw [conv_res hϖ hi hq hF hf (Or.inr rfl) hg.1 hg.2.1 (monomial_torusElement_mul_permMatrix ϖ e σ)]
  simp only [← mul_assoc, ← te_add_eq_mul, hg.2.2]
  by_cases hs : PreservesBlocks₂ i σ ∧ e ∈ U
  · obtain ⟨a, ha, b, hb, rfl⟩ := (hU e).1 hs.2
    rw [if_pos hs, Finset.sum_eq_single a]
    · rw [neg_add_cancel_left, if_pos ⟨hs.1, hb⟩]
    · intro a' ha' hne
      exact if_neg fun h => hne (hinj a' ha' a ha _ h.2 b hb (by rw [add_neg_cancel_left]))
    · exact fun h => absurd ha h
  · rw [if_neg hs]
    refine Finset.sum_eq_zero fun a ha => if_neg fun h => hs ⟨h.1, (hU e).2 ⟨a, ha, _, h.2, ?_⟩⟩
    rw [add_neg_cancel_left]

include hϖ hi hq hF in
theorem conv_maximalCompactIndicator_comm {f : G x n → B} {S : Finset (Fin n → ℤ)} (hf : Res i ϖ f S)
    (hsym : ∀ (e : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), e ∈ S → (fun c => e (σ c)) ∈ S) :
    conv (J1g i) f (maximalCompactIndicator₂ x n B) = conv (J1g i) (maximalCompactIndicator₂ x n B) f := by
  have hJ := parahoricSubgroup_le (x := x) (n := n) i
  have hK : BiInv (J1g i) (J1g i) (maximalCompactIndicator₂ x n B) := biInvariant_maximalCompactIndicator hJ hJ
  have hKf : HasFiniteCosetSupport (J1g i) (maximalCompactIndicator₂ x n B) := finiteSupport_maximalCompactIndicator (isOpen_parahoricSubgroup i)
  refine eq_of_mono hϖ hi hq hF (biInv_conv hf.1 hK) (finiteSupport_convolution hf.2.1 hKf hK) (biInv_conv hK hf.1)
    (finiteSupport_convolution hKf hf.2.1 hf.1) fun e σ => ?_
  have e1 : conv (J1g i) f (maximalCompactIndicator₂ x n B) (te ϖ e * pm σ) = if e ∈ S then 1 else 0 := by
    rw [conv_res hϖ hi hq hF hf (Or.inr rfl) hK hKf (monomial_torusElement_mul_permMatrix ϖ e σ)]
    simp only [← mul_assoc, ← te_add_eq_mul, maximalCompactIndicator₂, te_mul_pm_mem_KO_iff hϖ, neg_add_eq_zero]
    rw [Finset.sum_ite_eq']
  rw [e1, (hF x n i ϖ hϖ hi B hq).2 _ (Or.inr rfl) _ (Or.inr rfl) _ (Or.inr rfl) _ f hK hf.1 hKf hf.2.1 _
    (monomial_torusElement_mul_permMatrix ϖ e σ)]
  unfold monomialConvolution
  let M := MonomialSubgroup (x := x) (n := n) ϖ
  let J := J1g (x := x) (n := n) i
  let m : Equiv.Perm (Fin n) → M ⧸ J.subgroupOf M :=
    fun τ => QuotientGroup.mk ⟨pm τ, mem_monomialGroup.2 (monomial_permMatrix ϖ τ)⟩
  have hm : ∀ τ, ∃ j ∈ J, ((Quotient.out (m τ) : M) : G x n) = pm τ * j := fun τ => by
    have h := out_sub M J ⟨pm τ, mem_monomialGroup.2 (monomial_permMatrix ϖ τ)⟩
    exact ⟨_, h, (mul_inv_cancel_left _ _).symm⟩
  have hval : ∀ τ, maximalCompactIndicator₂ x n B ((Quotient.out (m τ) : M) : G x n) *
      f (((Quotient.out (m τ) : M) : G x n)⁻¹ * (te ϖ e * pm σ)) =
      if PreservesBlocks₂ i (τ⁻¹ * σ) ∧ (fun c => e (τ c)) ∈ S then 1 else 0 := fun τ => by
    obtain ⟨j, hj, ej⟩ := hm τ
    rw [ej, biInv_right hK hj, _root_.mul_inv_rev, mul_assoc, biInv_left hf.1 (J.inv_mem hj), permMatrix_inv_mul_torusElement_mul_permMatrix, hf.2.2,
      maximalCompactIndicator₂, if_pos, one_mul]
    have := (te_mul_pm_mem_KO_iff hϖ (e := (0 : Fin n → ℤ)) (σ := τ)).2 rfl
    rwa [torusElement_zero, one_mul] at this
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image m) ?_, Finset.sum_eq_single (m σ)]
  · rw [hval σ, inv_mul_cancel]
    refine if_congr ⟨fun h => ⟨preservesBlocks_one i, hsym e σ h⟩, fun h => ?_⟩ rfl rfl
    have := hsym _ σ⁻¹ h.2
    simpa using this
  · intro c hc hne
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hc
    rw [hval τ]
    refine if_neg fun h => hne ?_
    refine (mk_sub M J).2 ?_
    show (pm τ)⁻¹ * pm σ ∈ J
    rw [permMatrix_inv₂, permMatrix_mul₄]
    exact (permMatrix_level_criterion hϖ).2 h.1
  · exact fun h => absurd (Finset.mem_image.2 ⟨σ, Finset.mem_univ _, rfl⟩) h
  · intro h hh
    obtain ⟨e', τ, he⟩ := mono_cases (mem_monomialGroup.1 (Quotient.out h : M).2)
    have h1 := left_ne_zero_of_mul hh
    have h0 : e' = 0 := by
      by_contra hne
      exact h1 (if_neg (by rw [he, te_mul_pm_mem_KO_iff hϖ]; exact hne))
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨τ, Finset.mem_univ _, ?_⟩)
    refine ((mk_sub M J).2 ?_).trans (QuotientGroup.out_eq' h)
    show (pm τ)⁻¹ * ((Quotient.out h : M) : G x n) ∈ J
    rw [he, h0, torusElement_zero, one_mul, inv_mul_cancel]
    exact J.one_mem

end ArtinGaloisProofs.TraceMapHeckeCommute
