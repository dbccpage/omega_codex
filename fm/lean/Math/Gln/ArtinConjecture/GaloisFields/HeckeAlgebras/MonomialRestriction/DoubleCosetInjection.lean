import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.MonomialRestriction.LocalComponents
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeMonomialRestriction
open ArtinGalois.Fam ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGaloisProofs.f44 ArtinGaloisProofs.TraceMapHeckeCommute ArtinGalois.BlockPermutationLemmas

section loc
variable {x : LocalCorrespondence.LF} {b : ℕ}

def monomialPairMul (p q : (Fin (2 * b + 1) → ℤ) × Equiv.Perm (Fin (2 * b + 1))) :
    (Fin (2 * b + 1) → ℤ) × Equiv.Perm (Fin (2 * b + 1)) :=
  (p.1 + fun a => q.1 (p.2⁻¹ a), p.2 * q.2)

theorem te_mul_pm_mul1 (ϖ : x.Kˣ) (p q : (Fin (2 * b + 1) → ℤ) × Equiv.Perm (Fin (2 * b + 1))) :
    te ϖ (monomialPairMul p q).1 * pm (monomialPairMul p q).2 = te ϖ p.1 * pm p.2 * (te ϖ q.1 * pm q.2) := by
  show te ϖ (p.1 + fun a => q.1 (p.2⁻¹ a)) * pm (p.2 * q.2) = _
  rw [mul_assoc, ← mul_assoc (pm p.2), pm_mul_te_eq_te_mul_pm, te_add_eq_mul, ← permMatrix_mul₄]
  simp only [mul_assoc]
  rfl

theorem parahoricElement_mem_subgroup (n i : ℕ) :
    J1g (x := x) (n := n) i ∈ ({RamanujanSelberg.KO x.v n, J1g i} : Set (Subgroup (G x n))) := Or.inr rfl

theorem inW_iff_mem_WJ {N i : ℕ} {σ : Equiv.Perm (Fin N)} : PreservesBlocks₂ i σ ↔ σ ∈ BlockPermutationGroup N i :=
  ⟨fun h a => preservesBlocks_apply_lt_iff h a, fun h a ha => (h a).2 ha⟩

theorem bruhat (hF : ParahoricHeckeRestrictionBijective) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {R : Type} [CommRing R] [Nontrivial R]
    (hq : (x.q : R) = 1) (g : G x (2 * b + 1)) :
    ∃ (e : Fin (2 * b + 1) → ℤ) (σ : Equiv.Perm (Fin (2 * b + 1))), ∃ u ∈ J1g (x := x) (n := 2 * b + 1) (b + 1),
      ∃ u' ∈ J1g (x := x) (n := 2 * b + 1) (b + 1), g = u * (te ϖ e * pm σ) * u' := by
  by_contra hne
  have h1 := ((hF x (2 * b + 1) (b + 1) ϖ hϖ (by omega) R hq).1 _ (parahoricElement_mem_subgroup _ _) _ (parahoricElement_mem_subgroup _ _)).1
    (ArtinGaloisProofs.TraceMapHeckeCommute.ind (J1g (x := x) (n := 2 * b + 1) (b + 1)) R g) (biInv_ind _ g) (finiteSupport_doubleCosetIndicator (parahoricSubgroup_le _) (isOpen_parahoricSubgroup _) g)
    (fun y hy => by
      obtain ⟨e, σ, rfl⟩ := mono_cases hy
      by_contra h2
      obtain ⟨u, hu, u', hu', he⟩ := mul_ind_ne h2
      exact hne ⟨e, σ, u⁻¹, inv_mem hu, u'⁻¹, inv_mem hu', by rw [he]; group⟩)
  have := congrFun h1 g
  simp only [ArtinGaloisProofs.TraceMapHeckeCommute.ind, Pi.zero_apply] at this
  rw [if_pos ⟨1, one_mem _, 1, one_mem _, by group⟩] at this
  exact one_ne_zero this

theorem monomial_doubleCoset_injective (hF : ParahoricHeckeRestrictionBijective) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {R : Type} [CommRing R] [Nontrivial R]
    (hq : (x.q : R) = 1) (y0 y : (Fin (2 * b + 1) → ℤ) × Equiv.Perm (Fin (2 * b + 1)))
    (h : ∃ u ∈ J1g (x := x) (n := 2 * b + 1) (b + 1), ∃ u' ∈ J1g (x := x) (n := 2 * b + 1) (b + 1),
      te ϖ y.1 * pm y.2 = u * (te ϖ y0.1 * pm y0.2) * u') :
    ∃ σ σ' : Equiv.Perm (Fin (2 * b + 1)), σ ∈ BlockPermutationGroup (2 * b + 1) (b + 1) ∧ σ' ∈ BlockPermutationGroup (2 * b + 1) (b + 1) ∧
      y = monomialPairMul (monomialPairMul (0, σ) y0) (0, σ') := by
  set J := J1g (x := x) (n := 2 * b + 1) (b + 1) with hJdef
  set m0 : G x (2 * b + 1) := te ϖ y0.1 * pm y0.2 with hm0
  let W : Set (G x (2 * b + 1)) := {g | ∃ σ σ' : Equiv.Perm (Fin (2 * b + 1)), σ ∈ BlockPermutationGroup (2 * b + 1) (b + 1) ∧
    σ' ∈ BlockPermutationGroup (2 * b + 1) (b + 1) ∧ g = pm σ * m0 * pm σ'}
  have hpmJ : ∀ {u : G x (2 * b + 1)}, Mono ϖ u → u ∈ J → ∃ τ ∈ BlockPermutationGroup (2 * b + 1) (b + 1), u = pm τ := by
    intro u hu huJ
    obtain ⟨e, τ, rfl⟩ := mono_cases hu
    obtain ⟨he, hτ⟩ := (torusElement_mul_permMatrix_mem_parahoric_iff hϖ).1 huJ
    subst he
    exact ⟨τ, inW_iff_mem_WJ.1 hτ, by rw [torusElement_zero, one_mul]⟩
  have hWinv : ∀ g τ τ', τ ∈ BlockPermutationGroup (2 * b + 1) (b + 1) → τ' ∈ BlockPermutationGroup (2 * b + 1) (b + 1) →
      (pm τ' * g * pm τ ∈ W ↔ g ∈ W) := by
    intro g τ τ' hτ hτ'
    constructor
    · rintro ⟨σ, σ', hσ, hσ', e⟩
      refine ⟨τ'⁻¹ * σ, σ' * τ⁻¹, (BlockPermutationGroup _ _).mul_mem ((BlockPermutationGroup _ _).inv_mem hτ') hσ,
        (BlockPermutationGroup _ _).mul_mem hσ' ((BlockPermutationGroup _ _).inv_mem hτ), ?_⟩
      have : g = (pm τ')⁻¹ * (pm τ' * g * pm τ) * (pm τ)⁻¹ := by group
      rw [this, e, permMatrix_inv₂, permMatrix_inv₂, ← permMatrix_mul₄, ← permMatrix_mul₄]
      simp only [mul_assoc]
    · rintro ⟨σ, σ', hσ, hσ', rfl⟩
      refine ⟨τ' * σ, σ' * τ, (BlockPermutationGroup _ _).mul_mem hτ' hσ, (BlockPermutationGroup _ _).mul_mem hσ' hτ, ?_⟩
      rw [← permMatrix_mul₄, ← permMatrix_mul₄]
      simp only [mul_assoc]
  let f' : G x (2 * b + 1) → R := fun g => if g ∈ W then 1 else 0
  have hm0W : m0 ∈ W := ⟨1, 1, (BlockPermutationGroup _ _).one_mem, (BlockPermutationGroup _ _).one_mem, by rw [pm_one, one_mul, mul_one]⟩
  have hMG : ∀ σ : Equiv.Perm (Fin (2 * b + 1)), pm σ * m0 ∈ MonomialSubgroup (x := x) (n := 2 * b + 1) ϖ := fun σ =>
    (MonomialSubgroup ϖ).mul_mem (Subgroup.subset_closure (monomial_permMatrix ϖ σ)) (Subgroup.subset_closure (monomial_torusElement_mul_permMatrix ϖ _ _))
  obtain ⟨f, hbi, -, hff⟩ := ((hF x (2 * b + 1) (b + 1) ϖ hϖ (by omega) R hq).1 _ (parahoricElement_mem_subgroup _ _) _
    (parahoricElement_mem_subgroup _ _)).2 f' (fun g u u' _ hu hu' huJ hu'J => by
      obtain ⟨τ, hτ, rfl⟩ := hpmJ hu huJ
      obtain ⟨τ', hτ', rfl⟩ := hpmJ hu' hu'J
      simp only [f', hWinv g τ τ' hτ hτ']) (by
      refine (Set.finite_range fun σ : Equiv.Perm (Fin (2 * b + 1)) =>
        (QuotientGroup.mk (⟨pm σ * m0, hMG σ⟩ : ↥(MonomialSubgroup (x := x) (n := 2 * b + 1) ϖ)) :
          ↥(MonomialSubgroup (x := x) (n := 2 * b + 1) ϖ) ⧸ J.subgroupOf (MonomialSubgroup ϖ))).subset fun c hc => ?_
      have hc' : ((Quotient.out c : ↥(MonomialSubgroup (x := x) (n := 2 * b + 1) ϖ)) : G x (2 * b + 1)) ∈ W := by
        by_contra hn; exact hc (if_neg hn)
      obtain ⟨σ, σ', hσ, hσ', e⟩ := hc'
      refine ⟨σ, ?_⟩
      show _ = c
      rw [← QuotientGroup.out_eq' c, QuotientGroup.eq, Subgroup.mem_subgroupOf]
      show (pm σ * m0)⁻¹ * ((Quotient.out c : ↥(MonomialSubgroup (x := x) (n := 2 * b + 1) ϖ)) : G x (2 * b + 1)) ∈ J
      rw [e, show (pm σ * m0)⁻¹ * (pm σ * m0 * pm σ') = pm σ' by group]
      exact (permMatrix_level_criterion hϖ).2 (inW_iff_mem_WJ.2 hσ'))
  obtain ⟨u, hu, u', hu', e⟩ := h
  have hy : f (te ϖ y.1 * pm y.2) = 1 := by
    rw [e, hbi m0 u' hu' u hu, hff m0 (monomial_torusElement_mul_permMatrix ϖ _ _)]
    exact if_pos hm0W
  rw [hff _ (monomial_torusElement_mul_permMatrix ϖ _ _)] at hy
  have hyW : te ϖ y.1 * pm y.2 ∈ W := by
    by_contra hn
    simp only [f', if_neg hn] at hy
    exact zero_ne_one hy
  obtain ⟨σ, σ', hσ, hσ', e2⟩ := hyW
  refine ⟨σ, σ', hσ, hσ', ?_⟩
  have e3 : te ϖ y.1 * pm y.2 = te ϖ (monomialPairMul (monomialPairMul (0, σ) y0) (0, σ')).1 * pm (monomialPairMul (monomialPairMul (0, σ) y0) (0, σ')).2 := by
    rw [te_mul_pm_mul1, te_mul_pm_mul1, e2]
    simp only [torusElement_zero, one_mul]
    rfl
  obtain ⟨h1, h2⟩ := torusElement_mul_permMatrix_inj hϖ e3
  exact Prod.ext h1 h2

end loc
end ArtinGaloisProofs.HeckeMonomialRestriction
