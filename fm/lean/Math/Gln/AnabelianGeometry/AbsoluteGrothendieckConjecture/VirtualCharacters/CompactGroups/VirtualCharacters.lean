import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.CompactGroups.FiniteQuotients

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.CompactGroupCharacters
open AbsoluteGrothendieck.VirtualCharacterLemmas

theorem le_ker_of {P M : Type} [Group P] [Monoid M] (ρ : P →* M) (N : Subgroup P)
    (h : ∀ g, ∀ x ∈ N, ρ (g * x) = ρ g) : ∀ x ∈ N, ρ x = 1 := by
  intro x hx
  simpa using h 1 x hx

theorem virtualCharacterFiniteQuotient_holds : VirtualCharacterFiniteQuotient := by
  rintro P _ _ _ _ θ ⟨θ1, θ2, ⟨d1, ρ1, h1, e1⟩, ⟨d2, ρ2, h2, e2⟩, rfl⟩
  obtain ⟨N, hN, ho, hf⟩ := locallyConstantFiniteQuotient_proof P _ _ (h1.prodMk h2)
  refine ⟨N, hN, ho, fun N' _ hle => ?_⟩
  have k1 : ∀ x ∈ N', ρ1 x = 1 := fun x hx =>
    le_ker_of ρ1 N (fun g x hx => congrArg Prod.fst (hf g x hx)) x (hle hx)
  have k2 : ∀ x ∈ N', ρ2 x = 1 := fun x hx =>
    le_ker_of ρ2 N (fun g x hx => congrArg Prod.snd (hf g x hx)) x (hle hx)
  refine ⟨(fun q => (QuotientGroup.lift N' ρ1 k1 q).trace) -
    fun q => (QuotientGroup.lift N' ρ2 k2 q).trace,
    ⟨_, _, ⟨d1, _, fun _ => rfl⟩, ⟨d2, _, fun _ => rfl⟩, rfl⟩, fun g => ?_⟩
  simp only [Pi.sub_apply, e1, e2]
  rfl

theorem nrm_le (P : Type) [Group P] (f : P → ℝ) (N M : Subgroup P) [M.FiniteIndex]
    (hle : M ≤ N) (hf : ∀ g, ∀ x ∈ N, f (g * x) = f g) :
    ∑ᶠ q : P ⧸ M, f q.out = (∑ᶠ q : P ⧸ N, f q.out) * M.relIndex N := by
  classical
  have : N.FiniteIndex := Subgroup.finiteIndex_of_le hle
  have := Fintype.ofFinite (P ⧸ M)
  have := Fintype.ofFinite (P ⧸ N)
  let e := Subgroup.quotientEquivProdOfLE hle
  have : Finite (N ⧸ M.subgroupOf N) := inferInstance
  have := Fintype.ofFinite (N ⧸ M.subgroupOf N)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have key : ∀ q : P ⧸ M, f q.out = f (e q).1.out := by
    intro q
    have h1 : (e q).1 = (q.out : P ⧸ N) := by
      conv_lhs => rw [← q.out_eq]
      rfl
    rw [h1]
    obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul N q.out
    rw [hx, hf _ _ x.2]
  rw [Finset.sum_congr rfl fun q _ => key q,
    Equiv.sum_comp e (fun p => f p.1.out), Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Subgroup.relIndex, Subgroup.index, mul_comm]

theorem nrm_main : QuotientMeanIndependent := by
  intro P _ f N N' _ _ h h'
  have a := nrm_le P f N (N ⊓ N') inf_le_left h
  have b := nrm_le P f N' (N ⊓ N') inf_le_right h'
  have c := Subgroup.relIndex_mul_index (inf_le_left : N ⊓ N' ≤ N)
  have d := Subgroup.relIndex_mul_index (inf_le_right : N ⊓ N' ≤ N')
  have h0 : (N ⊓ N').index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have c' : (((N ⊓ N').relIndex N : ℕ) : ℝ) * N.index = (N ⊓ N').index := by exact_mod_cast c
  have d' : (((N ⊓ N').relIndex N' : ℕ) : ℝ) * N'.index = (N ⊓ N').index := by exact_mod_cast d
  have h0' : ((N ⊓ N').index : ℝ) ≠ 0 := by exact_mod_cast h0
  apply mul_right_cancel₀ h0'
  have e := a.symm.trans b
  calc _ = ((∑ᶠ q : P ⧸ N, f q.out) * (N ⊓ N').relIndex N) * N.index * N'.index := by
        rw [← c']; ring
    _ = _ := by rw [e, ← d']; ring

theorem finite_quot {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] (N : Subgroup P) (h : IsOpen (N : Set P)) : Finite (P ⧸ N) :=
  Subgroup.quotient_finite_of_isOpen N h

theorem pgroup_quot (l : ℕ) [Fact l.Prime] {P : Type} [Group P] [TopologicalSpace P]
    (hP : Pro l P) (N : Subgroup P) [hN : N.Normal] (h : IsOpen (N : Set P)) :
    IsPGroup l (P ⧸ N) := by
  obtain ⟨k, hk⟩ := hP N hN h
  exact IsPGroup.of_card hk

theorem lc_mk {P X : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (N : Subgroup P) (h : IsOpen (N : Set P)) (f : P ⧸ N → X) :
    IsLocallyConstant fun g : P => f (g : P ⧸ N) := by
  have : DiscreteTopology (P ⧸ N) := QuotientGroup.discreteTopology h
  exact (IsLocallyConstant.of_discrete f).comp_continuous QuotientGroup.continuous_mk

theorem profiniteExponentialSumCharacter_of_finite (l : ℕ) [Fact l.Prime] (hF : FiniteExponentialSumCharacter l) : ProfiniteExponentialSumCharacter l := by
  intro _ P _ _ _ _ _ _ n θ hP hn hθ hx
  obtain ⟨N, hN, ho, hf⟩ := virtualCharacterFiniteQuotient_holds P θ hθ
  obtain ⟨θ', hθ', e⟩ := hf N le_rfl
  have := finite_quot N ho
  have := Fintype.ofFinite (P ⧸ N)
  obtain ⟨lam, h1, h2⟩ := hF (P ⧸ N) n θ' (pgroup_quot l hP N ho) hn hθ' (by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨x, hx⟩ := hx g
    exact ⟨x, fun j => by rw [← hx j, e, QuotientGroup.mk_pow]⟩)
  exact ⟨fun i g => lam i g, fun i => ⟨lc_mk N ho _, fun g h => h1 i g h⟩,
    fun g => by rw [e, h2]⟩

end AbsoluteGrothendieck.VirtualCharacterLemmas.CompactGroupCharacters
