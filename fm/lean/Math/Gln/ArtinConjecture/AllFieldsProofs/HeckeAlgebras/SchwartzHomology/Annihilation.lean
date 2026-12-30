import Gln.ArtinConjecture.AllFieldsProofs.PadicGroups.SchwartzFunctions.TotallyComplexStatement
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.TorsionBound
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationTransfer
set_option autoImplicit false
open scoped Pointwise TensorProduct Topology
open Filter NumberField CategoryTheory
noncomputable section
namespace ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation
open ArtinAllFieldsProofs.P3_11

theorem contragredientLattice_act_eq_one {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {p : ℕ} {O : Type} [CommRing O] {ι : O →+* ℂ}
    (hι : Function.Injective ι) {J : Subgroup (ArithmeticGroupCohomology.GLa E N)} {V : Type} [AddCommGroup V] [Module O V]
    {σ : Representation O J V} {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (ArithmeticGroupCohomology.GLq E N) W}
    {σℂ : Representation ℂ (ArithmeticGroupCohomology.GLa E N) W} {B : V →+ Module.Dual ℂ W} (h : IntegralWeightHeckeData.IsContragredientLattice p ι σ ρ σℂ B)
    (j : J) (hj : ∀ w : AdelicSymplecticBasics.Pl E, (p : 𝓞 E) ∈ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w (j : ArithmeticGroupCohomology.GLa E N) = 1) : σ j = 1 := by
  obtain ⟨κ, e, hli, -⟩ := h.basis
  have inj : ∀ v, B v = 0 → v = 0 := fun v hv => by
    refine e.repr.injective (Finsupp.ext fun i => ?_)
    rw [map_zero, Finsupp.zero_apply]
    rw [← e.linearCombination_repr v, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hv
    simp only [h.semilin] at hv
    by_cases hi : i ∈ (e.repr v).support
    · have := linearIndependent_iff'.1 hli _ (fun i => ι (e.repr v i)) hv i hi
      exact hι (this.trans (map_zero ι).symm)
    · exact Finsupp.notMem_support_iff.1 hi
  have h1 : σℂ (j : ArithmeticGroupCohomology.GLa E N)⁻¹ = σℂ 1 := h.atP _ _ fun w hw => by rw [map_inv, hj w hw, inv_one, map_one]
  refine LinearMap.ext fun v => sub_eq_zero.1 (inj _ ?_)
  rw [map_sub, h.contra, h1, map_one, Module.End.one_apply, Module.End.one_eq_id, LinearMap.comp_id, sub_self]

end ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation

namespace ArtinAllFieldsProofs.P3_11
open ArtinAllFieldsLemmas.SchwartzHomologyAnnihilation

theorem prop2bJoin2_holds : ArtinAllFieldsProofs.P3_11.Prop2bJoin2 := by
  unfold ArtinAllFieldsProofs.P3_11.Prop2bJoin2 ArtinAllFieldsProofs.P3_11.Prop2bH2
  intro hData hLink hLift _homTripleScheme hHA hShap hDual hUCT hBW hOrb hHom E _ _ N hN p _ Kt hKt O _ _ _ _ hp hfin ι hι k hk
    ext he1 he2 he3 W _ _ ρ hρ Jt hJt T _ _ opO hsupp hhecke Tc _ _ β hβ hspan θ
  obtain ⟨b₀, hb₀⟩ := hLink hBW E N hN p Kt hKt O ι hι k hk ext he1 he2 he3 W ρ hρ
  refine ⟨max b₀ 1, fun b hb Np T₁ J hNp hT₁ hJ lam hlam L hLK hLχ a ha n hdies => ?_⟩
  have hb1 : 0 < b := lt_of_lt_of_le (lt_of_lt_of_le Nat.one_pos (le_max_right b₀ 1)) hb
  obtain ⟨t, ht⟩ := exists_isDiagPowersAtP (E := E) (N := N) p
  obtain ⟨Jm, hJm'⟩ := exists_lowerIwahori_subgroup p b Kt J hJ
  obtain ⟨hT, hJm, hG⟩ := hData E N hN p b hb1 Kt hKt Np T₁ J Jm t hNp hT₁ hJ hJm' ht
  obtain ⟨V, _, _, σ, v, ell, σℂ, B, _, _, hV, hB⟩ :=
    hb₀ b (le_trans (le_max_left _ _) hb) Np T₁ J Jm hT hJm hNp hT₁ hJ hJm' lam hlam
  have hyp : SchwartzLifting.Hyp p Np J Jm T₁ t σ hJm hT lam v ell := { hG, hV with }
  have hσ : ∀ j : J, (j : ArithmeticGroupCohomology.GLa E N) ∈ Jt → σ j = 1 := fun j hj =>
    contragredientLattice_act_eq_one hι hB j fun w hw => ((hJt _).1 hj w).1 hw
  obtain ⟨t₀, hθ, c₁, hc₁⟩ := hDual hOrb hHom E N hN p b hb1 Kt hKt Np T₁ J Jt t hNp hT₁ hJ hJt ht O hp hfin ι hι
    V σ W ρ σℂ B hB T opO hsupp hhecke Tc β hβ hspan θ L hLK hLχ a ha n hdies
  have hH := fun (M : Type) [AddCommGroup M] [Module O M] =>
    hHA E N hN p b hb1 Kt hKt Np T₁ J Jt t hNp hT₁ hJ hJt ht O σ hσ (opO t₀) (hsupp t₀) (hhecke t₀) M
  have hfg : Module.Finite O (groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))) (n - 1)) :=
    hShap p Np J Jm T₁ t σ hJm hT lam v ell hyp (M := O) (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) (hOrb E N J hG.compactJ hG.openJ)
      (fun g W hW i => hHom E N J hG.compactJ hG.openJ g O W hW i) (n - 1)
  obtain ⟨c₂, hc₂⟩ := tors_bound (p : O) hp (groupHomology (Rep.of (SchwartzLifting.leftTranslationRep₄ O J σ (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N))) (n - 1))
  have hp0 : ι (p : O) ≠ 0 := by rw [map_natCast]; exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨algebraMap O T ((p : O) ^ (2 * max c₁ c₂)) * t₀, ?_, ?_⟩
  · rw [hβ, map_mul, AlgHom.commutes, map_pow]
    exact mul_ne_zero (pow_ne_zero _ hp0) hθ
  · intro M _ _ _ f hf
    have hL := hLift (M := M) p Np J Jm T₁ t σ hJm hT lam v ell hyp (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) n
    refine kill Np J T₁ σ lam ell t (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) n (opO t₀) ((p : O) ^ (2 * max c₁ c₂)) hG.closedN hG.openJ
      hL.1 hL.2 (fun F hF => (hH M F hF).1) (fun F hF l => (hH M F hF).2 ell l) ?_ f ?_
    · refine hUCT p J σ hG.compactJ hG.openJ (opO t₀) (fun M' _ _ F hF => (hH M' F hF).1)
        (ArithmeticGroupCohomology.rationalToAdelicGL₅ E N) n (max c₁ c₂) ?_ ?_ M _ (fun F g => rfl)
      · intro g hg y
        have h0 := hc₁ g hg y
        rw [← Nat.sub_add_cancel (le_max_left c₁ c₂), pow_add, mul_smul, h0, smul_zero]
      · intro y hy
        rw [← Nat.sub_add_cancel (le_max_right c₁ c₂), pow_add, mul_smul, hc₂ y hy, smul_zero]
    · intro φ g
      rw [hf φ g, ← Algebra.smul_def, map_smul]

end ArtinAllFieldsProofs.P3_11
