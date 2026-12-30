import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ConjugateSelfDualCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AlgebraicCharacterExistence.Defs

set_option autoImplicit false

open scoped NumberField Pointwise Classical
open NumberField IsDedekindDomain DworkFamily.St ArtinGalois.Data
noncomputable section
namespace ArtinGaloisProofs.AlgebraicCharacterExistence₂

theorem unit_norm {x : WeilDeligneTheory.Pt} {u : x.Kˣ} (hu : u ∈ WeilDeligneTheory.F.CompletionUnits x.v) : ‖(u : x.K)‖ = 1 := by
  rw [LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, WeilDeligneTheory.F.mem_completionUnits_iff_ord.1 hu]; simp

theorem charsP (h0 : V0P) (hL : LocOrd) : CharsP := by
  intro p _ E K _ _ j hp _ _ _ hu m hm
  obtain ⟨v₀, p0, p1, q0, q1⟩ := h0 K p hp hu
  obtain ⟨ψ, h1, h2, h3⟩ := LocalLanglandsCorrespondence.ch.exists_th (K := K) v₀ ∅ (fun _ => 1) (fun _ h => absurd h (Finset.notMem_empty _))
    (fun w => m w.1.embedding) (fun w => LocalLanglandsCorrespondence.ch.mapPlace_complexConj_complexConj w)
  have alg : LocalCoefficients.Alg ψ fun τ => -m τ := LocalCoefficients.Gal.alg_of_loc (fun w => isEmptyElim w) fun w z => by
    show (ψ.χ ((1, Pi.mulSingle w z), 1) : ℂ) = _
    rw [h2, Finset.prod_eq_single w (fun w' _ h => by simp [h]) (by simp)]
    simp only [Pi.mulSingle_eq_same, Units.val_zpow_eq_zpow_val, Units.val_div_eq_div_val, AutomorphicRepresentationsGL.unitsConj_val, hm,
      neg_neg]
    rw [div_zpow, zpow_neg, div_eq_mul_inv]
  have unr : ∀ v : AutomorphicTensorProduct.Pl K, v ≠ v₀ → AutomorphicTensorProduct.cv v ≠ v₀ → ∀ u ∈ WeilDeligneTheory.F.CompletionUnits v, ψ.loc v u = 1 := fun v a b u hu' => by
    have := h3 v u a (by rw [LocalLanglandsCorrespondence.ch.mapPlace_complexConj]; exact b) (by simp) (unit_norm (x := WeilDeligneTheory.ptV K v) hu')
    simpa using this
  have hov : ∀ (P : Ideal Zb) (hP : P.IsMaximal), (p : Zb) ∈ P → (p : 𝓞 K) ∈ (AutomorphicRepresentationsGL.ptk K P hP).v.asIdeal :=
    fun P hP hpP => by
      rw [← (AutomorphicRepresentationsGL.ptk K P hP).ov]
      show (p : 𝓞 K) ∈ Ideal.comap (algebraMap (𝓞 K) Zb) P
      exact Ideal.mem_comap.2 (by simpa using hpP)
  have key3 : ∀ v : AutomorphicTensorProduct.Pl K, (p : 𝓞 K) ∈ v.asIdeal → ∀ u ∈ WeilDeligneTheory.F.CompletionUnits v, ψ.loc v u = 1 := fun v hv =>
    unr v (fun e => p0 (e ▸ hv)) (fun e => p1 (by rw [← e, AutomorphicTensorProduct.conjPlace_conjPlace₂]; exact hv))
  have key4 : ∀ v : AutomorphicTensorProduct.Pl K, ∃ n : ℕ, 0 < n ∧ Nat.Coprime n p ∧ ∀ u ∈ WeilDeligneTheory.F.CompletionUnits v, ψ.loc v u ^ n = 1 := by
    intro v
    by_cases e0 : v = v₀
    · subst e0; exact hL K ψ v p p0 q0
    by_cases e1 : AutomorphicTensorProduct.cv v = v₀
    · have e2 : v = AutomorphicTensorProduct.cv v₀ := by rw [← e1, AutomorphicTensorProduct.conjPlace_conjPlace₂]
      subst e2; exact hL K ψ (AutomorphicTensorProduct.cv v₀) p p1 q1
    exact ⟨1, one_pos, Nat.coprime_one_left _, fun u hu' => by rw [pow_one]; exact unr _ e0 e1 u hu'⟩
  exact ⟨ψ, alg, h1, fun P hP j' hj' _ => key3 _ (hov P hP (LarsenPink.Ind.mem hj')), fun P hP _ => key4 _⟩

end ArtinGaloisProofs.AlgebraicCharacterExistence₂
