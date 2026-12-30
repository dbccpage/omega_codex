import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.EisensteinLocus
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.CyclicChains
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8E_pol
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal DecompositionGroupAt Ine)

theorem coeff_prod {n : ℕ} {R : Type} [CommRing R] (α : Fin n → R) (k : ℕ) :
    (∏ j, (1 - C (α j) * X) : R[X]).coeff k = (-1) ^ k * ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ t, α j := by
  have e : (∏ j, (1 - C (α j) * X) : R[X])
      = ∑ t ∈ (Finset.univ : Finset (Fin n)).powerset, C ((-1) ^ t.card * ∏ j ∈ t, α j) * X ^ t.card := by
    simp_rw [sub_eq_add_neg]
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.prod_neg, Finset.prod_mul_distrib, Finset.prod_const, map_mul, map_pow, map_neg, map_one, map_prod]
    ring
  rw [e, finsetSum_coeff, Finset.mul_sum, Finset.powersetCard_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : t.card = k
  · rw [if_pos h, if_pos h.symm, h]
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem map_eisensteinProduct {n : ℕ} {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (α : Fin n → R) :
    f (ProperSubsetEulerProduct α) = ProperSubsetEulerProduct (fun i => f (α i)) := by
  simp [ProperSubsetEulerProduct, map_prod]

theorem Ef_comp_perm {n : ℕ} {R : Type} [CommRing R] (α : Fin n → R) (e : Equiv.Perm (Fin n)) :
    ProperSubsetEulerProduct (α ∘ e) = ProperSubsetEulerProduct α := by
  unfold ProperSubsetEulerProduct
  refine Finset.prod_equiv (Equiv.finsetCongr e) (fun J => ?_) (fun J _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.finsetCongr_apply]
    rw [Ne, Ne, Ne, Ne, Finset.map_eq_empty]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨a, fun h => b (Finset.map_injective e.toEmbedding (by rw [h, Finset.map_univ_equiv]))⟩
    · rintro ⟨a, b⟩
      exact ⟨a, fun h => b (by rw [h, Finset.map_univ_equiv])⟩
  · simp [Finset.prod_map]

attribute [local irreducible] ProperSubsetEulerProduct in
theorem exists_isEisensteinPolynomial (n : ℕ) : ∃ Q, IsEisensteinPolynomial n Q := by
  let P : MvPolynomial (Fin n) ℤ := ProperSubsetEulerProduct MvPolynomial.X
  have hP : MvPolynomial.IsSymmetric P := fun e => by
    show MvPolynomial.rename e (ProperSubsetEulerProduct MvPolynomial.X) = ProperSubsetEulerProduct MvPolynomial.X
    have h1 := map_eisensteinProduct (MvPolynomial.rename e : MvPolynomial (Fin n) ℤ →ₐ[ℤ] MvPolynomial (Fin n) ℤ).toRingHom MvPolynomial.X
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at h1
    rw [h1]
    exact Ef_comp_perm (MvPolynomial.X : Fin n → MvPolynomial (Fin n) ℤ) e
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (R := ℤ) (n := n) (by simp)
    ⟨P, hP⟩
  refine ⟨MvPolynomial.aeval (fun i : Fin n => (-1 : MvPolynomial ℕ ℤ) ^ ((i : ℕ) + 1) * MvPolynomial.X ((i : ℕ) + 1)) q, ?_⟩
  intro R _ α
  have hv := congrArg (fun x : MvPolynomial.symmetricSubalgebra (Fin n) ℤ => MvPolynomial.aeval α x.val) hq
  simp only [MvPolynomial.esymmAlgHom_apply] at hv
  rw [MvPolynomial.comp_aeval_apply] at hv
  have hr : MvPolynomial.aeval α P = ProperSubsetEulerProduct α := by
    have h1 := map_eisensteinProduct (MvPolynomial.aeval α : MvPolynomial (Fin n) ℤ →ₐ[ℤ] R).toRingHom MvPolynomial.X
    simpa using h1
  rw [← hr, ← hv, MvPolynomial.comp_aeval_apply]
  congr 2
  funext i
  rw [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, coeff_prod, ← mul_assoc, ← mul_pow,
    neg_one_mul, neg_neg, one_pow, one_mul]
  simp [MvPolynomial.esymm]

variable {K K' : Fld} [NumberField K] [NumberField K']

theorem fibre_fin (h : K ≤ K') (v : RamanujanSelberg.Pl K) : {w : RamanujanSelberg.Pl K' | AutomorphicTensorProduct.und h w = v}.Finite := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : Finite (v.asIdeal.primesOver (𝓞 K')) := (Algebra.QuasiFinite.finite_primesOver v.asIdeal).to_subtype
  exact Set.finite_coe_iff.1 (Finite.of_equiv _ (BaseChangeAndInduction.Q.fib h v).symm)

theorem exists_lies (w : RamanujanSelberg.Pl K') : ∃ P, Lies P w := by
  have := w.isMaximal
  obtain ⟨P, hP, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Zb) w.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K') Zb)]; exact bot_le)
  exact ⟨P, hP, e⟩

theorem lies_place_below (h : K ≤ K') {w : RamanujanSelberg.Pl K'} {P : Ideal Zb} (hP : Lies P w) : Lies P (AutomorphicTensorProduct.und h w) :=
  ⟨hP.1, AutomorphicTensorProduct.under_eq_placeUnder_of_under hP.2⟩

theorem deg_one (h : K ≤ K') (w : RamanujanSelberg.Pl K') (hq : (Ideal.absNorm w.asIdeal).Prime) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (AutomorphicTensorProduct.und h w).asIdeal ∧
      (letI := (AutomorphicRepresentationsGL.incl h).toAlgebra; w.asIdeal.inertiaDeg (𝓞 K) = 1) := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have : w.asIdeal.LiesOver (AutomorphicTensorProduct.und h w).asIdeal := ⟨((AutomorphicTensorProduct.placeBelow_eq_iff₃ h w _).1 rfl).symm⟩
  have e := Ideal.absNorm_pow_inertiaDeg (AutomorphicTensorProduct.und h w).asIdeal w.asIdeal
  rw [← e] at hq
  have f1 : w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    by_contra f
    exact Nat.Prime.not_prime_pow' f hq
  rw [f1, pow_one] at e
  exact ⟨e.symm, f1⟩

theorem dec_le (h : K ≤ K') (w : RamanujanSelberg.Pl K') (hu : AutomorphicTensorProduct.UnrIn h (AutomorphicTensorProduct.und h w)) (hq : (Ideal.absNorm w.asIdeal).Prime)
    {P : Ideal Zb} (hP : Lies P w) : DecompositionGroupAt P ⊓ Gal K ≤ Gal K' := by
  letI := (AutomorphicRepresentationsGL.incl h).toAlgebra
  haveI : IsScalarTower K K' Qb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := hP.1
  have he := (BaseChangeAndInduction.Q.ramification_inertia_unramified_place h _).1 hu _ (BaseChangeAndInduction.Q.mem_primesOver h (lies_place_below h hP).2)
  have hf : (P.under (𝓞 K')).inertiaDeg (𝓞 K) = 1 := by rw [hP.2]; exact (deg_one h w hq).2
  have := (CharactersWithLocalConditions.dict K K' P).2.1 ⟨he, hf⟩
  rwa [CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal, CharactersWithLocalConditions.galoisFixingSubgroupOfAlgebra_eq_gal] at this

theorem nullSeq_place_below (h : K ≤ K') (w : ℕ → RamanujanSelberg.Pl K') (hw : NullSeq w) (g : ℕ → ℕ) (hg : Tendsto g atTop atTop)
    (hi : Function.Injective fun k => AutomorphicTensorProduct.und h (w (g k))) : NullSeq fun k => (AutomorphicTensorProduct.und h (w (g k)) : RamanujanSelberg.Pl K) := by
  refine ⟨hi, fun k => ?_, fun L hKL fdL hc => ?_⟩
  · rw [← (deg_one h _ (hw.2.1 _)).1]
    exact hw.2.1 _
  · haveI := fdL
    have hsup : Gal (L ⊔ K') = Gal L ⊓ Gal K' := IntermediateField.fixingSubgroup_sup
    have hK : Gal K' ≤ Gal K := IntermediateField.fixingSubgroup_antitone h
    have e1 := hg.eventually (hw.2.2 (L ⊔ K') le_sup_right inferInstance fun a ha b hb => by
      rw [hsup]
      exact ⟨hc a (hK ha) b (hK hb), (Gal K').mul_mem ((Gal K').mul_mem ((Gal K').mul_mem ha hb)
        ((Gal K').inv_mem ha)) ((Gal K').inv_mem hb)⟩)
    have e2 : ∀ᶠ k in atTop, AutomorphicTensorProduct.UnrIn h (AutomorphicTensorProduct.und h (w (g k))) :=
      (hi.tendsto_cofinite.mono_left atTop_le_cofinite).eventually (CMBaseChange.eventually_unramifiedIn h)
    filter_upwards [e1, e2] with k h1 h2 P hP t ht
    obtain ⟨P', hP'⟩ := exists_lies (w (g k))
    haveI := hP.1
    haveI := hP'.1
    obtain ⟨s, hs, rfl⟩ := CharactersWithLocalConditions.trans_primes K P' P ((lies_place_below h hP').2.trans hP.2.symm)
    obtain ⟨tD, tk⟩ := Subgroup.mem_inf.1 ht
    have xk : s⁻¹ * t * s ∈ Gal K := (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hs) tk) hs
    have xD : s⁻¹ * t * s ∈ DecompositionGroupAt P' := AutomorphyLiftingStatement.mem_Dec_smul.1 tD
    have x' := dec_le h _ h2 (hw.2.1 _) hP' (Subgroup.mem_inf.2 ⟨xD, xk⟩)
    have xL : s⁻¹ * t * s ∈ Gal L := by
      have := h1 P' hP' (Subgroup.mem_inf.2 ⟨xD, x'⟩)
      rw [hsup] at this
      exact this.1
    have := (Gal L).mul_mem (hc s hs _ xk) xL
    simpa [mul_assoc] using this

end ArtinGaloisProofs.F8E_pol

namespace ArtinGalois.Fam
open ArtinGaloisProofs.F8E_pol

theorem existsEisensteinPolynomial_holds : ExistsEisensteinPolynomial := exists_isEisensteinPolynomial

theorem l7b_holds : L7b := by
  intro p _ K K' _ _ n H H' hle hH ⟨w, α, hw, hα, hn⟩
  obtain ⟨ε, εp, hf⟩ : ∃ ε > 0, ∃ᶠ m in atTop, ε ≤ ‖ProperSubsetEulerProduct (α m)‖ := by
    rw [NormedAddCommGroup.tendsto_atTop] at hn
    push Not at hn
    obtain ⟨ε, εp, hf⟩ := hn
    exact ⟨ε, εp, frequently_atTop.2 fun N => by simpa using hf N⟩
  have hgood := hf.and_eventually (hα.and ((hw.1.tendsto_cofinite.mono_left atTop_le_cofinite).eventually hH))
  have hinf : {m | ε ≤ ‖ProperSubsetEulerProduct (α m)‖ ∧ (H' (w m) = ∏ i, (1 - Polynomial.C (α m i) * Polynomial.X) ∧
      ∀ v, LiesOverWithResidueDegree (w m) v 1 → H' (w m) = H v)}.Infinite := Nat.frequently_atTop_iff_infinite.1 hgood
  have himg := (hinf.image hw.1.injOn)
  have himg2 : ((fun u => (AutomorphicTensorProduct.und hle u : RamanujanSelberg.Pl K)) '' (w '' {m | ε ≤ ‖ProperSubsetEulerProduct (α m)‖ ∧
      (H' (w m) = ∏ i, (1 - Polynomial.C (α m i) * Polynomial.X) ∧
      ∀ v, LiesOverWithResidueDegree (w m) v 1 → H' (w m) = H v)})).Infinite := by
    intro hfin
    exact himg ((hfin.biUnion fun v _ => fibre_fin hle v).subset fun u hu => Set.mem_biUnion ⟨u, hu, rfl⟩ rfl)
  let e := himg2.natEmbedding
  have hs : ∀ k, ∃ m, (ε ≤ ‖ProperSubsetEulerProduct (α m)‖ ∧ (H' (w m) = ∏ i, (1 - Polynomial.C (α m i) * Polynomial.X) ∧
      ∀ v, LiesOverWithResidueDegree (w m) v 1 → H' (w m) = H v)) ∧ AutomorphicTensorProduct.und hle (w m) = (e k).1 := fun k => by
    obtain ⟨_, ⟨m, hm, rfl⟩, h⟩ := (e k).2
    exact ⟨m, hm, h⟩
  choose g hg he using hs
  have hi : Function.Injective fun k => AutomorphicTensorProduct.und hle (w (g k)) := fun a b h => by
    simp only [he] at h
    exact e.injective (Subtype.ext h)
  have gi : Function.Injective g := fun a b h => hi (by simp only [h])
  refine ⟨_, fun k => α (g k), nullSeq_place_below hle w hw g gi.nat_tendsto_atTop hi, Eventually.of_forall fun k => ?_, fun t => ?_⟩
  · obtain ⟨P, hP⟩ := exists_lies (w (g k))
    have hd : LiesOverWithResidueDegree (w (g k)) (AutomorphicTensorProduct.und hle (w (g k))) 1 :=
      ⟨⟨P, hP.1, hP.2, (lies_place_below hle hP).2⟩, by rw [pow_one]; exact (deg_one hle _ (hw.2.1 _)).1⟩
    rw [← (hg k).2.2 _ hd, (hg k).2.1]
  · obtain ⟨N, hN⟩ := (NormedAddCommGroup.tendsto_atTop.1 t) ε εp
    have := hN N le_rfl
    rw [sub_zero] at this
    exact absurd (hg N).1 (not_le.2 this)

end ArtinGalois.Fam
