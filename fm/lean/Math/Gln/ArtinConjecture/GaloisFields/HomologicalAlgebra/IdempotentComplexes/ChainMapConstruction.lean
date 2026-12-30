import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.InversePairs
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LimitIsomorphism
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam
open DworkFamily.St (Ql)

set_option maxHeartbeats 800000 in
theorem core_main : ArtinGalois.Fam.Core := by
  unfold ArtinGalois.Fam.Core
  intro B A I rankAtPoint rkZ dY dZ ι κ τ _ _ uZ nZ tY tZ huZ hnZ _ _ hdY hdZ hb hn1 _ hI hfin hcomp hcm hlev
  have hp1 : ‖((B.p : ℕ) : Ql B.p)‖ < 1 := by
    have e : ((B.p : ℕ) : Ql B.p) = (((B.p : ℕ) : ℚ_[B.p]) : Ql B.p) := by
      exact (map_natCast _ _).symm
    rw [e, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  have hp0 : 0 ≤ ‖((B.p : ℕ) : Ql B.p)‖ := norm_nonneg _
  have hmono : ∀ m, I (m + 1) ≤ I m := fun m a ha => by
    rw [hI] at ha ⊢
    exact ha.trans (pow_le_pow_of_le_one hp0 hp1.le (Nat.le_succ m))
  have hsep : ∀ a : A, (∀ m, a ∈ I m) → a = 0 := fun a ha => by
    have hle : ‖(a : Ql B.p)‖ ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1)
        (Filter.Eventually.of_forall fun m => (hI m a).mp (ha m))
    have : (a : Ql B.p) = 0 := norm_le_zero_iff.mp hle
    exact Subtype.ext this
  obtain ⟨m0, hm0⟩ := hb
  have hrkZ : ∀ i, m0 < i → rkZ i = 0 := fun i hi => (hm0 i hi).2
  have fU := fun j => ArtinGaloisProofs.CompleteRingCompactness.exists_fitting_idempotent_chainMap B A I hn1 hI hp1 hfin hcomp hsep m0 hrkZ (huZ j)
  choose eU vU heU hvU hpU hmU hrU using fU
  have fN := fun k => ArtinGaloisProofs.CompleteRingCompactness.exists_fitting_idempotent_chainMap B A I hn1 hI hp1 hfin hcomp hsep m0 hrkZ (hnZ k)
  choose eN vN heN hvN hpN hmN hrN using fN
  let p : ι ⊕ κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A := Sum.elim eU (fun k i => 1 - eN k i)
  have hp : ∀ x, IsCM dZ dZ (p x) := by
    rintro (j | k)
    · exact heU j
    · exact isChainMap_sub_of_isChainMap isChainMap_id (heN k)
  have hpp : ∀ x i, p x i * p x i = p x i := by
    rintro (j | k) i
    · exact (hpU j i).1
    · exact IsIdempotentElem.one_sub (a := eN k i) (hpN k i).1
  let q : ι ⊕ κ → ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A := Sum.elim uZ nZ
  have hc0 : ∀ x y : (ι ⊕ κ) ⊕ τ, CommuteUpToHomotopy dZ (Sum.elim (Sum.elim uZ nZ) tZ x) (Sum.elim (Sum.elim uZ nZ) tZ y) := hcm
  have L2 : ∀ a : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) A, (∀ y, CommuteUpToHomotopy dZ a (q y)) → ∀ y, CommuteUpToHomotopy dZ a (p y) := by
    rintro a h (j | k)
    · exact hc_lift I hmono hfin hcomp hsep m0 hrkZ (huZ j)
        (fun m => by obtain ⟨N, -, hN⟩ := hmU j m; exact ⟨N, fun i => (hN i).1⟩) (h (Sum.inl j))
    · exact hc_one_sub (hc_lift I hmono hfin hcomp hsep m0 hrkZ (hnZ k)
        (fun m => by obtain ⟨N, -, hN⟩ := hmN k m; exact ⟨N, fun i => (hN i).1⟩) (h (Sum.inr k)))
  have Hpp : ∀ x y, CommuteUpToHomotopy dZ (p x) (p y) := fun x y =>
    L2 (p x) (fun y' => hc_symm (L2 (q y') (fun x' => hc0 (Sum.inl y') (Sum.inl x')) x)) y
  have Htp : ∀ t y, CommuteUpToHomotopy dZ (tZ t) (p y) := fun t => L2 (tZ t) (fun y => hc0 (Sum.inr t) (Sum.inl y))
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (ι ⊕ κ)
  let σ : Fin n → ι ⊕ κ := eqv.symm
  let P := PartialIdempotentProduct σ p n
  have hP : IsCM dZ dZ P := isCM_Qp hp n
  have hPP := Qp_mul_self_homotopic (σ := σ) hp hpp Hpp n
  have HtP : ∀ t, CommuteUpToHomotopy dZ (tZ t) P := fun t => HC_Qp hp (Htp t) n
  obtain ⟨E, vE, hE, hvE, hEprop, hEmod, -⟩ := ArtinGaloisProofs.CompleteRingCompactness.exists_fitting_idempotent_chainMap B A I hn1 hI hp1 hfin hcomp hsep m0 hrkZ hP
  have hEE : ∀ i, E i * E i = E i := fun i => (hEprop i).1
  have hEP : MatrixFamiliesHomotopic dZ dZ E P := ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_of_forall_quotient₂ I hmono hfin hcomp hsep m0 (fun i hi => ⟨hrkZ i hi, hrkZ i hi⟩)
    dZ dZ E P (fun m => by
      obtain ⟨N, hN0, hN⟩ := hEmod m
      have := ArtinGaloisProofs.CompleteRingCompactness.matrixFamiliesHomotopic_map₂ (pow_of_idem hP hPP N hN0) (Ideal.Quotient.mk (I m))
      exact matrixFamiliesHomotopic_congr this (fun i => (hN i).1.symm) (fun i => rfl))
  have HtE : ∀ t, CommuteUpToHomotopy dZ (tZ t) E := fun t => hc_lift I hmono hfin hcomp hsep m0 hrkZ hP
    (fun m => by obtain ⟨N, -, hN⟩ := hEmod m; exact ⟨N, fun i => (hN i).1⟩) (HtP t)
  have hσ : Function.Surjective σ := eqv.symm.surjective
  have hpU' : ∀ j i, eU j i * eU j i = eU j i := fun j i => (hpU j i).1
  have hpN' : ∀ k i, eN k i * eN k i = eN k i := fun k i => (hpN k i).1
  have hne : ∀ m, ∃ g gb, Good dY dZ E tY tZ (Ideal.Quotient.mk (I m)) g gb := by
    intro m
    obtain ⟨F, hF, hFH, htF⟩ := hlev m
    refine good_level _ hdY hdZ hE hEE HtE m0 hm0 F hF (fun i => (hFH i).1) (fun i => ?_) htF
    ext v
    rw [(hFH i).2, gen_range σ hσ p hp hpp Hpp hE hEP _ i v, Submodule.mem_inf, Submodule.mem_iInf,
      Submodule.mem_iInf, Sum.forall]
    have eU' : ∀ j, LinearMap.range (cohomologyMapOfChainMap ((hp (Sum.inl j)).map (Ideal.Quotient.mk (I m))) i) =
        fittingInvertiblePart (cohomologyMapOfChainMap ((huZ j).map (Ideal.Quotient.mk (I m))) i) := fun j => by
      obtain ⟨N, hN0, hN⟩ := hmU j m
      exact rangeU _ (huZ j) (hp (Sum.inl j)) hN0 (fun i => (hN i).1) (fun i => (hN i).2) i
    have eN' : ∀ k, LinearMap.range (cohomologyMapOfChainMap ((hp (Sum.inr k)).map (Ideal.Quotient.mk (I m))) i) =
        fittingNilpotentPart (cohomologyMapOfChainMap ((hnZ k).map (Ideal.Quotient.mk (I m))) i) := fun k => by
      obtain ⟨N, hN0, hN⟩ := hmN k m
      exact rangeN _ (hnZ k) (heN k) (hp (Sum.inr k)) (fun i => rfl) (hpN' k) hN0 (fun i => (hN i).1)
        (fun i => (hN i).2) i
    simp only [eU', eN']
  have hdec : ∀ m g gb, Good dY dZ E tY tZ (Ideal.Quotient.mk (I (m + 1))) g gb →
      Good dY dZ E tY tZ (Ideal.Quotient.mk (I m)) (fun i => (g i).map (Ideal.Quotient.factor (hmono m)))
        (fun i => (gb i).map (Ideal.Quotient.factor (hmono m))) := by
    intro m g gb hg
    have := good_comp _ (Ideal.Quotient.factor (hmono m)) hg
    rwa [Ideal.Quotient.factor_comp_mk] at this
  obtain ⟨G, Gb, hw⟩ := koenig I hmono hfin hcomp m0 hm0 (fun m g gb => Good dY dZ E tY tZ (Ideal.Quotient.mk (I m)) g gb)
    hdec hne
  obtain ⟨hG, hGb, HGb, HGG⟩ := good_A I hmono hfin hcomp hsep m0 hm0 G Gb hw
  refine ⟨G, hG, fun i => ?_, fun t m => matrixFamiliesHomotopic_congr ((hw m).2.2.2.2 t) (fun i => Matrix.map_mul.symm)
    (fun i => Matrix.map_mul.symm)⟩
  obtain ⟨hinj, hrG⟩ := good_Q A.subtype hG hGb hE HGb HGG i
  refine ⟨hinj, ?_⟩
  rw [hrG]
  ext v
  rw [gen_range σ hσ p hp hpp Hpp hE hEP _ i v, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_iInf, Sum.forall]
  have eU' : ∀ j, LinearMap.range (cohomologyMapOfChainMap ((hp (Sum.inl j)).map A.subtype) i) =
      unitPart (B := B) (cohomologyMapOfChainMap ((huZ j).map A.subtype) i) := fun j => by
    have e := cohomologyMap_congr ((hp (Sum.inl j)).map A.subtype) ((heU j).map A.subtype) (fun _ => rfl) i
    rw [e]; exact (hrU j i).1
  have eN' : ∀ k, LinearMap.range (cohomologyMapOfChainMap ((hp (Sum.inr k)).map A.subtype) i) =
      nilPart (B := B) (cohomologyMapOfChainMap ((hnZ k).map A.subtype) i) := fun k => by
    rw [rangeSub _ (heN k) (hp (Sum.inr k)) (fun i => rfl) (hpN' k) i]; exact (hrN k i).2
  simp only [eU', eN']

end ArtinGaloisProofs.IdempotentComplexCone
