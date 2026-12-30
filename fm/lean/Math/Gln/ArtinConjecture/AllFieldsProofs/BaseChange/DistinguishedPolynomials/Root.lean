import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace ArtinAllFieldsProofs.DistinguishedPolynomialComparison
open ArtinSoluble Iwasawa IsLocalRing Polynomial ArtinAllFields

variable {p : ℕ} [Fact p.Prime] {O B G H : Type} [CommRing O] [hO : IsCoef p O] [CommRing B] [CommGroup G] [TopologicalSpace G]
  [hG : IsFiniteZpModule p G] [CommGroup H] [TopologicalSpace H] [hH : IsFiniteZpModule p H]
include hO hG

include hH in
theorem exists_extend (y : Pt O G B) (J : Ideal B) [IsAdicComplete J B] (χ : H →* Bˣ) (hχ : AdicCont J χ) :
    ∃ z : Pt O (G × H) B, z.fst = y ∧ ∀ h, (z.snd.chr h : B) = χ h := by
  refine ⟨(y.germ H).map (eval (.id B) J χ hχ), ?_, fun h => ?_⟩
  · refine ((y.germ H).map_pull (eval (.id B) J χ hχ) (.inl G H)).trans ?_
    rw [show (y.germ H).pull (.inl G H) = _ from Pt.germ_fst y, Pt.map_map]
    refine RingHom.ext fun a => ?_
    simp [Pt.map]
  · simp [Pt.germ_of, Pt.coe_chr, Pt.map, Pt.pull]

include hH in
theorem exists_param {ι : Type} [Finite ι] {g : ι → H} (hg : IsFreeFamily p g) (y : Pt O G B) (J : Ideal B) [IsAdicComplete J B]
    (hp : (p : B) ∈ J) (b : ι → B) (hb : ∀ i, b i - 1 ∈ J) :
    ∃ z : Pt O (G × H) B, z.fst = y ∧ ∀ i, (z.snd.chr (g i) : B) = b i := by
  obtain ⟨χ, hχ, -, h1⟩ := hg.exists_char J hp b hb
  obtain ⟨z, e, h⟩ := exists_extend y J χ hχ
  exact ⟨z, e, fun i => (h _).trans (h1 i)⟩

set_option maxHeartbeats 1000000 in
theorem exists_root (y : Pt O G B) (I : Ideal B) [IsAdicComplete I B] (hp : (p : B) ∈ I) (W₀ : (Iwasawa O G)[X])
    (hm : W₀.Monic) (hd : ∀ i, ¬ IsUnit ((W₀ - (X - 1) ^ W₀.natDegree).coeff i)) (W : B[X]) (hW : W.Monic)
    (h : ∀ i, W.coeff i - y (W₀.coeff i) ∈ I) :
    ∃ z : Pt O (G × Multiplicative ℤ_[p]) (AdjoinRoot W),
      z.fst = y.map (AdjoinRoot.of W) ∧ (z.snd.chr (.ofAdd 1) : AdjoinRoot W) = AdjoinRoot.root W := by
  classical
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton (AdjoinRoot W) := subsingleton_of_zero_eq_one (by
      rw [← map_zero (AdjoinRoot.of W), ← map_one (AdjoinRoot.of W), Subsingleton.elim (0 : B) 1])
    exact ⟨(y.map (AdjoinRoot.of W)).pull (.fst _ _), RingHom.ext fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have one : (1 : B) ∉ I := fun e => one_ne_zero ((inferInstance : IsHausdorff I B).haus (1 : B) fun n => by
    rw [(Ideal.eq_top_iff_one I).2 e, Ideal.top_pow]; simp [SModEq.zero])
  set d := W₀.natDegree with hdd
  have ed : W.natDegree = d := by
    rcases lt_trichotomy W.natDegree d with l | l | l
    · refine absurd ?_ one
      have := h d
      rw [coeff_eq_zero_of_natDegree_lt l, show W₀.coeff d = 1 from hm.coeff_natDegree, map_one, zero_sub] at this
      exact neg_mem_iff.1 this
    · exact l
    · refine absurd ?_ one
      simpa [coeff_eq_zero_of_natDegree_lt l, hW.coeff_natDegree] using h W.natDegree
  let e : Fin d → Multiplicative (Fin d → ℤ_[p]) := fun i => .ofAdd (Pi.single i 1)
  obtain ⟨y', y1, y2⟩ := exists_param (g := e) (IsFreeFamily.of_hom (.id _) fun i => rfl) y I hp
    (fun i => 1 + (W.coeff i - y (W₀.coeff i))) fun i => by simpa using h i
  let A := Iwasawa O (G × Multiplicative (Fin d → ℤ_[p]))
  let t : Fin d → A := fun i => of O (1, e i) - 1
  let k : Iwasawa O G →+* A := (push O (.inl G _)).toRingHom
  let P : A[X] := W₀.map k + ∑ i : Fin d, C (t i) * X ^ (i : ℕ)
  have dk : (W₀.map k).degree = d := by
    rw [degree_eq_natDegree (hm.map k).ne_zero, hm.natDegree_map]
  have Pm : P.Monic := (hm.map k).add_of_left (dk ▸ degree_sum_fin_lt t)
  have PW : P.map y' = W := by
    ext n
    have yk : y' (k (W₀.coeff n)) = y (W₀.coeff n) := RingHom.congr_fun y1 _
    have yt (i : Fin d) : y' (t i) = W.coeff i - y (W₀.coeff i) := by
      have := y2 i
      simp only [Pt.chr_pull, Pt.coe_chr] at this
      simp [t, map_sub] 
      exact sub_eq_iff_eq_add'.2 this
    simp only [P, coeff_map, coeff_add, map_add, finsetSum_coeff, coeff_C_mul_X_pow, map_sum, apply_ite y', yk, yt, map_zero]
    by_cases hn : n < d
    · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun i _ ne => if_neg fun e => ne (Fin.ext e.symm)) (by simp), if_pos rfl]
      simp
    · rw [Finset.sum_eq_zero fun i _ => if_neg fun e => hn (e.trans_lt i.2), add_zero]
      rcases eq_or_lt_of_le (not_lt.1 hn) with rfl | l
      · rw [hdd, hm.coeff_natDegree, map_one, ← hdd, ← ed, hW.coeff_natDegree]
      · rw [coeff_eq_zero_of_natDegree_lt l, coeff_eq_zero_of_natDegree_lt (ed.trans_lt l), map_zero]
  let C₁ := AdjoinRoot P
  let J₀ : Ideal C₁ := (maximalIdeal A).map (AdjoinRoot.of P)
  have fin : (AdjoinRoot.of P).Finite := RingHom.finite_algebraMap.2 Pm.finite_adjoinRoot
  have c₀ : IsAdicComplete J₀ C₁ := complete_of_finite inferInstance fin
  have : IsNoetherianRing C₁ := inferInstanceAs (IsNoetherianRing (AdjoinRoot P))
  have tm (i : Fin d) : t i ∈ maximalIdeal A := by
    rw [maximalIdeal_eq]; exact of_sub_one_mem_adicIdeal _ _
  have Pd (n : ℕ) : ((X - 1) ^ d - P).coeff n ∈ maximalIdeal A := by
    have : ((X - 1) ^ d - P).coeff n = - k ((W₀ - (X - 1) ^ d).coeff n) - (∑ i : Fin d, C (t i) * X ^ (i : ℕ)).coeff n := by
      rw [← coeff_map]; simp [P, Polynomial.map_sub, Polynomial.map_pow]; ring
    rw [this]
    refine sub_mem (neg_mem (show k _ ∈ maximalIdeal A from fun u => hd n ((Iwasawa.isUnit_iff _).2 ?_))) ?_
    · have := (Iwasawa.isUnit_iff _).1 u
      simpa [k, aug_push] using this
    simp only [finsetSum_coeff, coeff_C_mul_X_pow]
    exact sum_mem fun i _ => by split_ifs <;> simp [tm]
  have pu : (AdjoinRoot.root P - 1) ^ d ∈ J₀ := by
    have m : (X - 1) ^ d - P ∈ (maximalIdeal A).map C := Ideal.mem_map_C_iff.2 Pd
    have := Ideal.mem_map_of_mem (AdjoinRoot.mk P) m
    rw [Ideal.map_map] at this
    simpa [J₀, AdjoinRoot.of] using this
  let J : Ideal C₁ := J₀ ⊔ Ideal.span {AdjoinRoot.root P - 1}
  have le : J ≤ J₀.radical := sup_le Ideal.le_radical ((Ideal.span_singleton_le_iff_mem _).2 ⟨d, pu⟩)
  have cJ : IsAdicComplete J C₁ := complete_of_le c₀ (IsNoetherian.noetherian _) le
  have pA : (p : A) ∈ maximalIdeal A := PComplete.mem_maximalIdeal p A
  obtain ⟨z, z1, z2⟩ := exists_param (H := Multiplicative ℤ_[p]) (g := fun _ : Unit => .ofAdd 1)
    (fun _ => ⟨.id _, rfl, by simp⟩) (Pt.univ O (G × Multiplicative (Fin d → ℤ_[p])) |>.map (AdjoinRoot.of P)) J
    (Ideal.mem_sup_left (by convert Ideal.mem_map_of_mem (AdjoinRoot.of P) pA using 1; exact (map_natCast _ _).symm)) (fun _ => AdjoinRoot.root P)
    (fun _ => Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  let φ : C₁ →+* AdjoinRoot W := AdjoinRoot.lift ((AdjoinRoot.of W).comp y') (AdjoinRoot.root W) (by
    rw [← eval₂_map, PW, AdjoinRoot.eval₂_root])
  refine ⟨(z.pull ((ContinuousMonoidHom.inl G _).prodMap (.id _))).map φ, RingHom.ext fun a => ?_, ?_⟩
  · have a1 := RingHom.congr_fun z1 (k a)
    have a2 := RingHom.congr_fun y1 a
    simp [Pt.pull, Pt.map, Pt.univ, push_push, k] at a1 a2 ⊢
    rw [show ((ContinuousMonoidHom.inl G (Multiplicative (Fin d → ℤ_[p]))).prodMap (ContinuousMonoidHom.id (Multiplicative ℤ_[p]))).comp
      (ContinuousMonoidHom.inl G (Multiplicative ℤ_[p])) = (ContinuousMonoidHom.inl _ (Multiplicative ℤ_[p])).comp (.inl G _) from rfl, a1]
    simp [φ, a2]
  · have := congrArg φ (z2 ())
    simp only [Pt.chr_pull, Pt.coe_chr_map]
    refine Eq.trans (congrArg (fun g => φ (z.chr g : C₁)) (?_ : _ = (ContinuousMonoidHom.inr _ _) (.ofAdd 1))) ?_
    · exact Prod.ext (map_one (ContinuousMonoidHom.inl G (Multiplicative (Fin d → ℤ_[p])))) rfl
    · simp only [Pt.chr_pull] at this
      exact this.trans (AdjoinRoot.lift_root _)

end ArtinAllFieldsProofs.DistinguishedPolynomialComparison
