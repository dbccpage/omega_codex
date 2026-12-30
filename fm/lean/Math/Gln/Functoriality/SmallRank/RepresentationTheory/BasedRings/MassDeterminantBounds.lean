import Gln.Functoriality.SmallRank.NumberFields.RootsOfUnity.MannTheorem
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.LeadingTermUnits
import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
import Gln.Functoriality.SmallRank.Statements.SatoTate.Chambers
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.SeparatingDirection
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.PowerSums
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.VietaDiscriminant
import Gln.Functoriality.SmallRank.HarmonicAnalysis.TorusMeasures.MaximumPrinciple
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.TraceForm
import Gln.Functoriality.SmallRank.RepresentationTheory.BasedRings.ChamberCrossing
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AlternantElementarySymmetric
variable {n : ℕ}

theorem alternant_eq_sum_sign_smul (μ : W n) : aa μ = ∑ s : Perm (Fin n), (s.sign : ℤ) • laurentMonomial₃ (pw s μ) := by
  simp [aa, alt]

def A : IntLaurentPolynomialRing n →+ IntLaurentPolynomialRing n := ∑ s : Perm (Fin n), (s.sign : ℤ) • (act s).toAddMonoidHom

theorem A_apply (g : IntLaurentPolynomialRing n) : A g = ∑ s : Perm (Fin n), (s.sign : ℤ) • act s g := by
  simp [A]

theorem alternant_eq_A_monomial (μ : W n) : aa μ = A (laurentMonomial₃ μ) := by simp [alternant_eq_sum_sign_smul, A_apply]

theorem sign_sq (t : Perm (Fin n)) : (t.sign : ℤ) * t.sign = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

theorem act_A (t : Perm (Fin n)) (g : IntLaurentPolynomialRing n) : act t (A g) = (t.sign : ℤ) • A g := by
  rw [A_apply, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun s => ?_
  simp only [map_zsmul, ← act_mul, smul_smul, Perm.sign_mul, Units.val_mul, coe_mulLeft]
  congr 1
  rw [← mul_assoc, sign_sq, one_mul]

theorem A_act (t : Perm (Fin n)) (g : IntLaurentPolynomialRing n) : A (act t g) = (t.sign : ℤ) • A g := by
  rw [A_apply, A_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun s => ?_
  simp only [← act_mul, smul_smul, Perm.sign_mul, Units.val_mul, coe_mulRight]
  congr 1
  rw [mul_comm (t.sign : ℤ), mul_assoc, sign_sq, mul_one]

theorem alternant_permWeight (t : Perm (Fin n)) (μ : W n) : aa (pw t μ) = (t.sign : ℤ) • aa μ := by
  rw [alternant_eq_A_monomial, alternant_eq_A_monomial, ← act_laurentMonomial, A_act]

theorem act_alternant (t : Perm (Fin n)) (μ : W n) : act t (aa μ) = (t.sign : ℤ) • aa μ := by
  rw [alternant_eq_A_monomial, act_A]

theorem A_mul {f : IntLaurentPolynomialRing n} (hf : Symm f) (g : IntLaurentPolynomialRing n) : A (f * g) = f * A g := by
  simp only [A_apply, map_mul, Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hf s]

theorem symm_mul (f : IntLaurentPolynomialRing n) (μ : W n) (hf : Symm f) :
    f * aa μ = f.coeff.sum fun w c => c • aa (μ + w) := by
  have h1 : f * laurentMonomial₃ μ = f.coeff.sum fun w c => c • laurentMonomial₃ (μ + w) := by
    conv_lhs => rw [eq_sum_smul_laurentMonomial f]
    rw [Finsupp.sum_mul]
    refine Finsupp.sum_congr fun w _ => ?_
    rw [smul_mul_assoc, ← laurentMonomial_add, add_comm]
  rw [alternant_eq_A_monomial, ← A_mul hf, h1, map_finsuppSum]
  simp only [map_zsmul, alternant_eq_A_monomial]

theorem staircase_eq_sub (i : Fin n) : dd n i = (n : ℤ) - 1 - i.val := by
  simp only [dd, del, and_true]
  rw [show (Finset.univ.filter fun j : Fin n => i < j) = Finset.Ioi i by ext; simp, Fin.card_Ioi]
  have := i.isLt
  omega

theorem eq_zero_of_eq_neg {f : IntLaurentPolynomialRing n} (h : f = -f) : f = 0 := by
  have h2 : f + f = 0 := by nth_rw 2 [h]; exact add_neg_cancel f
  ext w
  have := congrArg (fun g : IntLaurentPolynomialRing n => g.coeff w) h2
  simp at this
  simpa using this

theorem alternant_eq_zero_of_eq {μ : W n} {i j : Fin n} (hij : i ≠ j) (h : μ i = μ j) : aa μ = 0 := by
  have hp : pw (swap i j) μ = μ := by
    funext k
    simp only [permWeight_apply₂, swap_inv, swap_apply_def]
    split_ifs with h1 h2 <;> simp_all
  have := alternant_permWeight (swap i j) μ
  rw [hp, Perm.sign_swap hij] at this
  exact eq_zero_of_eq_neg (by simpa using this)

end AlternantElementarySymmetric
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AlternantElementarySymmetric
variable {n : ℕ}

theorem sa_step {ν : W n} (h : StrictAnti ν) :
    ∀ d : ℕ, ∀ i j : Fin n, j.val = i.val + d → ν j + j.val ≤ ν i + i.val
  | 0 => fun i j hj => by
    obtain rfl : j = i := Fin.ext (by omega)
    exact le_rfl
  | d + 1 => fun i j hj => by
    have hj' : j.val - 1 < n := by omega
    have h1 := sa_step h d i ⟨j.val - 1, hj'⟩ (by simp only; omega)
    have h2 : ν j < ν ⟨j.val - 1, hj'⟩ := h (by rw [Fin.lt_def]; simp only; omega)
    simp only at h1
    have : ((j.val - 1 : ℕ) : ℤ) = (j.val : ℤ) - 1 := by omega
    rw [this] at h1
    omega

theorem dom_of {ν : W n} (h : StrictAnti ν) : Dom (fun _ : Fin n => (0 : ℕ)) (ν - dd n) := by
  intro i j hij _
  have := sa_step h (j.val - i.val) i j (by rw [Fin.le_iff_val_le_val] at hij; omega)
  simp only [Pi.sub_apply, staircase_eq_sub]
  rw [Fin.le_iff_val_le_val] at hij
  omega

theorem sa_dom (l : OneBlockDominantWeight n) : StrictAnti (l.1 + dd n) := fun i j hij => by
  have h1 := l.2 i j hij.le rfl
  have h2 := Fin.lt_def.1 hij
  simp only [Pi.add_apply, staircase_eq_sub]
  omega

theorem uniq {ν : W n} {s : Perm (Fin n)} (h : StrictAnti ν) (h' : StrictAnti (pw s ν)) : s = 1 := by
  have hm : StrictMono (s⁻¹ : Perm (Fin n)) := fun a b hab => by
    have := h' hab
    simp only [permWeight_apply₂] at this
    by_contra hc
    push Not at hc
    exact absurd this (not_lt.2 (h.antitone hc))
  have hm' : StrictMono (s : Perm (Fin n)) := fun a b hab => by
    have : s⁻¹ (s a) < s⁻¹ (s b) := by simpa using hab
    exact hm.lt_iff_lt.1 this
  refine Equiv.ext fun a => ?_
  rw [Perm.one_apply]
  refine le_antisymm ?_ hm'.le_apply
  have := hm.le_apply (x := s a)
  simpa using this

theorem alternant_eq_zero_or_dominant (μ : W n) : aa μ = 0 ∨ ∃ l : OneBlockDominantWeight n, (∃ s, l.1 + dd n = pw s μ) ∧
    (aa μ = aa (l.1 + dd n) ∨ aa μ = -aa (l.1 + dd n)) := by
  by_cases hi : Function.Injective μ
  · right
    set σ := Tuple.sort (-μ)
    have hmono := Tuple.monotone_sort (-μ)
    have hsa : StrictAnti (pw σ⁻¹ μ) := by
      have ha : Antitone (pw σ⁻¹ μ) := fun a b hab => by
        have := hmono hab
        simp only [Function.comp, Pi.neg_apply, neg_le_neg_iff] at this
        simpa using this
      exact ha.strictAnti_of_injective (fun a b hab => σ.injective (hi (by simpa using hab)))
    refine ⟨⟨pw σ⁻¹ μ - dd n, dom_of hsa⟩, ⟨σ⁻¹, by simp⟩, ?_⟩
    simp only [sub_add_cancel, alternant_permWeight]
    rcases Int.units_eq_one_or (Perm.sign σ⁻¹) with h | h <;> simp [h]
  · left
    unfold Function.Injective at hi
    push Not at hi
    obtain ⟨i, j, hij, hne⟩ := hi
    exact alternant_eq_zero_of_eq hne hij

theorem coeff_alternant (ν ν' : W n) :
    (aa ν).coeff ν' = ∑ s : Perm (Fin n), (s.sign : ℤ) * if pw s ν = ν' then 1 else 0 := by
  rw [alternant_eq_sum_sign_smul]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul_apply,
    coeff_laurentMonomial, smul_eq_mul]

end AlternantElementarySymmetric
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AlternantElementarySymmetric
variable {n : ℕ}

theorem coeff_dom (l l' : OneBlockDominantWeight n) :
    (aa (l.1 + dd n)).coeff (l'.1 + dd n) = if l = l' then 1 else 0 := by
  rw [coeff_alternant]
  split_ifs with hl
  · subst hl
    rw [Finset.sum_eq_single 1]
    · simp
    · intro s _ hs
      rw [if_neg, mul_zero]
      intro he
      exact hs (uniq (sa_dom l) (by rw [he]; exact sa_dom l))
    · simp
  · refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg, mul_zero]
    intro he
    have := uniq (sa_dom l) (by rw [he]; exact sa_dom l')
    subst this
    apply hl
    apply Subtype.ext
    simpa using he

theorem coeff_alternant_permWeight (ν ν' : W n) (t : Perm (Fin n)) :
    (aa ν).coeff (pw t ν') = (t.sign : ℤ) * (aa ν).coeff ν' := by
  have h := congrArg (fun f : IntLaurentPolynomialRing n => f.coeff (pw t ν')) (act_alternant t ν)
  simp only [coeff_act, permWeight_inv_permWeight, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at h
  rw [h, ← mul_assoc, sign_sq, one_mul]

theorem coeff_zero_alternant_mul_bar (l l' : OneBlockDominantWeight n) : (aa (l.1 + dd n) * bar (aa (l'.1 + dd n))).coeff 0 =
    if l = l' then (n.factorial : ℤ) else 0 := by
  have hb : bar (aa (l'.1 + dd n)) =
      ∑ t : Perm (Fin n), (t.sign : ℤ) • laurentMonomial₃ (-pw t (l'.1 + dd n)) := by
    rw [alternant_eq_sum_sign_smul, map_sum]
    simp only [map_zsmul, bar_laurentMonomial]
  have key : ∀ t : Perm (Fin n), (aa (l.1 + dd n) * ((t.sign : ℤ) • laurentMonomial₃ (-pw t (l'.1 + dd n)))).coeff 0
      = if l = l' then 1 else 0 := by
    intro t
    rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul_apply, mul_comm, coeff_laurentMonomial_mul, zero_sub, neg_neg,
      coeff_alternant_permWeight, coeff_dom, smul_eq_mul, ← mul_assoc, sign_sq, one_mul]
  rw [hb, Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  split_ifs <;> simp

theorem eval_alternant_eq_det (x : Fin n → ℂˣ) (μ : W n) :
    evC x (aa μ) = (Matrix.of fun i j => (x i : ℂ) ^ μ j).det := by
  rw [alternant_eq_sum_sign_smul, map_sum, Matrix.det_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_zsmul, evalUnits_monomial, Units.smul_def]
  congr 1
  push_cast
  rw [← Equiv.prod_comp s]
  simp

end AlternantElementarySymmetric
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace AlternantElementarySymmetric
variable {n : ℕ}

theorem prod_pairs (f : Fin n → Fin n → ℂ) :
    ∏ i, ∏ j ∈ Finset.Ioi i, f i j = ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), f p.1 p.2 := by
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem eval_alternant_staircase_eq_prod_sub (x : Fin n → ℂˣ) : evC x (aa (dd n)) = ∏ i, ∏ j ∈ Finset.Ioi i, ((x i : ℂ) - x j) := by
  rw [eval_alternant_eq_det, ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  have hM : (Matrix.of fun i j => (x i : ℂ) ^ dd n j).submatrix Fin.revPerm Fin.revPerm =
      Matrix.vandermonde fun i => (x (Fin.rev i) : ℂ) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.vandermonde_apply, Fin.revPerm_apply, staircase_eq_sub,
      Fin.val_rev]
    rw [← zpow_natCast]
    congr 1
    have := j.isLt
    omega
  rw [hM, Matrix.det_vandermonde, prod_pairs, prod_pairs]
  refine Finset.prod_nbij' (fun p => (Fin.rev p.2, Fin.rev p.1)) (fun p => (Fin.rev p.2, Fin.rev p.1))
    ?_ ?_ ?_ ?_ ?_ <;> simp

theorem ind_apply (I : Finset (Fin n)) (k : Fin n) : (∑ i ∈ I, er i) k = if k ∈ I then 1 else 0 := by
  simp [er, Finset.sum_apply, Pi.single_apply]

theorem symm_laurent_esymm (r : ℕ) : Symm (es n r) := by
  intro s
  simp only [es, map_sum, act_laurentMonomial, permWeight_unitVector]
  refine Finset.sum_nbij' (fun I => I.map s.toEmbedding) (fun I => I.map s.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro I hI; simpa using hI
  · intro I hI; simpa using hI
  · intro I _; ext; simp
  · intro I _; ext; simp
  · intro I _; rw [Finset.sum_map]; rfl

theorem card_I0 {r : ℕ} (hr : r ≤ n) : (Finset.univ.filter fun i : Fin n => i.val < r).card = r := by
  rw [Fin.card_filter_val_lt, min_eq_right hr]

theorem gap {r : ℕ} (hr : r ≤ n) (I : Finset (Fin n)) (hI : I.card = r)
    (hne : I ≠ Finset.univ.filter (fun i : Fin n => i.val < r)) :
    ∃ i j : Fin n, i ∉ I ∧ j ∈ I ∧ j.val = i.val + 1 := by
  by_contra hc
  push Not at hc
  have down : ∀ d : ℕ, ∀ j ∈ I, ∀ k : Fin n, k.val + d = j.val → k ∈ I := by
    intro d
    induction d with
    | zero => intro j hj k hk; rwa [show k = j from Fin.ext (by omega)]
    | succ d ih =>
      intro j hj k hk
      have hk1 : k.val + 1 < n := by omega
      have h2 := ih j hj ⟨k.val + 1, hk1⟩ (by simp only; omega)
      by_contra hkI
      exact hc k _ hkI h2 rfl
  have hsub : I ⊆ Finset.univ.filter (fun i : Fin n => i.val < r) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h3 : Finset.Iic j ⊆ I := fun k hk => down (j.val - k.val) j hj k (by
      simp only [Finset.mem_Iic, Fin.le_def] at hk; omega)
    have h4 := Finset.card_le_card h3
    rw [Fin.card_Iic, hI] at h4
    omega
  exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [hI, card_I0 hr]))

theorem esymm_mul_alternant_dd (r : ℕ) (hr : r ≤ n) :
    es n r * aa (dd n) = aa ((fun i => if i.val < r then 1 else 0) + dd n) := by
  have h1 : es n r * aa (dd n) = ∑ I ∈ Finset.univ.powersetCard r, aa ((∑ i ∈ I, er i) + dd n) := by
    rw [alternant_eq_A_monomial, ← A_mul (symm_laurent_esymm r), es, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← laurentMonomial_add, alternant_eq_A_monomial]
  rw [h1, Finset.sum_eq_single (Finset.univ.filter fun i : Fin n => i.val < r)]
  · congr 2
    funext k
    rw [ind_apply]
    simp
  · intro I hI hne
    rw [Finset.mem_powersetCard] at hI
    obtain ⟨i, j, hi, hj, hij⟩ := gap hr I hI.2 hne
    refine alternant_eq_zero_of_eq (i := i) (j := j) (Fin.ne_of_val_ne (by omega)) ?_
    simp only [Pi.add_apply, ind_apply, if_neg hi, if_pos hj, staircase_eq_sub]
    omega
  · intro h
    exfalso
    exact h (Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, card_I0 hr⟩)

end AlternantElementarySymmetric
end SchurFunctorLifts
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts

theorem altF : AlternantBasicProperties := by
  intro n
  have h0 : Dom (fun _ : Fin n => (0 : ℕ)) (0 : W n) := fun _ _ _ _ => le_rfl
  refine ⟨?_, AlternantElementarySymmetric.staircase_eq_sub, fun s μ => ⟨AlternantElementarySymmetric.act_alternant s μ, AlternantElementarySymmetric.alternant_permWeight s μ⟩,
    fun f μ hf => AlternantElementarySymmetric.symm_mul f μ hf, AlternantElementarySymmetric.alternant_eq_zero_or_dominant, AlternantElementarySymmetric.coeff_dom, AlternantElementarySymmetric.coeff_zero_alternant_mul_bar,
    AlternantElementarySymmetric.eval_alternant_eq_det, AlternantElementarySymmetric.eval_alternant_staircase_eq_prod_sub, AlternantElementarySymmetric.esymm_mul_alternant_dd⟩
  intro h
  have := AlternantElementarySymmetric.coeff_dom (n := n) ⟨0, h0⟩ ⟨0, h0⟩
  simp [h] at this

end SchurFunctorLifts

end
end
section
open Equiv Polynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace VietaTorusPoints
variable {n : ℕ}

theorem vieta (n : ℕ) (c : ℕ → ℂ) (h0 : c 0 = 1) : ∃ z : Fin n → ℂ, ∀ r, r ≤ n →
    ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ I, z i = c r := by
  set g : ℂ[X] := ∑ i : Fin n, C ((-1) ^ (n - i.val) * c (n - i.val)) * X ^ (i : ℕ) with hg
  have hdeg : g.degree < n := degree_sum_fin_lt _
  set p : ℂ[X] := X ^ n + g with hp
  have hm : p.Monic := monic_X_pow_add hdeg
  have hd : p.natDegree = n := natDegree_eq_of_degree_eq_some (by
    rw [hp, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow])
  have hc : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hcn : p.roots.toList.length = n := by rw [Multiset.length_toList, hc, hd]
  let z : Fin n → ℂ := fun i => p.roots.toList.get (i.cast hcn.symm)
  have hz : (Finset.univ : Finset (Fin n)).val.map z = p.roots := by
    rw [Fin.univ_val_map]
    have : List.ofFn z = p.roots.toList := by
      apply List.ext_get
      · simp [hcn]
      · intro i h1 h2
        simp [z]
    rw [this]; simp
  refine ⟨z, fun r hr => ?_⟩
  rw [← Finset.esymm_map_val, hz]
  have hv := coeff_eq_esymm_roots_of_card hc (k := n - r) (by omega)
  rw [hd, hm.leadingCoeff, one_mul, show n - (n - r) = r by omega] at hv
  have hcoef : p.coeff (n - r) = (-1) ^ r * c r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have : g.coeff n = 0 := coeff_eq_zero_of_degree_lt hdeg
      simp [hp, h0, this]
    · have h2 : (X ^ n : ℂ[X]).coeff (n - r) = 0 := by
        rw [coeff_X_pow, if_neg (by omega)]
      have h3 : g.coeff (n - r) = (-1) ^ r * c r := by
        rw [hg, finsetSum_coeff, Finset.sum_eq_single (⟨n - r, by omega⟩ : Fin n)]
        · show (C ((-1) ^ (n - (n - r)) * c (n - (n - r))) * X ^ (n - r)).coeff (n - r) = _
          rw [coeff_C_mul_X_pow, if_pos rfl, show n - (n - r) = r by omega]
        · intro b _ hb
          rw [coeff_C_mul_X_pow, if_neg]
          intro h; exact hb (Fin.ext h.symm)
        · simp
      rw [hp, coeff_add, h2, h3, zero_add]
  rw [hcoef] at hv
  exact (mul_left_cancel₀ (pow_ne_zero r (by norm_num)) hv).symm

theorem eval_monomial_basisWeight (x : Fin n → ℂˣ) (i : Fin n) : evC x (laurentMonomial₃ (er i)) = x i := by
  rw [evalUnits_monomial, Finset.prod_eq_single i]
  · simp [er]
  · intro j _ hj; simp [er, hj]
  · simp

theorem eval_esymm_eq_sum_powersetCard (x : Fin n → ℂˣ) (r : ℕ) :
    evC x (es n r) = ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard r, ∏ i ∈ I, (x i : ℂ) := by
  unfold es
  rw [map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LaurentMonomialExponents.laurent_monomial_sum, map_prod]
  exact Finset.prod_congr rfl fun i _ => eval_monomial_basisWeight x i

theorem eval_monomial_pos_of_pos (x : Fin n → ℂˣ) (hx : ∀ i, ∃ a : ℝ, 0 < a ∧ (x i : ℂ) = a) (w : W n) :
    ∃ a : ℝ, 0 < a ∧ evC x (laurentMonomial₃ w) = a ∧ evC x⁻¹ (laurentMonomial₃ w) = (a⁻¹ : ℝ) := by
  choose a ha hxa using hx
  refine ⟨∏ i, a i ^ w i, Finset.prod_pos fun i _ => zpow_pos (ha i) _, ?_, ?_⟩
  · rw [evalUnits_monomial]; push_cast; simp [hxa]
  · rw [evalUnits_monomial]; push_cast; simp [hxa, Finset.prod_inv_distrib]

theorem two_card_le (x : Fin n → ℂˣ) (hx : ∀ i, ∃ a : ℝ, 0 < a ∧ (x i : ℂ) = a) (S : Multiset (W n)) :
    2 * (Multiset.card S : ℝ) ≤ (evC x (ms S)).re + (evC x⁻¹ (ms S)).re := by
  induction S using Multiset.induction_on with
  | empty => simp [ms]
  | cons w S ih =>
    obtain ⟨a, ha, h1, h2⟩ := eval_monomial_pos_of_pos x hx w
    have hms : ms (w ::ₘ S) = laurentMonomial₃ w + ms S := by simp [ms]
    rw [hms, map_add, map_add, Complex.add_re, Complex.add_re, h1, h2, Complex.ofReal_re,
      Complex.ofReal_re, Multiset.card_cons]
    have : 2 ≤ a + a⁻¹ := by
      have h3 : a + a⁻¹ - 2 = (a - 1) ^ 2 / a := by field_simp; ring
      have h4 : 0 ≤ (a - 1) ^ 2 / a := by positivity
      linarith
    push_cast
    linarith

theorem two_mass_le {f : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (x : Fin n → ℂˣ) (hx : ∀ i, ∃ a : ℝ, 0 < a ∧ (x i : ℂ) = a) :
    2 * (mass f : ℝ) ≤ ‖evC x f‖ + ‖evC x⁻¹ f‖ := by
  have h1 : ms (weightMultiset₂ f) = f := (eq_sum_monomial_weights hf).symm
  have h2 := two_card_le x hx (weightMultiset₂ f)
  rw [h1] at h2
  have h3 : (Multiset.card (weightMultiset₂ f) : ℝ) = mass f := by exact_mod_cast card_weights_eq_mass hf
  rw [h3] at h2
  have := Complex.re_le_norm (evC x f)
  have := Complex.re_le_norm (evC x⁻¹ f)
  linarith

theorem norm_zpow_le {y : ℂ} {q : ℝ} (hq : ‖y‖ ≤ q) (hq' : ‖y‖⁻¹ ≤ q) (m : ℤ) :
    ‖y ^ m‖ ≤ q ^ m.natAbs := by
  have h0 : 0 ≤ ‖y‖ := norm_nonneg _
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simpa using pow_le_pow_left₀ h0 hq k
  · have := pow_le_pow_left₀ (inv_nonneg.2 h0) hq' k
    simpa using this

theorem norm_det_le (x : Fin n → ℂˣ) {q : ℝ} (hq : ∀ i, ‖(x i : ℂ)‖ ≤ q) (hq' : ∀ i, ‖(x i : ℂ)‖⁻¹ ≤ q)
    (μ : W n) : ‖(Matrix.of fun i j => (x i : ℂ) ^ μ j).det‖ ≤ n.factorial * q ^ ∑ j, (μ j).natAbs := by
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ σ ∈ (Finset.univ : Finset (Perm (Fin n))),
      ‖Equiv.Perm.sign σ • ∏ i, (Matrix.of fun i j => (x i : ℂ) ^ μ j) (σ i) i‖ ≤ q ^ ∑ j, (μ j).natAbs := by
    intro σ _
    have h1 : ‖Equiv.Perm.sign σ • ∏ i, (Matrix.of fun i j => (x i : ℂ) ^ μ j) (σ i) i‖ =
        ‖∏ i, (Matrix.of fun i j => (x i : ℂ) ^ μ j) (σ i) i‖ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, norm_prod, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    exact norm_zpow_le (hq _) (hq' _) _
  refine (Finset.sum_le_card_nsmul _ _ _ this).trans ?_
  simp [Fintype.card_perm]

end VietaTorusPoints
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace VietaTorusPoints
variable {n : ℕ} {R B : Type} [CommRing R] {D : Dat R B} {k : R →+* IntLaurentPolynomialRing n} {lam : B ≃ OneBlockDominantWeight n}

def InverseAlternantConstant (x : Fin n → ℂˣ) : ℝ := n.factorial * (‖evC x (aa (dd n))‖⁻¹ + ‖evC x⁻¹ (aa (dd n))‖⁻¹)

theorem inverseAlternantConstant_nonneg (x : Fin n → ℂˣ) : 0 ≤ InverseAlternantConstant x := by unfold InverseAlternantConstant; positivity

theorem vandermonde_evC_alternant_dd_ne_zero (hA : AlternantBasicProperties) (x : Fin n → ℂˣ) (hx : Function.Injective fun i => (x i : ℂ)) :
    evC x (aa (dd n)) ≠ 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, h9, -⟩ := hA n
  rw [h9]
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 fun h => ?_
  exact (ne_of_lt (Finset.mem_Ioi.1 hj)) (hx h)

theorem bound1 (hA : AlternantBasicProperties) (x : Fin n → ℂˣ) {q : ℝ} (hq : ∀ i, ‖(x i : ℂ)‖ ≤ q)
    (hq' : ∀ i, ‖(x i : ℂ)‖⁻¹ ≤ q) {f : IntLaurentPolynomialRing n} {μ : W n}
    (h : f * aa (dd n) = aa μ ∨ f * aa (dd n) = -aa μ) (hz : evC x (aa (dd n)) ≠ 0) :
    ‖evC x f‖ ≤ ‖evC x (aa (dd n))‖⁻¹ * (n.factorial * q ^ ∑ j, (μ j).natAbs) := by
  obtain ⟨-, -, -, -, -, -, -, h8, -, -⟩ := hA n
  have e : ‖evC x f‖ * ‖evC x (aa (dd n))‖ = ‖evC x (aa μ)‖ := by
    rw [← norm_mul, ← map_mul]
    rcases h with h | h <;> simp [h]
  have b := norm_det_le x hq hq' μ
  rw [← h8] at b
  rw [inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 hz), e]
  exact b

theorem key (hI : IsSch D k (fun _ => 0) lam) (hA : AlternantBasicProperties) (χ : R →+* ℂ)
    (hχ : ∀ ρ, ‖χ (D.b ρ)‖ ≤ mass (k (D.b ρ))) (x : Fin n → ℂˣ)
    (hx : ∀ i, ∃ a : ℝ, 0 < a ∧ (x i : ℂ) = a) (hinj : Function.Injective fun i => (x i : ℂ))
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ i, ‖(x i : ℂ)‖ ≤ q) (hq' : ∀ i, ‖(x i : ℂ)‖⁻¹ ≤ q) (μ : W n) :
    ∃ y, k y * aa (dd n) = aa μ ∧ ‖χ y‖ ≤ InverseAlternantConstant x * q ^ ∑ j, (μ j).natAbs := by
  have hKq : 0 ≤ InverseAlternantConstant x * q ^ ∑ j, (μ j).natAbs := mul_nonneg (inverseAlternantConstant_nonneg x) (pow_nonneg hq0 _)
  obtain ⟨-, -, -, -, h5, -⟩ := hA n
  rcases h5 μ with h0 | ⟨l, -, hl⟩
  · exact ⟨0, by simp [h0], by simpa using hKq⟩
  have hρ : k (D.b (lam.symm l)) * aa (dd n) = aa (l.1 + dd n) := by
    have := hI.2.2.2 (lam.symm l)
    simpa using this
  have hS : (∀ a, HasNonnegCoeffs (k (D.b a)) ∧ k (D.b a) ≠ 0) ∧ k D.π = e1 n ∧ k (D.θ D.π) = bar (e1 n) := hI.2.1
  have hf : k (D.b (lam.symm l)) * aa (dd n) = aa μ ∨ k (D.b (lam.symm l)) * aa (dd n) = -aa μ := by
    rcases hl with h | h
    · left; rw [hρ, h]
    · right; rw [hρ, h, neg_neg]
  have hinj' : Function.Injective fun i => ((x⁻¹ i : ℂˣ) : ℂ) := fun i j h => by
    apply hinj
    simpa using h
  have b1 := bound1 hA x hq hq' hf (vandermonde_evC_alternant_dd_ne_zero hA x hinj)
  have b2 := bound1 hA x⁻¹ (q := q) (fun i => by simpa using hq' i) (fun i => by simpa using hq i) hf
    (vandermonde_evC_alternant_dd_ne_zero hA x⁻¹ hinj')
  have hm := two_mass_le (hS.1 (lam.symm l)).1 x hx
  have bd : ‖χ (D.b (lam.symm l))‖ ≤ InverseAlternantConstant x * q ^ ∑ j, (μ j).natAbs := by
    have h3 := hχ (lam.symm l)
    have h4 : 0 ≤ (mass (k (D.b (lam.symm l))) : ℝ) := (norm_nonneg _).trans h3
    have h5 : ‖evC x (k (D.b (lam.symm l)))‖ + ‖evC x⁻¹ (k (D.b (lam.symm l)))‖ ≤
        InverseAlternantConstant x * q ^ ∑ j, (μ j).natAbs := by
      unfold InverseAlternantConstant
      nlinarith [b1, b2]
    linarith
  rcases hl with h | h
  · exact ⟨D.b (lam.symm l), by rw [hρ, h], bd⟩
  · exact ⟨-D.b (lam.symm l), by rw [map_neg, neg_mul, hρ, h], by simpa using bd⟩

theorem coeff_sum_monomial_smul_alternant (μ : W n) (w : Fin n → W n) (S : Finset (Fin n)) :
    ((∑ r ∈ S, laurentMonomial₃ (w r) : IntLaurentPolynomialRing n).coeff.sum fun v c => c • aa (μ + v)) = ∑ r ∈ S, aa (μ + w r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (by simp) (by intros; simp [add_smul]), ih]
    congr 1
    simp [laurentMonomial₃, AddMonoidAlgebra.coeff_single]

theorem symm_pow (j : ℕ) : Symm (∑ r : Fin n, laurentMonomial₃ (j • er r) : IntLaurentPolynomialRing n) := fun s => by
  simp only [map_sum, act_laurentMonomial, map_nsmul, permWeight_unitVector]
  exact Equiv.sum_comp s fun r => laurentMonomial₃ (j • er r)

theorem psum (hI : IsSch D k (fun _ => 0) lam) (hA : AlternantBasicProperties) (χ : R →+* ℂ)
    (hχ : ∀ ρ, ‖χ (D.b ρ)‖ ≤ mass (k (D.b ρ))) (x : Fin n → ℂˣ)
    (hx : ∀ i, ∃ a : ℝ, 0 < a ∧ (x i : ℂ) = a) (hinj : Function.Injective fun i => (x i : ℂ))
    {q : ℝ} (hq1 : 1 ≤ q) (hq : ∀ i, ‖(x i : ℂ)‖ ≤ q) (hq' : ∀ i, ‖(x i : ℂ)‖⁻¹ ≤ q)
    (z : Fin n → ℂˣ) (hz : ∀ y, χ y = evC z (k y)) :
    ∃ C : ℝ, ∀ j : ℕ, ‖∑ i, (z i : ℂ) ^ j‖ ≤ C * q ^ j := by
  refine ⟨n * (InverseAlternantConstant x * q ^ ∑ i, (dd n i).natAbs), fun j => ?_⟩
  have hq0 : 0 ≤ q := by linarith
  choose y hy hb using fun r : Fin n => key hI hA χ hχ x hx hinj hq0 hq hq' (dd n + j • er r)
  have hne : aa (dd n) ≠ 0 := (hA n).1
  have h4 := (hA n).2.2.2.1
  have hk : k (∑ r, y r) = ∑ r : Fin n, laurentMonomial₃ (j • er r) := by
    apply mul_right_cancel₀ hne
    rw [map_sum, Finset.sum_mul, h4 _ _ (symm_pow j), coeff_sum_monomial_smul_alternant]
    exact Finset.sum_congr rfl fun r _ => hy r
  have e : ∑ i, (z i : ℂ) ^ j = χ (∑ r, y r) := by
    rw [hz, hk, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LaurentMonomialExponents.laurent_monomial_nsmul, map_pow, eval_monomial_basisWeight]
  rw [e, map_sum]
  have hS : ∀ r : Fin n, ∑ i, ((dd n + j • er r) i).natAbs ≤ ∑ i, (dd n i).natAbs + j := by
    intro r
    have h1 : ∑ i, ((j • er r : W n) i).natAbs = j := by
      rw [Finset.sum_eq_single r]
      · simp [er]
      · intro b _ hb; simp [er, hb]
      · simp
    calc ∑ i, ((dd n + j • er r) i).natAbs ≤ ∑ i, ((dd n i).natAbs + ((j • er r : W n) i).natAbs) :=
          Finset.sum_le_sum fun i _ => Int.natAbs_add_le _ _
      _ = ∑ i, (dd n i).natAbs + j := by rw [Finset.sum_add_distrib, h1]
  have hr : ∀ r ∈ (Finset.univ : Finset (Fin n)), ‖χ (y r)‖ ≤ InverseAlternantConstant x * q ^ (∑ i, (dd n i).natAbs) * q ^ j := by
    intro r _
    refine (hb r).trans ?_
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq1 (hS r)) (inverseAlternantConstant_nonneg x)
  calc ‖∑ r, χ (y r)‖ ≤ ∑ r, ‖χ (y r)‖ := norm_sum_le _ _
    _ ≤ ∑ _r : Fin n, InverseAlternantConstant x * q ^ (∑ i, (dd n i).natAbs) * q ^ j := Finset.sum_le_sum hr
    _ = _ := by simp [mul_assoc]

end VietaTorusPoints
end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace VietaTorusPoints
variable {n : ℕ}

theorem exists_pts {q : ℝ} (hq : 1 < q) : ∃ x : Fin n → ℂˣ, (∀ i, ∃ a : ℝ, 0 < a ∧ (x i : ℂ) = a) ∧
    Function.Injective (fun i => (x i : ℂ)) ∧ (∀ i, ‖(x i : ℂ)‖ ≤ q) ∧ ∀ i, ‖(x i : ℂ)‖⁻¹ ≤ q := by
  let a : Fin n → ℝ := fun i => 1 + (q - 1) * ((i.val : ℝ) / n)
  have h1 : ∀ i, 1 ≤ a i := fun i => by
    have : 0 ≤ (q - 1) * ((i.val : ℝ) / n) := mul_nonneg (by linarith) (by positivity)
    simp only [a]; linarith
  have h2 : ∀ i, a i ≤ q := fun i => by
    have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    have h3 : (i.val : ℝ) / n ≤ 1 := by
      rw [div_le_one hn]; exact_mod_cast i.isLt.le
    have : (q - 1) * ((i.val : ℝ) / n) ≤ (q - 1) * 1 := mul_le_mul_of_nonneg_left h3 (by linarith)
    simp only [a]; linarith
  have h0 : ∀ i, 0 < a i := fun i => by linarith [h1 i]
  have hnorm : ∀ i, ‖((a i : ℝ) : ℂ)‖ = a i := fun i => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 i).le]
  refine ⟨fun i => Units.mk0 ((a i : ℝ) : ℂ) (by exact_mod_cast (h0 i).ne'), fun i => ⟨a i, h0 i, rfl⟩,
    fun i j h => ?_, fun i => ?_, fun i => ?_⟩
  · have hn : (0 : ℝ) < n := by exact_mod_cast i.pos
    have h3 : a i = a j := Complex.ofReal_injective h
    have h4 : (q - 1) * ((i.val : ℝ) / n) = (q - 1) * ((j.val : ℝ) / n) := by
      simp only [a] at h3; linarith
    have h5 := mul_left_cancel₀ (by linarith : q - 1 ≠ 0) h4
    have h6 : (i.val : ℝ) = j.val := by
      field_simp at h5; exact h5
    exact Fin.ext (by exact_mod_cast h6)
  · simp only [Units.val_mk0, hnorm]; exact h2 i
  · simp only [Units.val_mk0, hnorm]
    exact (inv_le_one_of_one_le₀ (h1 i)).trans hq.le

theorem esymm_self_eq_monomial (n : ℕ) : es n n = laurentMonomial₃ (∑ i : Fin n, er i) := by
  have : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  unfold es
  rw [this, Finset.sum_singleton]

end VietaTorusPoints
open VietaTorusPoints

theorem ptOf : SchurBasisProperties → AlternantBasicProperties → PowerSumsBoundRoots → BoundedCharacterIsUnitaryPoint := by
  intro hS hA hPB n R B _ D hn k lam hI χ hχ
  obtain ⟨-, -, -, h4, ⟨ρ', hρ'⟩, -, h7, -⟩ := hS n R B D hn k lam hI
  have hE : ∀ r, ∃ y : R, r ≤ n → k y = es n r := fun r => by
    by_cases h : r ≤ n
    · obtain ⟨ρ, h', -⟩ := h4 r h
      exact ⟨_, fun _ => h'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose E hE using hE
  have hes0 : es n 0 = 1 := by simp [es]
  have hc0 : χ (E 0) = 1 := by
    have : E 0 = 1 := hI.1 (by rw [hE 0 (Nat.zero_le _), hes0, map_one])
    rw [this, map_one]
  obtain ⟨z0, hz0⟩ := vieta n (fun r => χ (E r)) hc0
  obtain ⟨ρn, hρn, -⟩ := h4 n le_rfl
  have hEn : E n = D.b ρn := hI.1 (by rw [hE n le_rfl, hρn])
  have hprod : χ (D.b ρn) * χ (D.b ρ') = 1 := by
    have : D.b ρn * D.b ρ' = 1 := hI.1 (by rw [map_mul, hρn, hρ', esymm_self_eq_monomial, bar_laurentMonomial, laurentMonomial_mul_neg, map_one])
    rw [← map_mul, this, map_one]
  have m1 : ‖χ (D.b ρn)‖ ≤ 1 := by
    have := hχ ρn
    rw [hρn, esymm_self_eq_monomial, mass_monomial₂] at this
    simpa using this
  have m2 : ‖χ (D.b ρ')‖ ≤ 1 := by
    have := hχ ρ'
    rw [hρ', esymm_self_eq_monomial, bar_laurentMonomial, mass_monomial₂] at this
    simpa using this
  have hcn : ‖χ (D.b ρn)‖ = 1 := by
    have h1 := congrArg norm hprod
    rw [norm_mul, norm_one] at h1
    refine le_antisymm m1 ?_
    calc (1 : ℝ) = ‖χ (D.b ρn)‖ * ‖χ (D.b ρ')‖ := h1.symm
      _ ≤ ‖χ (D.b ρn)‖ * 1 := mul_le_mul_of_nonneg_left m2 (norm_nonneg _)
      _ = _ := mul_one _
  have hpr : ∏ i, z0 i = χ (D.b ρn) := by
    have h1 := hz0 n le_rfl
    have h2 : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
    rw [h2, Finset.sum_singleton, hEn] at h1
    exact h1
  have nz : ∀ i, z0 i ≠ 0 := fun i h => by
    have h1 : ∏ i, z0 i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h
    rw [hpr] at h1
    rw [h1] at hcn
    simp at hcn
  let z : Fin n → ℂˣ := fun i => Units.mk0 (z0 i) (nz i)
  have hz : ∀ y, χ y = evC z (k y) := by
    have h1 : χ = (evC z).comp k := h7 _ _ fun y r hr hy => by
      have h2 : y = E r := hI.1 (by rw [hy, hE r hr])
      rw [h2, RingHom.comp_apply, hE r hr, eval_esymm_eq_sum_powersetCard]
      exact (hz0 r hr).symm
    exact fun y => RingHom.congr_fun h1 y
  have hb : ∀ i, ‖z0 i‖ ≤ 1 := fun i => by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨x, h1, h2, h3, h5⟩ := exists_pts (n := n) (q := 1 + ε) (by linarith)
    obtain ⟨C, hC⟩ := psum hI hA χ hχ x h1 h2 (by linarith) h3 h5 z hz
    exact hPB n z0 C (1 + ε) (by linarith) hC i
  refine ⟨z, fun i => ?_, hz⟩
  refine le_antisymm (hb i) ?_
  have h1 : ∏ j, ‖z0 j‖ = 1 := by rw [← norm_prod, hpr, hcn]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
  have h2 : ∏ j ∈ Finset.univ.erase i, ‖z0 j‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun j _ => hb j
  calc (1 : ℝ) = ‖z0 i‖ * ∏ j ∈ Finset.univ.erase i, ‖z0 j‖ := h1.symm
    _ ≤ ‖z0 i‖ * 1 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ = ‖(z i : ℂ)‖ := by simp [z]

end SchurFunctorLifts
end
end
section
open Equiv MvPolynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace ElementarySymmetricGeneration
variable {n : ℕ}

def ph (n : ℕ) : MvPolynomial (Fin n) ℤ →+* IntLaurentPolynomialRing n := eval₂Hom (Int.castRingHom _) fun i => laurentMonomial₃ (er i)

def dl (d : Fin n →₀ ℕ) : W n := fun i => (d i : ℤ)

theorem eq_of_dl_eq {d e : Fin n →₀ ℕ} (h : dl d = dl e) : d = e := by
  ext i
  have := congrFun h i
  simpa [dl] using this

theorem mvPolyToLaurent_X (i : Fin n) : ph n (X i) = laurentMonomial₃ (er i) := by
  simp [ph]

theorem mvPolyToLaurent_monomial (d : Fin n →₀ ℕ) (c : ℤ) : ph n (monomial d c) = c • laurentMonomial₃ (dl d) := by
  have h : dl d = ∑ i, d i • er i := by
    funext i
    simp [dl, er, Finset.sum_apply, Pi.single_apply]
  rw [ph, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), h, LaurentMonomialExponents.laurent_monomial_sum]
  simp only [LaurentMonomialExponents.laurent_monomial_nsmul, eq_intCast, zsmul_eq_mul]

theorem coeff_laurent_of_mvPolynomial (p : MvPolynomial (Fin n) ℤ) (d : Fin n →₀ ℕ) :
    (ph n p).coeff (dl d) = MvPolynomial.coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [mvPolyToLaurent_monomial, CompatibilityTheory.MvPolynomial.coeff_monomial]
    have : (c • laurentMonomial₃ (dl e) : IntLaurentPolynomialRing n).coeff (dl d) = c * (laurentMonomial₃ (dl e) : IntLaurentPolynomialRing n).coeff (dl d) := rfl
    rw [this, coeff_laurentMonomial]
    by_cases h : e = d
    · simp [h]
    · have : dl e ≠ dl d := fun h' => h (eq_of_dl_eq h')
      simp [h, this]
  | add p q hp hq => simp [map_add, hp, hq]

theorem mvPolyToLaurent_injective : Function.Injective (ph n) := fun p q h => by
  ext d
  rw [← coeff_laurent_of_mvPolynomial, ← coeff_laurent_of_mvPolynomial, h]

theorem mvPolyToLaurent_rename (s : Perm (Fin n)) (p : MvPolynomial (Fin n) ℤ) :
    ph n (rename s p) = act s (ph n p) := by
  have : (ph n).comp (rename s).toRingHom = (act s).comp (ph n) := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp [mvPolyToLaurent_X]
  exact congrArg (fun f => f p) this

theorem mvPolyToLaurent_esymm (r : ℕ) : ph n (esymm (Fin n) ℤ r) = es n r := by
  simp only [esymm, es, map_sum, map_prod, mvPolyToLaurent_X, LaurentMonomialExponents.laurent_monomial_sum]

theorem exists_mvPolynomial_of_nonneg_exponents (g : IntLaurentPolynomialRing n) (h : ∀ w, g.coeff w ≠ 0 → ∀ i, 0 ≤ w i) : ∃ p, ph n p = g := by
  refine ⟨∑ w ∈ g.coeff.support, monomial (Finsupp.equivFunOnFinite.symm fun i => (w i).toNat) (g.coeff w), ?_⟩
  rw [map_sum]
  conv_rhs => rw [eq_sum_smul_laurentMonomial g]
  rw [Finsupp.sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [mvPolyToLaurent_monomial]
  congr 2
  funext i
  simpa [dl] using h w (Finsupp.mem_support_iff.mp hw) i

variable (n) in
abbrev SymmetricLaurentSubring : Subring (IntLaurentPolynomialRing n) := Subring.closure ({g | ∃ r, r ≤ n ∧ g = es n r} ∪ {bar (es n n)})

theorem laurent_esymm_mem_of_le {r : ℕ} (h : r ≤ n) : es n r ∈ SymmetricLaurentSubring n := Subring.subset_closure (Or.inl ⟨r, h, rfl⟩)
theorem bar_mem : bar (es n n) ∈ SymmetricLaurentSubring n := Subring.subset_closure (Or.inr rfl)

theorem laurent_aeval_esymm_mem (q : MvPolynomial (Fin n) ℤ) :
    ph n (aeval (fun i : Fin n => esymm (Fin n) ℤ (i + 1)) q) ∈ SymmetricLaurentSubring n := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, mvPolyToLaurent_esymm]
    exact mul_mem hp (laurent_esymm_mem_of_le i.2)

theorem mvPolyToLaurent_mem_SS_of_isSymmetric (p : MvPolynomial (Fin n) ℤ) (hp : p.IsSymmetric) : ph n p ∈ SymmetricLaurentSubring n := by
  obtain ⟨q, hq⟩ := esymmAlgHom_surjective (σ := Fin n) (n := n) ℤ (by simp) ⟨p, hp⟩
  have : p = aeval (fun i : Fin n => esymm (Fin n) ℤ (i + 1)) q := by
    rw [← esymmAlgHom_apply, hq]
  rw [this]
  exact laurent_aeval_esymm_mem q

theorem esymm_top_eq_monomial_one : es n n = laurentMonomial₃ (fun _ => 1) := by
  have h : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [es, h, Finset.sum_singleton]
  congr 1
  funext i
  simp [er, Finset.sum_apply, Pi.single_apply]

theorem exists_bound (f : IntLaurentPolynomialRing n) : ∃ N : ℕ, ∀ w, f.coeff w ≠ 0 → ∀ i, -(N : ℤ) ≤ w i := by
  refine ⟨∑ w ∈ f.coeff.support, ∑ i, (w i).natAbs, fun w hw i => ?_⟩
  have h1 : (w i).natAbs ≤ ∑ i, (w i).natAbs :=
    Finset.single_le_sum (f := fun i => (w i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∑ i, (w i).natAbs ≤ ∑ w ∈ f.coeff.support, ∑ i, (w i).natAbs :=
    Finset.single_le_sum (f := fun w : W n => ∑ i, (w i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr hw)
  omega

end ElementarySymmetricGeneration
end SchurFunctorLifts
end
end
section
open Equiv MvPolynomial
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
open ElementarySymmetricGeneration
theorem gen0 : SymmetricLaurentGeneratedByEsymm := by
  intro n f hf
  obtain ⟨N, hN⟩ := exists_bound f
  set c : W n := N • (fun _ => (1 : ℤ)) with hc
  have hci : ∀ i, c i = N := fun i => by simp [hc]
  have hzc : laurentMonomial₃ c = es n n ^ N := by rw [hc, LaurentMonomialExponents.laurent_monomial_nsmul, esymm_top_eq_monomial_one]
  set g : IntLaurentPolynomialRing n := laurentMonomial₃ c * f with hg
  have hpos : ∀ w, g.coeff w ≠ 0 → ∀ i, 0 ≤ w i := fun w hw i => by
    rw [hg, coeff_laurentMonomial_mul] at hw
    have := hN _ hw i
    simp only [Pi.sub_apply, hci] at this
    omega
  obtain ⟨p, hp⟩ := exists_mvPolynomial_of_nonneg_exponents g hpos
  have hsym : p.IsSymmetric := fun s => by
    apply mvPolyToLaurent_injective
    rw [mvPolyToLaurent_rename, hp, hg, map_mul, hf s, act_laurentMonomial]
    congr 2
  have hmem : g ∈ SymmetricLaurentSubring n := hp ▸ mvPolyToLaurent_mem_SS_of_isSymmetric p hsym
  have hf' : f = bar (es n n) ^ N * g := by
    rw [hg, hzc, ← mul_assoc, ← mul_pow, esymm_top_eq_monomial_one, bar_laurentMonomial, laurentMonomial_neg_mul, one_pow, one_mul]
  rw [hf']
  exact mul_mem (pow_mem bar_mem N) hmem

end SchurFunctorLifts
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace VariableSumPrimeLemmas
variable {n : ℕ}
open MvPolynomial

def κ : (Fin n →₀ ℕ) →+ W n where
  toFun f i := (f i : ℤ)
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

def ι : MvPolynomial (Fin n) ℤ →+* IntLaurentPolynomialRing n := AddMonoidAlgebra.mapDomainRingHom ℤ (κ (n := n))

theorem κ_injective : Function.Injective (κ (n := n)) := by
  intro f g h; ext i; have := congrFun h i; simpa [κ] using this

theorem ι_injective : Function.Injective (ι (n := n)) :=
  AddMonoidAlgebra.mapDomain_injective κ_injective

theorem ι_monomial (s : Fin n →₀ ℕ) (c : ℤ) : ι (monomial s c) = c • laurentMonomial₃ (κ s) := by
  simp [ι, laurentMonomial₃, MvPolynomial.monomial, AddMonoidAlgebra.smul_single]

theorem κ_single (i : Fin n) : κ (Finsupp.single i 1) = er i := by
  ext j; simp [κ, er, Pi.single_apply, Finsupp.single_apply, eq_comm]

theorem ι_X (i : Fin n) : ι (X i) = laurentMonomial₃ (er i) := by
  rw [X, ι_monomial, κ_single, one_smul]

def cst (K : ℕ) : W n := fun _ => (K : ℤ)

theorem ι_cst (K : ℕ) : ι (monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin n => K) 1) = laurentMonomial₃ (cst K) := by
  rw [ι_monomial, one_smul]; congr 1

theorem cst_add (K L : ℕ) : cst (n := n) (K + L) = cst K + cst L := by
  ext i; simp [cst]

theorem clear (f : IntLaurentPolynomialRing n) : ∃ (K : ℕ) (p : MvPolynomial (Fin n) ℤ), laurentMonomial₃ (cst K) * f = ι p := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => exact ⟨0, 0, by simp⟩
  | hadd f g hf hg =>
    obtain ⟨K, p, hp⟩ := hf
    obtain ⟨L, q, hq⟩ := hg
    refine ⟨K + L, monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin n => L) 1 * p +
      monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin n => K) 1 * q, ?_⟩
    rw [map_add, map_mul, map_mul, ι_cst, ι_cst, ← hp, ← hq, cst_add, laurentMonomial_add]
    ring
  | hm w c =>
    refine ⟨∑ i, (w i).natAbs, monomial (Finsupp.equivFunOnFinite.symm
      fun i => ((∑ j, (w j).natAbs : ℕ) + w i).toNat) c, ?_⟩
    rw [ι_monomial, mul_smul_comm, ← laurentMonomial_add]
    congr 2
    ext i
    simp [κ, cst]
    have := Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg (w j)) (Finset.mem_univ i)
    have := neg_abs_le (w i)
    linarith

theorem prime_sum_X {I : Finset (Fin n)} {a : Fin n} (ha : a ∈ I) :
    Prime (∑ i ∈ I, X i : MvPolynomial (Fin n) ℤ) := by
  let ε := (Equiv.optionSubtypeNe a).symm
  let Φ := (renameEquiv ℤ ε).trans (optionEquivLeft ℤ {b // b ≠ a})
  have hXa : Φ (X a) = Polynomial.X := by
    simp [Φ, renameEquiv, ε, optionEquivLeft_X_none]
  have hXi : ∀ i, i ≠ a → Φ (X i) = Polynomial.C ((Φ (X i)).coeff 0) := by
    intro i hi
    have : Φ (X i) = Polynomial.C (X ⟨i, hi⟩) := by
      simp [Φ, renameEquiv, ε, Equiv.optionSubtypeNe_symm_of_ne hi, optionEquivLeft_X_some]
    rw [this, Polynomial.coeff_C_zero]
  have hΦ : Φ (∑ i ∈ I, X i) =
      Polynomial.X - Polynomial.C (-∑ i ∈ I.erase a, (Φ (X i)).coeff 0) := by
    rw [← Finset.add_sum_erase I _ ha, map_add, map_sum, hXa, map_neg, sub_neg_eq_add, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i hi => hXi i (Finset.ne_of_mem_erase hi)
  have := Polynomial.prime_X_sub_C (-∑ i ∈ I.erase a, (Φ (X i)).coeff 0)
  rw [← hΦ] at this
  exact (MulEquiv.prime_iff Φ).1 this

end VariableSumPrimeLemmas
end SchurFunctorLifts
end
end
section
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace VariableSumPrimeLemmas
variable {n : ℕ}
open MvPolynomial

theorem ι_sum (I : Finset (Fin n)) : ι (∑ i ∈ I, X i) = eI I := by
  simp [eI, map_sum, ι_X]

theorem eval_monomial_basisWeight_eq_coord (x : Fin n → ℂˣ) (j : Fin n) : evC x (laurentMonomial₃ (er j)) = x j := by
  rw [evalUnits_monomial]; congr 1
  rw [Finset.prod_eq_single j]
  · simp [er]
  · intro b _ hb; simp [er, Pi.single_apply, hb]
  · simp

theorem eval_variableSum_eq_sum (x : Fin n → ℂˣ) (I : Finset (Fin n)) : evC x (eI I) = ∑ i ∈ I, (x i : ℂ) := by
  simp [eI, map_sum, eval_monomial_basisWeight_eq_coord]

theorem variableSumPrime_holds : VariableSumPrime := by
  intro n I hI
  obtain ⟨a, ha⟩ : I.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨k, hk⟩ : ∃ k, k = (I.erase a).card := ⟨_, rfl⟩
  have hk2 : 2 ≤ k := by rw [hk, Finset.card_erase_of_mem ha]; omega
  have ht : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  let x0 : Fin n → ℂˣ := fun i => if i = a then Units.mk0 (-(k : ℂ)) (neg_ne_zero.2 ht) else 1
  have hsum : ∀ g : ℂ → ℂ, ∑ i ∈ I, g (x0 i : ℂ) = g (-(k : ℂ)) + k * g 1 := by
    intro g
    rw [← Finset.add_sum_erase I _ ha,
      Finset.sum_congr rfl (g := fun _ => g 1) (fun i hi => by simp [x0, Finset.ne_of_mem_erase hi])]
    simp [x0, Finset.sum_const, ← hk]
  have E0 : evC x0 (eI I) = 0 := by
    rw [eval_variableSum_eq_sum]; exact (hsum (fun z => z)).trans (by beta_reduce; ring)
  have E1 : evC x0 (bar (eI I)) = (-(k : ℂ))⁻¹ + k := by
    rw [evalUnits_bar, eval_variableSum_eq_sum]
    simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
    exact (hsum (fun z => z⁻¹)).trans (by beta_reduce; simp)
  have hP := prime_sum_X (n := n) ha
  have norm_eq_one_of_norm_sub_lt_one : ¬ IsUnit (eI I) := by
    intro hu; have := hu.map (evC x0); rw [E0] at this; exact not_isUnit_zero this
  refine ⟨⟨fun h => hP.ne_zero (ι_injective (by rw [ι_sum, h, map_zero])), norm_eq_one_of_norm_sub_lt_one, ?_⟩, ?_⟩
  · rintro f g ⟨h, hfg⟩
    obtain ⟨K, p, hp⟩ := clear f
    obtain ⟨L, q, hq⟩ := clear g
    obtain ⟨M, r, hr⟩ := clear h
    have key : ι (p * q * monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin n => M) 1) =
        ι (monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin n => K) 1 *
          monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin n => L) 1 * (∑ i ∈ I, X i) * r) := by
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, ι_cst, ι_cst, ι_cst, ι_sum, ← hp, ← hq, ← hr]
      linear_combination (laurentMonomial₃ (cst K) * laurentMonomial₃ (cst L) * laurentMonomial₃ (cst M)) * hfg
    have hdiv : (∑ i ∈ I, X i) ∣ p * q * monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin n => M) 1 :=
      ⟨monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin n => K) 1 *
        monomial (Finsupp.equivFunOnFinite.symm fun _ : Fin n => L) 1 * r, by rw [ι_injective key]; ring⟩
    rcases hP.dvd_or_dvd hdiv with h1 | h3
    · rcases hP.dvd_or_dvd h1 with h1 | h2
      · left
        have := map_dvd ι h1
        rw [ι_sum, ← hp] at this
        exact (isUnit_laurentMonomial _).dvd_mul_left.1 this
      · right
        have := map_dvd ι h2
        rw [ι_sum, ← hq] at this
        exact (isUnit_laurentMonomial _).dvd_mul_left.1 this
    · have := map_dvd ι h3
      rw [ι_sum, ι_cst] at this
      exact (norm_eq_one_of_norm_sub_lt_one (isUnit_of_dvd_unit this (isUnit_laurentMonomial _))).elim
  · rintro ⟨h, hh⟩
    have h0 := congrArg (evC x0) hh
    rw [E1, map_mul, E0, zero_mul, inv_neg] at h0
    have e : (k : ℂ)⁻¹ = k := by linear_combination -h0
    have h1 : (k : ℂ) * k = 1 := by
      calc (k : ℂ) * k = k * (k : ℂ)⁻¹ := by rw [e]
        _ = 1 := mul_inv_cancel₀ ht
    have : k * k = 1 := by exact_mod_cast h1
    nlinarith

end VariableSumPrimeLemmas
end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts

theorem cq : RootGraphCliques := VariableSumPrimeLemmas.root_graph_cliques

theorem pr : VariableSumPrime := VariableSumPrimeLemmas.variableSumPrime_holds

end SchurFunctorLifts

end
section
namespace SchurFunctorLifts
theorem mk' : UnitDiscRootsMonomialPower := mannKroneckerReduction_holds kr mannPartnerTerm_holds
theorem schurBasisProperties_holds : SchurBasisProperties := schFof altF gen0
theorem pt : BoundedCharacterIsUnitaryPoint := ptOf schurBasisProperties_holds altF pB
theorem n9 : N9 := discriminant_point_of_mann_kronecker mann_two_sums_roots_of_unity kr dT pS schurBasisProperties_holds pt
end SchurFunctorLifts
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace ChamberDistanceBound
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

def P (φ χ : T n → ℂ) : ℂ := ∫ t, φ t * conj (χ t) ∂dz n

def vf (f : IntLaurentPolynomialRing n) (t : T n) : ℂ := ev t f * g.u t

theorem memLp_two_torus_function (hE : g.E) (f : IntLaurentPolynomialRing n) : MemLp (vf g f) 2 (dz n) :=
  (memLp_ev f ⊤).mul hE.2.2.1

theorem integrable_P {φ χ : T n → ℂ} (hφ : MemLp φ 2 (dz n)) (hχ : MemLp χ 2 (dz n)) :
    Integrable (fun t => φ t * conj (χ t)) (dz n) :=
  hφ.integrable_mul hχ.star

theorem pt {f : IntLaurentPolynomialRing n} (hf : ∀ s ∈ g.G, act s f = f) (hE : g.E) (β : W n) (t : T n)
    (hh : ev t g.h ≠ 0) (hd : ev t (Del n ^ g.m) ≠ 0) :
    vf g f t * conj (vf g (g.Φ β) t) =
      ∑ s : g.G, (vf g f (t ∘ s) * ev (t ∘ s) (laurentMonomial₃ (-β))) := by
  have hΦ := congrArg (ev t) (g.hΦ β)
  simp only [map_mul, map_sum] at hΦ
  have e : vf g (g.Φ β) t =
      ∑ s : g.G, (ev t (act s g.h) * ev t (act s (laurentMonomial₃ β))) / ev t g.h := by
    unfold vf Gal.u
    rw [← Finset.sum_div, ← hΦ]
    field_simp
  rw [e, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hn := hE.2.1 s s.2 t
  have hs0 : ev t (act s g.h) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    exact hh (norm_eq_zero.1 hn.symm)
  have hz : ev t (act s (laurentMonomial₃ (-β))) = conj (ev t (act s (laurentMonomial₃ β))) := by
    have : laurentMonomial₃ (-β) = bar (laurentMonomial₃ β) := by simp [bar, laurentMonomial₃]
    rw [this, act_bar, ev_bar]
  have key : ev t (act s g.h) * conj (ev t (act s g.h)) = ev t g.h * conj (ev t g.h) := by
    rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hn]
  have hc0 : conj (ev t g.h) ≠ 0 := (map_ne_zero _).2 hh
  have k2 : conj (ev t (act s g.h)) / conj (ev t g.h) = ev t g.h / ev t (act s g.h) := by
    rw [div_eq_div_iff hc0 hs0]
    linear_combination key
  have hu : g.u (t ∘ s) = ev t (Del n ^ g.m) / ev t (act s g.h) := by
    unfold Gal.u
    rw [ev_perm, ev_perm, map_pow, act_Del, map_pow]
  simp only [vf]
  rw [hu, ev_perm, ev_perm, hf s s.2, hz, map_div₀, map_mul]
  unfold Gal.u
  calc _ = ev t f * ev t (Del n ^ g.m) * conj (ev t (act s (laurentMonomial₃ β))) / ev t g.h *
        (conj (ev t (act s g.h)) / conj (ev t g.h)) := by ring
    _ = _ := by rw [k2]; field_simp

theorem inner_eq_card_mul_coeff_of_invariant (hE : g.E) {f : IntLaurentPolynomialRing n} (hf : ∀ s ∈ g.G, act s f = f) (β : W n) :
    P (vf g f) (vf g (g.Φ β)) = (Nat.card g.G : ℂ) * g.co f β := by
  set F : T n → ℂ := fun t => vf g f t * ev t (laurentMonomial₃ (-β)) with hFd
  have hF : Integrable F (dz n) :=
    integrable_mul_evalTorus_monomial ((memLp_two_torus_function g hE f).integrable (by norm_num)) _
  have ae : (fun t => vf g f t * conj (vf g (g.Φ β) t)) =ᵐ[dz n] fun t => ∑ s : g.G, F (t ∘ s) := by
    filter_upwards [ev_ne_zero_ae g.h0, ev_ne_zero_ae (pow_ne_zero g.m (Del_ne_zero (n := n)))]
      with t h1 h2
    exact pt g hf hE β t h1 h2
  unfold P
  have hI : ∀ s : g.G, Integrable (fun t : T n => F (t ∘ s)) (dz n) := fun s =>
    ((measurePreserving_perm (s : Perm (Fin n))).integrable_comp_emb
      (coordPermMeasurableEquiv (s : Perm (Fin n))).measurableEmbedding).2 hF
  rw [integral_congr_ae ae, integral_finsetSum _ fun s _ => hI s]
  simp only [integral_perm]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rfl

theorem integrable_re {q : T n → ℂ} (hq : Integrable q (dz n)) :
    Integrable (fun t => (q t).re) (dz n) := Complex.reCLM.integrable_comp hq

theorem re_integral {q : T n → ℂ} (hq : Integrable q (dz n)) :
    ∫ t, (q t).re ∂dz n = (∫ t, q t ∂dz n).re := Complex.reCLM.integral_comp_comm hq

theorem sq_norm_sub {p w : T n → ℂ} (hp : MemLp p 2 (dz n)) (hw : MemLp w 2 (dz n)) :
    ∫ t, ‖p t - w t‖ ^ 2 ∂dz n = ∫ t, ‖p t‖ ^ 2 ∂dz n - 2 * (P p w).re + (P w w).re := by
  have i1 : Integrable (fun t => ‖p t‖ ^ 2) (dz n) := hp.integrable_norm_pow (by norm_num)
  have i2 := integrable_re (integrable_P hp hw)
  have i3 := integrable_re (integrable_P hw hw)
  have e : ∀ t, ‖p t - w t‖ ^ 2 =
      ‖p t‖ ^ 2 - 2 * (p t * conj (w t)).re + (w t * conj (w t)).re := fun t => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
      Complex.mul_conj, Complex.ofReal_re]
    ring
  have i4 : Integrable (fun t => ‖p t‖ ^ 2 - 2 * (p t * conj (w t)).re) (dz n) :=
    i1.sub (i2.const_mul 2)
  simp only [e]
  rw [integral_add i4 i3, integral_sub i1 (i2.const_mul 2),
    integral_const_mul, re_integral (integrable_P hp hw), re_integral (integrable_P hw hw)]
  rfl

theorem P_sum_right {ι : Type*} {p : T n → ℂ} (hp : MemLp p 2 (dz n)) (F : Finset ι)
    (σ : ι → T n → ℂ) (hσ : ∀ i, MemLp (σ i) 2 (dz n)) (c : ι → ℂ) :
    P p (fun t => ∑ i ∈ F, c i * σ i t) = ∑ i ∈ F, conj (c i) * P p (σ i) := by
  unfold P
  have e : ∀ t, p t * conj (∑ i ∈ F, c i * σ i t) =
      ∑ i ∈ F, conj (c i) * (p t * conj (σ i t)) := fun t => by
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (integrable_P hp (hσ i)).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem P_sum_left {ι : Type*} {q : T n → ℂ} (hq : MemLp q 2 (dz n)) (F : Finset ι)
    (σ : ι → T n → ℂ) (hσ : ∀ i, MemLp (σ i) 2 (dz n)) (c : ι → ℂ) :
    P (fun t => ∑ i ∈ F, c i * σ i t) q = ∑ i ∈ F, c i * P (σ i) q := by
  unfold P
  have e : ∀ t, (∑ i ∈ F, c i * σ i t) * conj (q t) =
      ∑ i ∈ F, c i * (σ i t * conj (q t)) := fun t => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (integrable_P (hσ i) hq).const_mul _]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem expand (hE : g.E) (hΦ : ∀ s ∈ g.G, ∀ β, act s (g.Φ β) = g.Φ β) {x : IntLaurentPolynomialRing n}
    (hx : ∀ s ∈ g.G, act s x = x) {ι : Type*} (F : Finset ι) (b : ι → W n) (c : ι → ℂ) :
    ∫ t, ‖vf g x t - ∑ i ∈ F, c i * vf g (g.Φ (b i)) t‖ ^ 2 ∂dz n =
      ∫ t, ‖vf g x t‖ ^ 2 ∂dz n - 2 * (Nat.card g.G : ℝ) * (∑ i ∈ F, conj (c i) * g.co x (b i)).re +
        (Nat.card g.G : ℝ) * (∑ i ∈ F, ∑ j ∈ F, c i * conj (c j) * g.co (g.Φ (b i)) (b j)).re := by
  have hσ : ∀ i, MemLp (vf g (g.Φ (b i))) 2 (dz n) := fun i => memLp_two_torus_function g hE _
  have hw : MemLp (fun t => ∑ i ∈ F, c i * vf g (g.Φ (b i)) t) 2 (dz n) :=
    memLp_finsetSum F fun i _ => (hσ i).const_mul (c i)
  rw [sq_norm_sub (memLp_two_torus_function g hE x) hw, P_sum_right (memLp_two_torus_function g hE x) F _ hσ c,
    P_sum_left hw F _ hσ c]
  have ipΦ : ∀ β β', P (vf g (g.Φ β)) (vf g (g.Φ β')) = (Nat.card g.G : ℂ) * g.co (g.Φ β) β' :=
    fun β β' => inner_eq_card_mul_coeff_of_invariant g hE (fun s hs => hΦ s hs β) β'
  simp only [P_sum_right (hσ _) F _ hσ c, inner_eq_card_mul_coeff_of_invariant g hE hx, ipΦ]
  have a1 : ∑ i ∈ F, conj (c i) * ((Nat.card g.G : ℂ) * g.co x (b i)) =
      ((Nat.card g.G : ℝ) : ℂ) * ∑ i ∈ F, conj (c i) * g.co x (b i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  have a2 : ∑ i ∈ F, c i * ∑ j ∈ F, conj (c j) * ((Nat.card g.G : ℂ) * g.co (g.Φ (b i)) (b j)) =
      ((Nat.card g.G : ℝ) : ℂ) * ∑ i ∈ F, ∑ j ∈ F, c i * conj (c j) * g.co (g.Φ (b i)) (b j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [a1, a2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

end ChamberDistanceBound
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace ChamberDistanceBound
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

theorem card_pos : (0 : ℝ) < Nat.card g.G := by
  exact_mod_cast Nat.card_pos

theorem inner_basis_self_eq_one (hF : D.ScalarProductProperties) (ρ : B) : D.ip (D.b ρ) (D.b ρ) = 1 := by
  rw [hF.2.2.2.2.1]
  simp

theorem integral_normSq_basis_image_le_card (hF : D.ScalarProductProperties) (hE : g.E) (ρ : B) :
    ∫ t, ‖vf g (g.k (D.b ρ)) t‖ ^ 2 ∂dz n ≤ (Nat.card g.G : ℝ) := by
  have h := hE.2.2.2.1 (D.b ρ)
  rw [inner_basis_self_eq_one hF] at h
  simpa [vf] using h

theorem form_le {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℂ) (A : ι → ι → ℂ) {η : ℝ}
    (hA : ∀ i ∈ F, ∀ j ∈ F, ‖A i j - (if i = j then 1 else 0)‖ ≤ η) (hη : 0 ≤ η) :
    (∑ i ∈ F, ∑ j ∈ F, c i * conj (c j) * A i j).re ≤
      (∑ i ∈ F, ‖c i‖ ^ 2) * (1 + η * F.card) := by
  set S := ∑ i ∈ F, ‖c i‖ ^ 2 with hS
  have e : ∑ i ∈ F, ∑ j ∈ F, c i * conj (c j) * A i j =
      (S : ℂ) + ∑ i ∈ F, ∑ j ∈ F, c i * conj (c j) * (A i j - (if i = j then 1 else 0)) := by
    have e1 : (S : ℂ) = ∑ i ∈ F, ∑ j ∈ F, c i * conj (c j) * (if i = j then 1 else 0) := by
      rw [hS]
      push_cast
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => by simp [hj.symm]]
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [e1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have b : ‖∑ i ∈ F, ∑ j ∈ F, c i * conj (c j) * (A i j - (if i = j then 1 else 0))‖ ≤
      η * (∑ i ∈ F, ‖c i‖) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have := mul_le_mul_of_nonneg_left (hA i hi j hj) (mul_nonneg (norm_nonneg (c i)) (norm_nonneg (c j)))
    linarith
  have cs : (∑ i ∈ F, ‖c i‖) ^ 2 ≤ F.card * S := sq_sum_le_card_mul_sum_sq
  rw [e, Complex.add_re, Complex.ofReal_re]
  have r := (Complex.re_le_norm _).trans b
  have := mul_le_mul_of_nonneg_left cs hη
  nlinarith

theorem bessel (hF : D.ScalarProductProperties) (hE : g.E) (hΦ : ∀ s ∈ g.G, ∀ β, act s (g.Φ β) = g.Φ β)
    (ρ : B) (F : Finset (W n)) (γ : W n) {η : ℝ} (hη : 0 ≤ η)
    (hA : ∀ a ∈ F, ∀ a' ∈ F, ‖g.co (g.Φ (γ + a)) (γ + a') - (if a = a' then 1 else 0)‖ ≤ η) :
    (∑ a ∈ F, ‖g.co (g.k (D.b ρ)) (γ + a)‖ ^ 2) * (1 - η * F.card) ≤ 1 := by
  set x := g.k (D.b ρ) with hxd
  have hx : ∀ s ∈ g.G, act s x = x := fun s hs => g.inv s hs _
  set c : W n → ℂ := fun a => g.co x (γ + a) with hc
  have ex := expand g hE hΦ hx F (fun a => γ + a) c
  have h0 : 0 ≤ ∫ t, ‖vf g x t - ∑ i ∈ F, c i * vf g (g.Φ (γ + i)) t‖ ^ 2 ∂dz n :=
    integral_nonneg fun t => by positivity
  have h1 := form_le F c (fun a a' => g.co (g.Φ (γ + a)) (γ + a')) hA hη
  have h2 : (∑ i ∈ F, conj (c i) * g.co x (γ + i)).re = ∑ a ∈ F, ‖c a‖ ^ 2 := by
    have : ∑ i ∈ F, conj (c i) * g.co x (γ + i) = ((∑ a ∈ F, ‖c a‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_comm, show g.co x (γ + a) = c a from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    rw [this, Complex.ofReal_re]
  have h3 := integral_normSq_basis_image_le_card g hF hE ρ
  have hN := card_pos g
  rw [ex, h2] at h0
  set S := ∑ a ∈ F, ‖c a‖ ^ 2
  set N : ℝ := ((Nat.card g.G : ℕ) : ℝ)
  have h4 := mul_le_mul_of_nonneg_left h1 hN.le
  have h5 : 0 ≤ N * (1 - 2 * S + S * (1 + η * F.card)) := by nlinarith
  have h6 := nonneg_of_mul_nonneg_right h5 hN
  nlinarith

end ChamberDistanceBound
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace ChamberDistanceBound
variable {R B : Type} [CommRing R] {D : Dat R B} {n : ℕ} (g : Gal D n)

theorem gap_mono {C C' : ℤ} {β : W n} (h : C' ≤ C) (hG : Gap C β) : Gap C' β :=
  fun i j hij => h.trans (hG i j hij)

theorem cl (hF : D.ScalarProductProperties) (hE : g.E) (hΦ : ∀ s ∈ g.G, ∀ β, act s (g.Φ β) = g.Φ β)
    (hO : Orth fun β β' => g.co (g.Φ β) β') (η : ℝ) (hη : 0 < η) (F : Finset (W n)) :
    ∃ C, ∀ γ, Gap C γ → ∀ ρ, ∑ a ∈ F, ‖g.co (g.k (D.b ρ)) (γ + a)‖ ^ 2 ≤ 1 + η := by
  set η' : ℝ := η / ((1 + η) * (F.card + 1)) with hη'd
  have hη' : 0 < η' := by positivity
  choose Cf hCf using fun a a' => hO η' hη' a a'
  obtain ⟨C, hC⟩ := ((F ×ˢ F).image fun p => Cf p.1 p.2).exists_le
  refine ⟨C, fun γ hγ ρ => ?_⟩
  have hb := bessel g hF hE hΦ ρ F γ hη'.le fun a ha a' ha' =>
    hCf a a' γ (gap_mono (hC _ (Finset.mem_image.2 ⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩)) hγ)
  set S := ∑ a ∈ F, ‖g.co (g.k (D.b ρ)) (γ + a)‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => by positivity
  set q := η' * F.card with hq
  have e1 : η' * ((1 + η) * (F.card + 1)) = η := by
    rw [hη'd]
    field_simp
  have hq1 : q * (1 + η) ≤ η := by
    have : 0 ≤ η' * (1 + η) := by positivity
    nlinarith
  have a : 1 ≤ (1 - q) * (1 + η) := by nlinarith
  calc S = S * 1 := (mul_one S).symm
    _ ≤ S * ((1 - q) * (1 + η)) := mul_le_mul_of_nonneg_left a hS0
    _ = (S * (1 - q)) * (1 + η) := by ring
    _ ≤ 1 * (1 + η) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = 1 + η := one_mul _

theorem eq_zero_of_lt {Q : IntLaurentPolynomialRing n} (h : ∫ t, ‖ev t Q‖ ^ 2 ∂dz n < 1) : Q = 0 := by
  by_contra hQ
  obtain ⟨w, hw⟩ := exists_coeff_ne hQ
  rw [parseval_ev, Finsupp.sum] at h
  have h1 : ((Q.coeff w : ℝ)) ^ 2 ≤ ∑ c ∈ Q.coeff.support, ((Q.coeff c : ℝ)) ^ 2 :=
    Finset.single_le_sum (f := fun c => ((Q.coeff c : ℝ)) ^ 2) (fun _ _ => sq_nonneg _)
      (Finsupp.mem_support_iff.2 hw)
  have h2 : (0 : ℤ) < Q.coeff w ^ 2 := by positivity
  have h3 : (1 : ℝ) ≤ ((Q.coeff w : ℝ)) ^ 2 := by exact_mod_cast h2
  linarith

theorem dist_le (hF : D.ScalarProductProperties) (hE : g.E) (hΦ : ∀ s ∈ g.G, ∀ β, act s (g.Φ β) = g.Φ β)
    (ρ : B) (β : W n) {E : ℤ} (hE1 : E * E = 1) {η : ℝ}
    (h1 : ‖(E : ℂ) * g.co (g.k (D.b ρ)) β - 1‖ ≤ η) (h2 : ‖g.co (g.Φ β) β - 1‖ ≤ η) :
    ∫ t, ‖vf g (g.k (D.b ρ)) t - (E : ℂ) * vf g (g.Φ β) t‖ ^ 2 ∂dz n ≤ 3 * (Nat.card g.G : ℝ) * η := by
  have ex := expand g hE hΦ (fun s hs => g.inv s hs (D.b ρ)) {β} id (fun _ => (E : ℂ))
  simp only [Finset.sum_singleton, id] at ex
  have hEc : (E : ℂ) * E = 1 := by exact_mod_cast hE1
  have hconj : conj (E : ℂ) = E := map_intCast _ E
  rw [ex, hconj, hEc, one_mul]
  have r1 : 1 - η ≤ ((E : ℂ) * g.co (g.k (D.b ρ)) β).re := by
    have := (Complex.re_le_norm (1 - (E : ℂ) * g.co (g.k (D.b ρ)) β)).trans ((norm_sub_rev _ _).le.trans h1)
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  have r2 : (g.co (g.Φ β) β).re ≤ 1 + η := by
    have := (Complex.re_le_norm (g.co (g.Φ β) β - 1)).trans h2
    simp only [Complex.sub_re, Complex.one_re] at this
    linarith
  have h3 := integral_normSq_basis_image_le_card g hF hE ρ
  have hN := card_pos g
  nlinarith

theorem f1 (hF : D.ScalarProductProperties) (hE : g.E) (hΦ : ∀ s ∈ g.G, ∀ β, act s (g.Φ β) = g.Φ β)
    (hO : Orth fun β β' => g.co (g.Φ β) β') :
    ∃ η > (0 : ℝ), ∃ C, ∀ β ρ (e : ℤˣ), Gap C β → ‖((e : ℤ) : ℂ) * g.co (g.k (D.b ρ)) β - 1‖ ≤ η →
      g.k (D.b ρ) = (e : ℤ) • g.Φ β := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_ev g.h).continuousOn
  have hN := card_pos g
  set N : ℝ := ((Nat.card g.G : ℕ) : ℝ) with hNd
  set η : ℝ := 1 / (4 * (M ^ 2 + 1) * N) with hηd
  have hη : 0 < η := by positivity
  obtain ⟨C, hC⟩ := hO η hη 0 0
  refine ⟨η, hη, C, fun β ρ e hG hc => ?_⟩
  have hee : ((e : ℤ)) * (e : ℤ) = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have h2 : ‖g.co (g.Φ β) β - 1‖ ≤ η := by simpa using hC β hG
  have hd := dist_le g hF hE hΦ ρ β hee hc h2
  set x := g.k (D.b ρ) with hxd
  set E : ℤ := (e : ℤ) with hEd
  set Q : IntLaurentPolynomialRing n := Del n ^ g.m * (x - E • g.Φ β) with hQ
  have hw : MemLp (fun t => vf g x t - (E : ℂ) * vf g (g.Φ β) t) 2 (dz n) :=
    (memLp_two_torus_function g hE x).sub ((memLp_two_torus_function g hE _).const_mul _)
  have hI : Integrable (fun t => ‖vf g x t - (E : ℂ) * vf g (g.Φ β) t‖ ^ 2) (dz n) :=
    hw.integrable_norm_pow (by norm_num)
  have hae : (fun t => ‖ev t Q‖ ^ 2) ≤ᵐ[dz n]
      fun t => M ^ 2 * ‖vf g x t - (E : ℂ) * vf g (g.Φ β) t‖ ^ 2 := by
    filter_upwards [ev_ne_zero_ae g.h0] with t ht
    have e1 : ev t Q = ev t g.h * (vf g x t - (E : ℂ) * vf g (g.Φ β) t) := by
      rw [hQ, map_mul, map_sub, map_zsmul, zsmul_eq_mul]
      simp only [vf, Gal.u]
      field_simp
    rw [e1, norm_mul, mul_pow]
    have := hM t (Set.mem_univ _)
    have h0 := norm_nonneg (ev t g.h)
    gcongr
  have hle := integral_mono_ae ((memLp_ev Q 2).integrable_norm_pow (by norm_num)) (hI.const_mul _) hae
  rw [integral_const_mul] at hle
  have hlt : ∫ t, ‖ev t Q‖ ^ 2 ∂dz n < 1 := by
    have e2 : 3 * N * η = 3 / (4 * (M ^ 2 + 1)) := by
      rw [hηd]
      field_simp
    rw [e2] at hd
    have e3 : M ^ 2 * (3 / (4 * (M ^ 2 + 1))) < 1 := by
      rw [mul_div_assoc', div_lt_one (by positivity)]
      nlinarith [sq_nonneg M]
    have := mul_le_mul_of_nonneg_left hd (sq_nonneg M)
    linarith
  have hQ0 := eq_zero_of_lt hlt
  rcases mul_eq_zero.1 hQ0 with h | h
  · exact absurd h (pow_ne_zero _ Del_ne_zero)
  · exact sub_eq_zero.1 h

end ChamberDistanceBound

theorem fC : CoefficientNormBoundsReduction := by
  intro n R B _ D _ g hF hE hFa hFj
  have hΦ := hFa.2.2.2.2.2.2
  have hO := hFj.2.2.2.2
  exact ⟨fun η hη F => ChamberDistanceBound.cl g hF hE hΦ hO η hη F, ChamberDistanceBound.f1 g hF hE hΦ hO⟩

end SchurFunctorLifts

end
end
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace SquareIntegrableBound
variable {n : ℕ}

attribute [local instance] instMeasureSpaceUnitAddCircle

theorem exists_V (c : W n → ℂ) (hc : ∀ F : Finset (W n), ∑ a ∈ F, ‖c a‖ ^ 2 ≤ 1) :
    ∃ V : T n → ℂ, MemLp V 2 (dz n) ∧ ∀ β, fc V β = c β := by
  have hs : Summable fun a => ‖c a‖ ^ 2 := summable_of_sum_le (fun _ => by positivity) hc
  have hm : Memℓp c 2 := by
    refine memℓp_gen ?_
    simpa using hs
  let x : lp (fun _ : W n => ℂ) 2 := ⟨c, hm⟩
  let g := (mFourierBasis (d := Fin n)).repr.symm x
  have hg : MemLp (g : T n → ℂ) 2 (volume : Measure (T n)) := Lp.memLp g
  refine ⟨g, hg, fun β => ?_⟩
  have h1 := mFourierCoeff_toLp_eq_fourierCoeff hg β
  rw [Lp.toLp_coeFn] at h1
  rw [← h1, ← mFourierBasis_repr]
  simp [g, x]

theorem memLp_ev_mul (p : IntLaurentPolynomialRing n) {f : T n → ℂ} (hf : MemLp f 2 (dz n)) :
    MemLp (fun t => ev t p * f t) 2 (dz n) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ t : T n, ‖ev t p‖ ≤ C :=
    ⟨_, ContinuousMap.norm_coe_le_norm (⟨_, continuous_ev p⟩ : C(T n, ℂ))⟩
  refine MemLp.of_le_mul (c := C) hf ((continuous_ev p).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC t) (norm_nonneg _)

theorem variableSum_ne_zero₂ {I : Finset (Fin n)} (hI : I.Nonempty) : eI I ≠ 0 := by
  obtain ⟨i, hi⟩ := hI
  unfold eI
  exact HasNonnegCoeffs.sum_ne_zero (fun _ _ => HasNonnegCoeffs.monomial_hasNonnegCoeffs _) hi (laurentMonomial_ne_zero _)

theorem fourierCoeff_variableSum_mul {I : Finset (Fin n)} {V : T n → ℂ} (hV : Integrable V (dz n)) (β : W n) :
    fc (fun t => ev t (eI I) * V t) β = ∑ i ∈ I, fc V (β - er i) := by
  have : (fun t => ev t (eI I) * V t) = fun t => ∑ i ∈ I, ev t (laurentMonomial₃ (er i)) * V t := by
    funext t
    simp only [eI, map_sum, Finset.sum_mul]
  rw [this, torusFourierCoeff_sum _ _ (fun i _ => integrable_mul_ev hV _)]
  exact Finset.sum_congr rfl fun i _ => fourierCoeff_monomial_mul _ _ _

def cI (I : Finset (Fin n)) (v : W n → ℂ) (g : W n) : ℂ := if IsSupportedWeightOfDegree I 0 g then v g else 0

theorem cI_sq_le (I : Finset (Fin n)) (v : W n → ℂ) (g : W n) : ‖cI I v g‖ ^ 2 ≤ ‖v g‖ ^ 2 := by
  unfold cI
  split_ifs
  · exact le_rfl
  · simp

theorem basisWeight_apply_of_ne {i j : Fin n} (h : j ≠ i) : er i j = 0 := by simp [er, h]

theorem sum_basisWeight_eq_one (i : Fin n) : ∑ j, er i j = 1 := by simp [er, Pi.single_apply]

theorem index_condition_basisVector_of_mem {I : Finset (Fin n)} {r : Fin n} (hr : r ∈ I) : IsSupportedWeightOfDegree I 1 (er r) :=
  ⟨fun _ hj => basisWeight_apply_of_ne fun h => hj (h ▸ hr), sum_basisWeight_eq_one r⟩

theorem LI_sub_basisWeight_iff {I : Finset (Fin n)} {β : W n} {i : Fin n} (hi : i ∈ I) :
    IsSupportedWeightOfDegree I 0 (β - er i) ↔ IsSupportedWeightOfDegree I 1 β := by
  have h1 : ∀ j, j ∉ I → er i j = 0 := fun j hj => basisWeight_apply_of_ne (fun h => hj (h ▸ hi))
  have h2 : ∑ j, (β - er i) j = ∑ j, β j - 1 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, sum_basisWeight_eq_one]
  unfold IsSupportedWeightOfDegree
  rw [h2]
  constructor
  · rintro ⟨a, b⟩
    exact ⟨fun j hj => by have := a j hj; simpa [h1 j hj] using this, by omega⟩
  · rintro ⟨a, b⟩
    exact ⟨fun j hj => by simp [a j hj, h1 j hj], by omega⟩

theorem fourierCoeff_variableSum_mul_eq_ite {I : Finset (Fin n)} {v : W n → ℂ} {N : W n → ℕ}
    (hN : ∀ β, IsSupportedWeightOfDegree I 1 β → ∑ i ∈ I, v (β - er i) = N β) {V : T n → ℂ}
    (hV : Integrable V (dz n)) (hc : ∀ β, fc V β = cI I v β) (β : W n) :
    fc (fun t => ev t (eI I) * V t) β = if IsSupportedWeightOfDegree I 1 β then (N β : ℂ) else 0 := by
  rw [fourierCoeff_variableSum_mul hV]
  simp only [hc]
  split_ifs with h
  · rw [← hN β h]
    exact Finset.sum_congr rfl fun i hi => by simp [cI, (LI_sub_basisWeight_iff hi).2 h]
  · exact Finset.sum_eq_zero fun i hi => by simp [cI, (LI_sub_basisWeight_iff hi).not.2 h]

theorem ae_cancel {e b : IntLaurentPolynomialRing n} (he : e ≠ 0) {V : T n → ℂ}
    (h : (fun t => ev t e * V t) =ᵐ[dz n] fun t => ev t (e * b)) :
    V =ᵐ[dz n] fun t => ev t b := by
  filter_upwards [h, ev_ne_zero_ae he] with t h1 h2
  have h3 : ev t e * V t = ev t (e * b) := h1
  rw [map_mul] at h3
  exact mul_left_cancel₀ h2 h3

theorem v_of_ae {I : Finset (Fin n)} {v : W n → ℂ} {V : T n → ℂ} {b : W n}
    (hc : ∀ β, fc V β = cI I v β) (h : V =ᵐ[dz n] fun t => ev t (laurentMonomial₃ b)) : ∃ a, v a = 1 := by
  refine ⟨b, ?_⟩
  have h1 := torusFourierCoeff_congr_ae h b
  rw [hc, fourierCoeff_eval_eq_coeff] at h1
  simp only [coeff_laurentMonomial_self, Int.cast_one] at h1
  unfold cI at h1
  split_ifs at h1 with h2
  · exact h1
  · exact absurd h1 (by norm_num)

theorem memLp_quot {e g p : IntLaurentPolynomialRing n} (he : e ≠ 0) {V : T n → ℂ} (hV : MemLp V 2 (dz n))
    (h : (fun t => ev t e * V t) =ᵐ[dz n] fun t => ev t p) (hg : ∀ t, ‖ev t g‖ ≤ ‖ev t p‖) :
    MemLp (fun t => ev t g / ev t e) 2 (dz n) := by
  refine MemLp.of_le_mul (c := 1) hV
    ((continuous_ev g).measurable.div (continuous_ev e).measurable).aestronglyMeasurable ?_
  filter_upwards [h, ev_ne_zero_ae he] with t h1 h2
  have h3 : ev t e * V t = ev t p := h1
  rw [one_mul, norm_div, div_le_iff₀ (norm_pos_iff.2 h2), mul_comm, ← norm_mul, h3]
  exact hg t

theorem fourierCoeff_sum_monomial (s : Finset (Fin n)) (f : Fin n → W n) (hf : Function.Injective f) (β : W n) :
    fc (fun t => ev t (∑ i ∈ s, laurentMonomial₃ (f i))) β = if β ∈ f '' (s : Set (Fin n)) then 1 else 0 := by
  have : (fun t : T n => ev t (∑ i ∈ s, laurentMonomial₃ (f i))) = fun t => ∑ i ∈ s, ev t (laurentMonomial₃ (f i)) := by
    funext t
    exact map_sum _ _ _
  rw [this, torusFourierCoeff_sum _ _ (fun i _ => integrable_ev _)]
  simp only [fourierCoeff_eval_eq_coeff, coeff_laurentMonomial]
  split_ifs with h
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hf.ne hj]) (fun h => absurd hi h)]
    simp
  · refine Finset.sum_eq_zero fun i hi => ?_
    have : f i ≠ β := fun e => h ⟨i, hi, e⟩
    simp [this]

theorem bar_zz' (w : W n) : bar (laurentMonomial₃ w) = laurentMonomial₃ (-w) := by simp [bar, laurentMonomial₃]

theorem monomial_mul_variableSum (a : W n) (I : Finset (Fin n)) : laurentMonomial₃ a * eI I = ∑ i ∈ I, laurentMonomial₃ (a + er i) := by
  simp only [eI, Finset.mul_sum, laurentMonomial_mul_laurentMonomial]

theorem monomial_mul_bar_variableSum (a : W n) (I : Finset (Fin n)) :
    laurentMonomial₃ a * bar (eI I) = ∑ i ∈ I, laurentMonomial₃ (a - er i) := by
  simp only [eI, map_sum, bar_zz', Finset.mul_sum, laurentMonomial_mul_laurentMonomial, sub_eq_add_neg]

theorem bar_two {i j : Fin n} (h : i ≠ j) :
    bar (eI {i, j}) = eI {i, j} * laurentMonomial₃ (-er i - er j) := by
  have h1 : er i + (-er i - er j) = -er j := by abel
  have h2 : er j + (-er i - er j) = -er i := by abel
  simp only [eI, Finset.sum_pair h, map_add, bar_zz', add_mul, laurentMonomial_mul_laurentMonomial, h1, h2]
  rw [add_comm]

theorem norm_ev_bar (t : T n) (f : IntLaurentPolynomialRing n) : ‖ev t (bar f)‖ = ‖ev t f‖ := by
  rw [ev_bar, RCLike.norm_conj]

theorem norm_torus_eval_monomial_mul (t : T n) (a : W n) (f : IntLaurentPolynomialRing n) : ‖ev t (laurentMonomial₃ a * f)‖ = ‖ev t f‖ := by
  rw [map_mul, norm_mul, norm_evalTorus_monomial, one_mul]

theorem coef_match {I : Finset (Fin n)} {N : W n → ℕ}
    (hcl : ∀ β β', IsSupportedWeightOfDegree I 1 β → IsSupportedWeightOfDegree I 1 β' → β ≠ β' → N β * N β' ≤ 1 ∧
      (N β * N β' ≠ 0 → ∃ i ∈ I, ∃ j ∈ I, β - er i = β' - er j))
    {s : Finset (Fin n)} {f : Fin n → W n} (hf : Function.Injective f) (hs : 2 ≤ s.card)
    (hS : {β | IsSupportedWeightOfDegree I 1 β ∧ N β ≠ 0} = f '' (s : Set (Fin n))) (β : W n) :
    (if β ∈ f '' (s : Set (Fin n)) then (1 : ℂ) else 0) = if IsSupportedWeightOfDegree I 1 β then (N β : ℂ) else 0 := by
  by_cases hβ : β ∈ f '' (s : Set (Fin n))
  · rw [if_pos hβ]
    have hm := hβ
    rw [← hS] at hm
    obtain ⟨j, -, rfl⟩ := hβ
    obtain ⟨i, hi, hij⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) j
    have hm' : f i ∈ {β | IsSupportedWeightOfDegree I 1 β ∧ N β ≠ 0} := by
      rw [hS]
      exact ⟨i, hi, rfl⟩
    have h1 := (hcl _ _ hm.1 hm'.1 (hf.ne hij.symm)).1
    have h2 : N (f j) ≤ N (f j) * N (f i) := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm'.2)
    have h3 : N (f j) = 1 := by
      have := hm.2
      omega
    rw [if_pos hm.1, h3]
    simp
  · rw [if_neg hβ]
    have hm : β ∉ {β | IsSupportedWeightOfDegree I 1 β ∧ N β ≠ 0} := by
      rw [hS]
      exact hβ
    split_ifs with h
    · have : N β = 0 := by
        by_contra h0
        exact hm ⟨h, h0⟩
      simp [this]
    · rfl

end SquareIntegrableBound
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology UnitAddTorus
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
namespace SquareIntegrableBound
variable {n : ℕ}

attribute [local instance] instMeasureSpaceUnitAddCircle

theorem case_three {h : IntLaurentPolynomialRing n} {m : ℕ} {I : Finset (Fin n)} {a : W n} {v : W n → ℂ} {V : T n → ℂ}
    (hL2 : L2) (hPR : VariableSumPrime) (h0 : h ≠ 0)
    (hu : MemLp (fun t => ev t (Del n ^ m) / ev t h) 2 (dz n))
    (hv1 : ∀ F : Finset (W n), ∑ a ∈ F, ‖v a‖ ^ 2 ≤ 1)
    (hv2 : ∀ β, ∃ z : ℤ, (h.coeff.sum fun w a => (a : ℂ) * v (β - w)) = z)
    (hI : 3 ≤ I.card) (hV : MemLp V 2 (dz n)) (hc : ∀ β, fc V β = cI I v β)
    (hE : (fun t => ev t (eI I) * V t) =ᵐ[dz n] fun t => ev t (laurentMonomial₃ a * bar (eI I))) : False := by
  have he : eI I ≠ 0 := variableSum_ne_zero₂ (Finset.card_pos.1 (by omega))
  have hn : ∀ᵐ t ∂dz n, ‖V t‖ = 1 := by
    filter_upwards [hE, ev_ne_zero_ae he] with t h1 h2
    have h3 : ev t (eI I) * V t = ev t (laurentMonomial₃ a * bar (eI I)) := h1
    have h4 := congrArg norm h3
    rw [norm_torus_eval_monomial_mul, norm_ev_bar, norm_mul] at h4
    exact mul_left_cancel₀ (norm_ne_zero_iff.2 h2) (h4.trans (mul_one _).symm)
  have hint : ∫ t, ‖V t‖ ^ 2 ∂dz n = 1 := by
    rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (hn.mono fun t ht => by simp [ht])]
    simp
  have hs := hasSum_sq_torusFourierCoeff hV
  rw [hint] at hs
  simp only [hc] at hs
  have hsv : Summable fun a => ‖v a‖ ^ 2 := summable_of_sum_le (fun _ => by positivity) hv1
  have hle : ∑' a, ‖v a‖ ^ 2 ≤ 1 := hsv.tsum_le_of_sum_le hv1
  have hcv : ∀ β, cI I v β = v β := by
    intro β
    by_cases hb : IsSupportedWeightOfDegree I 0 β
    · simp [cI, hb]
    · simp only [cI, if_neg hb]
      by_contra hne
      have hlt : (‖cI I v β‖ ^ 2) < ‖v β‖ ^ 2 := by
        have : 0 < ‖v β‖ := norm_pos_iff.2 fun e => hne e.symm
        have h5 := pow_pos this 2
        simpa [cI, hb] using h5
      have := hasSum_lt (fun x => cI_sq_le I v x) hlt hs hsv.hasSum
      linarith
  have hcv' : cI I v = v := funext hcv
  have hG : MemLp (fun t => ev t h * V t) 2 (dz n) := memLp_ev_mul h hV
  have hz : ∀ β, ∃ z : ℤ, fc (fun t => ev t h * V t) β = z := by
    intro β
    rw [fourierCoeff_eval_mul h (hV.integrable one_le_two)]
    simp only [hc, hcv']
    exact hv2 β
  choose z hz using hz
  have hfin : (Function.support z).Finite := by
    have h1 : ∀ᶠ β in cofinite, ‖fc (fun t => ev t h * V t) β‖ < 1 :=
      (tendsto_zero_iff_norm_tendsto_zero.1 (riemann_lebesgue hG)).eventually_lt_const zero_lt_one
    rw [Filter.eventually_cofinite] at h1
    refine h1.subset fun β hb => ?_
    have h2 : (1 : ℤ) ≤ |z β| := Int.one_le_abs hb
    have h3 : (1 : ℝ) ≤ |(z β : ℝ)| := by exact_mod_cast h2
    show ¬ _ < _
    rw [hz β, not_lt, Complex.norm_intCast]
    exact h3
  let P : IntLaurentPolynomialRing n := AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite z hfin)
  have hP : ∀ β, P.coeff β = z β := fun β => rfl
  have hGP : (fun t => ev t h * V t) =ᵐ[dz n] fun t => ev t P :=
    ae_eq_of_torusFourierCoeff_eq hG (memLp_ev P 2) fun β => by rw [hz, fourierCoeff_eval_eq_coeff, hP]
  have key : eI I * P = h * (laurentMonomial₃ a * bar (eI I)) := by
    apply ev_ae_injective
    filter_upwards [hE, hGP] with t h1 h2
    have h1' : ev t (eI I) * V t = ev t (laurentMonomial₃ a * bar (eI I)) := h1
    have h2' : ev t h * V t = ev t P := h2
    have e1 : ev t (eI I * P) = ev t (eI I) * ev t P := map_mul _ _ _
    have e2 : ev t (h * (laurentMonomial₃ a * bar (eI I))) = ev t h * ev t (laurentMonomial₃ a * bar (eI I)) := map_mul _ _ _
    rw [e1, e2, ← h1', ← h2']
    ring
  obtain ⟨hp, hnd⟩ := hPR n I hI
  have hd : eI I ∣ h * (laurentMonomial₃ a * bar (eI I)) := ⟨P, key.symm⟩
  rcases hp.dvd_or_dvd hd with hd | hd
  · obtain ⟨q, hq⟩ := hd
    have hq0 : q ≠ 0 := by
      rintro rfl
      exact h0 (by simpa using hq)
    apply hL2 n m I (by omega)
    refine (memLp_ev_mul q hu).ae_eq ?_
    filter_upwards [ev_ne_zero_ae he, ev_ne_zero_ae hq0] with t h1 h2
    rw [hq, map_mul]
    field_simp
  · exact hnd ((isUnit_laurentMonomial a).dvd_mul_left.1 hd)

theorem sbMain : LimitObjectIsMonomial := by
  intro hL2 hL2' hPR hCQ n m h I v h0 hu hLim
  obtain ⟨hv1, hv2, N, r, hrI, hNr, hN, hcl⟩ := hLim
  obtain ⟨V, hV, hc⟩ := exists_V (cI I v) fun F =>
    (Finset.sum_le_sum fun a _ => cI_sq_le I v a).trans (hv1 F)
  have hVi := hV.integrable one_le_two
  have he : eI I ≠ 0 := variableSum_ne_zero₂ ⟨r, hrI⟩
  have hfc := fourierCoeff_variableSum_mul_eq_ite hN hVi hc
  have hEV : MemLp (fun t => ev t (eI I) * V t) 2 (dz n) := memLp_ev_mul _ hV
  have hE : ∀ p : IntLaurentPolynomialRing n, (∀ β, fc (fun t => ev t p) β = if IsSupportedWeightOfDegree I 1 β then (N β : ℂ) else 0) →
      (fun t => ev t (eI I) * V t) =ᵐ[dz n] fun t => ev t p := fun p hp =>
    ae_eq_of_torusFourierCoeff_eq hEV (memLp_ev p 2) fun β => by rw [hfc, hp]
  have hrS : er r ∈ {β | IsSupportedWeightOfDegree I 1 β ∧ N β ≠ 0} := ⟨index_condition_basisVector_of_mem hrI, hNr⟩
  have hcq := hCQ n I {β | IsSupportedWeightOfDegree I 1 β ∧ N β ≠ 0} ⟨_, hrS⟩
    fun β hβ β' hβ' hne => (hcl β β' hβ.1 hβ'.1 hne).2 (mul_ne_zero hβ.2 hβ'.2)
  have hinj₁ : ∀ a : W n, Function.Injective fun i : Fin n => a + er i :=
    fun a i j e => basisWeight_injective (add_left_cancel e)
  have hinj₂ : ∀ a : W n, Function.Injective fun i : Fin n => a - er i :=
    fun a i j e => basisWeight_injective (sub_right_injective e)
  rcases hcq with ⟨β₀, hS⟩ | ⟨a, I', hsub, h2, hS | hS⟩
  ·
    have hβ₀ : er r = β₀ := by
      rw [hS] at hrS
      exact hrS
    subst hβ₀
    by_cases hcard : 2 ≤ I.card
    · exfalso
      have hp : ∀ β, fc (fun t => ev t ((N (er r) : IntLaurentPolynomialRing n) * laurentMonomial₃ (er r))) β =
          if IsSupportedWeightOfDegree I 1 β then (N β : ℂ) else 0 := by
        intro β
        have e1 : (fun t : T n => ev t ((N (er r) : IntLaurentPolynomialRing n) * laurentMonomial₃ (er r))) =
            fun t => (N (er r) : ℂ) * ev t (laurentMonomial₃ (er r)) := by
          funext t
          rw [map_mul, map_natCast]
        rw [e1, torusFourierCoeff_const_mul, fourierCoeff_eval_eq_coeff, coeff_laurentMonomial]
        by_cases hb : er r = β
        · subst hb
          simp [index_condition_basisVector_of_mem hrI]
        · have h3 : β ∉ {β | IsSupportedWeightOfDegree I 1 β ∧ N β ≠ 0} := by
            rw [hS]
            exact fun e => hb (Set.mem_singleton_iff.1 e).symm
          rw [if_neg hb]
          split_ifs with h4
          · have : N β = 0 := by
              by_contra h5
              exact h3 ⟨h4, h5⟩
            simp [this]
          · simp
      refine (hL2' hL2 n I I hcard).1 ?_
      have := memLp_quot (g := 1) he hV (hE _ hp) fun t => by
        rw [map_mul, map_natCast, norm_mul, norm_evalTorus_monomial, mul_one, map_one, norm_one,
          Complex.norm_natCast]
        exact_mod_cast Nat.pos_of_ne_zero hNr
      simpa using this
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.1 (by
        have := Finset.card_pos.2 ⟨r, hrI⟩
        omega : I.card = 1)
      have hrx : r = x := by
        rw [hx] at hrI
        exact Finset.mem_singleton.1 hrI
      subst hrx
      have h3 := hN (er r) (index_condition_basisVector_of_mem hrI)
      rw [hx, Finset.sum_singleton, sub_self] at h3
      have h4 := hv1 {0}
      rw [Finset.sum_singleton, h3, Complex.norm_natCast] at h4
      have h5 : N (er r) ^ 2 ≤ 1 := by exact_mod_cast h4
      have h6 : N (er r) = 1 := by
        have := Nat.pos_of_ne_zero hNr
        nlinarith
      exact ⟨0, by rw [h3, h6]; simp⟩
  ·
    have hp : ∀ β, fc (fun t => ev t (laurentMonomial₃ a * eI I')) β = if IsSupportedWeightOfDegree I 1 β then (N β : ℂ) else 0 := by
      intro β
      rw [monomial_mul_variableSum, fourierCoeff_sum_monomial I' _ (hinj₁ a)]
      exact coef_match hcl (hinj₁ a) h2 hS β
    have hEp := hE _ hp
    rcases hsub.eq_or_ssubset with rfl | hss
    · rw [mul_comm] at hEp
      exact v_of_ae hc (ae_cancel he hEp)
    · exfalso
      have hcI : 2 ≤ I.card := h2.trans (Finset.card_le_card hsub)
      exact (hL2' hL2 n I I' hcI).2 (Finset.card_pos.1 (by omega)) hss
        (memLp_quot he hV hEp fun t => (norm_torus_eval_monomial_mul t a _).ge)
  ·
    have hp : ∀ β, fc (fun t => ev t (laurentMonomial₃ a * bar (eI I'))) β =
        if IsSupportedWeightOfDegree I 1 β then (N β : ℂ) else 0 := by
      intro β
      rw [monomial_mul_bar_variableSum, fourierCoeff_sum_monomial I' _ (hinj₂ a)]
      exact coef_match hcl (hinj₂ a) h2 hS β
    have hEp := hE _ hp
    rcases hsub.eq_or_ssubset with rfl | hss
    · by_cases h3 : 3 ≤ I'.card
      · exact (case_three hL2 hPR h0 hu hv1 hv2 h3 hV hc hEp).elim
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 (by omega : I'.card = 2)
        rw [bar_two hij, mul_left_comm, laurentMonomial_mul_laurentMonomial] at hEp
        exact v_of_ae hc (ae_cancel he hEp)
    · exfalso
      have hcI : 2 ≤ I.card := h2.trans (Finset.card_le_card hsub)
      exact (hL2' hL2 n I I' hcI).2 (Finset.card_pos.1 (by omega)) hss
        (memLp_quot he hV hEp fun t => by rw [norm_torus_eval_monomial_mul, norm_ev_bar])

end SquareIntegrableBound
end SchurFunctorLifts
end
end
section
namespace SchurFunctorLifts
theorem uc : GaloisDataChamberImplication := GapHalfLemmas.galoisDataChamberImplication_of_parts l2 l2' pr cq la SquareIntegrableBound.sbMain geo fI fA fC cxE cr eN
end SchurFunctorLifts
end
