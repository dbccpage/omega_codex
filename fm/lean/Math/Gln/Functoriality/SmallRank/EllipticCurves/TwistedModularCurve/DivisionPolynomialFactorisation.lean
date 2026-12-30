import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.Completions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.DivisionPolynomialRoots
section
open scoped Classical
open Polynomial WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule IsLocalRing
noncomputable section
namespace TotallyRealModularity.P.F

theorem tors_ex {K : Type} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) {l : ℕ} (hl : l ≠ 0)
    (hΔ : W.Δ ≠ 0) (h0 : (l : K) ≠ 0) :
    ∃ T : Finset (Pt W), (∀ P, P ∈ T ↔ P ≠ 0 ∧ l • P = 0) ∧ T.card + 1 = l ^ 2 := by
  obtain ⟨-, hf, hc⟩ := L.n1 K W l hΔ hl
  have hs : ({P : Pt W | l • P = 0}).Finite := Set.finite_coe_iff.mp hf
  refine ⟨hs.toFinset.erase 0, fun P => by simp, ?_⟩
  have h0' : (0 : Pt W) ∈ hs.toFinset := by simp
  rw [Finset.card_erase_add_one h0', ← hc h0, ← Set.ncard_eq_toFinset_card _ hs]
  rfl

theorem psi_sq (d : DivisionPolynomialRootTorsion) {K : Type} [Field K] (W : WeierstrassCurve K) {l : ℕ} (hodd : Odd l)
    (hΔ : W.Δ ≠ 0) (h0 : (l : K) ≠ 0) (T : Finset (Pt W)) (hT : ∀ P, P ∈ T ↔ P ≠ 0 ∧ l • P = 0)
    (hc : T.card + 1 = l ^ 2) :
    (W.preΨ' l) ^ 2 = C ((l : K) ^ 2) * ∏ P ∈ T, (X - C (xc P)) := by
  have a0 : ∀ P ∈ T, P ≠ 0 := fun P h => ((hT P).1 h).1
  have an : ∀ P ∈ T, -P ∈ T := fun P h => (hT _).2
    ⟨neg_ne_zero.mpr (a0 P h), by rw [smul_neg, ((hT P).1 h).2, neg_zero]⟩
  have a2 : ∀ P ∈ T, P ≠ -P := fun P h => odd_ne hodd ((hT P).1 h).2 (a0 P h)
  have hcard := sq_card T a0 an a2
  rw [sq_prod T (fun z => X - C z) a0 an a2]
  set Z := T.image xc with hZ
  have hne : ¬ Even l := Nat.not_even_iff_odd.mpr hodd
  have hdeg : (W.preΨ' l).natDegree = Z.card := by
    rw [W.natDegree_preΨ' h0, if_neg hne]; omega
  have hlead : (W.preΨ' l).leadingCoeff = l := by
    rw [W.leadingCoeff_preΨ' h0, if_neg hne]
  have hne0 : W.preΨ' l ≠ 0 := W.preΨ'_ne_zero h0
  have hle : Z.val ≤ (W.preΨ' l).roots := by
    rw [Finset.val_le_iff_val_subset]
    intro z hz
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
    obtain ⟨hP0, hP1⟩ := (hT P).1 hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd rfl hP0
    · exact (mem_roots hne0).mpr ((d K W l x y h hΔ hodd).1 hP1)
  have hr : Z.val = (W.preΨ' l).roots := Multiset.eq_of_le_of_card_le hle (by
    rw [Finset.card_val, ← hdeg]; exact card_roots' _)
  have hp := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := W.preΨ' l) (by rw [← hr, Finset.card_val, hdeg])
  rw [← hr, hlead] at hp
  have : (Z.val.map fun a => X - C a).prod = ∏ z ∈ Z, (X - C z) := rfl
  rw [this] at hp
  nth_rw 1 [← hp]
  rw [mul_pow, C_pow]

def ls (O : ValuationSubring CharactersWithLocalConditions.Qb) (x : CharactersWithLocalConditions.Qb) : O := if h : x ∈ O then ⟨x, h⟩ else 0

theorem coe_ls_of_mem (O : ValuationSubring CharactersWithLocalConditions.Qb) {x : CharactersWithLocalConditions.Qb} (h : x ∈ O) : (ls O x : CharactersWithLocalConditions.Qb) = x := by
  rw [ls, dif_pos h]

theorem valuationResidue_eq_residue (O : ValuationSubring CharactersWithLocalConditions.Qb) (x : CharactersWithLocalConditions.Qb) : rs O x = residue O (ls O x) := by
  by_cases h : x ∈ O
  · rw [rs, ls, dif_pos h, dif_pos h]
  · rw [rs, ls, dif_neg h, dif_neg h, map_zero]

theorem gauss (O : ValuationSubring CharactersWithLocalConditions.Qb) {ι : Type} (S L : Finset ι) (x : ι → CharactersWithLocalConditions.Qb) (c₀ : CharactersWithLocalConditions.Qb) (ψ : O[X])
    (hS : ∀ i ∈ S, O.valuation (x i) ≤ 1) (hL : ∀ i ∈ L, 1 < O.valuation (x i))
    (h : ψ.map O.subtype = C c₀ * ((∏ i ∈ S, (X - C (x i))) * ∏ i ∈ L, (X - C (x i))))
    (hψ : ψ.map (residue O) ≠ 0) :
    O.valuation (c₀ * ∏ i ∈ L, (- x i)) = 1 ∧
      ψ.map (residue O) = C (rs O (c₀ * ∏ i ∈ L, (- x i))) * ∏ i ∈ S, (X - C (rs O (x i))) := by
  have hS' : ∀ i ∈ S, x i ∈ O := fun i hi => (O.valuation_le_one_iff _).1 (hS i hi)
  have hL0 : ∀ i ∈ L, x i ≠ 0 := fun i hi e => by
    have := hL i hi; rw [e, map_zero] at this; exact absurd this (by simp)
  have hLi : ∀ i ∈ L, O.valuation (x i)⁻¹ < 1 := fun i hi => by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ (hL i hi)
  have hL' : ∀ i ∈ L, (x i)⁻¹ ∈ O := fun i hi => (O.valuation_le_one_iff _).1 (hLi i hi).le
  set c := c₀ * ∏ i ∈ L, (- x i) with hc
  set A : O[X] := ∏ i ∈ S, (X - C (ls O (x i))) with hA
  set B : O[X] := ∏ i ∈ L, (1 - C (ls O (x i)⁻¹) * X) with hB
  have hAs : A.map O.subtype = ∏ i ∈ S, (X - C (x i)) := by
    rw [hA, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Polynomial.map_sub, map_X, map_C]
    congr 2
    exact coe_ls_of_mem O (hS' i hi)
  have hBs : C (∏ i ∈ L, (- x i)) * B.map O.subtype = ∏ i ∈ L, (X - C (x i)) := by
    rw [hB, Polynomial.map_prod, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    have e : O.subtype (ls O (x i)⁻¹) = (x i)⁻¹ := coe_ls_of_mem O (hL' i hi)
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, map_X, map_C, e]
    rw [mul_sub, mul_one, ← mul_assoc, ← C_mul, neg_mul, mul_inv_cancel₀ (hL0 i hi)]
    simp only [C_neg, C_1]
    ring
  have hAr : A.map (residue O) = ∏ i ∈ S, (X - C (rs O (x i))) := by
    rw [hA, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [Polynomial.map_sub, map_X, map_C, valuationResidue_eq_residue]
  have hBr : B.map (residue O) = 1 := by
    rw [hB, Polynomial.map_prod]
    refine Finset.prod_eq_one fun i hi => ?_
    have e : residue O (ls O (x i)⁻¹) = 0 := by
      rw [residue_eq_zero_iff, O.valuation_lt_one_iff, coe_ls_of_mem O (hL' i hi)]
      exact hLi i hi
    simp [e]
  have hm : ψ.map O.subtype = C c * (A * B).map O.subtype := by
    rw [h, Polynomial.map_mul, hAs, ← hBs, hc, C_mul]; ring
  have hPr : (A * B).map (residue O) = ∏ i ∈ S, (X - C (rs O (x i))) := by
    rw [Polynomial.map_mul, hAr, hBr, mul_one]
  have hA0 : (∏ i ∈ S, (X - C (rs O (x i)))) ≠ 0 :=
    (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).ne_zero
  obtain ⟨n, hn⟩ : ∃ n, residue O ((A * B).coeff n) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hA0
    rw [← hPr]
    ext m
    rw [coeff_map, hcon m, coeff_zero]
  have hu : IsUnit ((A * B).coeff n) := by
    by_contra hu
    exact hn ((residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu))
  obtain ⟨u, hu⟩ := hu
  have hcn : (ψ.coeff n : CharactersWithLocalConditions.Qb) = c * ((A * B).coeff n : O) := by
    have := congrArg (fun p => p.coeff n) hm
    simp only [coeff_map, coeff_C_mul] at this
    exact this
  set c' : O := ψ.coeff n * (↑u⁻¹ : O) with hc'
  have hcc : (c' : CharactersWithLocalConditions.Qb) = c := by
    have h1 : ((↑u : O) : CharactersWithLocalConditions.Qb) * ((↑u⁻¹ : O) : CharactersWithLocalConditions.Qb) = 1 := by
      rw [← MulMemClass.coe_mul, Units.mul_inv]; rfl
    rw [hc', MulMemClass.coe_mul, hcn, ← hu, mul_assoc, h1, mul_one]
  have hψ' : ψ = C c' * (A * B) := by
    apply Polynomial.map_injective O.subtype Subtype.val_injective
    rw [hm, Polynomial.map_mul (p := C c'), map_C]
    congr 2
    exact hcc.symm
  have hres : ψ.map (residue O) = C (residue O c') * ∏ i ∈ S, (X - C (rs O (x i))) := by
    rw [hψ', Polynomial.map_mul (p := C c'), map_C, hPr]
  have hcr : rs O c = residue O c' := by
    rw [valuationResidue_eq_residue]; congr 1
    apply Subtype.val_injective
    rw [← hcc]; exact coe_ls_of_mem O (by rw [hcc]; exact hcc ▸ c'.2)
  refine ⟨?_, by rw [hcr]; exact hres⟩
  have hun : IsUnit c' := by
    by_contra hu'
    apply hψ
    rw [hres, (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu'), map_zero, zero_mul]
  rw [← hcc]
  exact (O.valuation_eq_one_iff _).1 hun

end TotallyRealModularity.P.F
end
end
section
open scoped Classical
open Polynomial WeierstrassCurve WeierstrassCurve.Affine EllipticTateModule IsLocalRing CharactersWithLocalConditions
noncomputable section
namespace TotallyRealModularity.P.F

theorem twoTorsionCurve_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a b : R) :
    (cv a b).map f = cv (f a) (f b) := by
  simp [cv, WeierstrassCurve.map]

theorem psi_ne (d : DivisionPolynomialRootTorsion) {K : Type} [Field K] [IsAlgClosed K] (W : WeierstrassCurve K) {l : ℕ} (hodd : Odd l)
    (hΔ : W.Δ ≠ 0) : W.preΨ' l ≠ 0 := by
  intro h0
  have hy : ∀ x : K, ∃ y, W.toAffine.Nonsingular x y := by
    intro x
    let p : K[X] := X ^ 2 + C (W.a₁ * x + W.a₃) * X - C (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)
    have hd : p.natDegree = 2 := by simp only [p]; compute_degree!
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root p (fun e => by
      have : p.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr e.le
      omega)
    refine ⟨y, (equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 ((equation_iff _ _).2 ?_)⟩
    have : p.eval y = 0 := hy
    simp only [p, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at this
    linear_combination this
  choose y hy using hy
  have hf := (L.n1 K W l hΔ hodd.pos.ne').2.1
  let f : K → {P : Pt W // l • P = 0} := fun x =>
    ⟨.some x (y x) (hy x), (d K W l x (y x) (hy x) hΔ hodd).2 (by rw [h0]; simp)⟩
  have hinj : Function.Injective f := fun a b e => by
    have := congrArg (fun P => xc P.1) e
    exact this
  have := Finite.of_injective f hinj
  exact not_finite K

theorem valuationResidue_coe (O : ValuationSubring Qb) (a : O) : rs O a = residue O a := by
  rw [rs, dif_pos a.2]

theorem sqrt_poly {K : Type} [Field K] [IsAlgClosed K] (p Φ : K[X]) (c : K) (h : p ^ 2 = C c * Φ ^ 2) (hp : p ≠ 0) :
    ∃ e : K, e ≠ 0 ∧ p = C e * Φ := by
  obtain ⟨e, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
  have h1 : (p - C e * Φ) * (p + C e * Φ) = 0 := by
    rw [C_mul] at h; linear_combination h
  rcases mul_eq_zero.mp h1 with h2 | h2
  · have hp' : p = C e * Φ := sub_eq_zero.mp h2
    refine ⟨e, fun e0 => hp ?_, hp'⟩
    rw [hp', e0, C_0, zero_mul]
  · have hp' : p = C (-e) * Φ := by rw [C_neg]; linear_combination h2
    refine ⟨-e, fun e0 => hp ?_, hp'⟩
    rw [hp', e0, C_0, zero_mul]

theorem gd (O : ValuationSubring Qb) (A₂ A₄ : O) (hΔ : (cv (residue O A₂) (residue O A₄)).Δ ≠ 0) :
    Gd O.valuation (rs O) (cv (A₂ : Qb) (A₄ : Qb)) (cv (residue O A₂) (residue O A₄)) := by
  have hu : IsUnit (cv A₂ A₄).Δ := by
    by_contra hu
    apply hΔ
    rw [← twoTorsionCurve_map, WeierstrassCurve.map_Δ, (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu)]
  have hm : (cv (A₂ : Qb) (A₄ : Qb)).Δ = ((cv A₂ A₄).Δ : O) := by
    have := WeierstrassCurve.map_Δ (cv A₂ A₄) O.subtype
    rw [twoTorsionCurve_map] at this
    exact this
  refine ⟨MoretBaillyTheory.AbsoluteGaloisTransfer.rd O, ⟨?_, O.valuation_le_one A₂, ?_, O.valuation_le_one A₄, ?_, ?_⟩, ?_⟩
  · simp [cv]
  · simp [cv]
  · simp [cv]
  · rw [hm]; exact (O.valuation_eq_one_iff _).1 hu
  · have h0 : rs O 0 = 0 := by simpa using valuationResidue_coe O 0
    simp only [cv, valuationResidue_coe, h0]

theorem fac_core (d : DivisionPolynomialRootTorsion) (l : ℕ) (O : ValuationSubring Qb) (A₂ A₄ : O) (hl : l.Prime) (h5 : 5 ≤ l)
    (hv : O.valuation l < 1) (hΔ : (cv (residue O A₂) (residue O A₄)).Δ ≠ 0) :
    ∃ (c : ResidueField O) (Z : Finset (ResidueField O)), c ≠ 0 ∧
      (cv (residue O A₂) (residue O A₄)).preΨ' l = C c * ∏ x ∈ Z, (X - C x) ^ l ∧
      (Z.card = 0 ∨ Z.card = (l - 1) / 2) := by
  have hκ : IsAlgClosed (ResidueField O) := ValuationSubring.isAlgClosed_residueField O
  have hodd : Odd l := hl.odd_of_ne_two (by omega)
  have hG := gd O A₂ A₄ hΔ
  set W := cv (A₂ : Qb) (A₄ : Qb) with hW
  set Wb := cv (residue O A₂) (residue O A₄) with hWb
  have hψs : ((cv A₂ A₄).preΨ' l).map O.subtype = W.preΨ' l := by
    rw [← map_preΨ', twoTorsionCurve_map]; rfl
  have hψr : ((cv A₂ A₄).preΨ' l).map (residue O) = Wb.preΨ' l := by
    rw [← map_preΨ', twoTorsionCurve_map]
  obtain ⟨-, hadd, hker, hpt, -⟩ := L.red _ _ _ O.valuation (rs O) W Wb hG
  have hΔW : W.Δ ≠ 0 := fun e => by
    have := hG.int.Δ; rw [e, map_zero] at this; exact zero_ne_one this
  have hl0 : (l : Qb) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  obtain ⟨T, hT, hc⟩ := tors_ex W hl.ne_zero hΔW hl0
  let r : Pt W →+ Pt Wb := AddMonoidHom.mk' (red O.valuation (rs O) W Wb) hadd
  have hr : ∀ P, r P = red O.valuation (rs O) W Wb P := fun _ => rfl
  have hker' : ∀ P, r P = 0 ↔ E1 O.valuation P := hker
  have hsq := psi_sq d W hodd hΔW hl0 T hT hc
  have hne : Wb.preΨ' l ≠ 0 := psi_ne d Wb hodd hΔ
  have hT0 : (0 : Pt W) ∉ T := fun h => ((hT 0).1 h).1 rfl
  set S := T.filter (fun P => ¬ r P = 0) with hS
  set Lg := T.filter (fun P => r P = 0) with hLg
  have hsplit : ∏ P ∈ T, (X - C (xc P)) = (∏ P ∈ S, (X - C (xc P))) * ∏ P ∈ Lg, (X - C (xc P)) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not T _ _).symm
  have hSv : ∀ P ∈ S, O.valuation (xc P) ≤ 1 := fun P hP => by
    have h1 := (Finset.mem_filter.mp hP).2
    rw [hker', E1] at h1
    push Not at h1
    exact h1.2
  have hLv : ∀ P ∈ Lg, 1 < O.valuation (xc P) := fun P hP => by
    obtain ⟨h0, h1⟩ := Finset.mem_filter.mp hP
    rw [hker', E1] at h1
    exact h1.resolve_left ((hT P).1 h0).1
  obtain ⟨hcv, hgs⟩ := gauss O S Lg xc ((l : Qb) ^ 2) ((cv A₂ A₄).preΨ' l ^ 2) hSv hLv
    (by rw [Polynomial.map_pow, hψs, hsq, hsplit])
    (by rw [Polynomial.map_pow, hψr]; exact pow_ne_zero 2 hne)
  set c := (l : Qb) ^ 2 * ∏ P ∈ Lg, (- xc P) with hcdef
  rw [Polynomial.map_pow, hψr] at hgs
  have hxr : ∀ P ∈ S, rs O (xc P) = xc (r P) := fun P hP => by
    have h1 := hSv P hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd (map_zero r) (Finset.mem_filter.mp hP).2
    · obtain ⟨-, h', e⟩ := hpt x y h h1
      rw [hr, e]; rfl
  set G := insert (0 : Pt W) T with hGdef
  have hGm : ∀ P, P ∈ G ↔ l • P = 0 := fun P => by
    rw [hGdef, Finset.mem_insert, hT]
    by_cases h : P = 0 <;> simp [h]
  have hG0 : (0 : Pt W) ∈ G := (hGm 0).2 (smul_zero l)
  have hGs : ∀ a ∈ G, ∀ b ∈ G, a - b ∈ G := fun a ha b hb => by
    rw [hGm] at *; rw [smul_sub, ha, hb, sub_zero]
  have hGc : G.card = l ^ 2 := by rw [hGdef, Finset.card_insert_of_notMem hT0, hc]
  have hGf : G.filter (fun x => r x ≠ 0) = S := by
    ext P
    simp only [hGdef, Finset.mem_filter, Finset.mem_insert, hS]
    constructor
    · rintro ⟨rfl | h, e⟩
      · exact absurd (map_zero r) e
      · exact ⟨h, e⟩
    · rintro ⟨h, e⟩; exact ⟨Or.inr h, e⟩
  have hGk : G.filter (fun x => r x = 0) = insert 0 Lg := by
    ext P
    simp only [hGdef, Finset.mem_filter, Finset.mem_insert, hLg]
    constructor
    · rintro ⟨rfl | h, e⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h, e⟩
    · rintro (rfl | ⟨h, e⟩)
      · exact ⟨Or.inl rfl, map_zero r⟩
      · exact ⟨Or.inr h, e⟩
  set n := (G.filter (fun x => r x = 0)).card with hn
  set I := G.image r with hI
  have hcard : l ^ 2 = I.card * n := by
    rw [← hGc]; convert card_eq_card_image_mul_card_kernel G r hGs hG0
  have hprod : ∏ x ∈ S, (X - C (xc (r x)) : (ResidueField O)[X]) = ∏ b ∈ I.erase 0, (X - C (xc b)) ^ n := by
    rw [← hGf]; convert prod_filter_ne_zero_eq_prod_image_pow G r (fun b => X - C (xc b) : Pt Wb → (ResidueField O)[X]) hGs hG0
  set T' := I.erase 0 with hT'
  have hI0 : (0 : Pt Wb) ∈ I := Finset.mem_image.mpr ⟨0, hG0, map_zero r⟩
  have hIm : ∀ b ∈ I, ∃ a, l • a = 0 ∧ r a = b := fun b hb => by
    obtain ⟨a, ha, e⟩ := Finset.mem_image.mp hb
    exact ⟨a, (hGm a).1 ha, e⟩
  have a0 : ∀ P ∈ T', P ≠ 0 := fun P h => (Finset.mem_erase.mp h).1
  have an : ∀ P ∈ T', -P ∈ T' := fun P h => by
    obtain ⟨h0, h1⟩ := Finset.mem_erase.mp h
    obtain ⟨a, ha, rfl⟩ := hIm P h1
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr h0, Finset.mem_image.mpr
      ⟨-a, (hGm _).2 (by rw [smul_neg, ha, neg_zero]), map_neg r a⟩⟩
  have a2 : ∀ P ∈ T', P ≠ -P := fun P h => by
    obtain ⟨h0, h1⟩ := Finset.mem_erase.mp h
    obtain ⟨a, ha, rfl⟩ := hIm P h1
    exact odd_ne hodd (by rw [← map_nsmul, ha, map_zero]) h0
  have hZc := sq_card T' a0 an a2
  have hZp := sq_prod T' (fun z => (X - C z : (ResidueField O)[X])) a0 an a2
  set Z := T'.image xc with hZ
  have hIc : I.card = 2 * Z.card + 1 := by rw [← hZc, hT', Finset.card_erase_add_one hI0]
  have hfin : Wb.preΨ' l ^ 2 = C (rs O c) * (∏ z ∈ Z, (X - C z) ^ n) ^ 2 := by
    rw [hgs, Finset.prod_congr rfl fun P hP => by rw [hxr P hP], hprod, Finset.prod_pow, hZp,
      Finset.prod_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  obtain ⟨e, he0, he⟩ := sqrt_poly _ _ _ hfin hne
  obtain ⟨k, hk, hnk⟩ := (Nat.dvd_prime_pow hl).1 (Dvd.intro_left _ hcard.symm)
  have h2 : 2 ≤ l := hl.two_le
  interval_cases k
  · exfalso
    have hL0 : Lg = ∅ := by
      have : (insert 0 Lg : Finset (Pt W)).card = 1 := by rw [← hGk, ← hn, hnk, pow_zero]
      have h0L : (0 : Pt W) ∉ Lg := fun h => hT0 (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem h0L] at this
      exact Finset.card_eq_zero.mp (by omega)
    rw [hcdef, hL0, Finset.prod_empty, mul_one, map_pow] at hcv
    have : O.valuation (l : Qb) ^ 2 < 1 := pow_lt_one₀ zero_le hv (by norm_num)
    exact absurd hcv this.ne
  · rw [pow_one] at hnk
    refine ⟨e, Z, he0, by rw [he, hnk], Or.inr ?_⟩
    have : I.card = l := by
      rw [hnk, pow_two] at hcard
      exact (Nat.eq_of_mul_eq_mul_right hl.pos hcard).symm
    omega
  · have h1 : I.card = 1 := by
      rw [hnk] at hcard
      have : 0 < l ^ 2 := by positivity
      exact (Nat.eq_of_mul_eq_mul_right this (by rw [one_mul]; exact hcard)).symm
    have hZ0 : Z = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨e, ∅, he0, ?_, Or.inl rfl⟩
    rw [he, hZ0]; rfl

theorem fac' (d : DivisionPolynomialRootTorsion) : Fac := by
  intro l O a₂ a₄ hl h5 hv hΔ
  obtain ⟨A₂, rfl⟩ := residue_surjective a₂
  obtain ⟨A₄, rfl⟩ := residue_surjective a₄
  exact fac_core d l O A₂ A₄ hl h5 hv hΔ

end TotallyRealModularity.P.F
end
end
section
open scoped Classical
open Polynomial WeierstrassCurve IsLocalRing CharactersWithLocalConditions
noncomputable section
namespace TotallyRealModularity.P.F

theorem ex_O {l : ℕ} (hl : l.Prime) : ∃ O : ValuationSubring Qb, O.valuation l < 1 := by
  let A : Subring Qb := (Int.castRingHom Qb).range
  have hlA : (l : Qb) ∈ A := ⟨l, by simp⟩
  let I : Ideal A := Ideal.span {⟨l, hlA⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := Ideal.mem_span_singleton'.mp ((Ideal.eq_top_iff_one _).1 h)
    have h1 : (m : Qb) * l = 1 := by simpa using congrArg Subtype.val hm
    have h2 : m * l = 1 := by exact_mod_cast h1
    have := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h2) : IsUnit (l : ℤ))
    have := hl.two_le
    omega
  obtain ⟨B, -, hB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  exact ⟨B, hB ⟨_, Ideal.subset_span rfl, rfl⟩⟩

section κ
variable {l : ℕ} (O : ValuationSubring Qb)

theorem charP_res (hl : l.Prime) (hv : O.valuation l < 1) : CharP (ResidueField O) l := by
  rw [CharP.charP_iff_prime_eq_zero hl]
  have : ((l : O) : Qb) = l := by simp
  have h := (residue_eq_zero_iff (l : O)).2 ((O.valuation_lt_one_iff _).2 (by rw [this]; exact hv))
  simpa using h

theorem coeff_res (f : Fac) (hl : l.Prime) (h5 : 5 ≤ l) (hv : O.valuation l < 1) (a₂ a₄ : ResidueField O)
    (hΔ : (cv a₂ a₄).Δ ≠ 0) (i : ℕ) (hi : ¬ l ∣ i ∨ l * ((l - 1) / 2) < i) :
    ((cv a₂ a₄).preΨ' l).coeff i = 0 := by
  have := charP_res O hl hv
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨c, Z, -, hp, hZ⟩ := f l O a₂ a₄ hl h5 hv hΔ
  let h : (ResidueField O)[X] := C c * ∏ x ∈ Z, (X - C (x ^ l))
  have he : (cv a₂ a₄).preΨ' l = expand _ l h := by
    rw [hp, map_mul, map_prod, expand_C]
    congr 1
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [map_sub, expand_X, expand_C, sub_pow_char, C_pow]
  have hd : h.natDegree ≤ (l - 1) / 2 := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun x _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  rw [he, coeff_expand hl.pos]
  split_ifs with hli
  · refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd ?_)
    have := hi.resolve_left (not_not.mpr hli)
    obtain ⟨k, rfl⟩ := hli
    rw [Nat.mul_div_cancel_left _ hl.pos]
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
  · rfl

end κ

abbrev UniversalCoeffRing : Type := MvPolynomial (Fin 2) ℤ

theorem dvd_univ (f : Fac) {l : ℕ} (hl : l.Prime) (h5 : 5 ≤ l) (i : ℕ) (hi : ¬ l ∣ i ∨ l * ((l - 1) / 2) < i) :
    (l : UniversalCoeffRing) ∣ ((cv (MvPolynomial.X 0 : UniversalCoeffRing) (MvPolynomial.X 1)).preΨ' l).coeff i := by
  obtain ⟨O, hv⟩ := ex_O hl
  have hch := charP_res O hl hv
  have hκ : IsAlgClosed (ResidueField O) := ValuationSubring.isAlgClosed_residueField O
  have : Fact l.Prime := ⟨hl⟩
  set Cu := cv (MvPolynomial.X 0 : UniversalCoeffRing) (MvPolynomial.X 1) with hCu
  let q : UniversalCoeffRing →+* MvPolynomial (Fin 2) (ZMod l) := MvPolynomial.map (Int.castRingHom _)
  let ι : ZMod l →+* ResidueField O := ZMod.castHom dvd_rfl _
  let m := MvPolynomial.map (σ := Fin 2) ι
  have hm : Function.Injective m := MvPolynomial.map_injective _ ι.injective
  let ev (x : Fin 2 → ResidueField O) : UniversalCoeffRing →+* ResidueField O := (MvPolynomial.eval x).comp (m.comp q)
  have hevX : ∀ x j, ev x (MvPolynomial.X j) = x j := fun x j => by simp [ev, m, q]
  have hcv : ∀ x, Cu.map (ev x) = cv (x 0) (x 1) := fun x => by rw [hCu, twoTorsionCurve_map, hevX, hevX]
  have hΔ : ∀ x, ev x Cu.Δ = (cv (x 0) (x 1)).Δ := fun x => by rw [← hcv, WeierstrassCurve.map_Δ]
  have hc : ∀ x, ev x ((Cu.preΨ' l).coeff i) = ((cv (x 0) (x 1)).preΨ' l).coeff i := fun x => by
    rw [← hcv, map_preΨ', coeff_map]
  have hprod : q ((Cu.preΨ' l).coeff i) * q Cu.Δ = 0 := by
    apply hm
    rw [map_zero]
    apply MvPolynomial.funext
    intro x
    rw [map_zero, map_mul, map_mul]
    change ev x _ * ev x _ = 0
    by_cases h0 : (cv (x 0) (x 1)).Δ = 0
    · rw [hΔ, h0, mul_zero]
    · rw [hc, coeff_res O f hl h5 hv _ _ h0 i hi, zero_mul]
  have hδ : q Cu.Δ ≠ 0 := by
    intro e
    have h1 : ev ![0, 1] Cu.Δ = 0 := by
      change MvPolynomial.eval _ (m (q _)) = 0
      rw [e, map_zero, map_zero]
    rw [hΔ] at h1
    have h2 : (cv (0 : ResidueField O) 1).Δ = -64 := by
      simp [cv, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      norm_num
    have h3 : ((2 : ℕ) : ResidueField O) = 0 := by
      have h4 : ((2 ^ 6 : ℕ) : ResidueField O) = 0 := by
        push_cast
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h2] at h1
        linear_combination -h1
      rw [Nat.cast_pow] at h4
      exact pow_eq_zero_iff (by norm_num) |>.1 h4
    have := (CharP.cast_eq_zero_iff (ResidueField O) l 2).1 h3
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hu : q ((Cu.preΨ' l).coeff i) = 0 := (mul_eq_zero.mp hprod).resolve_right hδ
  have := (MvPolynomial.C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod l)) (l : ℤ)
    (fun r => by simpa using ZMod.intCast_zmod_eq_zero_iff_dvd r l) ((Cu.preΨ' l).coeff i)).2 hu
  simpa using this

theorem decomp {R : Type} [CommRing R] (P : R[X]) (l N : ℕ) (hl : 0 < l)
    (h : ∀ i, (¬ l ∣ i ∨ l * N < i) → (l : R) ∣ P.coeff i) :
    ∃ h χ : R[X], P = expand R l h + C (l : R) * χ ∧ h.natDegree ≤ N := by
  have h' : ∀ i, ∃ e, (¬ l ∣ i ∨ l * N < i) → P.coeff i = l * e := fun i => by
    by_cases c : ¬ l ∣ i ∨ l * N < i
    · obtain ⟨e, he⟩ := h i c
      exact ⟨e, fun _ => he⟩
    · exact ⟨0, fun c' => absurd c' c⟩
  choose e he using h'
  let H : R[X] := ∑ j ∈ Finset.range (N + 1), monomial j (P.coeff (l * j))
  let χ : R[X] := ∑ i ∈ Finset.range (P.natDegree + 1),
    monomial i (if ¬ l ∣ i ∨ l * N < i then e i else 0)
  have hH : ∀ j, H.coeff j = if j < N + 1 then P.coeff (l * j) else 0 := fun j => by
    simp [H, coeff_monomial]
  have hχ : ∀ i, χ.coeff i = if i < P.natDegree + 1 then (if ¬ l ∣ i ∨ l * N < i then e i else 0) else 0 := fun i => by
    simp only [χ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  refine ⟨H, χ, ?_, natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_⟩
  · ext i
    rw [coeff_add, coeff_C_mul, coeff_expand hl, hχ]
    by_cases c : ¬ l ∣ i ∨ l * N < i
    · have h1 : (if l ∣ i then H.coeff (i / l) else 0) = 0 := by
        split_ifs with hli
        · rw [hH, if_neg]
          have := c.resolve_left (not_not.mpr hli)
          obtain ⟨k, rfl⟩ := hli
          rw [Nat.mul_div_cancel_left _ hl]
          have := lt_of_mul_lt_mul_left this (Nat.zero_le _)
          omega
        · rfl
      rw [h1, zero_add, if_pos c]
      split_ifs with h2
      · exact he i c
      · rw [mul_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    · push Not at c
      obtain ⟨k, rfl⟩ := c.1
      have hk : k < N + 1 := by
        have := Nat.le_of_mul_le_mul_left c.2 hl
        omega
      have c' : ¬ (¬ l ∣ l * k ∨ l * N < l * k) := by push Not; exact c
      rw [if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ hl, hH, if_pos hk, if_neg c']
      simp
  · rw [hH, if_neg (by omega)]

theorem expand_of_factorisation (f : Fac) : Exp := by
  intro l R _ a₂ a₄ hl h5
  obtain ⟨h, χ, hp, hd⟩ := decomp _ l ((l - 1) / 2) hl.pos (fun i hi => dvd_univ f hl h5 i hi)
  let φ : UniversalCoeffRing →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) ![a₂, a₄]
  refine ⟨h.map φ, χ.map φ, ?_, natDegree_map_le.trans hd⟩
  have hc : (cv (MvPolynomial.X 0 : UniversalCoeffRing) (MvPolynomial.X 1)).map φ = cv a₂ a₄ := by
    rw [twoTorsionCurve_map]; simp [φ]
  rw [← hc, map_preΨ', hp, Polynomial.map_add, Polynomial.map_mul, map_expand, map_C, map_natCast]

end TotallyRealModularity.P.F
end
end
section
noncomputable section
namespace TotallyRealModularity.P

theorem divisionPolynomialRootTorsion_proof : DivisionPolynomialRootTorsion := F.divisionPolynomialRootTorsion_holds

theorem fac (d : DivisionPolynomialRootTorsion) : Fac := F.fac' d

theorem exp' (f : Fac) : Exp := F.expand_of_factorisation f

end TotallyRealModularity.P
end
end
