import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ComparisonStatements
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
section
open NumberField Complex Filter
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.RealBlockParameter
open ArchimedeanLanglandsParameter ArchimedeanWeilGroup.WeilGroupStructure ArchimedeanWeilGroup.RealParameterBlocks ArchimedeanWeilGroup.ParameterTraceEquality ArchimedeanWeilGroup.DiagonalCharacterTrace
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls trR trC InC InJ)
theorem prod_blk {n : ℕ} {l : Fin n → ℤ} {nx : Fin n → Fin n} {β : SymplecticTransfer.Blocks n} {s : Fin β.r → Fin n}
    (h1 : ∀ a, 0 < l a → (nx a).val = a.val + 1 ∧ l (nx a) < 0) (nn : ∀ i, 0 ≤ l (s i))
    (hb : ∀ t i, β.blk t = i ↔ t = s i ∨ 0 < l (s i) ∧ t = nx (s i)) (A B : Fin n → ℂ) :
    ∏ i, (if 0 < l (s i) then B (s i) else A (s i)) = (∏ i with l i = 0, A i) * ∏ i with 0 < l i, B i := by
  let f : Fin n → ℂ := fun a => if l a = 0 then A a else if 0 < l a then B a else 1
  have e := congrArg Additive.toMul (sum_blk (M := Additive ℂ) (fun a h => (h1 a h).1) hb (fun a => Additive.ofMul (f a)))
  simp only [toMul_sum, toMul_add, toMul_ofMul] at e
  have r : ∏ a, f a = (∏ i with l i = 0, A i) * ∏ i with 0 < l i, B i := by
    rw [Finset.prod_filter, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    simp only [f]
    rcases lt_trichotomy (l a) 0 with p | p | p
    · simp [p.ne, p.not_gt]
    · simp [p]
    · simp [p.ne', p]
  rw [← r, e]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : 0 < l (s i)
  · have := (h1 _ h).2
    simp [f, h, h.ne', this.ne, this.not_gt]
  · have : l (s i) = 0 := by have := nn i; omega
    simp [f, this]
theorem par_of (W : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) {F : Type} [Field F] {τ : F →+* ℂ} (hτ : ArchimedeanWeilGroup.IsRealEmbedding τ) {n : ℕ}
    (ρ : Representation ℂ (ArchimedeanLanglandsParameter.W τ) (Fin n → ℂ)) (φ : RealParameter₃) (hc : Cls ρ (trR φ)) :
    ∃ (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (l : Fin n → ℤ) (u : Fin n → ℂ) (e : Fin n → ℕ) (x : ArchimedeanLanglandsParameter.W τ) (r : ℕ)
      (s : Fin r → Fin n), x.1.val = ⟨0, 0, 1, 0⟩ ∧ IsOrderedWeightBasis ρ b l u ∧ (∀ i, l i = 0 → ρ x (b i) = (-1 : ℂ) ^ e i • b i) ∧
      (∀ i, 0 ≤ l (s i)) ∧ φ = Finset.univ.val.map (fun i => blockParameter (l (s i)) (u (s i)) (e (s i))) ∧
      ∀ A B : Fin n → ℂ, ∏ i, (if 0 < l (s i) then B (s i) else A (s i)) = (∏ i with l i = 0, A i) * ∏ i with 0 < l i, B i := by
  have w4 := W.w4a F τ _ ρ _ hc
  have w5 := W.w5
  have hd : ArchimedeanWeilGroup.dimR φ = n := by
    have h1 := w4.2.1
    rw [w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 φ] at h1
    simpa using h1
  have hs : ArchimedeanWeilGroup.IsStandardRealParameter (n := n) (fun _ => True) φ := hd ▸ W.w3e.1 φ
  obtain ⟨b, l, u, e, x, hx, ⟨hw, anti⟩, hj, -⟩ := ((W.w3 F τ _ ρ n).1 hτ _).2 ⟨φ, hs, hc⟩
  have xj : x.1 = quatJUnit := Units.ext hx
  have hz : ∀ (z : ℂˣ) a, ρ (toW τ z) (b a) = complexQuasiCharacter (l a) (u a) z • b a := fun z a => hw _ _ a rfl
  have hn : ∀ a, ∃ a' : Fin n, 0 < l a → a'.val = a.val + 1 ∧ ρ x (b a) = b a' ∧ Odd (e a + e a' + l a) := fun a => by
    by_cases p : 0 < l a
    · obtain ⟨a', q⟩ := (hj a).2.1 p
      exact ⟨a', fun _ => q⟩
    · exact ⟨a, fun q => absurd q p⟩
  choose nx hn using hn
  have h1 : ∀ a, 0 < l a → (nx a).val = a.val + 1 ∧ l (nx a) = -l a ∧ u (nx a) = u a ∧ Odd (e a + e (nx a) + l a) := by
    intro a p
    obtain ⟨q, r, t⟩ := hn a p
    have := AutomorphicRepresentationsGL.complexCharacter_injective (k := l (nx a)) (k' := -l a) (u := u (nx a)) (u' := u a) fun z => by
      have c : toW τ z * x = x * toW τ (star z) := Subtype.ext (by
        show complexUnitToQuat z * x.1 = x.1 * complexUnitToQuat (star z)
        rw [xj, j_mul, star_star])
      have d := congrArg (fun y => b.repr (ρ y (b a)) (nx a)) c
      simp only [map_mul, Module.End.mul_apply, r, hz, map_smul, Module.Basis.repr_self, Finsupp.smul_apply,
        Finsupp.single_eq_same, smul_eq_mul, mul_one] at d
      exact d.trans (complexChar_star_eq_neg _ _ _ z.ne_zero)
    exact ⟨q, this.1, this.2, t⟩
  obtain ⟨β, s, hs', nn, hb⟩ := blocks l nx (fun a p => ⟨(h1 a p).1, by have := (h1 a p).2.1; omega⟩) fun a => (hj a).2.2
  refine ⟨b, l, u, e, x, β.r, s, hx, ⟨hw, anti⟩, fun i => (hj i).1, nn, ?_,
    prod_blk (fun a p => ⟨(h1 a p).1, by have := (h1 a p).2.1; omega⟩) nn hb⟩
  have tr : ∀ y : ArchimedeanLanglandsParameter.W τ, trR (Finset.univ.val.map fun i => blockParameter (l (s i)) (u (s i)) (e (s i))) y.1 = LinearMap.trace ℂ _ (ρ y) := fun y => by
    rw [trace_diag b]
    rcases cases τ y with hy | hy
    · rw [trR, if_pos hy, complexTrace_resRC_blockParameter h1 nn hb]
      obtain ⟨z, e1, e2⟩ := exists_eq_complexUnitToQuat_of_inC hy
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hw y z a (by rw [e1]; rfl), e2]
      simp
    · rw [realTrace_blockParameter_eq_sum_ite h1 nn hb _ fun t => not_both t hy]
      obtain ⟨z, e1⟩ := exists_eq_mul_quatJUnit_of_inJ hy
      have e2 : y = toW τ z * x := Subtype.ext (by rw [e1, ← xj]; rfl)
      have e3 : ‖y.1.val‖ = ‖(z : ℂ)‖ := by rw [e1, Units.val_mul, norm_mul, norm_complexUnitToQuat, norm_j, mul_one]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [e3, e2, map_mul, Module.End.mul_apply]
      rcases lt_trichotomy (l a) 0 with p | p | p
      · obtain ⟨a', q, r⟩ := (hj a).2.2 p
        obtain rfl : a = nx a' := Fin.ext (by rw [(hn a' r).1, q])
        have c : x * x = toW τ (-1) := Subtype.ext (by
          show x.1 * x.1 = complexUnitToQuat (-1)
          rw [xj, j_sq])
        have d : ρ x (b (nx a')) = ρ (x * x) (b a') := by rw [map_mul, Module.End.mul_apply, (hn a' r).2.1]
        have ne : a' ≠ nx a' := fun t => by rw [← t] at q; omega
        rw [if_neg p.ne, d, c, hz, map_smul, hz]
        simp [ne]
      · rw [if_pos p, (hj a).1 p, map_smul, hz, p]
        simp [complexQuasiCharacter]
      · have ne : nx a ≠ a := fun t => by have := (hn a p).1; rw [t] at this; omega
        rw [if_neg p.ne', (hn a p).2.1, hz]
        simp [ne]
  refine w5.2.2.2.1 _ _ fun y hy => ?_
  have my : y ∈ ArchimedeanLanglandsParameter.W τ := by
    rcases hy with hy | hy
    · obtain ⟨z, e1, -⟩ := exists_eq_complexUnitToQuat_of_inC hy
      rw [e1]; exact complexUnitToQuat_mem_weilGroup τ z
    · obtain ⟨z, e1⟩ := exists_eq_mul_quatJUnit_of_inJ hy
      rw [e1]; exact mul_mem (complexUnitToQuat_mem_weilGroup τ z) (j_mem τ hτ)
  rw [← hc.2 ⟨y, my⟩]
  exact (tr ⟨y, my⟩).symm
end CompletedLFunctionTheory.RealBlockParameter
end
end
section
open NumberField Complex Filter
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.RealBlockParameter
open ArchimedeanWeilGroup.RealParameterBlocks
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls trR trC)
open SymmetricPowerDeduction (RI)
theorem toNat_odd (e : ℕ) : (decide (Odd e)).toNat = e % 2 := by
  have := odd_mod e
  have := Bool.toNat_lt (decide (Odd e))
  omega
theorem Linv_parB_eq_ite_inv_Gamma (l : ℤ) (u : ℂ) (e : ℕ) (h : 0 ≤ l) (z : ℂ) : RI.RealWeilLFactorInv (blockParameter l u e).1 (z + (blockParameter l u e).2) =
    if 0 < l then (Gammaℂ (z + u + l / 2))⁻¹ else (Gammaℝ (z + u + (e % 2 : ℕ)))⁻¹ := by
  by_cases p : 0 < l
  · obtain ⟨c, hc, hp⟩ := blockParameter_of_pos p u e
    rw [hp, if_pos p]
    subst hc
    show (Gammaℂ (z + (u.re : ℂ) + (u.im : ℂ) * I + ((c : ℕ) : ℂ) / 2))⁻¹ = _
    rw [add_assoc z, re_add_im]
    simp
  · rw [blockParameter_of_not_pos p, if_neg p]
    show (Gammaℝ (z + (u.re : ℂ) + (u.im : ℂ) * I + ((decide (Odd e)).toNat : ℂ)))⁻¹ = _
    rw [add_assoc z, re_add_im, toNat_odd]
def realEpsilonFactor (c : ℝ) (z : ℂ) (a : RI × ℝ) : ℂ := Sum.elim
  (fun p : Bool × ℝ => I ^ p.1.toNat * AutomorphicRepresentationsGL.chR p.1.toNat (a.2 + p.2 * I + z - 1 / 2) c)
  (fun p : ℕ+ × ℝ => I ^ ((p.1 : ℕ) + 1) * AutomorphicRepresentationsGL.chR ((p.1 : ℕ) + 1) (2 * (a.2 + p.2 * I + z - 1 / 2)) c) a.1
theorem realEpsilon_block_eq_ite (l : ℤ) (u : ℂ) (e : ℕ) (h : 0 ≤ l) (c : ℝ) (z : ℂ) : realEpsilonFactor c z (blockParameter l u e) =
    if 0 < l then I ^ (l + 1) * ArchimedeanLanglandsParameter.realQuasiCharacter (l.toNat + 1) (2 * (u + z - 1 / 2)) c
    else I ^ (e % 2) * ArchimedeanLanglandsParameter.realQuasiCharacter (e % 2) (u + z - 1 / 2) c := by
  by_cases p : 0 < l
  · obtain ⟨c', hc, hp⟩ := blockParameter_of_pos p u e
    rw [hp, if_pos p]
    subst hc
    show I ^ ((c' : ℕ) + 1) * AutomorphicRepresentationsGL.chR ((c' : ℕ) + 1) (2 * ((u.re : ℂ) + (u.im : ℂ) * I + z - 1 / 2)) c = _
    rw [re_add_im, Int.toNat_natCast, show (((c' : ℕ) : ℤ) + 1) = (((c' : ℕ) + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
    rfl
  · rw [blockParameter_of_not_pos p, if_neg p]
    show I ^ (decide (Odd e)).toNat * AutomorphicRepresentationsGL.chR (decide (Odd e)).toNat ((u.re : ℂ) + (u.im : ℂ) * I + z - 1 / 2) c = _
    rw [re_add_im, toNat_odd]
    rfl
theorem LR_map {r : ℕ} (f : Fin r → RI × ℝ) (z : ℂ) :
    LR (Finset.univ.val.map f) z = ∏ i, RI.RealWeilLFactorInv (f i).1 (z + (f i).2) := by
  show ((Finset.univ.val.map f).map fun a => RI.RealWeilLFactorInv a.1 (z + a.2)).prod = _
  rw [Multiset.map_map]; rfl
theorem eR_map_eq_prod_realEpsilonFactor {r : ℕ} (f : Fin r → RI × ℝ) (c : ℝ) (z : ℂ) :
    eR c (Finset.univ.val.map f) z = ∏ i, realEpsilonFactor c z (f i) := by
  show ((Finset.univ.val.map f).map (realEpsilonFactor c z)).prod = _
  rw [Multiset.map_map]; rfl
theorem natAbs_c (l : ℤ) : ((l.natAbs : ℕ) : ℂ) = ((|l| : ℤ) : ℂ) := by
  rw [← Int.natCast_natAbs]; simp
theorem complexLFactor_map_eq_prod {n : ℕ} (l : Fin n → ℤ) (u : Fin n → ℂ) (z : ℂ) :
    LC (Finset.univ.val.map fun a => (l a, u a)) z = ∏ i, (Gammaℂ (z + u i + |l i| / 2))⁻¹ := by
  show ((Finset.univ.val.map fun a => (l a, u a)).map fun a => RankinSelbergTheory.iC a.1 (z + a.2)).prod = _
  rw [Multiset.map_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp, RankinSelbergTheory.iC, natAbs_c]
theorem eC_map_eq_prod_chC {n : ℕ} (l : Fin n → ℤ) (u : Fin n → ℂ) (c z : ℂ) :
    eC c (Finset.univ.val.map fun a => (l a, u a)) z = ∏ i, I ^ |l i| * ArchimedeanLanglandsParameter.complexQuasiCharacter (l i) (u i + z - 1 / 2) c := by
  show ((Finset.univ.val.map fun a => (l a, u a)).map fun a => I ^ a.1.natAbs * AutomorphicRepresentationsGL.chC a.1 (a.2 + z - 1 / 2) c).prod = _
  rw [Multiset.map_map]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Function.comp]
  rw [← Int.natCast_natAbs, zpow_natCast]
  rfl
end CompletedLFunctionTheory.RealBlockParameter
namespace CompletedLFunctionTheory
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls trR trC)
open ArchimedeanWeilGroup.RealParameterBlocks
open CompletedLFunctionResults
theorem dA : ArchimedeanParameterReduction := by
  intro C CW F _ τ n ρ
  have W := ArchimedeanWeilGroup.wAll
  refine ⟨fun hτ φ hc => ?_, fun hτ φ hc => ?_⟩
  · obtain ⟨b, l, u, e, x, r, s, hx, hW, hj, nn, hφ, P⟩ := RealBlockParameter.par_of W hτ ρ φ hc
    refine ⟨fun z => ?_, fun c z => ?_, fun l' u' => ?_⟩
    · rw [((C F τ n ρ b l u 0 z hW).2 e x hx hj).1,
        ← P (fun i => (Gammaℝ (z + u i + (e i % 2 : ℕ)))⁻¹) (fun i => (Gammaℂ (z + u i + l i / 2))⁻¹), hφ, RealBlockParameter.LR_map]
      exact Finset.prod_congr rfl fun i _ => (RealBlockParameter.Linv_parB_eq_ite_inv_Gamma _ _ _ (nn i) z).symm
    · rw [((C F τ n ρ b l u c z hW).2 e x hx hj).2,
        ← P (fun i => I ^ (e i % 2) * ArchimedeanLanglandsParameter.realQuasiCharacter (e i % 2) (u i + z - 1 / 2) c.re)
          (fun i => I ^ (l i + 1) * ArchimedeanLanglandsParameter.realQuasiCharacter ((l i).toNat + 1) (2 * (u i + z - 1 / 2)) c.re), hφ, RealBlockParameter.eR_map_eq_prod_realEpsilonFactor]
      exact Finset.prod_congr rfl fun i _ => (RealBlockParameter.realEpsilon_block_eq_ite _ _ _ (nn i) _ z).symm
    · rw [(W.w3e.2.2.2 F τ _ ρ n b l u hW).1 φ hc, CW F τ n ρ b l u hW l' u']
      simp
  · have hd : φ.card = n := by
      have h1 := (W.w4a F τ _ ρ _ hc).2.1
      rw [W.w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 φ] at h1
      simpa using h1
    have hs : ArchimedeanWeilGroup.IsStandardComplexParameter (n := n) (fun _ => True) φ := hd ▸ W.w3e.2.1 φ
    obtain ⟨b, l, u, hW, -⟩ := ((W.w3 F τ _ ρ n).2 hτ _).2 ⟨φ, hs, hc⟩
    have hφ := (W.w3e.2.2.2 F τ _ ρ n b l u hW).2 φ hc
    refine ⟨fun z => ?_, fun c z => ?_, fun l' u' => ?_⟩
    · rw [(C F τ n ρ b l u 0 z hW).1.1, hφ, RealBlockParameter.complexLFactor_map_eq_prod]
    · rw [(C F τ n ρ b l u c z hW).1.2, hφ, RealBlockParameter.eC_map_eq_prod_chC]
    · rw [CW F τ n ρ b l u hW l' u', hφ]
      simp
end CompletedLFunctionTheory
end
end
