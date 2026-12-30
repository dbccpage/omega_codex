import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {K : Fld} [NumberField K]
theorem half_of (q a : ℝ) (hq : 1 < q) (h : (q ^ a) ^ 2 < q) : a < 1 / 2 := by
  have h0 : 0 < q := by linarith
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le] at h
  have := (Real.rpow_lt_rpow_left_iff hq).1 (h.trans_eq (Real.rpow_one q).symm)
  push_cast at this; linarith
theorem exists_satake_exponents_lt_half (hG : Glob) (hE : LocalExponentBounds) {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl K)
    (hs : (π.loc v).Sph) : ∃ Z : Multiset ℂ, sat (π.loc v) = Z.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧
      supp (localComponentClass π v) = Z.map (fun z => ch (nu _ z)) ∧ ∀ z ∈ Z, |z.re| < 1 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hG K n π v hn
  obtain ⟨Z, h1, h2⟩ := (h10 hs).2
  obtain ⟨b, -⟩ := hE K n π v hn hu
  refine ⟨Z, h1, h2, fun z hz => ?_⟩
  have hq := one_lt_residueCard₁₁ v
  have hq0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
  have hm : (SymplecticTransfer.qv v : ℂ) ^ (-z) ∈ sat (π.loc v) := h1 ▸ Multiset.mem_map_of_mem _ hz
  obtain ⟨b1, b2⟩ := (b hs).1 _ hm
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0] at b1
  rw [norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hq0] at b2
  rw [← Real.rpow_neg hq0.le] at b2
  have c1 := half_of _ _ hq b1
  have c2 := half_of _ _ hq b2
  simp only [Complex.neg_re] at c1 c2
  rw [abs_lt]; constructor <;> linarith
theorem spread (Z : Multiset ℂ) (hZ : ∀ z ∈ Z, |z.re| < 1 / 2) (f : ℂ → ℂ) (hf : ∀ z z', (f z - f z').re = (z - z').re ∨
    (f z - f z').re = -(z - z').re) : ∀ a ∈ Z.map f, ∀ b ∈ Z.map f, |(a - b).re| < 1 := by
  intro a ha b hb
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hb
  have h1 := hZ z hz; have h2 := hZ z' hz'
  rw [abs_lt] at h1 h2
  rcases hf z z' with e | e <;> rw [e] <;> simp only [Complex.sub_re] <;> rw [abs_lt] <;> constructor <;> linarith
theorem sat_twAbs (hG : Glob) (hE : LocalExponentBounds) {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl K)
    (hs : (π.loc v).Sph) (y : ℂ) : ((π.twAbs y).loc v).Sph ∧
      sat ((π.twAbs y).loc v) = (sat (π.loc v)).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-y)) := by
  obtain ⟨Z, h1, h2, h3⟩ := exists_satake_exponents_lt_half hG hE π hn hu v hs
  obtain ⟨-, -, -, hdm, -, -, h7, -⟩ := hG K n π v hn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := hG K n (π.twAbs y) v hn
  have hsupp : supp (localComponentClass (π.twAbs y) v) = (Z.map (· + y)).map fun z => ch (nu _ z) := by
    rw [h7 y, supp_tw (nu_cont y) (by rw [hdm]; exact hn), h2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp, twist_charClass, ← nu_add, add_comm]
  obtain ⟨hs', hsat⟩ := h11 _ hsupp (spread Z h3 _ fun z z' => Or.inl (by ring_nf))
  refine ⟨hs', ?_⟩
  have hq0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by have := one_lt_residueCard₁₁ v; exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith)
  rw [hsat, h1, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp, neg_add, Complex.cpow_add _ _ hq0]
theorem sat_dual (hG : Glob) (hE : LocalExponentBounds) {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl K)
    (hs : (π.loc v).Sph) : (π.dual.loc v).Sph ∧ sat (π.dual.loc v) = (sat (π.loc v)).map (·⁻¹) := by
  obtain ⟨Z, h1, h2, h3⟩ := exists_satake_exponents_lt_half hG hE π hn hu v hs
  obtain ⟨-, -, -, hdm, -, h6, -⟩ := hG K n π v hn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := hG K n π.dual v hn
  have hsupp : supp (localComponentClass π.dual v) = (Z.map Neg.neg).map fun z => ch (nu _ z) := by
    rw [h6, support_classDual (by rw [hdm]; exact hn), h2, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    simp only [Function.comp, classDual_character, nu_neg]
  obtain ⟨hs', hsat⟩ := h11 _ hsupp (spread Z h3 _ fun z z' => Or.inr (by simp only [Complex.sub_re, Complex.neg_re]; ring))
  refine ⟨hs', ?_⟩
  rw [hsat, h1, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]; exact Complex.cpow_neg _ _
theorem sat_conj (hE : LocalExponentBounds) {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl K)
    (hs : (π.loc v).Sph) : (sat (π.loc v)).map (starRingEnd ℂ) = (sat (π.loc v)).map (·⁻¹) :=
  ((hE K n π v hn hu).1 hs).2
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {K : Fld} [NumberField K]
theorem tens_map_eval (s t : Multiset ℂ) (a b x : ℂ) :
    (eulerPolynomial₂ (tens (s.map (· * a)) (t.map (· * b)))).eval x = (eulerPolynomial₂ (tens s t)).eval (a * b * x) := by
  rw [eulerPoly_tensor, eulerPoly_tensor]
  simp only [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  congr 1; refine Multiset.map_congr rfl fun c _ => ?_
  congr 1; refine Multiset.map_congr rfl fun d _ => ?_
  ring
theorem sat_ne (hG : Glob) (hE : LocalExponentBounds) {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl K)
    (hs : (π.loc v).Sph) : ∀ a ∈ sat (π.loc v), a ≠ 0 := by
  obtain ⟨Z, h1, -, -⟩ := exists_satake_exponents_lt_half hG hE π hn hu v hs
  intro a ha
  rw [h1] at ha
  obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 ha
  have hq := one_lt_residueCard₁₁ v
  exact Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith)))
theorem norm_prod_sat (hG : Glob) (hE : LocalExponentBounds) {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl K)
    (hs : (π.loc v).Sph) : ‖(sat (π.loc v)).prod‖ = 1 := by
  have hc := congrArg Multiset.prod (sat_conj hE π hn hu v hs)
  rw [← map_multiset_prod, Multiset.prod_map_inv, Multiset.map_id'] at hc
  have h0 : (sat (π.loc v)).prod ≠ 0 := Multiset.prod_ne_zero fun h => sat_ne hG hE π hn hu v hs 0 h rfl
  have h2 := Complex.mul_conj (sat (π.loc v)).prod
  rw [hc, mul_inv_cancel₀ h0, Complex.normSq_eq_norm_sq] at h2
  have h3 : ‖(sat (π.loc v)).prod‖ ^ 2 = 1 := by exact_mod_cast h2.symm
  nlinarith [norm_nonneg (sat (π.loc v)).prod]
theorem card_sat (hG : Glob) {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) (hs : (π.loc v).Sph) :
    Multiset.card (sat (π.loc v)) = n := by
  obtain ⟨α, -, h⟩ := glob_sat hG (cf π hn) v hs
  rw [h, ms, Multiset.card_map]; simp
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {K : Fld} [NumberField K]
theorem ex_u (π : CF K) : ∃ x : ℝ, (π.f.twAbs x).Unitary := by
  have : Nonempty (Fin π.rk) := ⟨⟨0, π.2⟩⟩
  exact π.f.exists_unitary
def xu (π : CF K) : ℝ := (ex_u π).choose
def uu (π : CF K) : Cusp K (Fin π.rk) := π.f.twAbs (xu π)
theorem unitaryNormalisation_unitary (π : CF K) : (uu π).Unitary := (ex_u π).choose_spec
def yy (π : CF K) : ℝ := -xu π
theorem f_eq (π : CF K) : π.f = (uu π).twAbs (yy π) := (AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_neg π.f (xu π)).symm
def U (π : CF K) : CF K := cf (uu π) π.2
def NormalisedDualForm (π : CF K) : CF K := cf (uu π).dual π.2
theorem conj_q (v : AutomorphicTensorProduct.Pl K) (y : ℝ) : (starRingEnd ℂ) ((SymplecticTransfer.qv v : ℂ) ^ (-(y : ℂ))) = (SymplecticTransfer.qv v : ℂ) ^ (-(y : ℂ)) := by
  have hq := one_lt_residueCard₁₁ v
  rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (by linarith), Complex.conj_ofReal]
theorem satake_eq_map_unitaryNormalisation (hG : Glob) (hE : LocalExponentBounds) (π : CF K) (v : AutomorphicTensorProduct.Pl K) (hs : ((uu π).loc v).Sph) :
    (π.f.loc v).Sph ∧ sat (π.f.loc v) = (sat ((uu π).loc v)).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-(yy π : ℂ))) := by
  rw [f_eq π]; exact sat_twAbs hG hE (uu π) π.2 (unitaryNormalisation_unitary π) v hs _
theorem conj_satake_eq_map_dual_unitaryNormalisation (hG : Glob) (hE : LocalExponentBounds) (π : CF K) (v : AutomorphicTensorProduct.Pl K) (hs : ((uu π).loc v).Sph) :
    (sat (π.f.loc v)).map (starRingEnd ℂ) = (sat ((uu π).dual.loc v)).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-(yy π : ℂ))) := by
  rw [(satake_eq_map_unitaryNormalisation hG hE π v hs).2, Multiset.map_map, (sat_dual hG hE (uu π) π.2 (unitaryNormalisation_unitary π) v hs).2,
    ← sat_conj hE (uu π) π.2 (unitaryNormalisation_unitary π) v hs, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp, map_mul, conj_q]
theorem cpow_shift (v : AutomorphicTensorProduct.Pl K) (y y' : ℝ) (s : ℂ) :
    (SymplecticTransfer.qv v : ℂ) ^ (-(y : ℂ)) * (SymplecticTransfer.qv v : ℂ) ^ (-(y' : ℂ)) * (SymplecticTransfer.qv v : ℂ) ^ (-s) = (SymplecticTransfer.qv v : ℂ) ^ (-(s + y + y')) := by
  have hq := one_lt_residueCard₁₁ v
  have h0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (show SymplecticTransfer.qv v ≠ 0 by linarith)
  rw [← Complex.cpow_add _ _ h0, ← Complex.cpow_add _ _ h0]; ring_nf
theorem eval_eulerFactor_isobaric_conj (hG : Glob) (hE : LocalExponentBounds) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) (hs : ∀ π ∈ A, ((uu π).loc v).Sph) (s : ℂ) :
    (eulerPolynomial₂ (tens (satI A v) ((satI A v).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) =
      ∏ i : A.toEnumFinset, ∏ j : A.toEnumFinset,
        RankinSelbergTheory.eul (sa hG (U i.1.1) v) (sa hG (NormalisedDualForm j.1.1) v) ((SymplecticTransfer.qv v : ℂ) ^ (-(s + yy i.1.1 + yy j.1.1))) := by
  rw [satI, Multiset.map_bind, eulerPoly_tensor_bind, Polynomial.eval_multiset_prod, Multiset.map_map]
  rw [← enum_prod A]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := hs _ (Multiset.mem_of_mem_toEnumFinset i.2)
  simp only [Function.comp, Polynomial.eval_multiset_prod, Multiset.map_map]
  rw [← enum_prod A]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj := hs _ (Multiset.mem_of_mem_toEnumFinset j.2)
  have e1 : sat ((uu i.1.1).loc v) = ms (sa hG (U i.1.1) v) := (sa_spec hG (U i.1.1) v hi).2
  have e2 : sat ((uu j.1.1).dual.loc v) = ms (sa hG (NormalisedDualForm j.1.1) v) :=
    (sa_spec hG (NormalisedDualForm j.1.1) v (sat_dual hG hE (uu j.1.1) j.1.1.2 (unitaryNormalisation_unitary _) v hj).1).2
  rw [(satake_eq_map_unitaryNormalisation hG hE _ v hi).2, conj_satake_eq_map_dual_unitaryNormalisation hG hE _ v hj, tens_map_eval, e1, e2, eval_tens, cpow_shift]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.UnitarityOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
variable {K : Fld} [NumberField K]
theorem norm_prod_isobaricSatake (hG : Glob) (hE : LocalExponentBounds) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) (hs : ∀ π ∈ A, ((uu π).loc v).Sph) :
    ‖(satI A v).prod‖ = ∏ i : A.toEnumFinset, (SymplecticTransfer.qv v) ^ (-(yy i.1.1) * i.1.1.rk) := by
  have hq := one_lt_residueCard₁₁ v
  have hq0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
  rw [satI, Multiset.prod_bind, ← enum_prod A, norm_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := hs _ (Multiset.mem_of_mem_toEnumFinset i.2)
  rw [(satake_eq_map_unitaryNormalisation hG hE _ v hi).2, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, norm_mul, norm_pow, Multiset.map_id',
    norm_prod_sat hG hE _ i.1.1.2 (unitaryNormalisation_unitary _) v hi, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos hq0,
    card_sat hG _ i.1.1.2 v hi, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
  simp
theorem sum_y (hG : Glob) (hE : LocalExponentBounds) (A : Isob K) (v : AutomorphicTensorProduct.Pl K) (hs : ∀ π ∈ A, ((uu π).loc v).Sph)
    (h1 : ‖(satI A v).prod‖ = 1) : ∑ i : A.toEnumFinset, yy i.1.1 * i.1.1.rk = 0 := by
  have hq := one_lt_residueCard₁₁ v
  have hq0 : (0 : ℝ) < SymplecticTransfer.qv v := by linarith
  rw [norm_prod_isobaricSatake hG hE A v hs] at h1
  have hl := congrArg Real.log h1
  rw [Real.log_prod (fun i _ => (Real.rpow_pos_of_pos hq0 _).ne'), Real.log_one] at hl
  simp only [Real.log_rpow hq0] at hl
  rw [← Finset.sum_mul] at hl
  have hlog : 0 < Real.log (SymplecticTransfer.qv v) := Real.log_pos hq
  have := (mul_eq_zero.1 hl).resolve_right hlog.ne'
  rw [← neg_eq_zero, ← this, ← Finset.sum_neg_distrib]
  simp [neg_mul]
theorem od_uu_dual_one_eq_one (π : CF K) : od (uu π) (uu π).dual ((1 : ℝ) : ℂ) = 1 := by
  rw [od, if_pos]
  refine ⟨by simp, ⟨rfl, ?_⟩⟩
  simp [AutomorphicRepresentationsGL.ArthurClozelStrongLifting.tw_zero]
theorem poleOrder_eq_zero_of_re_ne_one {n m : ℕ} (π : Cusp K (Fin n)) (π' : Cusp K (Fin m)) (c : ℂ) (hc : c.re ≠ 1) : od π π' c = 0 := by
  rw [od, if_neg fun h => hc h.1]
end BaseChangeAndInduction.UnitarityOfLifts
end
end
