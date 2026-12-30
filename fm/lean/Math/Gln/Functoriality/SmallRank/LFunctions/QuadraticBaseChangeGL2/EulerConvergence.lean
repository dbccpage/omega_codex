import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitExactness
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.UnramifiedSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace BaseChangeEulerConvergence
theorem mult_inv {ι : Type} {x : ι → ℂ} {b : ι → ℝ} (hb : Summable b) (h : ∀ i, ‖x i‖ ≤ b i) (h2 : ∀ i, ‖x i‖ ≤ 1 / 2) :
    Multipliable fun i => (1 - x i)⁻¹ := by
  have key : ∀ i, ‖(1 - x i)⁻¹ - 1‖ ≤ 2 * b i := fun i => by
    have n1 : 1 / 2 ≤ ‖1 - x i‖ := by
      have := norm_sub_norm_le 1 (x i)
      have := h2 i
      simp only [norm_one] at *
      linarith
    have n0 : 1 - x i ≠ 0 := fun e => by rw [e, norm_zero] at n1; norm_num at n1
    have e : (1 - x i)⁻¹ - 1 = x i * (1 - x i)⁻¹ := by field_simp; ring
    rw [e, norm_mul, norm_inv]
    have : ‖1 - x i‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    nlinarith [norm_nonneg (x i), h i, norm_nonneg (1 - x i), inv_nonneg.2 (norm_nonneg (1 - x i))]
  have := multipliable_one_add_of_summable ((hb.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) key)
  simpa using this
theorem mult_ae {ι : Type} {f g : ι → ℂ} (hg : Multipliable g) (h0 : ∀ i, g i ≠ 0) (e : ∀ᶠ i in cofinite, f i = g i) :
    Multipliable f := by
  have hh : Multipliable fun i => f i / g i := by
    refine multipliable_of_hasFiniteMulSupport ((eventually_cofinite.1 e).subset fun i hi hne => hi ?_)
    simp [hne, div_self (h0 i)]
  have := hg.mul hh
  refine this.congr fun i => ?_
  field_simp [h0 i]
theorem mult_fin {ι : Type} {n m : ℕ} {q : ι → ℝ} {X : ι → Fin m → Fin n → ℂ} (hb : Summable q) (hq : ∀ w, q w ≤ 1 / 2)
    (h : ∀ w j i, ‖X w j i‖ ≤ q w) : Multipliable fun w => ∏ j, ∏ i, (1 - X w j i)⁻¹ :=
  multipliable_prod fun j _ => multipliable_prod fun i _ => mult_inv hb (fun w => h w j i) fun w => (h w j i).trans (hq w)
theorem fin_ne {n m : ℕ} {X : Fin m → Fin n → ℂ} (h : ∀ j i, ‖X j i‖ ≤ 1 / 2) : ∏ j, ∏ i, (1 - X j i)⁻¹ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero fun e => by
    have := h j i
    rw [← sub_eq_zero.1 e, norm_one] at this
    norm_num at this
theorem ev_bd {q : ℝ} (hq : 1 < q) {x y s : ℂ} (hx : ‖x‖ ^ 2 < q) (hy : ‖y‖ ^ 2 < q) (hs : 3 ≤ s.re) :
    ‖x * y * (q : ℂ) ^ (-s)‖ ≤ q ^ (-2 : ℝ) := by
  have q0 : 0 < q := by linarith
  have a : ‖x‖ * ‖y‖ ≤ q := by
    have : (‖x‖ * ‖y‖) ^ 2 < q ^ 2 := by
      rw [mul_pow, sq q]
      exact mul_lt_mul'' hx hy (by positivity) (by positivity)
    exact (lt_of_pow_lt_pow_left₀ 2 q0.le this).le
  have b : ‖(q : ℂ) ^ (-s)‖ ≤ q ^ (-3 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by simpa using hs)
  rw [norm_mul, norm_mul]
  calc ‖x‖ * ‖y‖ * ‖(q : ℂ) ^ (-s)‖ ≤ q * q ^ (-3 : ℝ) := mul_le_mul a b (norm_nonneg _) q0.le
    _ = q ^ (-2 : ℝ) := by
      nth_rewrite 1 [← Real.rpow_one q]
      rw [← Real.rpow_add q0]; norm_num
theorem z_bd {q : ℝ} (hq : 1 < q) {z : ℂ} (h : |z.re| < 1 / 2) :
    ‖(q : ℂ) ^ (-z)‖ ^ 2 < q ∧ ‖((q : ℂ) ^ (-z))⁻¹‖ ^ 2 < q := by
  have q0 : 0 < q := by linarith
  have e1 : ‖(q : ℂ) ^ (-z)‖ = q ^ (-z.re) := by rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
  have e2 : ‖((q : ℂ) ^ (-z))⁻¹‖ = q ^ (z.re) := by rw [norm_inv, e1, ← Real.rpow_neg q0.le, neg_neg]
  have sq : ∀ t : ℝ, (q ^ t) ^ 2 = q ^ (t * 2) := fun t => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le]; norm_num
  obtain ⟨l, u⟩ := abs_lt.1 h
  rw [e1, e2, sq, sq]
  constructor
  · exact (Real.rpow_lt_rpow_of_exponent_lt hq (by linarith : -z.re * 2 < 1)).trans_eq (Real.rpow_one q)
  · exact (Real.rpow_lt_rpow_of_exponent_lt hq (by linarith : z.re * 2 < 1)).trans_eq (Real.rpow_one q)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem gammaData_of_lEpsilon_unramified_character (hG : Glob) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) {w : AutomorphicTensorProduct.Pl k} (z : ℂ) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc w) (ch (nu (ptV k w) z)).out.2 (ψv w) P Pd ε) :
    G.IsClassRankinSelbergData (ψv w) (cl (π.loc w)) (ch (nu (ptV k w) z)) P Pd ε := by
  obtain ⟨a, b, c, -⟩ := hG _ _ π w hn
  have kc : Continuous (nu (ptV k w) z) := nu_cont z
  have d0 : 0 < dm (ch (nu (ptV k w) z)) := by rw [dim_charClass kc]; exact one_pos
  have gp : IsGenericClass (ψv w) (ch (nu (ptV k w) z)) := LocalHarmonicAnalysis.LinkedSegments.Cu.gp (WeilDeligneTheory.F.psi_good _) (cuspidal_charClass kc)
  have i0 : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric (ψv w) (ch (nu (ptV k w) z)).out.2 :=
    G.irreducibleGeneric_of_generic_class (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact d0) (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact gp)
  exact ⟨_, _, _, _, ⟨hn, a, b⟩, i0, rfl, LocalHarmonicAnalysis.LinkedSegments.cl_out _, L⟩
theorem one_nu {w : AutomorphicTensorProduct.Pl k} (z : ℂ) : LocalCoefficients.BaseChangeRankOne.One (v := w) (LocalCoefficients.chr (ptV k w) (nu (ptV k w) z)) (nu (ptV k w) z) :=
  LocalCoefficients.BaseChangeRankOne.one_chr _
theorem hecke_unramified_character {w : AutomorphicTensorProduct.Pl k} (z : ℂ) : HeckeM (K := k) (v := w) (n := 1) (LocalCoefficients.chr (ptV k w) (nu (ptV k w) z))
    (fun _ : Fin 1 => (SymplecticTransfer.qv w : ℂ) ^ (-z)) := by
  have nu1 : ((nu (ptV k w) z) (SymplecticTransfer.unif w) : ℂ) = ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-z) := BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k w) z
  exact ((one_nu (w := w) z).hecke (nu_cont z) (fun _ : Fin 1 => (SymplecticTransfer.qv w : ℂ) ^ (-z))).2 ⟨BaseChangeAndInduction.TwistActionPoleCount.absValuePow_unramified w z, nu1.symm⟩
theorem unr_data (hG : Glob) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) {w : AutomorphicTensorProduct.Pl k} {α : Fin n → ℂ}
    (hα : HeckeM (π.loc w) α) (z : ℂ) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc w) (ch (nu (ptV k w) z)).out.2 (ψv w) P Pd ε) :
    P = RankinSelbergTheory.rankinSelbergEulerPolynomial α (fun _ : Fin 1 => (SymplecticTransfer.qv w : ℂ) ^ (-z)) ∧
    Pd = RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ (fun _ : Fin 1 => (SymplecticTransfer.qv w : ℂ) ^ (-z))⁻¹ ∧ (SymplecticTransfer.Unram w (ψv w) → ε = 1) := by
  have D := gammaData_of_lEpsilon_unramified_character hG π hn z L
  obtain ⟨a, b, c, -⟩ := hG _ _ π w hn
  have kc : Continuous (nu (ptV k w) z) := nu_cont z
  have g1 : (LocalCoefficients.chr (ptV k w) (nu (ptV k w) z)).Good := good_chr kc
  have L' : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc w) (LocalCoefficients.chr (ptV k w) (nu (ptV k w) z)) (ψv w) P Pd ε := G.IsClassRankinSelbergData.any a g1 D
  have d0 : 0 < dm (ch (nu (ptV k w) z)) := by rw [dim_charClass kc]; exact one_pos
  have gp : IsGenericClass (ψv w) (ch (nu (ptV k w) z)) := LocalHarmonicAnalysis.LinkedSegments.Cu.gp (WeilDeligneTheory.F.psi_good _) (cuspidal_charClass kc)
  have i1 : LocalHarmonicAnalysis.RankinSelbergGammaFactors.IsIrreducibleGeneric (ψv w) (LocalCoefficients.chr (ptV k w) (nu (ptV k w) z)) := G.irreducibleGeneric_of_generic_class d0 gp
  exact RankinSelbergTheory.le_unr hn one_pos a g1 hα (hecke_unramified_character z) c.1 c.2 b i1.2.2 L'
end BaseChangeEulerConvergence
end AutomorphicTensorProduct
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace BaseChangeEulerConvergence
variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {r : ℕ}
theorem ex_fin {M : Multiset ℂ} {n} (h : M.card = n) : ∃ y : Fin n → ℂ, M = Finset.univ.val.map y := by
  subst h
  induction M using Quot.ind with | _ l => exact ⟨l.get, ((Fin.univ_val_map _).trans (congrArg _ l.ofFn_get)).symm⟩
theorem multipliable_euler_product_datum {n m : ℕ} (φ : CD S r) (Q : ∀ w, Cl (ptV k w) → Polynomial ℂ) {s : ℂ} (hs : 3 ≤ s.re)
    (H : ∀ᶠ w in cofinite, ∃ (A : Fin n → ℂ) (B : Fin m → ℂ) (F : Fin m → Cl (ptV k w)), φ.D w = Finset.univ.val.map F ∧
      (∀ j, Q w (F j) = RankinSelbergTheory.rankinSelbergEulerPolynomial A (fun _ : Fin 1 => B j)) ∧ (∀ i, ‖A i‖ ^ 2 < SymplecticTransfer.qv w) ∧ ∀ j, ‖B j‖ ^ 2 < SymplecticTransfer.qv w) :
    Multipliable (Ai.TwistedLocalLFactor φ Q s) := by
  let C : {w // w ∉ S} → Prop := fun w => ∃ (A : Fin n → ℂ) (B : Fin m → ℂ) (F : Fin m → Cl (ptV k w.1)),
    φ.D w.1 = Finset.univ.val.map F ∧ (∀ j, Q w.1 (F j) = RankinSelbergTheory.rankinSelbergEulerPolynomial A (fun _ : Fin 1 => B j)) ∧
    (∀ i, ‖A i‖ ^ 2 < SymplecticTransfer.qv w.1) ∧ ∀ j, ‖B j‖ ^ 2 < SymplecticTransfer.qv w.1
  have ex : ∀ w : {w // w ∉ S}, ∃ X : Fin m → Fin n → ℂ, (∀ j i, ‖X j i‖ ≤ SymplecticTransfer.qv w.1 ^ (-2 : ℝ)) ∧
      (C w → Ai.TwistedLocalLFactor φ Q s w = ∏ j, ∏ i, (1 - X j i)⁻¹) := fun w => by
    by_cases c : C w
    · obtain ⟨A, B, F, e, hQ, hA, hB⟩ := id c
      refine ⟨fun j i => A i * B j * (SymplecticTransfer.qv w.1 : ℂ) ^ (-s), fun j i => ev_bd (SymplecticTransfer.one_lt_residueCard₇ _) (hA i) (hB j) hs, fun _ => ?_⟩
      simp only [Ai.TwistedLocalLFactor, e, Multiset.map_map, Function.comp_def, hQ]
      rw [← Finset.prod_eq_multiset_prod, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [evq, RankinSelbergTheory.rankinSelbergEulerPolynomial, Polynomial.eval_prod, Finset.prod_inv_distrib]
    · exact ⟨fun _ _ => 0, fun j i => by rw [norm_zero]; exact (Real.rpow_pos_of_pos (SymplecticTransfer.residueCard_pos₃ w.1) _).le, fun h => (c h).elim⟩
  choose X hX hL using ex
  have q2 : ∀ w : AutomorphicTensorProduct.Pl k, SymplecticTransfer.qv w ^ (-2 : ℝ) ≤ 1 / 2 := fun w => by
    have h2 : (2 : ℝ) ≤ SymplecticTransfer.qv w := SymplecticTransfer.two_le_residueCard₃ w
    have : SymplecticTransfer.qv w ^ (-2 : ℝ) ≤ 2 ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos two_pos h2 (by norm_num)
    refine this.trans ?_
    rw [Real.rpow_neg two_pos.le]
    norm_num
  have sm : Summable fun w : {w // w ∉ S} => SymplecticTransfer.qv w.1 ^ (-2 : ℝ) :=
    (SymplecticTransfer.summable_residueCard_rpow_neg₂ (F := k) one_lt_two).subtype _
  refine mult_ae (mult_fin sm (fun w => q2 w.1) hX) (fun w => fin_ne fun j i => (hX w j i).trans (q2 w.1)) ?_
  have : ∀ᶠ w : {w // w ∉ S} in cofinite, C w := Subtype.val_injective.tendsto_cofinite.eventually H
  exact this.mono fun w c => hL w c
end BaseChangeEulerConvergence
theorem baseChange_datum_multipliable (hG : Glob) (hE : LocalExponentBounds) : BaseChangeAndInduction.CyclicBaseChange₃.DatumEulerProductMultipliable := by
  intro k k' _ _ h a τ ha hτ S' φ hD P Pd ε hl
  have key : ∀ᶠ w in cofinite, w ∉ S' → ∃ (α : Fin τ.rk → ℂ) (t : Fin a.rk → ℂ),
      (∀ i, ‖α i‖ ^ 2 < SymplecticTransfer.qv w ∧ ‖(α i)⁻¹‖ ^ 2 < SymplecticTransfer.qv w) ∧
      (∀ j, ‖(SymplecticTransfer.qv w : ℂ) ^ (-t j)‖ ^ 2 < SymplecticTransfer.qv w ∧ ‖((SymplecticTransfer.qv w : ℂ) ^ (-t j))⁻¹‖ ^ 2 < SymplecticTransfer.qv w) ∧
      φ.D w = Finset.univ.val.map (fun j => ch (nu (ptV k' w) (t j))) ∧
      ∀ j, P w (ch (nu (ptV k' w) (t j))) = RankinSelbergTheory.rankinSelbergEulerPolynomial α (fun _ : Fin 1 => (SymplecticTransfer.qv w : ℂ) ^ (-t j)) ∧
        Pd w (ch (nu (ptV k' w) (t j))) = RankinSelbergTheory.rankinSelbergEulerPolynomial α⁻¹ (fun _ : Fin 1 => (SymplecticTransfer.qv w : ℂ) ^ (-t j))⁻¹ ∧
        ε w (ch (nu (ptV k' w) (t j))) = 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e1⟩ := hG k' τ.rk τ.f (Classical.arbitrary _) τ.2
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, e2⟩ := hG k a.rk a.f (Classical.arbitrary _) a.2
    filter_upwards [e1, BaseChangeAndInduction.eventually_placeUnder (h := h) e2, RankinSelbergTheory.psi_unr k'] with w s1 s2 u hw
    obtain ⟨α, hα, hs⟩ := ((hG k' τ.rk τ.f w τ.2).2.2.2.2.2.2.2.2.2.1 s1).1
    have hb := ((hE k' τ.rk τ.f w τ.2 hτ).1 s1).1
    have hz := CyclicBaseChange₃.formUnramifiedExponents_spec hG a (und h w) s2
    have card : (CyclicBaseChange₃.Zs a (und h w)).card = a.rk := by
      obtain ⟨β, hβ, hs'⟩ := ((hG k a.rk a.f (und h w) a.2).2.2.2.2.2.2.2.2.2.1 s2).1
      have := congrArg Multiset.card (hs'.symm.trans hz.1)
      simpa using this.symm
    obtain ⟨t, ht⟩ := BaseChangeEulerConvergence.ex_fin card
    have eD : φ.D w = Finset.univ.val.map (fun j => ch (nu (ptV k' w) (t j))) := by
      rw [hD, CyclicBaseChange₃.BaseChangeLocalDatum, if_pos s2, ht, Multiset.map_map]; rfl
    have tz : ∀ j, |(t j).re| < 1 / 2 := fun j => CyclicBaseChange₃.abs_re_formUnramifiedExponents_lt_half hG hE a ha _ s2 _ (by
      rw [ht]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j))
    refine ⟨α, t, fun i => hb _ (by rw [hs]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)),
      fun j => BaseChangeEulerConvergence.z_bd (SymplecticTransfer.one_lt_residueCard₇ w) (tz j), eD, fun j => ?_⟩
    have hm : ch (nu (ptV k' w) (t j)) ∈ φ.D w := by
      rw [eD]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ j)
    obtain ⟨a1, a2, a3⟩ := BaseChangeEulerConvergence.unr_data hG τ.f τ.2 hα (t j) (hl w hw _ hm)
    exact ⟨a1, a2, a3 u⟩
  have key' : ∀ᶠ w in cofinite, w ∉ S' := S'.finite_toSet.compl_mem_cofinite
  refine ⟨fun s hs => ⟨BaseChangeEulerConvergence.multipliable_euler_product_datum (n := τ.rk) (m := a.rk) φ P hs ?_, BaseChangeEulerConvergence.multipliable_euler_product_datum (n := τ.rk) (m := a.rk) φ Pd hs ?_⟩, ?_⟩
  · filter_upwards [key, key'] with w c hw
    obtain ⟨α, t, h1, h2, h3, h4⟩ := c hw
    exact ⟨α, _, _, h3, fun j => (h4 j).1, fun i => (h1 i).1, fun j => (h2 j).1⟩
  · filter_upwards [key, key'] with w c hw
    obtain ⟨α, t, h1, h2, h3, h4⟩ := c hw
    exact ⟨α⁻¹, fun j => ((SymplecticTransfer.qv w : ℂ) ^ (-t j))⁻¹, _, h3, fun j => (h4 j).2.1, fun i => (h1 i).2, fun j => (h2 j).2⟩
  · refine (eventually_cofinite.1 (key.and key')).subset ?_
    rintro w ⟨t0, ht⟩ ⟨c, hw⟩
    obtain ⟨α, t, -, -, h3, h4⟩ := c hw
    refine ht ?_
    rw [h3, Multiset.map_map]
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
    simp [(h4 j).2.2]
end AutomorphicTensorProduct
end
end
