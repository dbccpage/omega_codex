import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AsaiFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.WeakInduction
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (one_lt_residueCard₁₁ cpow_shift sa sa_spec od poleOrder_eq_zero_of_re_ne_one regroup eventually_forall_placesOver₂ spherical_and_satake_conj_below qv_below_ringEquiv)
variable {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem localEval_mul (v : AutomorphicTensorProduct.Pl k) (P Q : ℂ[X]) (z : ℂ) : evq v (P * Q) z = evq v P z * evq v Q z := eval_mul
def IsHolomorphicProductAlmostAll (G : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (e : ℝ) : Prop := ∃ S : Finset (AutomorphicTensorProduct.Pl k), ∀ S' ⊇ S, ∃ (f : ℂ → ℂ) (x₀ : ℝ),
  DifferentiableOn ℂ f {s | 1 + 2 * e < s.re} ∧ ∀ z : ℂ, x₀ < z.re → HasProd (fun v : {v // v ∉ S'} => G v.1 z) (f z)
theorem cont_one (e : ℝ) : IsHolomorphicProductAlmostAll (k := k) (fun _ _ => 1) e :=
  ⟨∅, fun _ _ => ⟨fun _ => 1, 0, differentiableOn_const _, fun _ _ => hasProd_one⟩⟩
theorem IsHolomorphicProductAlmostAll.mul {G G' : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {e : ℝ} (a : IsHolomorphicProductAlmostAll G e) (b : IsHolomorphicProductAlmostAll G' e) : IsHolomorphicProductAlmostAll (fun v z => G v z * G' v z) e := by
  obtain ⟨S, hS⟩ := a
  obtain ⟨S₂, hS₂⟩ := b
  refine ⟨S ∪ S₂, fun S' h => ?_⟩
  obtain ⟨f, x, d, p⟩ := hS S' (Finset.union_subset_left h)
  obtain ⟨f₂, x₂, d₂, p₂⟩ := hS₂ S' (Finset.union_subset_right h)
  exact ⟨fun z => f z * f₂ z, max x x₂, d.mul d₂, fun z hz =>
    (p z (lt_of_le_of_lt (le_max_left _ _) hz)).mul (p₂ z (lt_of_le_of_lt (le_max_right _ _) hz))⟩
theorem IsHolomorphicProductAlmostAll.congr {G G' : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {e : ℝ} (a : IsHolomorphicProductAlmostAll G e) (h : ∀ᶠ v in cofinite, ∀ z, G v z = G' v z) : IsHolomorphicProductAlmostAll G' e := by
  obtain ⟨S, hS⟩ := a
  have fin := Filter.eventually_cofinite.1 h
  refine ⟨S ∪ fin.toFinset, fun S' hs => ?_⟩
  obtain ⟨f, x, d, p⟩ := hS S' (Finset.union_subset_left hs)
  refine ⟨f, x, d, fun z hz => ?_⟩
  convert p z hz using 2 with v
  by_contra c
  have : v.1 ∈ fin.toFinset := fin.mem_toFinset.2 fun g => c (g z).symm
  exact v.2 (Finset.union_subset_right hs this)
def ShiftedSatakeFamily (p : ℝ × CF k') (w : AutomorphicTensorProduct.Pl k') : Multiset ℂ := (sat (p.2.f.loc w)).map (cq w p.1 * ·)
def TM (M : Multiset (ℝ × CF k')) (w : AutomorphicTensorProduct.Pl k') : Multiset ℂ := M.bind fun p => ShiftedSatakeFamily p w
theorem TM_cons_eq_Ts_add (p : ℝ × CF k') (M : Multiset (ℝ × CF k')) : TM (p ::ₘ M) = fun w => ShiftedSatakeFamily p w + TM M w := by
  funext w; simp [TM]
theorem Xc_add_eq_mul (h : k ≤ k') (T T₁ T₂ : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) :
    AsaiCrossTerm h σ T (fun w => T₁ w + T₂ w) v = AsaiCrossTerm h σ T T₁ v * AsaiCrossTerm h σ T T₂ v := by
  simp only [AsaiCrossTerm, tens_add_r, eulerPolynomial_add_eq_mul, map_mul, Finset.prod_mul_distrib]
theorem Xc_zero_eq_one (h : k ≤ k') (T : AutomorphicTensorProduct.Pl k' → Multiset ℂ) (v : AutomorphicTensorProduct.Pl k) : AsaiCrossTerm h σ T (fun _ => 0) v = 1 := by
  have : ∀ a : Multiset ℂ, tens a 0 = 0 := fun a => by simp [tens]
  simp [AsaiCrossTerm, this, eulerPolynomial₂]
theorem cont_x (I : In) (h : k ≤ k') (ξ ξ' : CF k') (u : ξ.f.Unitary) (u' : ξ'.f.Unitary) {e y y' : ℝ} (hy : -y ≤ e) (hy' : -y' ≤ e) :
    IsHolomorphicProductAlmostAll (fun v z => ∏ w ∈ ov h v, (RankinSelbergTheory.eul (sa I.glob ξ w) (sa I.glob ξ' w) ((SymplecticTransfer.qv w : ℂ) ^ (-(z + y + y'))))⁻¹) e := by
  have hG := I.glob
  have f1 := Filter.eventually_cofinite.1 ((BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG ξ).and (BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG ξ'))
  refine ⟨f1.toFinset.image (und h), fun S' hS => ?_⟩
  set S'' := S'.biUnion (ov h) with hS''
  have good : ∀ w ∉ S'', (ξ.f.loc w).Sph ∧ (ξ'.f.loc w).Sph := fun w hw => by
    by_contra c
    exact hw (Finset.mem_biUnion.2 ⟨und h w, hS (Finset.mem_image.2 ⟨w, f1.mem_toFinset.2 c, rfl⟩), BaseChangeAndInduction.UnitarityOfLifts.mem_placesOver₇.2 rfl⟩)
  have sA : RankinSelbergTheory.Sat ξ.f S'' (sa hG ξ) := fun w hw => (sa_spec hG ξ w (good w hw).1).1
  have sB : RankinSelbergTheory.Sat ξ'.f S'' (sa hG ξ') := fun w hw => (sa_spec hG ξ' w (good w hw).2).1
  obtain ⟨F, R, dF, dR, -, -, pR, H⟩ := partial_lFunction_eq_entire_quotient I.part ξ.f ξ'.f S'' _ _ ξ.2 ξ'.2 u u' sA sB (0 : ℂ)
  have o : od ξ.f ξ'.f (0 : ℂ) = 0 := poleOrder_eq_zero_of_re_ne_one _ _ _ (by simp)
  have m : ∀ z : ℂ, 1 + 2 * e < z.re → 1 < (z + y + y').re := fun z hz => by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  refine ⟨fun z => F (z + y + y') / R (z + y + y'), 1 + 2 * e, ?_, fun z hz => ?_⟩
  · refine DifferentiableOn.div (dF.comp (by fun_prop)).differentiableOn (dR.comp (by fun_prop)).differentiableOn fun z hz => pR _ (m z hz)
  · have := H _ (m z hz)
    rw [o, pow_zero, one_mul] at this
    exact regroup h S' (fun w => (RankinSelbergTheory.eul (sa hG ξ w) (sa hG ξ' w) ((SymplecticTransfer.qv w : ℂ) ^ (-(z + y + y'))))⁻¹) _ this
theorem tau_tau {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} (g : IsSplitOrInertPlace h σ v) {w} (hw : w ∈ ov h v) : tau σ w ∈ ov h v ∧ tau σ (tau σ w) = w := by
  rcases g with ⟨w₁, w₂, ne, e, f1, f2, t1, t2⟩ | ⟨w', e, f, t⟩
  · rw [e, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [t1, t2, e]; simp
    · rw [t2, t1, e]; simp
  · rw [e, Finset.mem_singleton] at hw
    subst hw
    rw [t, t, e]; simp
theorem cont_cross (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (p p' : ℝ × CF k') (u : p.2.f.Unitary) (u' : p'.2.f.Unitary)
    {e : ℝ} (hy : -p.1 ≤ e) (hy' : -p'.1 ≤ e) : IsHolomorphicProductAlmostAll (fun v z => (evq v (AsaiCrossTerm C.le σ (ShiftedSatakeFamily p) (ShiftedSatakeFamily p') v) z)⁻¹) e := by
  have hG := I.glob
  have hE := I.exp
  let ξc : CF k' := cf (p'.2.f.cj σ) p'.2.2
  have uc : ξc.f.Unitary := AutomorphicRepresentationsGL.ArthurClozelStrongLifting.unitary_cj_of_unitary u' σ
  refine (cont_x I C.le p.2 ξc u uc hy hy').congr ?_
  filter_upwards [eventually_goodPlace_quadratic hPl C, eventually_forall_placesOver₂ C.le ((BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG p.2).and ((BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG p'.2).and (BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG ξc)))] with v g hs z
  rw [eval_asaiCrossTerm, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  obtain ⟨t1, t2⟩ := tau_tau g hw
  have c := spherical_and_satake_conj_below hG hE p'.2.f p'.2.2 u' σ (tau σ w) (hs _ t1).2.1
  rw [show below σ.toRingHom (tau σ w) = w from t2] at c
  have e1 : sat (p'.2.f.loc (tau σ w)) = ms (sa hG ξc w) := c.2.symm.trans (sa_spec hG ξc w (hs _ hw).2.2).2
  have e2 : SymplecticTransfer.qv (tau σ w) = SymplecticTransfer.qv w := qv_below_ringEquiv hG p.2 σ w
  have e3 : cq (tau σ w) p'.1 = cq w p'.1 := by simp only [cq, e2]
  rw [ShiftedSatakeFamily, ShiftedSatakeFamily, e1, e3, (sa_spec hG p.2 w (hs _ hw).1).2, tens_smul, eval_eulerPolynomial_map_mul, BaseChangeAndInduction.UnitarityOfLifts.eval_tens]
  simp only [cq]
  rw [cpow_shift]
theorem cont_crossM (I : In) (hPl : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η) (p : ℝ × CF k') (u : p.2.f.Unitary) (M : Multiset (ℝ × CF k'))
    {e : ℝ} (hy : -p.1 ≤ e) (hM : ∀ p' ∈ M, -p'.1 ≤ e ∧ p'.2.f.Unitary) :
    IsHolomorphicProductAlmostAll (fun v z => (evq v (AsaiCrossTerm C.le σ (ShiftedSatakeFamily p) (TM M) v) z)⁻¹) e := by
  induction M using Multiset.induction_on with
  | empty =>
    refine (cont_one e).congr (Eventually.of_forall fun v z => ?_)
    have : TM (0 : Multiset (ℝ × CF k')) = fun _ => 0 := by funext w; simp [TM]
    rw [this, Xc_zero_eq_one]; simp [evq]
  | cons p' M ih =>
    have a := hM p' (Multiset.mem_cons_self _ _)
    refine ((cont_cross I hPl C p p' u a.2 hy a.1).mul (ih fun x hx => hM x (Multiset.mem_cons_of_mem hx))).congr
      (Eventually.of_forall fun v z => ?_)
    rw [TM_cons_eq_Ts_add, Xc_add_eq_mul, localEval_mul, mul_inv]
theorem cont_one_form (hPl : AutomorphicTensorProduct.Places) [IsTotallyComplex k] (H : AsH) (C : CycExt k k' 2 s σ η) (p : ℝ × CF k') (u : p.2.f.Unitary)
    {e : ℝ} (hy : -p.1 ≤ e) : IsHolomorphicProductAlmostAll (fun v z => (evq v (aE C.le (ShiftedSatakeFamily p) v) z)⁻¹) e := by
  obtain ⟨S, hS⟩ := H k k' s σ η C p.2 u
  have A : IsHolomorphicProductAlmostAll (fun v z => (evq v (asE C.le {p.2} v) (z + p.1 + p.1))⁻¹) e := by
    refine ⟨S, fun S' h => ?_⟩
    obtain ⟨f, x, d, q⟩ := hS S' h
    have m : ∀ z : ℂ, 1 + 2 * e < z.re → 1 < (z + p.1 + p.1).re := fun z hz => by
      simp only [Complex.add_re, Complex.ofReal_re]; linarith
    refine ⟨fun z => f (z + p.1 + p.1), x - 2 * p.1, ?_, fun z hz => ?_⟩
    · exact d.comp (by fun_prop) fun z hz => m z hz
    · refine q _ ?_
      simp only [Complex.add_re, Complex.ofReal_re]; linarith
  refine A.congr ?_
  filter_upwards [eventually_goodPlace_quadratic hPl C] with v g z
  have e1 : ShiftedSatakeFamily p = fun w => (satI {p.2} w).map (cq w p.1 * ·) := by
    funext w; simp [ShiftedSatakeFamily, satI]
  rw [e1, asaiFactor_shift _ _ _ g, asaiEuler_eq_asaiFactor_satake]
theorem as_cont (I : In) (hPl : AutomorphicTensorProduct.Places) [IsTotallyComplex k] (H : AsH) (C : CycExt k k' 2 s σ η) (M : Multiset (ℝ × CF k'))
    {e : ℝ} (hM : ∀ p ∈ M, -p.1 ≤ e ∧ p.2.f.Unitary) : IsHolomorphicProductAlmostAll (fun v z => (evq v (aE C.le (TM M) v) z)⁻¹) e := by
  induction M using Multiset.induction_on with
  | empty =>
    refine (cont_one e).congr ?_
    filter_upwards [eventually_goodPlace_quadratic hPl C] with v g z
    have : TM (0 : Multiset (ℝ × CF k')) = fun _ => 0 := by funext w; simp [TM]
    rw [this]
    rcases g with ⟨w₁, w₂, ne, e, -⟩ | ⟨w, e, -⟩
    · rw [asaiFactor_split _ _ _ ne e]; simp [evq, tens, eulerPolynomial₂]
    · rw [asaiFactor_of_unique_place _ _ _ e, asaiPolynomial_def, e2_zero]; simp [evq, eulerPolynomial₂]
  | cons p M ih =>
    have a := hM p (Multiset.mem_cons_self _ _)
    have hM' : ∀ x ∈ M, -x.1 ≤ e ∧ x.2.f.Unitary := fun x hx => hM x (Multiset.mem_cons_of_mem hx)
    refine (((cont_one_form hPl H C p a.2 a.1).mul (ih hM')).mul (cont_crossM I hPl C p a.2 M a.1 hM')).congr ?_
    filter_upwards [eventually_goodPlace_quadratic hPl C] with v g z
    rw [TM_cons_eq_Ts_add, asaiFactor_add _ _ _ _ g, localEval_mul, localEval_mul, mul_inv, mul_inv]
end CMBaseChange
