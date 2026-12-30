import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.DeligneGammaFactor
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.LocalBrauerTheorem
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ExactParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.ChangeOfGlobalField
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FunctionalEquation
section
open NumberField Filter
open scoped Classical Pointwise Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CharacterInduction
open iso
variable {x y : Pt} {s : G} {n m : ℕ} {θ φ : G → ℂ}
def InducedCharacter₃ (x y : Pt) (s : G) (θ : G → ℂ) : G → ℂ := restrictConjCharacter x.W s⁻¹ (induceCharacter (WW x.k y.P) y.W θ)
theorem ic_IX_relIndex_mul (o : WeilDeligneTheory.Ov x y s) (h : IC y n θ) : IC x (y.W.relIndex (WW x.k y.P) * n) (InducedCharacter₃ x y s θ) :=
  (o.ind weil (isWeilCharacter_iff.1 h)).isWeilCharacter₂
theorem ic_resC (o : WeilDeligneTheory.Ov x y s) (h : IC x n θ) : IC y n (restrictConjCharacter y.W s θ) := (o.res weil (isWeilCharacter_iff.1 h)).isWeilCharacter₂
theorem res_mul (H : Subgroup G) (s : G) (θ φ : G → ℂ) : restrictConjCharacter H s (θ * φ) = restrictConjCharacter H s θ * restrictConjCharacter H s φ := funext fun g => by
  by_cases m : g ∈ H
  · simp only [Pi.mul_apply, restrictConjCharacter_of_mem m]
  · simp only [Pi.mul_apply, restrictConjCharacter_of_not_mem m, mul_zero]
theorem gD_IX_eq_lamI_pow_mul (A : GaloisWeilCharacterProperties) (o : WeilDeligneTheory.Ov x y s) (h : IC y n θ) (z : ℂ) :
    gD x (psi x) (InducedCharacter₃ x y s θ) z = mg.lambdaFactor x y s ^ n * gD y (psi y) θ z := by
  have hi := (o.ind weil (isWeilCharacter_iff.1 h)).isWeilCharacter₂
  have d : parameterDim (parameterOfCharacter y θ) = n := Nat.cast_injective (R := ℂ) (by
    rw [Z_dim weil y, invariant_parameterOfCharacter weil y (isWeilCharacter_iff.1 h), (isWeilCharacter_iff.1 h).one])
  have e := E.epsilon_induceParameter ClassFieldsTheory.deligne41 WeilDeligneTheory.psi' o (parameterOfCharacter y θ) z
  rw [d] at e
  unfold gD InducedCharacter₃
  rw [mg.parC_dual A hi, mg.parC_dual A h, mg.parC_resC_indC o (isWeilCharacter_iff.1 h), ← induceParameter_dual weil o, parameterLFactorInv_induceParameter weil o, parameterLFactorInv_induceParameter weil o]
  change parameterEpsilon _ z * _ / _ = _ * (parameterEpsilon _ z * _ / _)
  rw [e, mg.lambdaFactor, mul_assoc, mul_div_assoc, mul_div_assoc]
theorem proj (o : WeilDeligneTheory.Ov x y s) (h : IC y n θ) (h' : IC x m φ) : InducedCharacter₃ x y s θ * φ = InducedCharacter₃ x y s (θ * restrictConjCharacter y.W s φ) := by
  have h1 := isWeilCharacter_iff.1 h
  have h0 := isWeilCharacter_iff.1 h'
  have h2 := h1.mul (o.res weil h0)
  funext g
  obtain ⟨T, _, r, hr⟩ := o.reps weil
  unfold InducedCharacter₃
  rw [Pi.mul_apply, o.ind_eq weil hr h1, o.ind_eq weil hr h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.mul_apply]
  by_cases e : (s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ) ∈ y.W
  · have hd : s⁻¹ * r τ * s ∈ x.D := (weil.le x).2 ((o.memW weil).1 (hr.mem τ))
    rw [restrictConjCharacter_of_mem e, ← h0.cls weil hd g,
      show (s⁻¹ * r τ * s)⁻¹ * g * (s⁻¹ * r τ * s) = s⁻¹ * ((s⁻¹ * r τ)⁻¹ * g * (s⁻¹ * r τ)) * s by group]
  · rw [h1.not_mem e, zero_mul, zero_mul]
theorem m1_inducedCharacter (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (o : WeilDeligneTheory.Ov x y s) (h : IC y n θ) : m1 x (InducedCharacter₃ x y s θ) = m1 y θ := by
  have gx := WeilDeligneTheory.F.psi_good x
  have gy := WeilDeligneTheory.F.psi_good y
  have h' := ic_IX_relIndex_mul o h
  have p := B x _ _ _ gx h'
  have p' := B y _ _ _ gy h
  have key := eq_of_sub_shift_eq_of_bounded_support p.2.2.2.2.2.1 p'.2.2.2.2.2.1 fun z => by
    have e : gD x (psi x) (InducedCharacter₃ x y s θ) = fun z => mg.lambdaFactor x y s ^ n * gD y (psi y) θ z := funext (gD_IX_eq_lamI_pow_mul A o h)
    have q := p.2.2.2.2.1 z
    rw [e, order_c B gy h (pow_ne_zero n (mg.lambdaFactor_ne_zero o)), p'.2.2.2.2.1 z] at q
    exact (WithTop.coe_injective q).symm
  have k0 := congrFun key 0
  simpa [nu_zero, mul_trivialChar_of_properties A h, mul_trivialChar_of_properties A h'] using k0
theorem frob (A : GaloisWeilCharacterProperties) (B : GaloisDeligneFactorProperties) (o : WeilDeligneTheory.Ov x y s) (h : IC y n θ) (h' : IC x m φ) :
    m1 x (InducedCharacter₃ x y s θ * φ) = m1 y (θ * restrictConjCharacter y.W s φ) := by
  rw [proj o h h', m1_inducedCharacter A B o (isWeilChar_mul_of_properties A h (ic_resC o h'))]
theorem m1_sum (A : GaloisWeilCharacterProperties) {ι : Type} (S : Finset ι) (f : ι → G → ℂ) (h : ∀ i ∈ S, ∃ n, IC x n (f i)) :
    (∃ n, IC x n (∑ i ∈ S, f i)) ∧ m1 x (∑ i ∈ S, f i) = ∑ i ∈ S, m1 x (f i) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨⟨0, by simpa using isWeilChar_zero_of_properties A⟩, by simpa using (A x 0 0 0 0).2.2.2.1⟩
  | insert a S ha ih =>
    obtain ⟨⟨n, i1⟩, i2⟩ := ih fun i m => h i (Finset.mem_insert_of_mem m)
    obtain ⟨m, j⟩ := h a (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, m1_add A j i1, i2]
    exact ⟨⟨_, isWeilChar_add_of_properties A j i1⟩, rfl⟩
theorem m1_ev (B : GaloisDeligneFactorProperties) (h : IC x n θ) (z : ℂ) : ∀ᶠ t in 𝓝[≠] z, m1 x (θ * chQ x (nu x t)) = 0 := by
  obtain ⟨Q, q0, hQ⟩ := (B x _ _ _ (WeilDeligneTheory.F.psi_good x) h).2.2.2.2.2.2.1
  have q : Q ≠ 0 := by rintro rfl; simp at q0
  filter_upwards [(isMeromorphicNowhereLocallyZero_iff.1 (BaseChangeAndInduction.SupportCharacterSeparation.meromorphic_eval_qpow (v := x.v) q) z).2] with t ht
  rw [← (hQ t).2]
  exact Polynomial.rootMultiplicity_eq_zero ht
theorem ex_fin (x : Pt) (z : ℂ) {p : ℂ → Prop} (h : ∀ᶠ t in 𝓝[≠] z, p t) : ∃ (t : ℂ) (N : ℕ), 0 < N ∧ (∀ a, nu x t a ^ N = 1) ∧ p (z + t) := by
  have l : Complex.log (SymplecticTransfer.qv x.v) ≠ 0 := by
    rw [← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ x.v).le]; exact_mod_cast (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ x.v)).ne'
  set c : ℂ := 2 * Real.pi * Complex.I / Complex.log (SymplecticTransfer.qv x.v) with hc
  have c0 : c ≠ 0 := div_ne_zero Complex.two_pi_I_ne_zero l
  have c1 : nu x c = 1 := by
    rw [← nu_zero]
    refine BaseChangeAndInduction.SupportCharacterSeparation.nu_eq ?_
    rw [neg_zero, Complex.cpow_zero, Complex.cpow_def_of_ne_zero (BaseChangeAndInduction.SupportCharacterSeparation.qne _), hc, mul_neg, mul_div_cancel₀ _ l, Complex.exp_neg,
      Complex.exp_two_pi_mul_I, inv_one]
  have T : Tendsto (fun N : ℕ => z + c / ((N : ℂ) + 1)) atTop (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun N => ?_⟩
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul c |>.const_add z
      simpa [div_eq_mul_inv] using this
    · simpa using div_ne_zero c0 (Nat.cast_add_one_ne_zero N)
  obtain ⟨N, hN⟩ := (T.eventually h).exists
  refine ⟨c / ((N : ℂ) + 1), N + 1, N.succ_pos, fun a => ?_, hN⟩
  have pw : ∀ (t : ℂ) (j : ℕ), nu x t a ^ j = nu x (j * t) a := fun t j => by
    induction j with
    | zero => simp [nu_zero]
    | succ j ih => rw [pow_succ, ih, ← MonoidHom.mul_apply, ← nu_add]; congr 2; push_cast; ring
  rw [pw, Nat.cast_add_one, mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero N), c1, MonoidHom.one_apply]
end CharacterInduction
end LocalLanglandsCorrespondence
end
end
section
open NumberField Filter
open scoped Classical Pointwise Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalLanglandsCorrespondence
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CharacterInduction
open iso
variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K}
abbrev sw (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl K) : G := mv (ptV k v) (ptV K w)
theorem ovF : PlaceLiesOver₆ h v w ↔ w ∈ ov h v := by
  rw [AutomorphicTensorProduct.mem_placesOver₅, AutomorphicTensorProduct.placeBelow_eq_iff₃]; rfl
theorem pointOver_placeConjugator (m : w ∈ ov h v) : WeilDeligneTheory.Ov (ptV k v) (ptV K w) (sw v w) := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver (ovF.2 m)
theorem isCharacter_isobaricParameter (x : Pt) (A : Isob x.k) : IC x (parameterDim (parI x A)) (wI x A) := recs.isWeilChar_paramChar _
abbrev wV (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : G → ℂ := wI (ptV k v) A
def BCw (A : Isob k) (A' : Isob K) (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl K) : Prop := wV A' w = restrictConjCharacter (ptV K w).W (sw v w) (wV A v)
def AIv (h : k ≤ K) (A' : Isob K) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : Prop :=
  wV A v = ∑ w ∈ ov h v, InducedCharacter₃ (ptV k v) (ptV K w) (sw v w) (wV A' w)
theorem nu_sh {x : Pt} (μ : Chr x) (z t : ℂ) : μ * nu x z = μ * nu x (-t) * nu x (z + t) := MonoidHom.ext fun a => by
  simp only [nu_add, nu_neg, MonoidHom.mul_apply, MonoidHom.inv_apply]
  rw [mul_assoc, mul_comm (nu x z a), inv_mul_cancel_left]
theorem nu_sh' {x : Pt} (μ : Chr x) (z : ℂ) : nu x z * (nu x (-z) * μ) = μ := MonoidHom.ext fun a => by
  simp only [nu_neg, MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_cancel_left]
structure Hy : Prop where
  Z : SupercuspidalCorrespondenceExists
  I : AutomorphicTensorProduct.In
  A : GaloisWeilCharacterProperties
  B : GaloisDeligneFactorProperties
variable (H : Hy)
include H
theorem wV_eq_Wc_supI (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : wV A v = continuous_galois_character_reciprocity.SupportCharacterSum (ptV k v) (isobaricSupport A v) :=
  rect.isobaricChar_eq_sum_isobaricSupport H.Z H.I.glob (recS H.A) (ptV k v) A
theorem wV_twI (ξ : Hecke k) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (c : Continuous (lch ξ v)) : wV (twI ξ A) v = wV A v * chQ _ (lch ξ v) := by
  obtain ⟨s, hs⟩ := H.Z (ptV k v)
  rw [wV_eq_Wc_supI H, wV_eq_Wc_supI H, BaseChangeAndInduction.LocalBaseChange₃.isobaricSupport_isobaricTwist_eq_map H.I.glob, continuous_galois_character_reciprocity.W_tw H.Z hs (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global H.I.glob A v) c]
theorem gam_eq (A T : Isob k) (v : AutomorphicTensorProduct.Pl k) {μ : Chr (ptV k v)} (c : Continuous μ) (z : ℂ) :
    multisetGammaFactor (isobaricSupport A v) ((isobaricSupport T v).map (tw μ)) (ψv v) z = gD (ptV k v) (psi _) (wV A v * wV T v * chQ _ μ) z := by
  obtain ⟨s, hs⟩ := H.Z (ptV k v)
  have cA := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global H.I.glob A v
  have cT := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global H.I.glob T v
  rw [continuous_galois_character_reciprocity.gmM H.A H.B H.Z hs (WeilDeligneTheory.F.psi_good _) cA (cT.tw c), continuous_galois_character_reciprocity.W_tw H.Z hs cT c, wV_eq_Wc_supI H, wV_eq_Wc_supI H, mul_assoc]
theorem ic3 (A T : Isob k) (v : AutomorphicTensorProduct.Pl k) {μ : Chr (ptV k v)} (c : Continuous μ) :
    ∃ n, IC (ptV k v) n (wV A v * wV T v * chQ _ μ) :=
  ⟨_, isWeilChar_mul_of_properties H.A (isWeilChar_mul_of_properties H.A (isCharacter_isobaricParameter _ _) (isCharacter_isobaricParameter _ _)) (isWeilChar_reciprocityChar H.A c)⟩
omit H in
theorem continuous_cN (m : w ∈ ov h v) {μ : Chr (ptV k v)} (c : Continuous μ) : Continuous (cN h w μ) :=
  c.comp (LocalCoefficients.BaseChangeRankOne.continuous_nmP (pointOver_placeConjugator m).mid_le)
theorem pair {A' T' : Isob K} {X T : Isob k} (uA : AutomorphicTensorProduct.Unit A') (uT' : AutomorphicTensorProduct.Unit T') (uX : AutomorphicTensorProduct.Unit X) (uT : AutomorphicTensorProduct.Unit T)
    (hA : IsWeakAutomorphicInduction h A' X) (hT : WBC h T T') (v : AutomorphicTensorProduct.Pl k) {μ : Chr (ptV k v)} (c : Continuous μ) :
    m1 (ptV k v) (wV X v * wV T v * chQ _ μ) = ∑ w ∈ ov h v, m1 (ptV K w) (wV A' w * wV T' w * chQ _ (cN h w μ)) := by
  obtain ⟨c₀, c0, e⟩ := BaseChangeAndInduction.LocalBaseChange₃.pairs H.I.gammaComparisonOverExtensions₂ H.I.glob (h := h) (A' := A') (B' := dualI T') (X := X) (Y := dualI T) uA
    (by rwa [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual]) uX (by rwa [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual]) (by simpa only [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual] using BaseChangeAndInduction.LocalBaseChange₃.eu1 hA hT)
  have e1 := e v μ c
  simp only [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual] at e1
  have ex : ∀ w, ∃ n, w ∈ ov h v → IC (ptV K w) n (wV A' w * wV T' w * chQ _ (cN h w μ)) := fun w => by
    by_cases m : w ∈ ov h v
    · exact (ic3 H A' T' w (continuous_cN m c)).imp fun _ i _ => i
    · exact ⟨0, fun m' => absurd m' m⟩
  choose n hn using ex
  have ii : ∀ w ∈ ov h v, ∃ r, IC (ptV k v) r (InducedCharacter₃ (ptV k v) (ptV K w) (sw v w) (wV A' w * wV T' w * chQ _ (cN h w μ))) :=
    fun w m => ⟨_, ic_IX_relIndex_mul (pointOver_placeConjugator m) (hn w m)⟩
  obtain ⟨⟨r, i1⟩, s1⟩ := m1_sum H.A _ _ ii
  obtain ⟨r', i2⟩ := ic3 H X T v c
  have l0 : ∏ w ∈ ov h v, mg.lambdaFactor (ptV k v) (ptV K w) (sw v w) ^ n w ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun w m => pow_ne_zero _ (mg.lambdaFactor_ne_zero (pointOver_placeConjugator m))
  rw [← Finset.sum_congr rfl fun w m => m1_inducedCharacter H.A H.B (pointOver_placeConjugator m) (hn w m), ← s1]
  refine (virtualInductionSum_of_inputs.trivialMult_eq_of_deligneGamma_proportional H.A H.B (WeilDeligneTheory.F.psi_good _) i1 i2 one_ne_zero (mul_ne_zero l0 (c0 v)) ?_).symm
  filter_upwards [e1] with z hz
  rw [gam_eq H X T v c, Finset.prod_congr rfl fun w m => gam_eq H A' T' w (continuous_cN m c) z] at hz
  rw [one_mul, (mg.deligneGamma_sum H.A H.B _ _ _ ii).2, Finset.prod_apply,
    Finset.prod_congr rfl fun w m => gD_IX_eq_lamI_pow_mul H.A (pointOver_placeConjugator m) (hn w m) z, Finset.prod_mul_distrib, hz]
  exact (mul_assoc _ _ _).symm
theorem frob_sum (B : Isob K) (v : AutomorphicTensorProduct.Pl k) {n : ℕ} {φ : G → ℂ} (i : IC (ptV k v) n φ) {μ : Chr (ptV k v)} (c : Continuous μ) :
    (∃ r, IC (ptV k v) r (∑ w ∈ ov h v, InducedCharacter₃ (ptV k v) (ptV K w) (sw v w) (wV B w))) ∧
    m1 (ptV k v) ((∑ w ∈ ov h v, InducedCharacter₃ (ptV k v) (ptV K w) (sw v w) (wV B w)) * φ * chQ _ μ) =
      ∑ w ∈ ov h v, m1 (ptV K w) (wV B w * restrictConjCharacter (ptV K w).W (sw v w) φ * chQ _ (cN h w μ)) := by
  have i' := isWeilChar_mul_of_properties H.A i (isWeilChar_reciprocityChar H.A c)
  refine ⟨(m1_sum H.A _ _ fun w m => ⟨_, ic_IX_relIndex_mul (pointOver_placeConjugator m) (isCharacter_isobaricParameter _ _)⟩).1, ?_⟩
  rw [mul_assoc, Finset.sum_mul, (m1_sum H.A _ _ fun w m => ⟨_, isWeilChar_mul_of_properties H.A (ic_IX_relIndex_mul (pointOver_placeConjugator m) (isCharacter_isobaricParameter _ _)) i'⟩).2]
  refine Finset.sum_congr rfl fun w m => ?_
  rw [frob H.A H.B (pointOver_placeConjugator m) (isCharacter_isobaricParameter _ _) i', res_mul, mg.resC_chQ (pointOver_placeConjugator m), mul_assoc]
  rfl
omit H in
def SeparatesCharacters (x : Pt) (𝓣 : Set (G → ℂ)) : Prop := ∀ (n n' : ℕ) (θ θ' : G → ℂ), IC x n θ → IC x n' θ' →
  (∀ t ∈ 𝓣, ∀ μ : Chr x, Continuous μ → m1 x (θ * t * chQ x μ) = m1 x (θ' * t * chQ x μ)) → θ = θ'
theorem localInduction_of_baseChange_restriction {𝓣 : Set (G → ℂ)} (t : SeparatesCharacters (ptV k v) 𝓣)
    (hT : ∀ τ ∈ 𝓣, ∃ (T : Isob k) (T' : Isob K), AutomorphicTensorProduct.Unit T ∧ AutomorphicTensorProduct.Unit T' ∧ WBC h T T' ∧ τ = wV T v ∧ ∀ w ∈ ov h v, BCw T T' v w)
    {A' : Isob K} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (W : IsWeakAutomorphicInduction h A' A) : AIv h A' A v := by
  obtain ⟨r, ir⟩ := (frob_sum (h := h) H A' v (isWeilChar_zero_of_properties H.A) (μ := 1) continuous_const).1
  refine t _ _ _ _ (isCharacter_isobaricParameter _ _) ir fun τ m μ c => ?_
  obtain ⟨T, T', u, u', b, rfl, e⟩ := hT τ m
  rw [pair H uA' u' uA u W b v c, (frob_sum H A' v (isCharacter_isobaricParameter _ _) c).2]
  exact Finset.sum_congr rfl fun w m => by rw [e w m]
theorem localBaseChange_of_induction {w₀ : AutomorphicTensorProduct.Pl K} (m₀ : w₀ ∈ ov h v) {𝓣 : Set (G → ℂ)} (t : SeparatesCharacters (ptV K w₀) 𝓣)
    (hT : ∀ τ ∈ 𝓣, ∃ B : Isob K, AutomorphicTensorProduct.Unit B ∧ τ = wV B w₀)
    (ai : ∀ B : Isob K, AutomorphicTensorProduct.Unit B → ∃ C, AutomorphicTensorProduct.Unit C ∧ IsWeakAutomorphicInduction h B C ∧ AIv h B C v)
    {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (W : WBC h A A') : BCw A A' v w₀ := by
  have iR : ∀ w ∈ ov h v, IC (ptV K w) _ (restrictConjCharacter (ptV K w).W (sw v w) (wV A v)) := fun w m => ic_resC (pointOver_placeConjugator m) (isCharacter_isobaricParameter _ _)
  refine t _ _ _ _ (isCharacter_isobaricParameter _ _) (iR w₀ m₀) fun τ m μ c => ?_
  obtain ⟨B, uB, rfl⟩ := hT τ m
  obtain ⟨z, μ₀, N, N0, c₀, p₀, rfl⟩ := BaseChangeAndInduction.SupportCharacterSeparation.fin_char c
  have ev : ∀ᶠ t in 𝓝[≠] z, ∀ w ∈ ov h v, m1 (ptV K w) (wV B w * wV A' w * chQ _ (nu _ t)) = 0 ∧
      m1 (ptV K w) (wV B w * restrictConjCharacter (ptV K w).W (sw v w) (wV A v) * chQ _ (nu _ t)) = 0 :=
    (Filter.eventually_all_finset _).2 fun w m => (m1_ev H.B (isWeilChar_mul_of_properties H.A (isCharacter_isobaricParameter _ _) (isCharacter_isobaricParameter _ _)) z).and
      (m1_ev H.B (isWeilChar_mul_of_properties H.A (isCharacter_isobaricParameter _ _) (iR w m)) z)
  obtain ⟨t, M, M0, pM, ht⟩ := ex_fin (ptV K w₀) z ev
  have c₁ : Continuous (μ₀ * nu (ptV K w₀) (-t) : Chr (ptV K w₀)) := c₀.mul (nu_cont _)
  obtain ⟨ξ, f0, x0, x1⟩ := BaseChangeAndInduction.SupportCharacterSeparation.exists_heckeChar_loc_eq_of_finiteOrder (ov h v) m₀ c₁ (Nat.mul_pos N0 M0) fun a => by
    rw [MonoidHom.mul_apply, mul_pow, pow_mul, p₀, one_pow, one_mul, nu_neg, MonoidHom.inv_apply, inv_pow, mul_comm N, pow_mul, pM,
      one_pow, inv_one]
  have uB' := BaseChangeAndInduction.LocalBaseChange₃.unitary_isobaricTwist_of_unitary H.I.glob uB (BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_of_finiteOrder f0)
  obtain ⟨C, uC, wC, aC⟩ := ai _ uB'
  have e1 := pair H uB' uA' uC uA wC W v (nu_cont (z + t))
  rw [aC, (frob_sum H _ v (isCharacter_isobaricParameter _ _) (nu_cont (z + t))).2] at e1
  have one : ∀ w ∈ ov h v, w ≠ w₀ → wV (twI ξ B) w = wV B w := fun w m ne => by
    have e : lch ξ w = 1 := x1 w m ne
    rw [wV_twI H ξ B w (by rw [e]; exact continuous_const), e, mul_trivialChar_of_properties H.A (isCharacter_isobaricParameter _ _)]
  rw [Finset.sum_eq_single_of_mem w₀ m₀ fun w m ne => by
      rw [one w m ne, BaseChangeAndInduction.SupportCharacterSeparation.compNorm_absValuePow (AutomorphicTensorProduct.mem_placesOver₅.1 m)]; exact (ht w m).2,
    Finset.sum_eq_single_of_mem w₀ m₀ fun w m ne => by
      rw [one w m ne, BaseChangeAndInduction.SupportCharacterSeparation.compNorm_absValuePow (AutomorphicTensorProduct.mem_placesOver₅.1 m)]; exact (ht w m).1] at e1
  have e0 : lch ξ w₀ = μ₀ * nu (ptV K w₀) (-t) := x0
  have ee : ∀ φ : G → ℂ, wV (twI ξ B) w₀ * φ * chQ _ (cN h w₀ (nu (ptV k v) (z + t))) =
      φ * wV B w₀ * chQ _ (μ₀ * nu (ptV K w₀) z) := fun φ => by
    rw [wV_twI H ξ B w₀ (by rw [e0]; exact c₁), e0, BaseChangeAndInduction.SupportCharacterSeparation.compNorm_absValuePow (AutomorphicTensorProduct.mem_placesOver₅.1 m₀),
      nu_sh μ₀ z t, reciprocityChar_mul_of_continuous H.A _ c₁]
    ring
  rw [ee, ee] at e1
  exact e1.symm
end CharacterInduction
end LocalLanglandsCorrespondence
end
end
