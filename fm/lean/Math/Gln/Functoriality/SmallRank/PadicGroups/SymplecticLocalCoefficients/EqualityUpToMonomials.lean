import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.SimpleReflection
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.OneDimensionalAlgebra
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.PrincipalSeriesGamma
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.OpenCellIntegrals
import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.GenericTransfer
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalHarmonicAnalysis.MirabolicRankinSelberg SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {f g f' g' h : ℂ → ℂ} {χ : Fv F v → ℂ}
variable (v) in
def EqUpToMonomial (f g : ℂ → ℂ) : Prop := ∃ (c : ℂ) (k : ℤ), c ≠ 0 ∧ ∀ᶠ s in lR, f s = c * Xs v s ^ k * g s
theorem EqUpToMonomial.of (e : ∀ᶠ s in lR, f s = g s) : EqUpToMonomial v f g := ⟨1, 0, one_ne_zero, e.mono fun s e => by simp [e]⟩
theorem EqUpToMonomial.refl : EqUpToMonomial v f f := .of (.of_forall fun _ => rfl)
theorem EqUpToMonomial.mul (a : EqUpToMonomial v f g) (b : EqUpToMonomial v f' g') : EqUpToMonomial v (fun s => f s * f' s) fun s => g s * g' s :=
  let ⟨c, k, c0, a⟩ := a; let ⟨c', k', c0', b⟩ := b
  ⟨c * c', k + k', mul_ne_zero c0 c0', (a.and b).mono fun s e => by simp only [e.1, e.2, zpow_add₀ (residueCardNegPow_ne_zero s)]; ring⟩
theorem EqUpToMonomial.inv (a : EqUpToMonomial v f g) : EqUpToMonomial v (fun s => (f s)⁻¹) fun s => (g s)⁻¹ :=
  let ⟨c, k, c0, a⟩ := a
  ⟨c⁻¹, -k, inv_ne_zero c0, a.mono fun s e => by simp only [e, _root_.zpow_neg, _root_.mul_inv]⟩
theorem EqUpToMonomial.symm (a : EqUpToMonomial v f g) : EqUpToMonomial v g f :=
  let ⟨c, k, c0, a⟩ := a
  ⟨c⁻¹, -k, inv_ne_zero c0, a.mono fun s e => by
    have := zpow_ne_zero k (residueCardNegPow_ne_zero (v := v) s)
    simp only [e, _root_.zpow_neg]; field_simp⟩
theorem EqUpToMonomial.trans (a : EqUpToMonomial v f g) (b : EqUpToMonomial v g h) : EqUpToMonomial v f h :=
  let ⟨c, k, c0, a⟩ := a; let ⟨c', k', c0', b⟩ := b
  ⟨c * c', k + k', mul_ne_zero c0 c0', (a.and b).mono fun s e => by simp only [e.1, e.2, zpow_add₀ (residueCardNegPow_ne_zero s)]; ring⟩
theorem EqUpToMonomial.prod {I : Type} (S : Finset I) {f g : I → ℂ → ℂ} (a : ∀ i, EqUpToMonomial v (f i) (g i)) :
    EqUpToMonomial v (fun s => ∏ i ∈ S, f i s) fun s => ∏ i ∈ S, g i s := by
  induction S using Finset.induction_on with
  | empty => exact .refl
  | insert i S h ih => simp only [Finset.prod_insert h]; exact (a i).mul ih
theorem EqUpToMonomial.ne (a : EqUpToMonomial v f g) (b : ∀ᶠ s in lR, g s ≠ 0) : ∀ᶠ s in lR, f s ≠ 0 :=
  let ⟨c, k, c0, a⟩ := a
  (a.and b).mono fun s e => by simp [e.1, e.2, c0, zpow_ne_zero k (residueCardNegPow_ne_zero s)]
theorem EqUpToMonomial.const {c : ℂ} (h : c ≠ 0) : EqUpToMonomial v (fun _ => c) fun _ => 1 := ⟨c, 0, h, .of_forall fun s => by simp⟩
theorem EqUpToMonomial.tw (q : IsQuasiCharacter₃ χ) {a} (h : a ≠ 0) : EqUpToMonomial v (fun s => tw χ s a) fun _ => 1 :=
  let ⟨m, hm⟩ := exists_norm_zpow h
  ⟨χ a, -m, q.ne h, .of_forall fun s => by simp only [SymplecticLocalCoefficients₂.tw, hm, cpow_q, mul_one]⟩
theorem eqUpToMonomial_iff : EqUpToMonomial v f g ↔ ∃ (c : ℂ) (k : ℤ) (x₀ : ℝ), c ≠ 0 ∧ ∀ s : ℂ, x₀ < s.re → f s = c * (qv v : ℂ) ^ (k * s) * g s := by
  have e : ∀ (k : ℤ) (s : ℂ), (qv v : ℂ) ^ (k * s) = Xs v s ^ (-k) := fun k s => by
    rw [Xs, ← Complex.cpow_int_mul]; congr 1; push_cast; ring
  refine ⟨fun ⟨c, k, c0, a⟩ => let ⟨x, a⟩ := ev_lR.1 a; ⟨c, -k, x, c0, fun s hs => by rw [e, neg_neg]; exact a s hs⟩,
    fun ⟨c, k, x, c0, a⟩ => ⟨c, -k, c0, ev_lR.2 ⟨x, fun s hs => by rw [← e]; exact a s hs⟩⟩⟩
theorem EqUpToMonomial.mono {ε : ℂ → ℂ} (h : LocalHarmonicAnalysis.Ja.Mono v ε) : EqUpToMonomial v (fun s => ε (1 - s)) fun _ => 1 :=
  let ⟨c, f, c0, h⟩ := h
  eqUpToMonomial_iff.2 ⟨c * (qv v : ℂ) ^ (-f : ℂ), f, 0, mul_ne_zero c0 (Complex.cpow_ne_zero_iff.2 (.inl qc0)), fun s _ => by
    rw [h, mul_one, mul_assoc, ← Complex.cpow_add _ _ qc0]; congr 2; ring⟩
theorem le_ev {a b} {ρ : Rp (GLv (Fin a) v)} {τ : Rp (GLv (Fin b) v)} {P Pd ε} (L : HasPairLAndEpsilonFactors ρ τ ψ P Pd ε) :
    ∀ᶠ s in lR, P.eval (Xs v (1 - s)) ≠ 0 ∧ Pd.eval (Xs v s) ≠ 0 :=
  (LocalHarmonicAnalysis.WhittakerTypeLFactors.ev_refl (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L).1).and (poly_ev (by have := (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L).2; rintro rfl; simp at this))
theorem gam_ne {a b} {ρ : Rp (GLv (Fin a) v)} {τ : Rp (GLv (Fin b) v)} {P Pd ε} (L : HasPairLAndEpsilonFactors ρ τ ψ P Pd ε) :
    ∀ᶠ s in lR, gammaFactorRatio v P Pd s ≠ 0 := (le_ev L).mono fun s h => div_ne_zero h.2 h.1
theorem tate_eqUpToMonomial_gamma_inv (hc : Continuous ψ) (h1 : ψ ≠ 1) (q : IsQuasiCharacter₃ χ) {τ : Rp (GLv (Fin 1) v)} (g : τ.Good) (h : Ch τ fun x => (χ x)⁻¹) {Q Qd η}
    (L : HasPairLAndEpsilonFactors (triv (GLv (Fin 1) v)) τ ψ Q Qd η) : EqUpToMonomial v (fun s => LL ψ (ks χ s)) fun s => (gammaFactorRatio v Q Qd s)⁻¹ := by
  obtain ⟨c, d, k, d0, H⟩ := tate hc h1 q g h L
  have c0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨s, a, b⟩ := (H.and (le_ev L)).exists
    simp [d0, b.1, zpow_ne_zero _ (residueCardNegPow_ne_zero s)] at a
  refine ⟨d / c, k, div_ne_zero d0 c0, (H.and (le_ev L)).mono fun s ⟨a, b, e⟩ => ?_⟩
  simp only [gammaFactorRatio, ← Xs.eq_1]; field_simp; linear_combination a
def x0 (η : (Fv F v)ˣ →* ℂˣ) (y : Fv F v) : ℂ := if h : y = 0 then 0 else η (Units.mk0 y h)
variable {η η' : (Fv F v)ˣ →* ℂˣ}
theorem x0_u (u : (Fv F v)ˣ) : x0 η u = η u := by simp [x0]
theorem x0_mul : x0 (η * η') = x0 η * x0 η' := funext fun y => by simp only [x0, Pi.mul_apply]; split_ifs <;> simp
theorem x0_inv : x0 η⁻¹ = (x0 η)⁻¹ := funext fun y => by simp only [x0, Pi.inv_apply]; split_ifs <;> simp
theorem isCharacterIsotypic_of_iso_twist_det {ρ : Rp (GLv (Fin 1) v)} (i : AutomorphicRepresentationsGL.IsIsomorphicRep (twC (triv _) (η.comp GeneralLinearGroup.det)) ρ) : Ch ρ (x0 η) := by
  obtain ⟨e, he⟩ := i
  refine ⟨⟨e (1 : ℂ), e.map_ne_zero_iff.2 (one_ne_zero (α := ℂ))⟩, fun k y => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [← he, ← map_smul, ← GeneralLinearGroup.val_det_apply, x0_u]; rfl
theorem Ch.uniq {ρ : Rp (GLv (Fin 1) v)} {χ' : Fv F v → ℂ} (h : Ch ρ χ) (h' : Ch ρ χ') (z : χ 0 = 0) (z' : χ' 0 = 0) : χ = χ' :=
  funext fun y => by
    by_cases e : y = 0
    · rw [e, z, z']
    obtain ⟨w, w0⟩ := h.1
    have := (h.2 (dg fun _ => Units.mk0 y e) w).symm.trans (h'.2 _ w)
    simpa [dg] using smul_left_injective ℂ w0 this
theorem prod_liftCharsSpToGL {A M : Type} [Group A] [CommMonoid M] {n : ℕ} (χ : Fin n → A →* ℂˣ) (G : (A →* ℂˣ) → M) :
    ∏ i, G (liftCharsSpToGL χ i) = G 1 * ∏ i, G (χ i) * G (χ i)⁻¹ := by
  rw [← Equiv.prod_comp (finCongr (show n + (1 + n) = 2 * n + 1 by omega)), Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_one,
    Finset.prod_mul_distrib, ← Equiv.prod_comp Fin.revPerm fun i => G (χ i)⁻¹, mul_left_comm]
  congr 1
  · simp [liftCharsSpToGL]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp [liftCharsSpToGL]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [liftCharsSpToGL, dif_neg (by simp), dif_pos (by simp)]
  congr 3; ext; simp; omega
theorem mem_borelPrincipalSeries_of_mem_principalSeriesSp {n : ℕ} [NeZero n] {χ : Fin n → (Fv F v)ˣ →* ℂˣ} {φ} (q : ∀ i, IsQuasiCharacter₃ (x0 (χ i))) (h : φ ∈ principalSeriesSp v χ) :
    φ ∈ BorelPrincipalSeries (mu fun i => x0 (χ i)) := ⟨h.1, fun p hp g => by
  have d : ∀ c, (pj (lB n) p).val c c = dd p c := fun c => by rw [leviProjection_apply hp, if_pos rfl]; rfl
  have e : pj (lB n) p = mS (dg fun i => Units.mk0 (dd p (.inl i)) (B_diag hp _)) := Subtype.ext (Matrix.ext fun a b => by
    by_cases c : a = b
    · subst c; rw [d]
      rcases a with a | a
      · simp [mS, dg]
      · rw [show dd p (.inr a) = _ from dd_swap_eq_inv hp (.inl a)]; simp [mS, dg, Units.inv_mk]
    · rw [mem_leviSp.1 (leviProjection_mem_leviSp hp) a b (by rw [weight_borelCocharacter]; exact borelWeight_injective.ne c)]
      rcases a with a | a <;> rcases b with b | b <;> simp_all [mS, dg, Units.inv_mk])
  have := h.2 _ (SymplecticLocalCoefficient.localUnipotentRadicalSp_lB_eq_NS (v := v) (k := n) ▸ pj_inv_mul_mem_uSp hp) (fun i => Units.mk0 (dd p (.inl i)) (B_diag hp _)) g
  rw [← e, mul_inv_cancel_left] at this
  rw [this, mu]; simp only [← x0_u]; rfl⟩
section
open WeilDeligneTheory
variable {x : Pt} {ψ : AddChar x.K Circle}
attribute [local instance] PrincipalSeriesSegments.fact_weilGroupTheorems
theorem qc_x0 {η : x.Kˣ →* ℂˣ} (c : Continuous η) : IsQuasiCharacter₃ (x0 η) := by
  obtain ⟨χ, q, h⟩ := exists_quasiCharacter_isCharacterIsotypic (PrincipalSeriesSegments.sc_chr c).2.1
  rwa [← h.uniq (isCharacterIsotypic_of_iso_twist_det Lc.RIso.refl) q.zero (by simp [x0])]
theorem gl_side (G : GoodPsi x ψ) {N : ℕ} (hN : 0 < N) {χ : Fin N → x.Kˣ →* ℂˣ} (c : ∀ i, Continuous (χ i)) {ω : x.Kˣ →* ℂˣ}
    (cω : Continuous ω) {Pi : Rp (GLv (Fin N) x.v)} {τ : Rp (GLv (Fin 1) x.v)} (g : Pi.Good) (w : AutomorphicRepresentationsGL.Generic Pi ψ)
    (s : ∃ φ, CharStd x Pi φ ∧ sup φ = ∑ i, parameterOfQuasicharacter x (χ i)) (i : AutomorphicRepresentationsGL.IsIsomorphicRep τ (chr x ω)) {P Pd ε} (L : HasPairLAndEpsilonFactors Pi τ ψ P Pd ε)
    {Q Qd : Fin N → Polynomial ℂ} {η : Fin N → ℂ → ℂ} (M : ∀ j, HasPairLAndEpsilonFactors (triv (GLv (Fin 1) x.v)) (chr x (χ j * ω)) ψ (Q j) (Qd j) (η j)) :
    EqUpToMonomial x.v (gammaFactorRatio x.v P Pd) fun s => ∏ j, gammaFactorRatio x.v (Q j) (Qd j) s := by
  obtain ⟨φ, S, e⟩ := s
  have sg := PrincipalSeriesSegments.seg_chr cω i
  have A := psPair tate11 x N 1 Pi τ _ _ ψ P Pd ε hN one_pos S (PrincipalSeriesSegments.std_seg cω sg) G w (PrincipalSeriesSegments.gen_seg G sg) L
  have sω : sup (parameterOfQuasicharacter x ω) = parameterOfQuasicharacter x ω := by
    obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton wlf cω
    rw [p]; exact (Multiset.singleton_bind _ _).trans (by simp [locOf])
  have i1 : AutomorphicRepresentationsGL.IsIsomorphicRep (triv (GLv (Fin 1) x.v)) (chr x 1) := ⟨.refl _ _, fun g (y : ℂ) => (one_mul y).symm⟩
  have B := fun j => (tate11 x 1 (χ j * ω) _ _ ψ continuous_const ((c j).mul cω) i1 Lc.RIso.refl G).2 _ _ _ (M j)
  simp only [show ∀ j, 1 * (χ j * ω) = χ j * ω from fun j => MonoidHom.ext fun _ => one_mul _] at B
  have m0 := EqUpToMonomial.mono (LocalHarmonicAnalysis.Ja.mono_LE g sg.2.1 G.1 G.2 w (PrincipalSeriesSegments.gen_seg G sg) L)
  have m1 := EqUpToMonomial.prod Finset.univ fun j => EqUpToMonomial.mono (LocalHarmonicAnalysis.Ja.mono_LE Lc.good_triv (PrincipalSeriesSegments.sc_chr ((c j).mul cω)).2.1 G.1 G.2
    (PrincipalSeriesSegments.gen_seg G (PrincipalSeriesSegments.seg_chr continuous_const i1)) (PrincipalSeriesSegments.gen_seg G (PrincipalSeriesSegments.seg_chr ((c j).mul cω) Lc.RIso.refl)) (M j))
  have n1 := m1.ne (.of_forall fun _ => by simp)
  refine (EqUpToMonomial.of ?_).trans (((m0.mul m1.inv).mul (.refl (f := fun s => ∏ j, gammaFactorRatio x.v (Q j) (Qd j) s))).trans (.of (.of_forall fun s => by simp)))
  filter_upwards [n1, le_ev L, eventually_all.2 fun j => le_ev (M j)] with s a b d
  have := Ld.gam ClassFieldsTheory.deligne41 G (tenP φ (spQ x ω 0)) (1 - s)
  rw [(wlf.laws x).supTensor, e, PrincipalSeriesSegments.specialParameter_zero cω, sω, Ld.tenP_sum_left₂, ← PrincipalSeriesSegments.specialParameter_zero cω, ← (A _).1, ← (A _).2.1, ← (A _).2.2,
    PrincipalSeriesSegments.specialParameter_zero cω] at this
  simp only [PrincipalSeriesSegments.par_mul (c _) cω, PrincipalSeriesSegments.dual_sum, PrincipalSeriesSegments.L_sum, Ld.eps_sum, fun j => PrincipalSeriesSegments.par_inv (χ := χ j * ω) ((c j).mul cω), ← (B _ _).1, ← (B _ _).2.1,
    ← (B _ _).2.2, evq, sub_sub_cancel, ← Xs.eq_1] at this
  have := Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => (d j).1
  have := b.1
  simp only [gammaFactorRatio, Finset.prod_div_distrib, ← Xs.eq_1]
  field_simp
  linear_combination -‹ε (1 - s) * _ * _ = _›
end
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalHarmonicAnalysis.MirabolicRankinSelberg SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
open WeilDeligneTheory
attribute [local instance] PrincipalSeriesSegments.fact_weilGroupTheorems
theorem update_cn_j0 {n : ℕ} (θ θ' : Fv F v → ℂ) (κ : Fin n → Fv F v → ℂ) : Function.update (cn θ κ) (j0 n) θ' = cn θ' κ :=
  funext fun i => by
    induction i using Fin.addCases with
    | left i => rw [show Fin.castAdd n i = j0 n from Fin.ext (by simp [j0]), Function.update_self]; rfl
    | right i => rw [Function.update_of_ne (by simp [j0, Fin.ext_iff])]; simp [cn]
theorem PL_cn_eq_LL_mul_prod {n : ℕ} {ψ : AddChar (Fv F v) Circle} (θ θ' : Fv F v → ℂ) (κ : Fin n → Fv F v → ℂ) : TateIntegralProduct ψ (cn θ κ) (j0 n) θ' =
    LL ψ (dn θ') * ∏ i, LL ψ (dn (θ' * (κ i)⁻¹)) * LL ψ (dn (θ' * κ i)) := by
  rw [TateIntegralProduct, show Finset.Ioi (j0 n) = Finset.univ.map (Fin.natAddEmb 1) from Finset.ext fun i => by
    induction i using Fin.addCases with
    | left i => simp [show Fin.castAdd n i = j0 n from Fin.ext (by simp [j0]), j0, Fin.ext_iff]
    | right i => simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.lt_def, j0, Fin.val_natAdd]
                 exact ⟨fun _ => ⟨i, rfl⟩, fun _ => by omega⟩, Finset.prod_map]
  simp [cn]
theorem dn_tw (χ κ : Fv F v → ℂ) (q : IsQuasiCharacter₃ χ) (s : ℂ) : dn (tw χ s * κ) = ks (χ * κ) s := funext fun y => by
  by_cases e : y = 0
  · simp [dn, tw, ks, e, q.zero]
  · simp only [dn, tw, ks, Pi.mul_apply]
    rw [Complex.cpow_sub _ _ (by simpa using e), Complex.cpow_one]; ring
theorem x0_one {χ : Fv F v → ℂ} (q : IsQuasiCharacter₃ χ) : χ * (x0 1)⁻¹ = χ := funext fun y => by
  by_cases e : y = 0 <;> simp [x0, e, q.zero]
theorem continuous_liftCharsSpToGL {x : Pt} {n} {χ : Fin n → x.Kˣ →* ℂˣ} (c : ∀ i, Continuous (χ i)) (j) : Continuous (liftCharsSpToGL χ j) := by
  unfold liftCharsSpToGL; split_ifs
  exacts [c _, (c _).inv, continuous_const]
theorem core {n} (hn : 0 < n) {x : Pt} {ψ : AddChar x.K Circle} {χ : Fin n → x.Kˣ →* ℂˣ} {𝒲 : Submodule ℂ (Sp n x.K → ℂ)}
    {Pi : Rp (GLv (Fin (2 * n + 1)) x.v)} (G : GoodPsi x ψ) (c : ∀ i, Continuous (χ i)) (wm : IsWhittakerModel₂ ψ 𝒲) (sb : SubFn (principalSeriesSp x.v χ) 𝒲)
    (g : Pi.Good) (w : AutomorphicRepresentationsGL.Generic Pi ψ) (sq : ∃ φ, CharStd x Pi φ ∧ sup φ = ∑ i, parameterOfQuasicharacter x (liftCharsSpToGL χ i)) : GamEq_ 1 ψ 𝒲 Pi := by
  intro τ ρ P Pd ε Q Qd η t r d L L0
  obtain ⟨A, T, a1, a2, a3, a4⟩ := sb
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ω', cω', i'⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one r.2.1
  obtain ⟨ω, cω, i⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one t.2.1
  have hρ := isCharacterIsotypic_of_iso_twist_det i'
  have q := qc_x0 cω'
  have e : x0 ω = fun y => (x0 ω' y)⁻¹ := (isCharacterIsotypic_of_iso_twist_det i).uniq (hρ.dual (isCharacterIsotypic_of_iso_twist_det i) d) (by simp [x0]) (by simp [x0])
  have qκ := fun i => qc_x0 (c i)
  have D : IsPrincipalSeriesWhittakerMap ψ (fun i => x0 (χ i)) A 𝒲 T := ⟨qκ, fun f hf => mem_borelPrincipalSeries_of_mem_principalSeriesSp qκ (a1 hf), a2, a3, a4, wm⟩
  have E : LcDat ψ ρ 𝒲 := ⟨G.1, G.2, one_pos, r.2.1, generic_of_isCharacterIsotypic hρ q, wm⟩
  have cl : ∀ j, Continuous (liftCharsSpToGL χ j) := continuous_liftCharsSpToGL c
  have i1 : AutomorphicRepresentationsGL.IsIsomorphicRep (triv (GLv (Fin 1) x.v)) (chr x 1) := ⟨.refl _ _, fun g (y : ℂ) => (one_mul y).symm⟩
  choose R Rd e' M using fun j => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x 1 1 (triv _) (chr x (liftCharsSpToGL χ j * ω)) ψ one_pos one_pos Lc.good_triv
    (PrincipalSeriesSegments.sc_chr ((cl j).mul cω)).2.1 G (PrincipalSeriesSegments.gen_seg G (PrincipalSeriesSegments.seg_chr continuous_const i1))
    (PrincipalSeriesSegments.gen_seg G (PrincipalSeriesSegments.seg_chr ((cl j).mul cω) Lc.RIso.refl))
  have Gs := gl_side G (Nat.succ_pos _) cl cω g w sq (ZelevinskyClassification.sy i) L M
  have qj : ∀ {η : x.Kˣ →* ℂˣ}, Continuous η → IsQuasiCharacter₃ (x0 ω' * (x0 η)⁻¹) := fun h => q.mul' (qc_x0 h).inv2
  have TT := EqUpToMonomial.prod Finset.univ fun j => tate_eqUpToMonomial_gamma_inv G.1 G.2 (qj (cl j)) (PrincipalSeriesSegments.sc_chr ((cl j).mul cω)).2.1 (by
    convert isCharacterIsotypic_of_iso_twist_det (η := liftCharsSpToGL χ j * ω) Lc.RIso.refl using 1
    funext y; simp [x0_mul, e, mul_comm]) (M j)
  obtain ⟨a0, h0, hu, z, W⟩ := w0_dec (v := x.v) (n := n)
  obtain ⟨c1, c2, hc⟩ := exists_MM_eq_smul_map_dN (v := x.v) (n := n)
  obtain ⟨c3, a, c4, a5, H⟩ := chain G.1 G.2 n (j0 n) (cn (x0 1) fun i => x0 (χ i)) (by simp [j0]; omega) fun i => by
    induction i using Fin.addCases <;> simp [cn, qκ, qc_x0 (x := x) (η := 1) continuous_const]
  obtain ⟨x1, I⟩ := intertwining_convergence _ x.v 1 n ψ ρ 𝒲 E
  have pl : ∀ s, TateIntegralProduct ψ (cn (x0 1) fun i => x0 (χ i)) (j0 n) (tw (x0 ω') s) = ∏ j, LL ψ (ks (x0 ω' * (x0 (liftCharsSpToGL χ j))⁻¹) s) := fun s => by
    rw [PL_cn_eq_LL_mul_prod, prod_liftCharsSpToGL χ fun η => LL ψ (ks (x0 ω' * (x0 η)⁻¹) s), x0_one q, ← mul_one (tw _ s), dn_tw _ _ q, mul_one, mul_one]
    simp only [dn_tw _ _ q, x0_inv, inv_inv]
  have nz := TT.ne (eventually_all.2 (fun j => gam_ne (M j)) |>.mono fun s h => Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero (h j))
  have key : ∀ᶠ s in lR, lcoef ψ ρ 𝒲 s * (c0 ψ a0 h0 hu (fun i => x0 (χ i)) (tw (x0 ω') s)⁻¹ * (c3 * tw (x0 ω') s a *
      ∏ j, LL ψ (ks (x0 ω' * (x0 (liftCharsSpToGL χ j))⁻¹) s))) = c1 := by
    filter_upwards [ev_lR.2 ⟨x1, I⟩, nz, q.eventually_boundedOnBalls_mul_norm_cpow, eventually_all.2 fun i => (qj (c i)).eventually_boundedOnBalls_mul_norm_cpow,
      eventually_all.2 fun i => (q.mul' (qκ i)).eventually_boundedOnBalls_mul_norm_cpow] with s I n0 b1 b2 b3
    have t : IsQuasiCharacter₃ (tw (x0 ω') s) := q.tw s
    have := H _ t (by rw [← mul_one (tw _ s), dn_tw _ _ q, mul_one]; exact b1) fun i hi => by
      induction i using Fin.addCases with
      | left i => exact absurd hi (by simp [j0, Fin.lt_def])
      | right i => simp only [dn_tw _ _ q, cn, Fin.addCases_right]; exact ⟨b2 i, b3 i⟩
    rw [update_cn_j0, update_cn_j0, pl] at this
    exact lc_eq D W E q hρ I c2 hc (mul_ne_zero (mul_ne_zero c4 (t.ne a5)) n0) this
  have m0 : mu (fun i => x0 (χ i)) (dd h0) ≠ 0 := left_ne_zero_of_mul_eq_one (b := mu _ (dd h0⁻¹)) (by
    rw [← mu_mul qκ, ← diagonalPart_mul_of_mem_borel W.2.1 (inv_mem W.2.1), mul_inv_cancel, diagonalPart_eq_one_of_unipotent (one_mem _), mu_one qκ])
  have mc : EqUpToMonomial x.v (fun s => c0 ψ a0 h0 hu (fun i => x0 (χ i)) (tw (x0 ω') s)⁻¹) fun _ => 1 :=
    ((EqUpToMonomial.const (inv_ne_zero (unipotentCharacter_ne_zero₂ _))).mul (((EqUpToMonomial.tw q a0.det_ne_zero).inv.mul (EqUpToMonomial.const (pow_ne_zero _
      (Complex.ofReal_ne_zero.2 (SymplecticLocalCoefficient.det_pos a0).ne')))).mul (EqUpToMonomial.const m0))).trans (.of (.of_forall fun _ => by simp))
  have Y := mc.mul (((EqUpToMonomial.const c4).mul (EqUpToMonomial.tw q a5)).mul TT)
  have Y0 := Y.ne (eventually_all.2 (fun j => gam_ne (M j)) |>.mono fun s h => by
    simpa using Finset.prod_ne_zero_iff.2 fun j (_ : j ∈ Finset.univ) => h j)
  have Z : EqUpToMonomial x.v (lcoef ψ ρ 𝒲) (gammaFactorRatio x.v P Pd) := ((EqUpToMonomial.of ((key.and Y0).mono fun s h => (eq_mul_inv_iff_mul_eq₀ h.2).2 h.1)).trans
    ((EqUpToMonomial.const (show (c1 : ℂ) ≠ 0 by simpa using c2)).mul Y.inv)).trans ((EqUpToMonomial.of (.of_forall fun s => by simp)).trans Gs.symm)
  have Z0 := eqUpToMonomial_iff.2 (localCoefficientEqGammaSLTwo_of_tateIntegral _ x.v ψ τ ρ Q Qd η G.1 G.2 t r d L0)
  refine eqUpToMonomial_iff.1 (((Z.mul (EqUpToMonomial.refl (f := gammaFactorRatio x.v Q Qd))).mul Z0.inv).trans (.of ((gam_ne L0).mono fun s h => ?_)))
  field_simp
theorem gammaEqPrincipalSeries_aux : GammaEqPrincipalSeries := fun n hn x ψ χ 𝒲 Pi G c wm sb g w sq =>
  core hn G c wm sb g w (psAll x _ Pi _ ψ (Nat.succ_pos _) (continuous_liftCharsSpToGL c) g sq G w)
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalHarmonicAnalysis.MirabolicRankinSelberg SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
open WeilDeligneTheory
attribute [local instance] PrincipalSeriesSegments.fact_weilGroupTheorems
theorem psUnr : PsUnr := fun x n χ t u e => by
  have k : ∀ (μ : Fin n → ℤ) (k : Fin n → x.Kˣ), (∀ i, ‖(k i).val‖ = 1) →
      tμ n x.v μ * dg k = dg (fun i => unif x.v ^ μ i * k i) ∧ (∏ i, (χ i (unif x.v ^ μ i * k i) : ℂ) *
        (‖(unif x.v ^ μ i * k i).val‖ : ℂ) ^ (n - i)) = (∏ i, (t i : ℂ) ^ μ i) * (δBh n x.v μ : ℂ) := fun μ k hk => by
    refine ⟨Units.ext (by simp [tμ, SymplecticTransfer.dg]), ?_⟩
    rw [LC.δBh_eq, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos (residueCard_pos₃ _), Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_mul, u i _ (hk i), mul_one, map_zpow, e, Units.val_mul, norm_mul, hk, mul_one, norm_unif_zpow, Units.val_zpow_eq_zpow_val,
      ← Complex.ofReal_pow, ← zpow_natCast, ← _root_.zpow_mul, ← Real.rpow_intCast]
    congr 3; push_cast [Nat.cast_sub i.2.le]; ring
  refine Set.ext fun f => and_congr_right fun _ => forall₂_congr fun w hw => ⟨fun h μ j g hj => by rw [(k μ j hj).1, h, (k μ j hj).2],
    fun h s g => ?_⟩
  choose m hm using fun i => exists_norm_zpow (s i).ne_zero
  have hj : ∀ i, ‖(unif x.v ^ m i * s i).val‖ = 1 := fun i => by
    rw [Units.val_mul, norm_mul, norm_unif_zpow, hm, ← zpow_add₀ (residueCard_ne_zero₄ _)]; simp
  have := h (-m) _ g hj
  rw [(k _ _ hj).1, ← (k _ _ hj).2] at this
  simpa only [Pi.neg_apply, _root_.zpow_neg, inv_mul_cancel_left] using this
theorem sum_parQ_liftCharsSpToGL {x : Pt} {n} (χ : Fin n → x.Kˣ →* ℂˣ) :
    ∑ i, parameterOfQuasicharacter x (liftCharsSpToGL χ i) = parameterOfQuasicharacter x 1 + ∑ i, (parameterOfQuasicharacter x (χ i) + parameterOfQuasicharacter x (χ i)⁻¹) :=
  prod_liftCharsSpToGL (M := Multiplicative (WeilDeligneTheory.Par x)) χ fun η => .ofAdd (parameterOfQuasicharacter x η)
theorem om_eq_of_Xs_eq {x : Pt} {z z' : ℂ} (h : Xs x.v z = Xs x.v z') : E.om x z = E.om x z' := MonoidHom.ext fun a => Units.ext (by
  obtain ⟨m, hm⟩ := exists_norm_zpow a.ne_zero
  rw [Lc.om_eq_norm_cpow, Lc.om_eq_norm_cpow, hm, cpow_q, cpow_q, h])
theorem inv_normCharacter_eq_neg {x : Pt} (z : ℂ) : (E.om x z)⁻¹ = E.om x (-z) := MonoidHom.ext fun a => Units.ext (by
  simp [Lc.om_eq_norm_cpow, Complex.cpow_neg])
theorem om_zero_eq_one {x : Pt} : E.om x 0 = 1 := MonoidHom.ext fun a => Units.ext (by simp [Lc.om_eq_norm_cpow])
theorem gammaEq_any_char : GammaEqAnyChar := fun x n ψ 𝒲 t Pi α hn G wm sb g ⟨_, z, sq, hz⟩ e ge => by
  let lg : ℂ → ℂ := fun a => -(Complex.log a / Complex.log (qv x.v))
  have hl : ∀ a ≠ 0, Xs x.v (lg a) = a := fun a ha => by
    rw [Xs, neg_neg, Complex.cpow_def_of_ne_zero qc0, mul_div_cancel₀ _ (by
      rw [← Complex.ofReal_log (residueCard_pos₃ _).le]; exact_mod_cast (Real.log_pos (one_lt_residueCard₇ _)).ne'), Complex.exp_log ha]
  obtain ⟨φ, a, b⟩ := psAll x _ Pi (fun i => E.om x (z i)) ψ (by omega) (fun _ => E.continuous_normQuasicharacter _) g (by
    rw [← Lc.induced_twist_zero_eq (β := borel (2 * n + 1))] at sq
    rwa [show borelBlockCharacter x (fun i => E.om x (z i)) = fun i => (AutomorphicRepresentationsGL.triv _).tw (z i) from funext fun i => (Lc.tw_eq _ _).symm]) G ge
  refine core hn (χ := fun i => E.om x (lg (t i))) G (fun _ => E.continuous_normQuasicharacter _) wm ((psUnr x n (fun i => E.om x (lg (t i))) t
    (fun i a h => Units.ext (by simp [Lc.om_eq_norm_cpow, h])) fun i => Units.ext ?_).symm ▸ sb) g ge ⟨φ, a, ?_⟩
  · have := cpow_q (v := x.v) (-1) (lg (t i))
    rw [_root_.zpow_neg_one, ← norm_unif] at this
    rw [Lc.om_eq_norm_cpow, this, hl _ (t i).ne_zero]; simp
  have := congrArg (fun m => (m.map fun a => parameterOfQuasicharacter x (E.om x (lg a))).sum) e
  simp only [ms, Multiset.map_map] at this
  rw [b, sum_parQ_liftCharsSpToGL, Finset.sum_congr rfl (g := fun i => parameterOfQuasicharacter x (E.om x (lg (α i)))) fun i _ => by
    rw [om_eq_of_Xs_eq (z' := lg (α i)) (by rw [hz, ← Xs, hl _ (residueCardNegPow_ne_zero _)])]]
  refine this.trans ((Fintype.sum_option fun a => parameterOfQuasicharacter x (E.om x (lg (soEig t a)))).trans ?_)
  rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  congr 1
  · simp [soEig, lg, om_zero_eq_one]
  · refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
    have := hl _ (t i).ne_zero
    rw [Xs, Complex.cpow_neg] at this
    rw [inv_normCharacter_eq_neg, show soEig t (some (.inr i)) = ((t i)⁻¹ : ℂˣ) from rfl, om_eq_of_Xs_eq (z' := -lg (t i)) ((hl _ (t i)⁻¹.ne_zero).trans (by
      rw [Xs, neg_neg, ← _root_.inv_inj, this]; simp))]
theorem gamSt : GamSt := fun x ψ 𝒲 Pi G wm sb h => by
  refine core one_pos G (fun _ => E.continuous_normQuasicharacter _) wm sb h.2.1 (PrincipalSeriesSegments.gen_seg G h) ⟨_, PrincipalSeriesSegments.std_seg continuous_const h, ?_⟩
  rw [sum_parQ_liftCharsSpToGL, Fin.sum_univ_one, inv_normCharacter_eq_neg, ← one_mul (E.om x 1), ← one_mul (E.om x (-1)), PrincipalSeriesSegments.par_tw continuous_const,
    PrincipalSeriesSegments.par_tw continuous_const, spQ]
  obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton (x := x) wlf (χ := 1) continuous_const
  rw [p, show (1 : ℂ) = (1 : ℝ) by simp, ← Complex.ofReal_neg, Red.twistParameter_real_eq_shift, Red.twistParameter_real_eq_shift]
  refine (Multiset.singleton_bind _ _).trans ?_
  simp [locOf, SymmetricPowerDeduction.Loc.shift, Multiset.range_succ]
  rw [show ((3 : ℝ) - 1) / 2 - 2 = -1 by norm_num, show t + (((3 : ℝ) - 1) / 2 - 1) = t by norm_num,
    show ((3 : ℝ) - 1) / 2 = 1 by norm_num]
  simp only [← Multiset.singleton_add]; abel
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalHarmonicAnalysis.MirabolicRankinSelberg SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
open WeilDeligneTheory
attribute [local instance] PrincipalSeriesSegments.fact_weilGroupTheorems
theorem sub_of {H X : Type} [Group H] [TopologicalSpace H] [AddCommGroup X] [Module ℂ X] {ρ : Rp H} {𝒲 : Submodule ℂ (H → ℂ)}
    (wm : IrrAdmFn 𝒲) (a : IsIsoToFunctionSpace (X := ℂ) 𝒲 ρ) {P : Set (H → X)} (b : EmbedsInFunctionSpace P ρ) {P' : Set (H → ℂ)}
    (c : ∀ l : X →ₗ[ℂ] ℂ, ∀ f ∈ P, (fun g => l (f g)) ∈ P') : SubFn P' 𝒲 := by
  obtain ⟨T', i', r', e'⟩ := a
  obtain ⟨T, i, m, e⟩ := b
  obtain ⟨W, hW, W0⟩ := (Submodule.ne_bot_iff _).1 wm.2.1
  obtain ⟨y0, rfl⟩ : W ∈ Set.range T' := r' ▸ hW
  obtain ⟨g0, hg⟩ := Function.ne_iff.1 (show T y0 ≠ 0 from fun z => W0 (by rw [i (z.trans (map_zero T).symm), map_zero]))
  obtain ⟨l, l1⟩ := Module.Projective.exists_dual_eq_one ℂ hg
  let S : ρ.Y →ₗ[ℂ] (H → ℂ) := LinearMap.pi fun g => l ∘ₗ LinearMap.proj g ∘ₗ T
  have eS : ∀ g y, S (ρ.π g y) = rt g (S y) := fun g y => funext fun h => by simp [S, e, rt]
  have mem : ∀ y, T' y ∈ 𝒲 := fun y => show T' y ∈ (𝒲 : Set _) from r' ▸ ⟨y, rfl⟩
  have k : LinearMap.ker S = ⊥ := by
    rcases wm.2.2.2.1 ((LinearMap.ker S).map T') (by rintro _ ⟨y, -, rfl⟩; exact mem y) (by
      rintro g _ ⟨y, hy, rfl⟩; exact ⟨ρ.π g y, (eS g y).trans (by rw [show S y = 0 from hy]; rfl), e' g y⟩) with h | h
    · exact (Submodule.eq_bot_iff _).2 fun y hy => i' (((Submodule.eq_bot_iff _).1 h _ ⟨y, hy, rfl⟩).trans (map_zero T').symm)
    · obtain ⟨y, hy, c⟩ : T' y0 ∈ (LinearMap.ker S).map T' := h.symm ▸ mem y0
      exact absurd ((i' c ▸ congrFun hy g0 : l (T y0 g0) = 0).symm.trans l1) zero_ne_one
  obtain ⟨L, hL⟩ := S.exists_leftInverse_of_injective k
  have hL' : ∀ y, L (S y) = y := LinearMap.congr_fun hL
  refine ⟨LinearMap.range S, T' ∘ₗ L, ?_, by rintro g _ ⟨y, rfl⟩; exact ⟨_, eS g y⟩, ?_, by
    rintro g _ ⟨y, rfl⟩; simp only [← eS, LinearMap.comp_apply, hL', e']⟩
  · rintro _ ⟨y, rfl⟩; exact c l _ (m y)
  · refine le_antisymm (by rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; simpa [hL'] using mem y) fun W hW => ?_
    obtain ⟨y, rfl⟩ : W ∈ Set.range T' := r' ▸ hW
    exact ⟨S y, ⟨y, rfl⟩, by simp [hL']⟩
theorem psInd : PsInd := fun x n ψ D r η ρ 𝒲 hl hδ wm em => sub_of wm.1.1 wm.2 em fun l f m => by
  have sm : ∀ a (h : Sp D.n0 x.K) y, D.act a h y = (∏ i, (η i (GeneralLinearGroup.det (a (D.lam i))) : ℂ)) • y := fun a h y => by
    have : h = 1 := Subtype.ext (Matrix.ext fun c => by
      have : ∀ k : Fin D.n0, False := fun k => by
        have := (D.he _).2 ⟨k, rfl⟩; have := (D.e k).2; rw [hl, borelCocharacter] at *; omega
      rcases c with c | c <;> exact (this c).elim)
    let σ : Fin n ≃ positiveWeightValues D.lam := Equiv.ofBijective (fun i => ⟨D.lam i, mem_positiveWeightValues.2 ⟨⟨i, rfl⟩, by have := i.2; rw [hl, borelCocharacter]; omega⟩⟩)
      ⟨fun i j k => by have := congrArg Subtype.val k; simp only [hl, borelCocharacter] at this; omega,
        fun c => let ⟨⟨i, k⟩, _⟩ := mem_positiveWeightValues.1 c.2; ⟨i, Subtype.ext k⟩⟩
    have k : (PiTensorProduct.map fun c : positiveWeightValues D.lam => (D.δ c).π (a c)) =
        (∏ i, (η i (GeneralLinearGroup.det (a (D.lam i))) : ℂ)) • LinearMap.id := by
      ext y
      simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, LinearMap.smul_apply, LinearMap.id_apply]
      rw [← σ.symm.prod_comp, ← MultilinearMap.map_smul_univ]
      congr 1; funext c
      obtain ⟨i, rfl⟩ := σ.surjective c
      rw [σ.symm_apply_apply]; exact hδ i _ _
    rw [SymplecticLeviDatum.act, this, map_one, k, TensorProduct.map_smul_left]; simp [Module.End.one_eq_id]
  · refine ⟨m.1.comp l, fun u hu t g => ?_⟩
    have inj : Function.Injective D.lam := fun i j k => by simp only [hl, borelCocharacter] at k; omega
    let a : ∀ c, GLv (Blk D.lam c) x.v := fun c => ⟨diagonal fun i => (t i.1).val, diagonal fun i => ((t i.1)⁻¹).val, by simp, by simp⟩
    have da : ∀ i, GeneralLinearGroup.det (a (D.lam i)) = t i := fun i => Units.ext (by
      simp only [GeneralLinearGroup.val_det_apply, a, det_diagonal]
      exact Fintype.prod_eq_single (⟨i, rfl⟩ : Blk D.lam (D.lam i)) fun j hj => absurd (Subtype.ext (inj j.2)) hj)
    have := m.2 (mS (SymplecticTransfer.dg t) * u) (mem_parabolicSp.2 fun c d k => by
      rw [hl, show borelCocharacter n = lB n from rfl, weight_borelCocharacter] at k
      rw [(Sg_siegelLevi_diagonal t c).row, mem_unipotentRadicalSp.1 hu c d k.le, one_apply_ne (by rintro rfl; omega), mul_zero]) a 1 g ⟨fun c _ i j => by
      obtain rfl : i = j := Subtype.ext (inj (i.2.trans j.2.symm))
      rw [(Sg_siegelLevi_diagonal t _).row, mem_unipotentRadicalSp.1 hu _ _ le_rfl]; simp [a, mS, SymplecticTransfer.dg], fun c => by
      have : ∀ k : Fin D.n0, False := fun k => by
        have := (D.he _).2 ⟨k, rfl⟩; have := (D.e k).2; rw [hl, borelCocharacter] at *; omega
      rcases c with c | c <;> exact (this c).elim⟩
    show l (f _) = _ * l (f g)
    rw [this, sm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, Finset.prod_congr (show positiveWeightValues D.lam = Finset.univ.image D.lam from
      Finset.filter_true_of_mem fun c hc => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc; have := i.2; rw [hl, borelCocharacter]; omega) fun _ _ => rfl,
      Finset.prod_image fun i _ j _ k => inj k, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
    have ρ1 : rhoL D.lam (D.lam i) = (n - i : ℕ) := by
      rw [rhoL, show (Finset.univ.filter fun a => D.lam a < D.lam i) = Finset.Ioi i from Finset.ext fun a => by
        simp only [hl, borelCocharacter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]; omega,
        show (Finset.univ.filter fun a => D.lam a = D.lam i) = {i} from Finset.ext fun a => by simp [inj.eq_iff],
        Fin.card_Ioi, Finset.card_singleton, show n - i = n - 1 - i + 1 by have := i.2; omega]
      push_cast; ring
    rw [← GeneralLinearGroup.val_det_apply, da, ρ1, Real.rpow_add (norm_pos_iff.2 (t i).ne_zero), Real.rpow_natCast,
      MonoidHom.mul_apply, Units.val_mul, Lc.om_eq_norm_cpow, ← Complex.ofReal_cpow (norm_nonneg _)]
    push_cast; ring
theorem gamInd : GamInd := fun x n ψ D r η ρ 𝒲 Pi hn G c hl hδ wm em g w sq =>
  gammaEqPrincipalSeries_aux n hn x ψ _ 𝒲 Pi G (fun i => (c i).mul (E.continuous_normQuasicharacter _)) wm.1 (psInd x n ψ D r η ρ 𝒲 hl hδ wm em) g w sq
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
namespace LocalCoefficients
theorem localCoefficientEqGammaSLTwo_holds : LocalCoefficientEqGammaSLTwo := SymplecticLocalCoefficients₂.localCoefficientEqGammaSLTwo_of_tateIntegral
theorem gammaEqPrincipalSeries_holds : GammaEqPrincipalSeries := SymplecticLocalCoefficients₂.gammaEqPrincipalSeries_aux
theorem psUnr : PsUnr := SymplecticLocalCoefficients₂.psUnr
theorem gammaEq_any_char : GammaEqAnyChar := SymplecticLocalCoefficients₂.gammaEq_any_char
theorem gamSt : GamSt := SymplecticLocalCoefficients₂.gamSt
theorem psInd : PsInd := SymplecticLocalCoefficients₂.psInd
theorem gamInd : GamInd := SymplecticLocalCoefficients₂.gamInd
end LocalCoefficients
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymmetricPowerDeduction SymmetricPowerDeduction.Loc LocalCoefficients.SymplecticLocalCoefficients₂ LocalHarmonicAnalysis.MirabolicRankinSelberg WeilDeligneTheory
open SymplecticTransfer hiding dualP
open AutomorphicComparison (Rp GLv)
attribute [local instance] PrincipalSeriesSegments.fact_weilGroupTheorems
section
variable {F : Type} [Field F] [NumberField F] {v : AdelicSymplecticBasics.Pl F} {n N : ℕ} {ψ : AddChar (Fv F v) Circle}
  {𝒲 : Submodule ℂ (Sp n (Fv F v) → ℂ)} {t : Fin n → ℂˣ} {Pi : Rp (GLv (Fin N) v)}
def Gam (v : AdelicSymplecticBasics.Pl F) (t : Fin n → ℂˣ) (r s : ℂ) : ℂ :=
  ∏ a, (1 - soEig t a * r * (qv v : ℂ) ^ (-s)) / (1 - soEig t a * r⁻¹ * (qv v : ℂ) ^ (-(1 - s)))
theorem assemble (hn : 0 < n) (hc : Continuous ψ) (wm : IsWhittakerModel₂ ψ 𝒲) (odd : OddUnram v ψ) (sph : ∃ W ∈ 𝒲, IsNormalizedSphericalSp W)
    (sb : SubFn (unramifiedPrincipalSeries v t) 𝒲) (H : ∀ (τ : Rp (GLv (Fin 1) v)) (ω : (Fv F v)ˣ →* ℂˣ) P Pd ε, Continuous ω → IsUnramifiedLocalCharacter₂ ω → τ.Good →
      IsIsomorphicRep (twC (AutomorphicRepresentationsGL.triv _) (ω.comp GeneralLinearGroup.det)) τ → AutomorphicRepresentationsGL.Generic τ ψ → HasPairLAndEpsilonFactors Pi τ ψ P Pd ε →
      ∃ (c : ℂ) (k : ℤ), c ≠ 0 ∧ ∀ᶠ s in lR, gammaFactorRatio v P Pd s = c * Xs v s ^ k * Gam v t (ω (unif v) : ℂ)⁻¹ s) :
    GamEqU ψ 𝒲 Pi := fun τ ρ P Pd ε Q Qd η ⟨y0, y1, y2⟩ st sr d L L1 => by
  have h1 : ψ ≠ 1 := fun e => odd.2.2.elim fun x h => h.2 (by simp [e])
  obtain ⟨χ, q, h⟩ := exists_quasiCharacter_isCharacterIsotypic sr.2.1
  obtain ⟨χ', -, h'⟩ := exists_quasiCharacter_isCharacterIsotypic st.2.1
  have h' := h.dual h' d
  obtain ⟨ω, co, e, he⟩ := AutomorphicRepresentationsGL.Ld.exists_iso_character_twist_of_gl_one st.2.1
  have dd : ∀ a : (Fv F v)ˣ, GeneralLinearGroup.det (dg fun _ : Fin 1 => a) = a := fun a => Units.ext (by simp [SymplecticTransfer.dg])
  have om : ∀ a : (Fv F v)ˣ, (ω a : ℂ) = (χ a)⁻¹ := fun a => by
    have : (ω (GeneralLinearGroup.det (dg fun _ : Fin 1 => a)) : ℂ) * 1 = (χ (dg fun _ : Fin 1 => a).val.det)⁻¹ * 1 :=
      e.injective ((he (dg fun _ => a) (1 : ℂ)).trans ((h'.2 _ _).trans (e.map_smul _ _).symm))
    rw [← GeneralLinearGroup.val_det_apply] at this
    simpa [dd] using this
  have cu : ∀ k ∈ IntegralGLSubgroup v (Fin 1), χ k.val.det = 1 := fun k hk => by
    have := y2 k hk
    rw [h'.2] at this
    exact inv_eq_one.1 (smul_left_injective ℂ y1 (this.trans (one_smul _ _).symm))
  have U : IsUnramifiedLocalCharacter₂ ω := fun a ha => Units.ext (by
    have := cu _ (diagonal_mem_integralGL_iff.2 fun _ : Fin 1 => ha)
    rw [← GeneralLinearGroup.val_det_apply, dd] at this
    simp [om, this])
  obtain ⟨c1, k1, x1, n1, e1⟩ := lcUnr F v n ψ 𝒲 t ρ (χ (unif v)) hn hc wm odd sph sb sr.2.1
    (let ⟨y, y0⟩ := h.1; ⟨y, y0, fun k hk => by rw [h.2, cu k hk, one_smul]⟩) fun y => by
      rw [h.2, tμ, ← GeneralLinearGroup.val_det_apply]; simp only [_root_.Pi.one_apply, zpow_one, dd]
  obtain ⟨c2, k2, x2, n2, e2⟩ := localCoefficientEqGammaSLTwo_holds F v ψ τ ρ Q Qd η hc h1 st sr d L1
  obtain ⟨c3, k3, n3, e3⟩ := H τ ω P Pd ε co U st.2.1 ⟨e, he⟩ (generic_of_isCharacterIsotypic h' q.inv') L
  refine ⟨c1 / (c2 * c3), k1 - k2 + k3, (ev_lR.1 ?_).imp fun x hx => ⟨by simp [*], hx⟩⟩
  filter_upwards [ev_lR.2 ⟨x1, e1⟩, ev_lR.2 ⟨x2, e2⟩, e3, LocalHarmonicAnalysis.WhittakerTypeLFactors.ev_refl (v := v) (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L1).1,
    poly_ev (v := v) (P := Qd) (by have := (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one L1).2; rintro rfl; simp at this)] with s a b c f g
  have gq : gammaFactorRatio v Q Qd s ≠ 0 := div_ne_zero g f
  have X0 := residueCardNegPow_ne_zero (v := v) s
  rw [a, b, c, om, inv_inv, Gam, Fintype.prod_option]
  simp only [Complex.cpow_int_mul, eq_inv_of_mul_eq_one_left (residueCard_cpow_mul_negPow s), zpow_add₀ (inv_ne_zero X0), zpow_sub₀ (inv_ne_zero X0),
    show soEig t none = 1 from rfl, one_mul, _root_.inv_zpow]
  have := zpow_ne_zero k1 X0; have := zpow_ne_zero k2 X0; have := zpow_ne_zero k3 X0
  field_simp
theorem so_inv (t : Fin n → ℂˣ) (φ : ℂ → ℂ) : ∏ a, φ (soEig t a)⁻¹ = ∏ a, φ (soEig t a) :=
  Fintype.prod_equiv (Equiv.sumComm _ _).optionCongr _ _ fun a => by rcases a with _ | a | a <;> simp [soEig]
end
variable {x : Pt} {n : ℕ} {t : Fin n → ℂˣ}
theorem L_unr {φ : Par x} (h : Unr φ) (s : ℂ) : ParameterLFactorInv φ s = ((sat φ).map fun a => 1 - a * (qv x.v : ℂ) ^ (-s)).prod := by
  rw [ParameterLFactorInv, sat, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  have := h a ha
  simp only [locOf, Function.comp] at this ⊢
  rw [if_pos this.2, this.1, Lc.q_eq, mul_assoc, Complex.ofReal_natCast, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 (by have := GaloisRepresentationBasics.q_pos x; exact_mod_cast this.ne'))]
  congr 3; simp
theorem parameter_unramified_and_satake_eq {ω : x.Kˣ →* ℂˣ} (c : Continuous ω) (U : IsUnramifiedLocalCharacter₂ ω) : Unr (parameterOfQuasicharacter x ω) ∧ sat (parameterOfQuasicharacter x ω) = {(ω (unif x.v) : ℂ)} := by
  obtain ⟨a, u, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton wlf c
  have := PrincipalSeriesSegments.val_unif c p U 0
  rw [p]
  exact ⟨fun b hb => Multiset.mem_singleton.1 hb ▸ ⟨rfl, (PrincipalSeriesSegments.unr_iff c p).2 U⟩, congrArg (fun z : ℂ => ({z} : Multiset ℂ)) (by simpa [locOf] using this)⟩
theorem gam_unr {φ : Par x} (h : IsUnramifiedSatakeParameter t φ) {ω : x.Kˣ →* ℂˣ} (c : Continuous ω) (U : IsUnramifiedLocalCharacter₂ ω) (s : ℂ) :
    ParameterLFactorInv (dualP (tenP φ (parameterOfQuasicharacter x ω))) s / ParameterLFactorInv (tenP φ (parameterOfQuasicharacter x ω)) (1 - s) = Gam x.v t (ω (unif x.v) : ℂ)⁻¹ s := by
  have H := wlf.laws x
  have u := H.unramified_tensorParameter h.1 (parameter_unramified_and_satake_eq c U).1
  rw [L_unr u, L_unr (H.unramified_dualParameter u), H.sat_dual u, H.satakeClass_tensorParameter (GaloisRepresentationBasics.q_pos x).ne' h.1 (parameter_unramified_and_satake_eq c U).1, h.2, (parameter_unramified_and_satake_eq c U).2,
    Gam, Finset.prod_div_distrib, ← so_inv t fun a => 1 - a * _ * (qv x.v : ℂ) ^ (-s)]
  simp only [Multiset.map_singleton, Multiset.bind_singleton, Multiset.map_map, Function.comp_def, mul_inv, inv_inv]
  rfl
theorem gammaEq_unramified_char (S : SupercuspidalCorrespondenceExists) : GammaEqUnramifiedChar := fun K S0 n ψ v 𝒲 t Pi hn wm odd sph sb g u ge =>
  assemble hn (lp_good ψ v).1 wm odd sph sb fun τ ω P Pd ε c U gt i gτ L => by
    have R := (recs S).1 (pt K v)
    have p := R.pair _ _ Pi τ _ P Pd ε (by omega) one_pos g gt (lp_good ψ v) ge gτ L
    rw [← R.iso _ _ (.refl _) _ τ (PrincipalSeriesSegments.sc_chr (x := pt K v) c).2.1 i, R.gl1 ω c] at p
    refine ⟨1, 0, one_ne_zero, .of_forall fun s => ?_⟩
    rw [zpow_zero, one_mul, one_mul]
    exact (congrArg₂ (· / ·) (p s).2.1 (p (1 - s)).1).trans (gam_unr u c U s)
end LocalCoefficients.SymplecticLocalCoefficients
end
end
