import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Defs
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.Main
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MaximalParabolic
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.QuotientIntegral
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GaloisTransport
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.PrincipalSeriesSegments
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso iso_of transf seg_iso seg_congr seg_self one_quo quo_congr)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle} {χ χ' : x.Kˣ →* ℂˣ}
theorem z98 : SegmentProductWhittakerType := fun x n β π ψ G s => by
  choose m σ k s using s
  have g := fun i => Lt.good_fin (s i).2.1
  have d : LocalHarmonicAnalysis.LinkedSegments.Dat β π _ := ⟨g, rfl⟩
  obtain ⟨l, l0, hl⟩ := d.gn G (List.forall_mem_ofFn_iff.2 fun i =>
    ⟨_, _, (s i).2.1, LocalHarmonicAnalysis.LinkedSegments.class_reindex _ (g i), LocalHarmonicAnalysis.DescendingProductExponents.qGen _ _ _ _ _ _ _ G (s i)⟩)
  exact ⟨l, l0, hl, fun l' h' => d.w1 G l l' hl h' l0⟩
theorem weilGroupTheorems_of_fact [h : Fact WeilGroupTheorems] : WeilGroupTheorems := h.out
variable [Fact WeilGroupTheorems]
theorem zelevinsky_parameter_character_eq (h : Continuous χ) (t g) : Z x (parameterOfQuasicharacter x χ) t g = chQ x χ g :=
  invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 ((weilGroupTheorems_of_fact.rc.ch1 x _).2 ⟨χ, h, rfl⟩)) t g
theorem par_mul (h : Continuous χ) (h' : Continuous χ') : tenP (parameterOfQuasicharacter x χ) (parameterOfQuasicharacter x χ') = parameterOfQuasicharacter x (χ * χ') :=
  Z_inj weil x (funext fun t => funext fun g => by
    rw [z_tenP weil, zelevinsky_parameter_character_eq h, zelevinsky_parameter_character_eq h', zelevinsky_parameter_character_eq (χ := χ * χ') (h.mul h')]
    by_cases hg : g ∈ x.W
    · simp [chQ, subgroupExtendByZero_of_mem₂ _ hg]
    · simp [chQ, subgroupExtendByZero_of_not_mem _ hg])
theorem par_inv (h : Continuous χ) : dualP (parameterOfQuasicharacter x χ) = parameterOfQuasicharacter x χ⁻¹ :=
  Z_inj weil x (funext fun t => funext fun g => by
    rw [Z_dual weil, zelevinsky_parameter_character_eq h, zelevinsky_parameter_character_eq (χ := χ⁻¹) h.inv]
    by_cases hg : g ∈ x.W
    · rw [chQ, chQ, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (inv_mem hg)]
      exact congrArg (fun u : ℂˣ => (u : ℂ)) ((congrArg χ (map_inv (weilReciprocityMap x) ⟨g, hg⟩)).trans (map_inv _ _))
    · rw [chQ, chQ, subgroupExtendByZero_of_not_mem _ hg, subgroupExtendByZero_of_not_mem _ (mt inv_mem_iff.1 hg)])
theorem parameter_normCharacter_eq (z) : parameterOfQuasicharacter x (E.om x z) = parameterOfCharacter x (nrm x.k x.P z * WeilDeligneTheory.triv x.W) := by
  rw [parameterOfQuasicharacter, ← one_mul (E.om x z), E.character_mul_normQuasicharacter weilGroupTheorems_of_fact.rc, chQ_one_eq_triv, mul_comm]
theorem par_tw (h : Continuous χ) (z) : parameterOfQuasicharacter x (χ * E.om x z) = twP z (parameterOfQuasicharacter x χ) := by
  rw [← par_mul h (E.continuous_normQuasicharacter z), parameter_normCharacter_eq, tenP_normCharacter_eq_twist]
theorem par_norm (h : Continuous χ) {a t} (e : parameterOfQuasicharacter x χ = {((a, 0), t)}) (z) : ‖(χ z : ℂ)‖ = ‖(z : x.K)‖ ^ t := by
  obtain ⟨w, rfl⟩ := weilGroupTheorems_of_fact.rc.surj x z
  obtain ⟨d, ρ, s, -, b, hρ⟩ := a.2
  have k : ∀ w : x.W, (ρ w).trace * nrm x.k x.P t w = χ (weilReciprocityMap x w) := fun w => by
    have := zelevinsky_parameter_character_eq h 1 w
    rw [e, ZelevinskyClassification.Z1 (c := (a, t)), symPowTrace_zero, mul_one, Pi.mul_apply, hρ, ch, chQ, subgroupExtendByZero_coe, subgroupExtendByZero_coe] at this
    exact this
  obtain rfl : d = 1 := by
    have := k 1
    simpa [nrm, deg_one weil] using this
  have : (ρ w).trace = (ρ w).det := by simp [trace]
  rw [← k, norm_mul, this, det_bdd b, one_mul, norm_nrm weil, SymplecticTransfer.norm_of_val _ (weilGroupTheorems_of_fact.rc.val x w), q_eq,
    ← Real.rpow_intCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
  simp
theorem exp_uniq {t u : ℝ} (h : ∀ z : x.Kˣ, ‖(z : x.K)‖ ^ t = ‖(z : x.K)‖ ^ u) : t = u := by
  have := h (unif x.v)⁻¹
  rw [Units.val_inv_eq_inv_val, norm_inv, norm_unif, inv_inv] at this
  have h1 : (1 : ℝ) < qv x.v := by rw [q_eq]; exact_mod_cast (weil.phi x).2.2.1
  exact le_antisymm ((Real.rpow_le_rpow_left_iff h1).1 this.le) ((Real.rpow_le_rpow_left_iff h1).1 this.ge)
theorem chr_pi (g) (y : ℂ) : (chr x χ).π g y = (χ (GeneralLinearGroup.det g) : ℂ) * y := rfl
theorem expo_chr_of_norm_eq_rpow {t : ℝ} (h : ∀ z, ‖(χ z : ℂ)‖ = ‖(z : x.K)‖ ^ t) : HasCentralExponent₄ (chr x χ) t := fun ω c z => by
  have : (χ _ : ℂ) * 1 = ω z * 1 := LinearMap.congr_fun (c z) (1 : ℂ)
  rw [mul_one, mul_one] at this
  rw [← this, h]; simp [GeneralLinearGroup.scalar]
theorem sc_chr (h : Continuous χ) : SC (chr x χ) :=
  ⟨one_pos, ZelevinskyClassification.good_charTwist good_triv h, fun c ⟨b, hb⟩ => absurd hb (by rw [Subsingleton.elim b c]; exact lt_irrefl _)⟩
theorem chr_tw (z) : IsIsomorphicRep ((chr x χ).tw z) (chr x (χ * E.om x z)) := ⟨.refl _ _, fun g (y : ℂ) => by
  show (‖g.val.det‖ : ℂ) ^ z * ((χ _ : ℂ) * y) = ((χ _ * E.om x z _ : ℂˣ) : ℂ) * y
  rw [Units.val_mul, om_eq_norm_cpow, GeneralLinearGroup.val_det_apply]; ring⟩
theorem dual_character_iso_character_inv : IsIsomorphicRep (du (chr x χ)) (chr x χ⁻¹) := ⟨.refl _ _, fun g (y : ℂ) => by
  show (χ (GeneralLinearGroup.det (Red.it g)) : ℂ) * y = (((χ (GeneralLinearGroup.det g))⁻¹ : ℂˣ) : ℂ) * y
  rw [← map_inv, ← map_inv]
  congr 3⟩
theorem seg_to {σ σ' : Rp (GLv (Fin m) x.v)} {ρ : Rp (GLv (Fin n) x.v)} (h : IsIsomorphicRep σ σ') (s : IsSeg σ k ρ) : IsSeg σ' k ρ :=
  seg_congr (.refl _) (tr (reidx_perm_iso _ _) (sy h)) (ZelevinskyClassification.Supercuspidal₂.iso s.1 h) s
theorem seg_th {σ : Rp (GLv (Fin m) x.v)} {ρ : Rp (GLv (Fin n) x.v)} (h : IsSeg σ k ρ) : IsSeg (du σ) k (th ρ) := by
  obtain ⟨s, g', β, π, d, f, q⟩ := h
  choose f hf using f
  obtain rfl := funext hf
  rw [← induced_twist_zero_eq] at q
  have q := quo_th q
  have : rπ (fun i => (reidx (f i) σ).tw (-rhoB β.r i)) = fun k => (rπ (fun i => reidx (f i) σ) k).tw (-rhoB β.r k) :=
    funext fun k => by
      have : - -rhoB β.r (Fin.revPerm.symm k) = -rhoB β.r k := by
        have : k.1 + 1 ≤ β.r := k.2
        simp only [rhoB, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev]
        rw [Nat.cast_sub this]; push_cast; ring
      rw [rπ, du_tw_eq_tw_neg, this]
      exact congrArg (Rp.mk _) (MonoidHom.ext fun g => congrArg
        (fun u => (‖u‖ : ℂ) ^ (-rhoB β.r k) • (rπ (fun i => reidx (f i) σ) k).π g) (det_reindexGL₂ _ g))
  rw [this, induced_twist_zero_eq] at q
  exact ⟨LocalHarmonicAnalysis.DescendingProductExponents.supercuspidal_dual s, good_reidx _ (good_dual₂ g'), rv β, _, d, fun i => ⟨(rf β i).trans (f _), rfl⟩, q⟩
def Sg (τ : Rp (GLv (Fin n) x.v)) (a : IrrF x × ℝ) : Prop :=
  ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ IsSeg (chr x χ) a.1.2 τ ∧ parameterOfQuasicharacter x χ = {((a.1.1, 0), a.2)}
variable {τ : Rp (GLv (Fin n) x.v)} {τ' : Rp (GLv (Fin m) x.v)} {a b : IrrF x × ℝ}
theorem Sg.good : Sg τ a → τ.Good := fun ⟨_, _, h, _⟩ => h.2.1
theorem Sg.pos : Sg τ a → 0 < n := fun ⟨_, _, h, _⟩ => LocalHarmonicAnalysis.DescendingProductExponents.seg_pos h
theorem Sg.iso (h : Sg τ a) (e) (i : IsIsomorphicRep (reidx e τ) τ') : Sg τ' a :=
  transf (fun _ ρ => Sg ρ a) (fun _ _ _ i ⟨χ, c, h, k⟩ => ⟨χ, c, seg_iso i h, k⟩) e i h
theorem Sg.gen (G : GoodPsi x ψ) : Sg τ a → Generic τ ψ := fun ⟨_, _, h, _⟩ =>
  gen_iff.2 (LocalHarmonicAnalysis.DescendingProductExponents.qGen _ _ _ _ _ _ _ G h)
theorem Sg.th : Sg τ a → Sg (th τ) ((locOf x).dual a.1, -a.2) := fun ⟨χ, c, h, e⟩ =>
  ⟨χ⁻¹, c.inv, seg_to dual_character_iso_character_inv (seg_th h), by rw [← par_inv c, e]; rfl⟩
theorem Sg.tw (z) : Sg τ a → Sg (τ.tw z) (tw1 z a) := fun ⟨χ, c, h, e⟩ =>
  ⟨χ * E.om x z, c.mul (E.continuous_normQuasicharacter z), seg_to (chr_tw z) (LocalHarmonicAnalysis.LinkedSegments.seg_tw h z), by rw [par_tw c, e]; rfl⟩
theorem segment_character_of_parameter_eq (c : Continuous χ) {a t} (e : parameterOfQuasicharacter x χ = {((a, 0), t)}) : Sg (chr x χ) ((a, 0), t) :=
  ⟨χ, c, seg_self (sc_chr c), e⟩
theorem Sg.one (h : Sg τ a) (e : a.1.2 = 0) : ∃ (h : n = 1) (χ : x.Kˣ →* ℂˣ), Continuous χ ∧ IsIsomorphicRep (h ▸ τ) (chr x χ) ∧ parameterOfQuasicharacter x χ = {a} := by
  obtain ⟨χ, c, h, k⟩ := h
  rw [e] at h
  obtain rfl : n = 1 := (LocalHarmonicAnalysis.DescendingProductExponents.seg_dual h).1
  exact ⟨rfl, χ, c, LocalHarmonicAnalysis.DescendingProductExponents.seg_uniq h (seg_self h.1), by rw [k, ← e]⟩
def IsStandardModuleQuotient (ρ : Rp (GLv (Fin n) x.v)) (φ : Par x) : Prop := ρ.Good ∧ ∃ (β : Blocks n) (a : Fin β.r → IrrF x × ℝ)
  (π : ∀ i, Rp (GLv (β.B i) x.v)), φ = ∑ i, {a i} ∧ (∀ i, Sg (reindexToFin (π i)) (a i)) ∧ (Antitone fun i => (a i).2) ∧
    Quo (ParabolicInducedSpace β π 0) ρ
theorem Sg.st (h : Sg τ a) : IsStandardModuleQuotient τ {a} := ⟨h.good, β1 h.pos, fun _ => a, _, (Fin.sum_univ_one fun _ => ({a} : Par x)).symm,
  fun i => h.iso ((Fintype.equivFin _).symm.trans (e1 h.pos i)) (sy (rx2 _ _ _ _)), fun _ _ _ => le_rfl, one_quo h.pos h.good⟩
theorem IsStandardModuleQuotient.th {φ} : IsStandardModuleQuotient τ φ → IsStandardModuleQuotient (th τ) (dualP φ) := fun ⟨g, β, a, π, e, s, o, q⟩ =>
  ⟨good_reidx _ (good_dual₂ g), rv β, fun k => ((locOf x).dual (a k.rev).1, -(a k.rev).2), rπ π, by
    refine Eq.trans ?_ (Equiv.sum_comp Fin.revPerm fun k => ({((locOf x).dual (a k).1, -(a k).2)} : Par x)).symm
    rw [e, AutomorphicComparison.sum_sing, AutomorphicComparison.sum_sing, SymmetricPowerDeduction.Loc.dualP, Multiset.map_map]; rfl,
  fun k => (s _).th.iso (((Fintype.equivFin _).symm.trans (rf β k)).trans (Fintype.equivFin _))
    (tr (iso_reidx_of_iso _ (rx2 (Fintype.equivFin _).symm _ (Fin.revPerm.trans (Fintype.equivFin _).symm) (du _)))
      (tr (rx2 _ _ ((Fintype.equivFin _).symm.trans (rf β k)) _) (sy (rx2 _ _ _ _)))),
  fun i j hij => neg_le_neg (o (Fin.rev_le_rev.2 hij)), quo_th q⟩
theorem st_of {φ} : CharStd x τ φ → IsStandardModuleQuotient τ φ := fun ⟨g, β, Δ, χ, k, t, o, h, q, e⟩ => by
  choose a u p using fun i => ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact (h i).1
  obtain rfl : u = t := funext fun i => exp_uniq fun z => (par_norm (h i).1 (p i) z).symm.trans ((h i).2.1 z)
  exact ⟨g, β, fun i => ((a i, k i), u i), Δ, by simp only [e, spQ, p]; rfl, fun i => ⟨_, (h i).1, (h i).2.2, p i⟩, o, q⟩
end LocalCoefficients.PrincipalSeriesSegments
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.PrincipalSeriesSegments
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso iso_of transf seg_iso seg_congr seg_self one_quo quo_congr)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle} {χ χ' : x.Kˣ →* ℂˣ}
variable [Fact WeilGroupTheorems] {τ ρ : Rp (GLv (Fin n) x.v)} {τ' ρ' : Rp (GLv (Fin m) x.v)} {a b : IrrF x × ℝ} {φ φ' : Par x}
section
variable (gp : GoodPsi x ψ)
include gp
theorem eqv {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {a : Fin β.r → IrrF x × ℝ} (h : ∀ i, Sg (reindexToFin (π i)) (a i))
    (g : Rp.Good ρ) (q : Quo (ParabolicInducedSpace β π 0) ρ) (w : Generic ρ ψ) : Eqv ψ (parabolicProduct β π) ρ :=
  have s : AreSegments β π := fun i => let ⟨_, _, s, _⟩ := h i; ⟨_, _, _, s⟩
  ⟨whittakerModel_induced_eq_of_quotient q w (z98 x n β π ψ gp s), whittakerModel_induced_eq_of_quotient q (gen_inv' w) (z98 x n β π _ (goodPsi_inv gp) s),
    sgn_quo (fun i => Lt.good_fin (h i).good) g q⟩
theorem ex1 (h : Sg τ a) (h' : Sg τ' b) : ∃ P Pd ε, HasPairLAndEpsilonFactors τ τ' ψ P Pd ε :=
  LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x n m τ τ' ψ h.pos h'.pos h.good h'.good gp (h.gen gp) (h'.gen gp)
variable (T : Tate11)
include T
theorem lFactor_segment_eq_parameterLFactorInv_of_zero (h : Sg τ a) (h' : Sg τ' b) (e : a.2 = 0) (e' : b.2 = 0) {P} (l : LF τ τ' ψ P) (s) :
    evq x.v P s = ParameterLFactorInv (tenP (l := locOf x) {a} {b}) s := by
  obtain ⟨⟨a, k⟩, t⟩ := a
  obtain ⟨⟨b, k'⟩, t'⟩ := b
  obtain ⟨χ, c, h, p⟩ := h
  obtain ⟨χ', c', h', p'⟩ := h'
  obtain ⟨Q, _, _, h0⟩ := ex1 gp (segment_character_of_parameter_eq c p) (segment_character_of_parameter_eq c' p')
  rw [LocalHarmonicAnalysis.j82 x _ _ _ _ _ _ _ _ _ _ ψ P Q gp h h' (expo_chr_of_norm_eq_rpow (e ▸ par_norm c p)) (expo_chr_of_norm_eq_rpow (e' ▸ par_norm c' p')) l (lFactor_and_dual_lFactor_of_le h0).1 s,
    L_seg]
  refine Finset.prod_congr rfl fun u _ => ?_
  rw [(T x χ χ' _ _ ψ c c' RIso.refl RIso.refl gp).1 Q (lFactor_and_dual_lFactor_of_le h0).1, ← par_mul c c', p, p']
theorem lFactor_segment_eq_parameterLFactorInv (h : Sg τ a) (h' : Sg τ' b) {P} (l : LF τ τ' ψ P) (s) :
    evq x.v P s = ParameterLFactorInv (tenP (l := locOf x) {a} {b}) s := by
  have := lFactor_segment_eq_parameterLFactorInv_of_zero gp T (h.tw (-a.2 : ℝ)) (h'.tw (-b.2 : ℝ)) (by simp [tw1]) (by simp [tw1]) (lFactor_twist _ _ l) (s + a.2 + b.2)
  rw [evalQPowNeg_shift] at this
  convert this using 1
  · congr 1; push_cast; ring
  · simp only [tw1, Complex.ofReal_im, Complex.ofReal_re, twistIrr_zero, tenP, ParameterLFactorInv, Multiset.singleton_bind, Multiset.map_map, Function.comp]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun c _ => ?_)
    congr 1; push_cast; ring
theorem L_all (hn : 0 < n) (hm : 0 < m) (S : IsStandardModuleQuotient ρ φ) (S' : IsStandardModuleQuotient ρ' φ') (w : Generic ρ ψ) (w' : Generic ρ' ψ) {P}
    (h : LF ρ ρ' ψ P) (s) : evq x.v P s = ParameterLFactorInv (tenP φ φ') s := by
  obtain ⟨g, β, a, π, e, k, o, q⟩ := S
  obtain ⟨g', β', a', π', e', k', o', q'⟩ := S'
  choose Q Qd η hQ using fun i j => ex1 gp (k i) (k' j)
  have lt : ∀ {n} {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {a : Fin β.r → IrrF x × ℝ}, (∀ i, Sg (reindexToFin (π i)) (a i)) →
      (Antitone fun i => (a i).2) → IsLanglandsType β π := fun k o =>
    ⟨_, o, fun i => let ⟨_, c, s, p⟩ := k i; ⟨_, _, _, s, expo_chr_of_norm_eq_rpow (par_norm c p)⟩⟩
  rw [LocalHarmonicAnalysis.j94 x n m β β' π π' ψ P Q hn hm gp (lt k o) (lt k' o')
    (((eqv gp k g q w).le (eqv gp k' g' q' w')).2 h) fun i j => (lFactor_and_dual_lFactor_of_le (hQ i j)).1, e, e', tenP_sum_left₂]
  simp only [tensorParameter_sum, parameterLFactorInv_sum₂, evq, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => lFactor_segment_eq_parameterLFactorInv gp T (k i) (k' j) (lFactor_and_dual_lFactor_of_le (hQ i j)).1 s
theorem L_two (hn : 0 < n) (hm : 0 < m) (S : IsStandardModuleQuotient ρ φ) (S' : IsStandardModuleQuotient ρ' φ') (w : Generic ρ ψ) (w' : Generic ρ' ψ) {P Pd ε}
    (h : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : evq x.v P = ParameterLFactorInv (tenP φ φ') ∧ evq x.v Pd = ParameterLFactorInv (dualP (tenP φ φ')) :=
  ⟨funext (L_all gp T hn hm S S' w w' (lFactor_and_dual_lFactor_of_le h).1), funext fun s => by
    rw [(weilGroupTheorems_of_fact.laws x).dual_tensorParameter]
    exact L_all (goodPsi_inv gp) T hn hm S.th S'.th (gen_th w) (gen_th w') (lFactor_and_dual_lFactor_of_le h).2 s⟩
end
def HasSegmentDecomposition (ρ : Rp (GLv (Fin n) x.v)) (φ : Par x) (p : IrrF x × ℝ → Prop) : Prop :=
  ∃ (β : Blocks n) (a : Fin β.r → IrrF x × ℝ) (π : ∀ i, Rp (GLv (β.B i) x.v)), sup φ = sup (∑ i, ({a i} : Par x)) ∧
    (∀ i, Sg (reindexToFin (π i)) (a i)) ∧ (∀ i, p (a i)) ∧ Quo (ParabolicInducedSpace β π 0) ρ
def EpsilonMatchesTensorParameter (ψ : AddChar x.K Circle) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) (φ φ' : Par x) : Prop :=
  ∀ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ε = epsPsi x ψ (tenP φ φ')
theorem hasSegmentDecomposition_true : IsStandardModuleQuotient ρ φ → HasSegmentDecomposition ρ φ fun _ => True :=
  fun ⟨_, β, a, π, e, k, _, q⟩ => ⟨β, a, π, by rw [e], k, fun _ => trivial, q⟩
theorem hasSegmentDecomposition_singleton (h : Sg ρ a) : HasSegmentDecomposition ρ {a} fun a => a.1.2 = 0 := by
  obtain ⟨⟨a, j⟩, t⟩ := a
  obtain ⟨χ, c, ⟨s, -, β, π, hr, f, q⟩, e1⟩ := h
  replace hr : β.r = j + 1 := hr
  refine ⟨β, fun i => ((a, 0), t - ((j : ℝ) / 2 - i)), fun i => (π i).tw (-rhoB β.r i), ?_, fun i => ?_,
    fun _ => rfl, by rw [induced_twist_zero_eq]; exact q⟩
  · rw [(weilGroupTheorems_of_fact.laws x).sup_of_len (φ := ∑ i, _) fun b hb => by obtain ⟨i, rfl⟩ := AutomorphicComparison.mem_sum_sing.1 hb; rfl,
      Fin.sum_univ_eq_sum_range (fun i : ℕ => ({((a, 0), t - ((j : ℝ) / 2 - i))} : Par x)), hr, ← Finset.sum_range_reflect]
    refine (Multiset.singleton_bind _ _).trans ((Multiset.bind_singleton _ _).symm.trans
      (Finset.sum_congr (s₁ := Finset.range (j + 1)) rfl fun i hi => ?_))
    have : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
    simp [locOf, this]; ring
  · have : -rhoB β.r i = ((-((j : ℝ) / 2 - i) : ℝ) : ℂ) := by simp [rhoB, hr]
    obtain ⟨f, hf⟩ := f i
    have k := (segment_character_of_parameter_eq c e1).tw (-rhoB β.r i)
    rw [show tw1 (-rhoB β.r i) ((a, 0), t) = ((a, 0), t - ((j : ℝ) / 2 - i)) by
      rw [this, tw1, Complex.ofReal_im, Complex.ofReal_re, twistIrr_zero]; rfl] at k
    beta_reduce
    rw [hf]
    exact k.iso ((Fintype.equivFin _).symm.trans f) (tr (sy (rx2 f _ _ _)) (iso_reidx_of_iso _ (reidx_twist_iso _ _ _)))
variable (D : DeligneEpsilonExistsUnique₂) (gp : GoodPsi x ψ) (T : Tate11) (hn : 0 < n) (hm : 0 < m) (S : IsStandardModuleQuotient ρ φ) (S' : IsStandardModuleQuotient ρ' φ')
  (w : Generic ρ ψ) (w' : Generic ρ' ψ)
include D gp T hn hm S S' w w'
theorem e_cont {P Pd ε} (h : HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε) : Continuous ε := by
  obtain ⟨c, f, e⟩ := LocalHarmonicAnalysis.j27 x n m ρ ρ' ψ P Pd ε hn hm S.1 S'.1 gp w w' h
  rw [funext e]
  exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast (residueCard_pos₃ _).ne')))
theorem step1 {p} (d : HasSegmentDecomposition ρ φ p) (H : ∀ (N : ℕ) (τ : Rp (GLv (Fin N) x.v)) a, Sg τ a → p a → EpsilonMatchesTensorParameter ψ τ ρ' {a} φ') :
    EpsilonMatchesTensorParameter ψ ρ ρ' φ φ' := fun P Pd ε h => by
  obtain ⟨β, a, π, e, k, hp, q⟩ := d
  choose Q Qd η hQ using fun i => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x _ m _ ρ' ψ (k i).pos hm (k i).good S'.1 gp ((k i).gen gp) w'
  have := (LocalHarmonicAnalysis.j31 x n m β π ρ' ψ P Pd ε Q Qd η hn hm gp (fun i => ⟨Lt.good_fin (k i).good, (k i).gen gp⟩) S'.1 w').1
    (((eqv gp k S.1 q w).le Eqv.rfl).1 h) hQ
  have l := fun i => L_two gp T (k i).pos hm (k i).st S' ((k i).gen gp) w' (hQ i)
  have l0 := L_two gp T hn hm S S' w w' h
  refine alg weilGroupTheorems_of_fact D gp (e_cont D gp T hn hm S S' w w' h) (Ψ := fun i => tenP {a i} φ')
    (by simp only [← tenP_sum_left₂, (weilGroupTheorems_of_fact.laws x).supTensor, e]) fun s => ?_
  simpa only [l0.1, l0.2, (l _).1, (l _).2, fun i => H _ _ _ (k i) (hp i) _ _ _ (hQ i)] using this s
theorem step2 {p} (d : HasSegmentDecomposition ρ' φ' p) (H : ∀ (N : ℕ) (τ : Rp (GLv (Fin N) x.v)) a, Sg τ a → p a → EpsilonMatchesTensorParameter ψ ρ τ φ {a}) :
    EpsilonMatchesTensorParameter ψ ρ ρ' φ φ' := fun P Pd ε h => by
  obtain ⟨β, a, π, e, k, hp, q⟩ := d
  choose Q Qd η hQ using fun i => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x n _ ρ _ ψ hn (k i).pos S.1 (k i).good gp w ((k i).gen gp)
  have := (LocalHarmonicAnalysis.j31 x m n β π ρ ψ P Pd ε Q Qd η hm hn gp (fun i => ⟨Lt.good_fin (k i).good, (k i).gen gp⟩) S.1 w).2
    ((Eqv.rfl.le (eqv gp k S'.1 q w')).1 h) hQ
  have l := fun i => L_two gp T hn (k i).pos S (k i).st w ((k i).gen gp) (hQ i)
  have l0 := L_two gp T hn hm S S' w w' h
  refine alg weilGroupTheorems_of_fact D gp (e_cont D gp T hn hm S S' w w' h) (Ψ := fun i => tenP φ {a i})
    (by simp only [← tensorParameter_sum, (weilGroupTheorems_of_fact.laws x).supTensor, e]) fun s => ?_
  simpa only [l0.1, l0.2, (l _).1, (l _).2, fun i => H _ _ _ (k i) (hp i) _ _ _ (hQ i)] using this s
theorem E_all : EpsilonMatchesTensorParameter ψ ρ ρ' φ φ' := by
  refine step2 D gp T hn hm S S' w w' (hasSegmentDecomposition_true S') fun _ τ _ a _ =>
    step2 D gp T hn a.pos S a.st w (a.gen gp) (hasSegmentDecomposition_singleton a) fun _ τ' u a' hu => ?_
  refine step1 D gp T hn a'.pos S a'.st w (a'.gen gp) (hasSegmentDecomposition_true S) fun _ τ _ a _ =>
    step1 D gp T a.pos a'.pos a.st a'.st (a.gen gp) (a'.gen gp) (hasSegmentDecomposition_singleton a) fun _ τ _ a hv P Pd ε h => funext fun s => ?_
  obtain ⟨rfl, χ, c, i, p⟩ := a.one hv
  obtain ⟨rfl, χ', c', i', p'⟩ := a'.one hu
  rw [← p, ← p', par_mul c c']
  exact ((T x χ χ' _ _ ψ c c' i i' gp).2 P Pd ε h s).2.2
end LocalCoefficients.PrincipalSeriesSegments
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.PrincipalSeriesSegments
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso iso_of transf seg_iso seg_congr seg_self one_quo quo_congr)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle} {χ χ' : x.Kˣ →* ℂˣ}
variable [Fact WeilGroupTheorems] {τ ρ : Rp (GLv (Fin n) x.v)} {τ' ρ' : Rp (GLv (Fin m) x.v)} {a b : IrrF x × ℝ} {φ φ' : Par x}
theorem pair (D : DeligneEpsilonExistsUnique₂) (T : Tate11) : PsPair := fun x n m ρ ρ' φ φ' ψ P Pd ε hn hm S S' gp w w' h s =>
  have l := L_two gp T hn hm (st_of S) (st_of S') w w' h
  ⟨congrFun l.1 s, congrFun l.2 s, congrFun (E_all D gp T hn hm (st_of S) (st_of S') w w' _ _ _ h) s⟩
theorem rec_reindex_eq {r : RecFun x} (R : IsRec x r) (e : ι' ≃ ι) {ρ : Rp (GLv ι x.v)} (h : ρ.Good) : r ι' (reidx e ρ) = r ι ρ :=
  (R.iso ι ι' e ρ _ h RIso.refl).symm
theorem Sg.rc {r : RecFun x} (R : IsRec x r) (h : Sg τ a) : r _ τ = {a} := by
  have n0 := h.pos
  obtain ⟨χ, c, ⟨s, g, β, π, d, f, q⟩, p⟩ := h
  rw [R.seg n β π _ _ τ n0 (fun i => by
    obtain ⟨f, hf⟩ := f i; rw [hf]; exact ⟨good_reidx _ s.2.1, (rec_reindex_eq R _ s.2.1).trans ((R.gl1 χ c).trans p)⟩) g q, d]; rfl
theorem psRec : PsRec := fun x r R n ρ φ S => by
  obtain ⟨g, β, a, π, rfl, s, o, q⟩ := st_of S
  exact R.lang n β π a ρ (fun i => have g := Lt.good_fin (s i).good
    ⟨g, (rec_reindex_eq R _ g).symm.trans ((s i).rc R)⟩) (noPrec o) g q
theorem ex_exp (c : Continuous χ) : ∃ t : ℝ, ∀ z, ‖(χ z : ℂ)‖ = ‖(z : x.K)‖ ^ t :=
  let ⟨_, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c; ⟨t, par_norm c p⟩
theorem isSeg_of_iso_reindex {σ : Rp (GLv (Fin k) x.v)} {j} (h : IsSeg σ j τ) (e) (i : IsIsomorphicRep (reidx e τ) τ') : IsSeg σ j τ' :=
  transf (fun _ ρ => IsSeg σ j ρ) (fun _ _ _ => seg_iso) e i h
theorem std_seg (c : Continuous χ) (h : IsSeg (chr x χ) k ρ) : CharStd x ρ (spQ x χ k) :=
  let ⟨t, e⟩ := ex_exp c
  have n0 := LocalHarmonicAnalysis.DescendingProductExponents.seg_pos h
  ⟨h.2.1, β1 n0, _, fun _ => χ, fun _ => k, fun _ => t, fun _ _ _ => le_rfl, fun i =>
    ⟨c, e, isSeg_of_iso_reindex h ((Fintype.equivFin _).symm.trans (e1 n0 i)) (sy (rx2 _ _ _ _))⟩, one_quo n0 h.2.1,
    (Fin.sum_univ_one fun _ => spQ x χ k).symm⟩
theorem specialParameter_zero (c : Continuous χ) : spQ x χ 0 = parameterOfQuasicharacter x χ := by
  obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c
  rw [spQ, p]; rfl
theorem seg_chr {ρ : Rp (GLv (Fin 1) x.v)} (c : Continuous χ) (i : IsIsomorphicRep ρ (chr x χ)) : IsSeg (chr x χ) 0 ρ :=
  seg_iso (sy i) (seg_self (sc_chr c))
theorem seg_blk (c : Continuous χ) (h : Fintype.card ι = 1) :
    IsSeg (chr x χ) 0 (reindexToFin (twC (triv (GLv ι x.v)) (χ.comp GeneralLinearGroup.det))) :=
  isSeg_of_iso_reindex (seg_self (sc_chr c)) ((Fintype.equivFin _).symm.trans (Fintype.equivFinOfCardEq h))
    (tr (ZelevinskyClassification.reidx_charTwist_iso _ _ _) (sy (ZelevinskyClassification.reidx_charTwist_iso _ _ _)))
theorem tenP_spQ_clebschGordan (c : Continuous χ) (c' : Continuous χ') (k k' : ℕ) : tenP (spQ x χ k) (spQ x χ' k') =
    ∑ i ∈ Finset.range (min k k' + 1), spQ x (χ * χ') (k + k' - 2 * i) := by
  obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c
  obtain ⟨b, u, q⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c'
  obtain ⟨d, v, r⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact (χ := χ * χ') (c.mul c')
  have e := par_mul c c'
  rw [p, q, r] at e
  simp only [spQ, p, q, r, tenP, Multiset.map_singleton, Multiset.singleton_bind, locOf, min_self, zero_add,
    Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero] at e ⊢
  generalize boundedConstituents x.k x.P _ = M at e ⊢
  have e' : M.map (fun c => ((c, 0), t + u)) = {((d, 0), v)} := by
    rw [← e, Multiset.map_bind, ← Multiset.bind_singleton]; simp
  obtain ⟨y, rfl, hy⟩ := Multiset.map_eq_singleton.1 e'
  obtain ⟨h1, rfl⟩ := Prod.ext_iff.1 hy
  obtain rfl : y = d := congrArg Prod.fst h1
  rw [Multiset.singleton_bind, Finset.sum_range_succ_comm, Multiset.map_cons, Multiset.map_map, ← Multiset.bind_singleton]; rfl
theorem dual_specialParameter (c : Continuous χ) (k) : dualP (spQ x χ k) = spQ x χ⁻¹ k := by
  obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c
  rw [spQ, spQ, ← par_inv c, p]; rfl
theorem par_val (c : Continuous χ) {a t} (p : parameterOfQuasicharacter x χ = {((a, 0), t)}) (w : x.W) :
    a.1 w * nrm x.k x.P t w = χ (weilReciprocityMap x w) := by
  have := zelevinsky_parameter_character_eq c 1 w
  rwa [p, ZelevinskyClassification.Z1 (c := (a, t)), symPowTrace_zero, mul_one, Pi.mul_apply, chQ, subgroupExtendByZero_coe] at this
theorem norm_rec (w : x.W) : ‖(weilReciprocityMap x w : x.K)‖ = (x.q : ℝ) ^ deg x.k x.P w := by
  rw [SymplecticTransfer.norm_of_val _ (weilGroupTheorems_of_fact.rc.val x w), q_eq]
theorem unr_iff (c : Continuous χ) {a t} (p : parameterOfQuasicharacter x χ = {((a, 0), t)}) : IsUnramifiedIrreducible a ↔ IsUnramifiedQuasiCharacter x χ := by
  have h1 : (1 : ℝ) < x.q := by exact_mod_cast (weil.phi x).2.2.1
  refine ⟨fun h u hu => ?_, fun h g hg => ?_⟩
  · obtain ⟨w, rfl⟩ := weilGroupTheorems_of_fact.rc.surj x u
    have hw := (mem_localInertiaGroup_iff_deg_eq_zero weil w.2).2 (zpow_right_injective₀ (by linarith) h1.ne' (((norm_rec w).symm.trans hu).trans (zpow_zero _).symm))
    have := par_val c p w
    rw [h _ hw, nrm_I weil x _ hw, one_mul] at this
    exact Units.ext this.symm
  · lift g to x.W using (weil.le x).1 hg
    have := par_val c p g
    rwa [h _ (by rw [norm_rec, (mem_localInertiaGroup_iff_deg_eq_zero weil g.2).1 hg, zpow_zero]), nrm_I weil x _ hg, mul_one] at this
theorem val_unif (c : Continuous χ) {a t} (p : parameterOfQuasicharacter x χ = {((a, 0), t)}) (u : IsUnramifiedQuasiCharacter x χ) (z : ℂ) :
    a.1 (Phi x.k x.P) * (x.q : ℂ) ^ (-(z + t)) = χ (unif x.v) * (qv x.v : ℂ) ^ (-z) := by
  have := par_val c p ⟨_, (weil.phi x).1⟩
  have e := u (weilReciprocityMap x ⟨_, (weil.phi x).1⟩ * (unif x.v)⁻¹) (by
    rw [Units.val_mul, norm_mul, norm_rec, Units.val_inv_eq_inv_val, norm_inv, norm_unif, inv_inv, q_eq, (weil.phi x).2.1]
    rw [_root_.zpow_neg_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 (q_ne weil x))))
  rw [map_mul, map_inv, mul_inv_eq_one] at e
  rw [← e, ← this, P.nrm_Phi, q_eq, neg_add, Complex.cpow_add _ _ (q_ne weil x)]; push_cast; ring
theorem parameterLFactorInv_specialParameter (c : Continuous χ) (k s) : ParameterLFactorInv (spQ x χ k) s = InverseTateLFactor x χ (s + k / 2) := by
  obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c
  rw [spQ, p, InverseTateLFactor]
  simp only [ParameterLFactorInv, Multiset.map_singleton, Multiset.prod_singleton, locOf]
  rw [unr_iff c p]
  split_ifs with h
  · rw [← val_unif c p h]; congr 3; ring
  · rfl
theorem epsilon_specialParameter (D : DeligneEpsilonExistsUnique₂) (gp : GoodPsi x ψ) (c : Continuous χ) (k s) : epsPsi x ψ (spQ x χ k) s =
    (∏ i ∈ Finset.range (k + 1), epsPsi x ψ (parameterOfQuasicharacter x χ) (s + k / 2 - i)) * specialFrobeniusDet x χ k s := by
  obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c
  rw [spQ, p, specialFrobeniusDet]
  simp only [epsPsi, Multiset.map_singleton, Multiset.prod_singleton]
  rw [indecomposableEpsilon, unr_iff c p, E.e_seg D psi' gp (E.ch_of_irreducible a)]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [E.indecomposableEpsilon_eq, seg, Finset.range_zero, Finset.prod_empty, mul_one, zero_add, Finset.range_one, Finset.sum_singleton]
    congr 3; push_cast; ring
  · split_ifs with h
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [← val_unif c p h]; congr 3; ring
    · rfl
theorem st_seg {z : ℂ} (hn : 0 < n) (g : ρ.Good)
    (q : Quo (ParabolicInducedSpace (borel n) (fun _ => AutomorphicRepresentationsGL.triv _) fun i : Fin n => z - rhoB n i) ρ) : IsSeg (chr x (E.om x z)) (n - 1) ρ := by
  have e : ParabolicInducedSpace (borel n) (fun _ => (AutomorphicRepresentationsGL.triv _).tw z) (fun i => -rhoB n i) =
      ParabolicInducedSpace (v := x.v) (borel n) (fun _ => AutomorphicRepresentationsGL.triv _) fun i : Fin n => z - rhoB n i :=
    (ind_tw (β := borel n) (π := fun _ => AutomorphicRepresentationsGL.triv _) (z := fun _ => z) _).trans (congrArg _ (funext fun i => (sub_eq_add_neg _ _).symm))
  rw [← e] at q
  exact ⟨sc_chr (E.continuous_normQuasicharacter z), g, borel n, fun i => reidx (Fintype.equivFinOfCardEq (card_borel i)) _, (Nat.sub_add_cancel hn).symm,
    fun i => ⟨_, rfl⟩, quo_congr (fun i => by rw [tw_eq]; exact sy (ZelevinskyClassification.reidx_charTwist_iso _ _ _)) q⟩
end LocalCoefficients.PrincipalSeriesSegments
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.PrincipalSeriesSegments
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso iso_of transf seg_iso seg_congr seg_self one_quo quo_congr)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle} {χ χ' : x.Kˣ →* ℂˣ}
variable [Fact WeilGroupTheorems] {τ ρ : Rp (GLv (Fin n) x.v)} {τ' ρ' : Rp (GLv (Fin m) x.v)} {a b : IrrF x × ℝ} {φ φ' : Par x}
theorem gen_seg (gp : GoodPsi x ψ) {σ : Rp (GLv (Fin m) x.v)} (h : IsSeg σ k ρ) : Generic ρ ψ :=
  gen_iff.2 (LocalHarmonicAnalysis.DescendingProductExponents.qGen _ _ _ _ _ _ _ gp h)
theorem L_q (c : Continuous χ) (s) : ParameterLFactorInv (parameterOfQuasicharacter x χ) s = InverseTateLFactor x χ s := by
  rw [← specialParameter_zero c, parameterLFactorInv_specialParameter c]; simp
theorem L_sum {α} (S : Finset α) (f : α → Par x) (s) : ParameterLFactorInv (∑ a ∈ S, f a) s = ∏ a ∈ S, ParameterLFactorInv (f a) s := by
  classical induction S using Finset.induction_on with
  | empty => simp [ParameterLFactorInv]
  | insert a S h ih => rw [Finset.sum_insert h, Finset.prod_insert h, parameterLFactorInv_add, ih]
theorem dual_sum {α : Type} (S : Finset α) (f : α → Par x) : dualP (∑ a ∈ S, f a) = ∑ a ∈ S, dualP (f a) :=
  P.multiset_map_finset_sum₂₅ S f _
theorem std_ps {χ : Fin n → x.Kˣ →* ℂˣ} {t : Fin n → ℝ} (c : ∀ i, Continuous (χ i)) (o : Antitone t)
    (e : ∀ i z, ‖(χ i z : ℂ)‖ = ‖(z : x.K)‖ ^ t i) (g : ρ.Good) (q : Quo (ParabolicInducedSpace (borel n) (borelBlockCharacter x χ) 0) ρ) :
    CharStd x ρ (∑ i, parameterOfQuasicharacter x (χ i)) :=
  ⟨g, borel n, _, χ, fun _ => 0, t, o, fun i => ⟨c i, e i, seg_blk (c i) (card_borel i)⟩, q,
    Finset.sum_congr rfl fun i _ => (specialParameter_zero (c i)).symm⟩
variable (D : DeligneEpsilonExistsUnique₂) (T : Tate11)
include D T
theorem psChar : PsChar := fun x n χ χ' t ρ ρ' ψ P Pd ε hn c c' o e g q i gp w h s => by
  have := pair D T x n 1 ρ ρ' _ _ ψ P Pd ε hn one_pos (std_ps c o e g q) (std_seg c' (seg_chr c' i)) gp w
    (gen_seg gp (seg_chr c' i)) h s
  have k : ∀ i, Continuous (χ i * χ') := fun i => (c i).mul c'
  simp only [specialParameter_zero c', tenP_sum_left₂, fun i => par_mul (c i) c', dual_sum, L_sum, eps_sum, fun i => par_inv (k i),
    fun i => L_q (k i), fun i => L_q (χ := (χ i * χ')⁻¹) (k i).inv] at this
  exact this
theorem stSt : StSt := fun x n m k k' χ χ' ρ ρ' ψ P Pd ε c c' a a' gp h => by
  have := pair D T x n m ρ ρ' _ _ ψ P Pd ε (LocalHarmonicAnalysis.DescendingProductExponents.seg_pos a) (LocalHarmonicAnalysis.DescendingProductExponents.seg_pos a') (std_seg c a) (std_seg c' a') gp
    (gen_seg gp a) (gen_seg gp a') h
  rw [tenP_spQ_clebschGordan c c'] at this
  have k : Continuous (χ * χ') := c.mul c'
  refine ⟨this, fun s => ?_⟩
  have := this s
  simp only [dual_sum, L_sum, dual_specialParameter k, parameterLFactorInv_specialParameter k, parameterLFactorInv_specialParameter (χ := (χ * χ')⁻¹) k.inv] at this
  exact ⟨this.1, this.2.1⟩
theorem stChar : StChar := fun x n k χ χ' ρ ρ' ψ P Pd ε c c' a i gp h s => by
  obtain ⟨l, l'⟩ := stSt D T x n 1 k 0 χ χ' ρ ρ' ψ P Pd ε c c' a (seg_chr c' i) gp h
  have e := (l s).2.2
  have l' := l' s
  simp only [Nat.zero_le, min_eq_right, zero_add, Finset.range_one, Finset.sum_singleton, Finset.prod_singleton, add_zero, mul_zero,
    Nat.sub_zero] at e l'
  exact ⟨l'.1, l'.2, e.trans (epsilon_specialParameter D gp (χ := χ * χ') (c.mul c') k s)⟩
omit D T
theorem unramified_normCharacter_mul_iff (z) : IsUnramifiedQuasiCharacter x (E.om x z * χ) ↔ IsUnramifiedQuasiCharacter x χ := forall₂_congr fun u hu => by
  rw [MonoidHom.mul_apply, show E.om x z u = 1 from Units.ext (by rw [om_eq_norm_cpow, hu]; simp), one_mul]
theorem normCharacter_mul_apply_uniformizer (z s) : ((E.om x z * χ) (unif x.v) : ℂ) * (qv x.v : ℂ) ^ (-s) = χ (unif x.v) * (qv x.v : ℂ) ^ (-(s + z)) := by
  rw [MonoidHom.mul_apply, Units.val_mul, om_eq_norm_cpow, norm_unif, ← _root_.zpow_neg_one, zpow_cpow (residueCard_pos₃ _), neg_add,
    Complex.cpow_add _ _ q0]
  simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_mul, one_mul]; ring
theorem inverseTateLFactor_normCharacter_mul (z s) : InverseTateLFactor x (E.om x z * χ) s = InverseTateLFactor x χ (s + z) := by rw [InverseTateLFactor, InverseTateLFactor, unramified_normCharacter_mul_iff, normCharacter_mul_apply_uniformizer]
theorem frobeniusDet_normCharacter_mul (z s) : specialFrobeniusDet x (E.om x z * χ) k s = specialFrobeniusDet x χ k (s + z) := by
  rw [specialFrobeniusDet, specialFrobeniusDet, unramified_normCharacter_mul_iff]
  simp only [normCharacter_mul_apply_uniformizer]
  congr 2; funext i; congr 4; ring
theorem epsilon_normCharacter_mul (c : Continuous χ) (z s) : epsPsi x ψ (parameterOfQuasicharacter x (E.om x z * χ)) s = epsPsi x ψ (parameterOfQuasicharacter x χ) (s + z) := by
  obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c
  rw [show E.om x z * χ = χ * E.om x z from MonoidHom.ext fun _ => mul_comm _ _, par_tw c, p, twistParameter_singleton]
  simp only [epsPsi, Multiset.map_singleton, Multiset.prod_singleton, tw1, twI, E.indecomposableEpsilon_eq, seg, Finset.range_zero, Finset.prod_empty,
    mul_one, zero_add, Finset.range_one, Finset.sum_singleton, mul_assoc, ← nrm_add weil]
  congr 3
  conv_rhs => rw [← Complex.re_add_im z]
  push_cast; ring
theorem inv_normCharacter_mul (z) : (E.om x z * χ)⁻¹ = E.om x (-z) * χ⁻¹ := by
  ext a
  simp only [MonoidHom.inv_apply, MonoidHom.mul_apply, Units.val_inv_eq_inv_val, Units.val_mul, om_eq_norm_cpow, Complex.cpow_neg, mul_inv]
theorem isStChar (D : DeligneEpsilonExistsUnique₂) (T : Tate11) : IsStChar := fun x n ρ hn ⟨g, z, q⟩ => ⟨z, q, fun χ' ρ' ψ P Pd ε c i gp h s => by
  have := stChar D T x n _ _ χ' ρ ρ' ψ P Pd ε (E.continuous_normQuasicharacter z) c (st_seg hn g q) i gp h s
  simp only [inv_normCharacter_mul, inverseTateLFactor_normCharacter_mul, frobeniusDet_normCharacter_mul, epsilon_normCharacter_mul c, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one] at this
  refine ⟨this.1.trans (by congr 1; ring), this.2.1.trans (by congr 1; ring), this.2.2.trans ?_⟩
  congr 2; funext i; congr 1; ring⟩
end LocalCoefficients.PrincipalSeriesSegments
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.PrincipalSeriesSegments
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso iso_of transf seg_iso seg_congr seg_self one_quo quo_congr)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle} {χ χ' : x.Kˣ →* ℂˣ}
open LocalHarmonicAnalysis.LinkedSegments (cl cl_eq class_reindex cl_eq_of_rIso Cl Dat supp pts dm dm_class_eq_card iso_of_class_eq₂)
variable [Fact WeilGroupTheorems] {ρ : Rp (GLv (Fin n) x.v)} {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)}
theorem unl {Δ : Fin β.r → AutomorphicRepresentationsGL.Sg x.v} (q : IsSegmentQuotientFamily β π Δ) (u : ∀ i j, ¬ (Δ i).Linked (Δ j)) {χ : Fin β.r → x.Kˣ →* ℂˣ}
    (c : ∀ i, Continuous (χ i)) (h : ∀ i, IsSeg (chr x (χ i)) (Δ i).k (reindexToFin (π i))) (g : ρ.Good) (s : IsSubquotientRep (ParabolicInducedSpace β π 0) ρ) :
    CharStd x ρ (∑ i, spQ x (χ i) (Δ i).k) ∧ ∀ ψ, GoodPsi x ψ → Generic ρ ψ := by
  choose t e using fun i => ex_exp (c i)
  have gi := fun i => Lt.good_fin (q i).2.1
  obtain ⟨γ, a, e1, d, o⟩ := AutomorphicComparison.exists_blocks (n := n) (Finset.univ.val : Multiset (Fin β.r)) (fun i => Fintype.card (β.B i)) t
    (fun i _ => Fintype.card_pos_iff.2 (ne_B β i)) (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sum_card β)
  rw [AutomorphicComparison.sum_sing] at e1
  have bi : Function.Bijective a := ⟨fun i j => Multiset.inj_on_of_nodup_map (e1 ▸ Finset.univ.nodup) i (by simp) j (by simp),
    fun i => by simpa using (e1 ▸ Finset.mem_univ_val i : i ∈ Finset.univ.val.map a)⟩
  let A := Equiv.ofBijective a bi
  let π' : ∀ j, Rp (GLv (γ.B j) x.v) := fun j => reidx (Fintype.equivOfCardEq (d j)) (π (a j))
  have k : ∀ j, cl (π (a j)) = cl (π' j) := fun j => (class_reindex _ (gi _)).symm
  have k' : ∀ j {m} {σ : Rp (GLv (Fin m) x.v)} {l}, IsSeg σ l (reindexToFin (π (a j))) → IsSeg σ l (reindexToFin (π' j)) := fun j _ _ _ h =>
    LocalHarmonicAnalysis.LinkedSegments.seg_cl h ((class_reindex _ (gi _)).trans (k j))
  have q' : IsSegmentQuotientFamily γ π' fun j => Δ (a j) := fun j => k' j (q _)
  have s' := (LocalHarmonicAnalysis.ClassTwistDual.comm_all x n β γ π π' Δ A.symm q u fun i => cl_eq.1
    ((congrArg (fun i => cl (π i)) (A.apply_symm_apply i).symm).trans (k _))).subquotient_mono s
  have gX : (parabolicProduct γ π').Good := ⟨Red.smooth_induced_rep, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.1 (LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x _ γ π' _ q' fun i j => u _ _)⟩
  have i := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sq_iso gX g ((Red.sq_iff (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).1 s')
  refine ⟨⟨g, γ, π', fun j => χ (a j), fun j => (Δ (a j)).k, fun j => t (a j), o, fun j => ⟨c _, e _, k' j (h _)⟩,
    quo_iso (AutomorphicComparison.quo_self _) i, (A.sum_comp fun i => spQ x (χ i) (Δ i).k).symm⟩, fun ψ G => ?_⟩
  obtain ⟨Λ, l0, l, -⟩ := z98 x n γ π' ψ G fun j => ⟨_, _, _, q' j⟩
  exact gen_iso i (gen_iff.2 ⟨Λ, l0, l⟩)
theorem psUnl : UnlinkedSegmentInduction := fun x n ρ β Δ χ k c c' h u g s => unl (Δ := fun i => ⟨1, _, k i, c i⟩) h u c' h g s
def pc (c : Cl x) : Par x := Classical.epsilon fun φ => ∃ χ : x.Kˣ →* ℂˣ, Continuous χ ∧ cl (chr x χ) = c ∧ φ = parameterOfQuasicharacter x χ
theorem pc_cl_chr_eq_parQ (c : Continuous χ) : pc (cl (chr x χ)) = parameterOfQuasicharacter x χ := by
  obtain ⟨η, c', e, k⟩ := Classical.epsilon_spec (p := fun φ => ∃ η : x.Kˣ →* ℂˣ, Continuous η ∧ cl (chr x η) = cl (chr x χ) ∧
    φ = parameterOfQuasicharacter x η) ⟨_, χ, c, rfl, rfl⟩
  obtain ⟨T, hT⟩ := iso_of_class_eq₂ (sc_chr c').2.1 (sc_chr c).2.1 e
  refine k.trans (congrArg _ (MonoidHom.ext fun z => Units.ext ?_))
  have := hT (GeneralLinearGroup.scalar _ z) (1 : ℂ)
  have d : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin 1) z) = z := Units.ext (by simp [GeneralLinearGroup.scalar])
  change T ((η _ : ℂ) • (1 : ℂ)) = (χ _ : ℂ) • T (1 : ℂ) at this
  rw [map_smul, d] at this
  exact smul_left_injective ℂ (T.map_ne_zero_iff.2 (one_ne_zero (α := ℂ))) this
theorem support_specialParameter_eq_sum (c : Continuous χ) {Δ : AutomorphicRepresentationsGL.Sg x.v} {e} (i : IsIsomorphicRep (reidx e Δ.σ) (chr x χ)) :
    sup (spQ x χ Δ.k) = ((pts Δ : Multiset (Cl x)).map pc).sum := by
  obtain ⟨a, t, p⟩ := ZelevinskyClassification.exists_parQ_eq_singleton weilGroupTheorems_of_fact c
  have k : ∀ j : ℕ, pc (cl (Δ.σ.tw (j - Δ.k / 2))) = {((a, 0), t + (j - Δ.k / 2))} := fun j => by
    rw [cl_eq.2 ⟨e, tr (reidx_twist_iso _ _ _) (tr (iso_tw _ i) (chr_tw _))⟩, pc_cl_chr_eq_parQ (c.mul (E.continuous_normQuasicharacter _)), par_tw c, p,
      show (j - Δ.k / 2 : ℂ) = ((j - Δ.k / 2 : ℝ) : ℂ) by push_cast; rfl, twistParameter_real_eq_shift]; rfl
  rw [spQ, p, pts, Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp, k]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ({((a, 0), t + (j - Δ.k / 2))} : Par x)), ← Finset.sum_range_reflect]
  refine (Multiset.singleton_bind _ _).trans ((Multiset.bind_singleton _ _).symm.trans
    (Finset.sum_congr (s₁ := Finset.range (Δ.k + 1)) rfl fun i hi => ?_))
  have : i ≤ Δ.k := by simpa [Nat.lt_succ_iff] using hi
  simp [locOf, this]; ring
theorem psAll : PsAll := fun x n ρ χ ψ hn c g s G w => by
  obtain ⟨β, π, Δ, q, u, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ x n ρ ψ hn g G w
  have gi := fun i => Lt.good_fin (q i).2.1
  have s' : IsSubquotientRep (ParabolicInducedSpace β π 0) ρ := subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (quo_iso (AutomorphicComparison.quo_self _) i)
  have b : ∀ j, cl (borelBlockCharacter x χ j) = cl (chr x (χ j)) := fun j =>
    (cl_eq.2 ⟨Fintype.equivFinOfCardEq (card_borel j), ZelevinskyClassification.reidx_charTwist_iso (x := x) _ (AutomorphicRepresentationsGL.triv _) (χ j)⟩).symm
  have e1 : supp (cl ρ) = Finset.univ.val.map fun j => cl (chr x (χ j)) := by
    rw [LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.supp_eq_of_subquotient_supercuspidal (M := List.ofFn fun j => cl (borelBlockCharacter x χ j)) ⟨n, ρ, borel n, borelBlockCharacter x χ, g, rfl, ⟨fun j => ZelevinskyClassification.good_charTwist (x := x) (good_triv (x := x)) (c j), rfl⟩, s⟩
      (List.forall_mem_ofFn_iff.2 fun j => ⟨_, _, sc_chr (c j), (b j).symm⟩), Fin.univ_val_map]
    exact congrArg (fun f => ((List.ofFn f : List _) : Multiset (Cl x))) (funext b)
  have e2 : supp (cl ρ) = ∑ i, (pts (Δ i) : Multiset (Cl x)) := by
    rw [LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct.supp (L := List.ofFn fun j => cl (π j)) ⟨n, ρ, _, _, g, rfl, ⟨gi, rfl⟩, s'⟩, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => (congrArg LocalHarmonicAnalysis.LinkedSegments.supp (class_reindex _ (gi i)).symm).trans (LocalHarmonicAnalysis.LinkedSegments.seg_supp (q i))
  have k : ∀ i, ∃ η : x.Kˣ →* ℂˣ, Continuous η ∧ ∃ e, IsIsomorphicRep (reidx e (Δ i).σ) (chr x η) := fun i => by
    have : cl ((Δ i).σ.tw ((0 : ℕ) - (Δ i).k / 2)) ∈ supp (cl ρ) :=
      e2 ▸ Multiset.mem_sum.2 ⟨i, by simp, List.mem_ofFn.2 ⟨0, rfl⟩⟩
    obtain ⟨j, -, e⟩ := Multiset.mem_map.1 (e1 ▸ this)
    obtain ⟨f, -⟩ := cl_eq.1 e
    obtain ⟨η, a, b⟩ := exists_iso_character_twist_of_gl_one (good_reidx f.symm (Δ i).sc.2.1)
    exact ⟨η, a, _, sy b⟩
  choose η c' e k using k
  refine ⟨_, (unl q u c' (fun i => seg_congr (e i).symm (tr (iso_reidx_of_iso _ (sy (k i))) (reidx_reidx_iso _ _ _)) (sc_chr (c' i)) (q i)) g s').1, ?_⟩
  rw [sup_sum, Finset.sum_congr rfl fun i _ => support_specialParameter_eq_sum (c' i) (k i), ← Multiset.sum_sum, show ∑ i, Multiset.map pc (pts (Δ i) : Multiset (Cl x)) =
    Multiset.map pc (∑ i, (pts (Δ i) : Multiset (Cl x))) from by
      simpa only [Multiset.coe_mapAddMonoidHom] using (map_sum (Multiset.mapAddMonoidHom (pc (x := x))) (fun i => (pts (Δ i) : Multiset (Cl x))) Finset.univ).symm, ← e2, e1, Multiset.map_map]
  simp only [Function.comp, pc_cl_chr_eq_parQ (c _)]; rfl
end LocalCoefficients.PrincipalSeriesSegments
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.PrincipalSeriesSegments
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Ld
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open Lc SymmetricPowerDeduction.Loc Topology
open Red (th du rv rπ rf quo_th good_dual₂ du_tw_eq_tw_neg du_reidx_comm twistParameter_real_eq_shift)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso iso_of transf seg_iso seg_congr seg_self one_quo quo_congr)
open WeilDeligneTheory hiding shift
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {ψ : AddChar x.K Circle} {χ χ' : x.Kˣ →* ℂˣ}
open LocalHarmonicAnalysis.LinkedSegments (cl cl_eq class_reindex cl_eq_of_rIso Cl Dat iso_of_class_eq₂ ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ IsGenericClass generic_iff_isGenericClass exists_class_embeds_product ClassProductRelation dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass RankOneResults)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (BlockInducedRepresentation)
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {A B L M : List (Cl x)} {a b : Cl x}
def AllConstituentsGeneric (ψ : AddChar x.K Circle) (L : List (Cl x)) : Prop := ∀ φ, ClassEmbedsInProduct φ L → IsGenericClass ψ φ
variable (H : RankOneResults x ψ)
include H
theorem AllConstituentsGeneric.loc (p : ∀ a ∈ A ++ B, 0 < dm a) (h : AllConstituentsGeneric ψ (A ++ [a, b] ++ B)) : AllConstituentsGeneric ψ [a, b] := fun α e => by
  obtain ⟨φ, k⟩ := exists_class_embeds_product (L := A ++ α :: B) fun c hc => by
    rcases List.mem_append.1 hc with h | h
    · exact p c (by simp [h])
    · rcases List.mem_cons.1 h with rfl | h
      · have := e.dim.2 a (by simp)
        rw [e.dim.1]; simp; omega
      · exact p c (by simp [h])
  exact k.sq.gp H.G (h φ (k.ins e)) α (by simp)
theorem irreducible_of_allConstituentsGeneric (g : ∀ a ∈ L, IsGenericClass ψ a) (h : AllConstituentsGeneric ψ L) (h' : AllConstituentsGeneric ψ (L.map mirrorClass)) : LocalHarmonicAnalysis.ClassTwistDual.IsIrreducibleProduct L := fun n β π d =>
  LocalHarmonicAnalysis.ClassTwistDual.irr_of H.G d h fun φ e => let ⟨_, du⟩ := (LocalHarmonicAnalysis.ClassTwistDual.ProductRelation.gd e).du
    du.symm.gp H (h' _ (LocalHarmonicAnalysis.ClassTwistDual.IsQuotientOfProduct.du (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a k => LocalHarmonicAnalysis.ClassTwistDual.DU_thc_of_GP H (g a k))) du e))
omit H in
theorem AllConstituentsGeneric.mir (h : AllConstituentsGeneric ψ [mirrorClass a, mirrorClass b]) : AllConstituentsGeneric ψ [b, a] := fun φ e =>
  LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass φ ▸ LocalHarmonicAnalysis.ClassTwistDual.genericProduct_th (h _ (by simpa using LocalHarmonicAnalysis.ClassTwistDual.EmbedsInProduct.th e))
theorem AllConstituentsGeneric.sw (ga : IsGenericClass ψ a) (gb : IsGenericClass ψ b) (h : AllConstituentsGeneric ψ (A ++ [a, b] ++ B)) (h1 : AllConstituentsGeneric ψ [a, b]) (h2 : AllConstituentsGeneric ψ [mirrorClass a, mirrorClass b]) :
    AllConstituentsGeneric ψ (A ++ [b, a] ++ B) := fun φ e => by
  obtain ⟨α, s1, s2⟩ := e.grp (by simp)
  obtain ⟨α', k⟩ := exists_class_embeds_product (L := [a, b]) (by simpa [and_comm] using s1.dim.2)
  have i : LocalHarmonicAnalysis.ClassTwistDual.IsIrreducibleProduct [b, a] := irreducible_of_allConstituentsGeneric H (by simp [ga, gb]) h2.mir (AllConstituentsGeneric.mir (by simpa [LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass] using h1))
  obtain rfl := LocalHarmonicAnalysis.ClassTwistDual.gu H (i.gp H.G (by simp [ga, gb]) s1) (h1 _ k) (by simp [LocalHarmonicAnalysis.ClassTwistDual.SubquotientOfProduct.supp s1, LocalHarmonicAnalysis.ClassTwistDual.SubquotientOfProduct.supp k.sq, add_comm])
  exact h φ (s2.ins k)
theorem allGeneric_perm {l l' : List (Cl x)} (h : l.Perm l') : ∀ A, (∀ a ∈ A ++ l, IsGenericClass ψ a ∧ 0 < dm a ∧ 0 < dm (mirrorClass a)) →
    AllConstituentsGeneric ψ (A ++ l) ∧ AllConstituentsGeneric ψ ((A ++ l).map mirrorClass) → AllConstituentsGeneric ψ (A ++ l') ∧ AllConstituentsGeneric ψ ((A ++ l').map mirrorClass) := by
  induction h with
  | nil => exact fun _ _ => id
  | cons a _ ih => exact fun A c e => by simpa using ih (A ++ [a]) (by simpa using c) (by simpa using e)
  | swap a b l =>
    intro A c ⟨e, e'⟩
    have e1 : AllConstituentsGeneric ψ (A ++ [b, a] ++ l) := by simpa using e
    have e2 : AllConstituentsGeneric ψ (A.map mirrorClass ++ [mirrorClass b, mirrorClass a] ++ l.map mirrorClass) := by simpa using e'
    have l1 := e1.loc H fun u hu => (c u (by simp at hu ⊢; tauto)).2.1
    have l2 := e2.loc H fun u hu => by
      rw [← List.map_append] at hu
      obtain ⟨u, hv, rfl⟩ := List.mem_map.1 hu
      exact (c u (by simp at hv ⊢; tauto)).2.2
    have ga := (c a (by simp)).1
    have gb := (c b (by simp)).1
    exact ⟨by simpa using e1.sw H gb ga l1 l2, by
      simpa using e2.sw H (LocalHarmonicAnalysis.ClassTwistDual.genericProduct_th gb) (LocalHarmonicAnalysis.ClassTwistDual.genericProduct_th ga) l2 (by simpa [LocalHarmonicAnalysis.ClassTwistDual.mirrorClass_mirrorClass] using l1)⟩
  | trans a b ih ih' => exact fun A c e => ih' A (fun u hu => c u ((a.append_left A).mem_iff.2 hu)) (ih A c e)
theorem allConstituentsGeneric_of_good_induced (d : Dat β π L) (g : ∀ a ∈ L, IsGenericClass ψ a) (gi : (parabolicProduct β π).Good) : AllConstituentsGeneric ψ L := fun φ e => by
  obtain ⟨m, ρ, β', π', g', rfl, d', -⟩ := id e
  obtain rfl : m = n := d'.sum.symm.trans d.sum
  rw [← cl_eq_of_rIso gi (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sq_iso gi g' ((Red.sq_iff _).1 (e.any g' d).subquotient_of_embedding))]
  exact (generic_iff_isGenericClass gi).1 (d.gn H.G g)
theorem irr_perm {γ : Blocks n} {π' : ∀ i, Rp (GLv (γ.B i) x.v)} (d : Dat β π L) (d' : Dat γ π' M) (p : L.Perm M)
    (g : ∀ a ∈ L, IsGenericClass ψ a) (gi : (parabolicProduct β π).Good) : (parabolicProduct γ π').Good ∧ IsIsomorphicRep (parabolicProduct β π) (parabolicProduct γ π') := by
  obtain ⟨σ, d2, du⟩ := LocalHarmonicAnalysis.ClassTwistDual.productDatum_dual d (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun a k => LocalHarmonicAnalysis.ClassTwistDual.DU_thc_of_GP H (g a k)))
  have h := allGeneric_perm H p [] (fun a k => ⟨g a k, d.pos a k, d2.pos _ (List.mem_map_of_mem k)⟩) ⟨allConstituentsGeneric_of_good_induced H d g gi,
    allConstituentsGeneric_of_good_induced H d2 (List.forall_mem_map.2 fun a k => LocalHarmonicAnalysis.ClassTwistDual.genericProduct_th (g a k)) ⟨Red.smooth_induced_rep, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_dual d.1 d2.1 du gi.2⟩⟩
  have g' : ∀ a ∈ M, IsGenericClass ψ a := fun a k => g a (p.mem_iff.2 k)
  have gj : (parabolicProduct γ π').Good := ⟨Red.smooth_induced_rep, irreducible_of_allConstituentsGeneric H g' h.1 h.2 n γ π' d'⟩
  have s : ClassSubquotientOfProduct (cl (parabolicProduct β π)) L := ⟨n, _, β, π, gi, rfl, d, subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (AutomorphicComparison.quo_self _)⟩
  have s' : ClassSubquotientOfProduct (cl (parabolicProduct γ π')) M := ⟨n, _, γ, π', gj, rfl, d', subquotient_of_quotient (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) (AutomorphicComparison.quo_self _)⟩
  exact ⟨gj, iso_of_class_eq₂ gi gj (LocalHarmonicAnalysis.ClassTwistDual.gu H ((generic_iff_isGenericClass gi).1 (d.gn H.G g)) ((generic_iff_isGenericClass gj).1 (d'.gn H.G g')) (by
    rw [LocalHarmonicAnalysis.ClassTwistDual.SubquotientOfProduct.supp s, LocalHarmonicAnalysis.ClassTwistDual.SubquotientOfProduct.supp s']; exact (p.map _).sum_eq))⟩
omit H
variable [Fact WeilGroupTheorems]
theorem psIrr : PsIrr := fun x n ρ β π χ k c h g i => by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  choose t e using fun i => ex_exp (c i)
  have gi := fun i => Lt.good_fin (h i).2.1
  obtain ⟨γ, a, e1, d, o⟩ := AutomorphicComparison.exists_blocks (n := n) (Finset.univ.val : Multiset (Fin β.r)) (fun i => Fintype.card (β.B i)) t
    (fun i _ => Fintype.card_pos_iff.2 (ne_B β i)) (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sum_card β)
  rw [AutomorphicComparison.sum_sing] at e1
  have bi : Function.Bijective a := ⟨fun i j => Multiset.inj_on_of_nodup_map (e1 ▸ Finset.univ.nodup) i (by simp) j (by simp),
    fun i => by simpa using (e1 ▸ Finset.mem_univ_val i : i ∈ Finset.univ.val.map a)⟩
  let π' : ∀ j, Rp (GLv (γ.B j) x.v) := fun j => reidx (Fintype.equivOfCardEq (d j)) (π (a j))
  have k1 : ∀ j, cl (π (a j)) = cl (π' j) := fun j => (class_reindex _ (gi _)).symm
  obtain ⟨-, i'⟩ := irr_perm (LocalHarmonicAnalysis.ClassTwistDual.hy G) (π := π) (π' := π') ⟨gi, rfl⟩ ⟨fun j => good_reidx _ (gi _), rfl⟩
    (Multiset.coe_eq_coe.1 (by
      rw [← Fin.univ_val_map, ← Fin.univ_val_map, e1, Multiset.map_map]; exact Multiset.map_congr rfl fun j _ => k1 j))
    (List.forall_mem_ofFn_iff.2 fun i => ⟨_, _, (h i).2.1, class_reindex _ (gi i), LocalHarmonicAnalysis.DescendingProductExponents.qGen _ _ _ _ _ _ _ G (h i)⟩)
    (CM.good_iso (sy i) g)
  refine ⟨⟨g, γ, π', fun j => χ (a j), fun j => k (a j), fun j => t (a j), o, fun j => ⟨c _, e _,
    LocalHarmonicAnalysis.LinkedSegments.seg_cl (h _) ((class_reindex _ (gi _)).trans (k1 j))⟩, quo_iso (AutomorphicComparison.quo_self _) (sy (tr i i')),
    ((Equiv.ofBijective a bi).sum_comp fun i => spQ x (χ i) (k i)).symm⟩, fun ψ G => ?_⟩
  obtain ⟨Λ, l0, l, -⟩ := z98 x n β π ψ G fun j => ⟨_, _, _, h j⟩
  exact gen_iso (sy i) (gen_iff.2 ⟨Λ, l0, l⟩)
theorem psProd (D : DeligneEpsilonExistsUnique₂) (T : Tate11) : PsProd := fun x n m ρ ρ' β β' Δ Δ' χ χ' k k' ψ hn hm c c' h h' g g' i i' G =>
  have a := psIrr x n ρ β Δ χ k c h g i
  have b := psIrr x m ρ' β' Δ' χ' k' c' h' g' i'
  ⟨LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x n m ρ ρ' ψ hn hm g g' G (a.2 ψ G) (b.2 ψ G),
    fun P Pd ε => pair D T x n m ρ ρ' _ _ ψ P Pd ε hn hm a.1 b.1 G (a.2 ψ G) (b.2 ψ G)⟩
theorem psGen (D : DeligneEpsilonExistsUnique₂) (T : Tate11) : PsGen := fun x n m ρ ρ' χ χ' ψ hn hm c c' g g' s s' G w w' =>
  let ⟨φ, a, e⟩ := psAll x n ρ χ ψ hn c g s G w
  let ⟨φ', b, e'⟩ := psAll x m ρ' χ' ψ hm c' g' s' G w'
  ⟨φ, φ', a, b, e, e', LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds x n m ρ ρ' ψ hn hm g g' G w w', fun P Pd ε => pair D T x n m ρ ρ' _ _ ψ P Pd ε hn hm a b G w w'⟩
end LocalCoefficients.PrincipalSeriesSegments
end
end
