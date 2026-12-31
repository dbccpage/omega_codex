import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Defs
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Global
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ChevalleyCongruenceDensity
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.RelationTheorem
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace SupportCharacterSeparation
variable {x : Pt}
theorem fin_char {χ : Chr x} (h : Continuous χ) : ∃ (s : ℂ) (ξ : Chr x) (n : ℕ), 0 < n ∧ Continuous ξ ∧
    (∀ a, ξ a ^ n = 1) ∧ χ = ξ * nu x s := by
  obtain ⟨π, hπ⟩ := WeilDeligneTheory.F.ex_pi x.v
  obtain ⟨s, hs⟩ := ClassFieldsTheory.D.exists_normCharacter_eq_zpow x (χ π)
  have c : Continuous (χ / E.om x s : Chr x) := h.div' (E.continuous_normQuasicharacter s)
  obtain ⟨m, m0, hm⟩ := WeilDeligneTheory.R.exists_pow_units_mem_of_isOpen (ClassFieldsTheory.D.open_ker c)
  refine ⟨s, _, m, m0, c, fun a => ?_, MonoidHom.ext fun _ => (div_mul_cancel _ _).symm⟩
  have p : (χ / E.om x s : Chr x) π = 1 := show χ π / E.om x s π = 1 by simp [hs, hπ]
  have := (hm (a * π ^ (-WeilDeligneTheory.F.od a)) (WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 (by rw [WeilDeligneTheory.F.completion_ord_mul, WeilDeligneTheory.F.completion_ord_zpow, hπ]; ring))).1
  replace this : (χ / E.om x s : Chr x) _ = 1 := this
  rwa [map_pow, map_mul, map_zpow, p, one_zpow, mul_one] at this
theorem exists_heckeChar_loc_eq_of_finiteOrder {k : Fld} [NumberField k] (S : Finset (AutomorphicTensorProduct.Pl k)) {v₀} (h0 : v₀ ∈ S) {ξ : Chr (ptV k v₀)}
    (c : Continuous ξ) {n : ℕ} (n0 : 0 < n) (hn : ∀ a, ξ a ^ n = 1) :
    ∃ χ : Hecke k, Fin0 χ ∧ χ.loc v₀ = ξ ∧ ∀ v ∈ S, v ≠ v₀ → χ.loc v = 1 := by
  let l : IdeleGroup₄ k →* ℂˣ := ξ.comp (evI v₀)
  obtain ⟨μ, ho, hp, ⟨N, N0, hN⟩, hμ⟩ := RankinSelbergTheory.clozel_harris_taylor k S (A := ℂˣ) (fun m hm x => by
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) (Nat.pos_of_ne_zero hm)
      exact ⟨Units.mk0 z (by rintro rfl; exact x.ne_zero (by rw [← hz, zero_pow hm])), Units.ext (by simpa using hz)⟩) l
    ((Subgroup.isOpen_mono (H₂ := ξ.ker) inf_le_left (ClassFieldsTheory.D.open_ker c)).preimage (continuous_ideleComponent₄ v₀)) n0 fun a => hn _
  have e1 : ∀ v x, evI v (localIdeleEmbedding₂ (K := k) v x) = x := fun v x => Units.ext (ev_update_self v 1 x.val)
  have e2 : ∀ v w x, w ≠ v → evI w (localIdeleEmbedding₂ (K := k) v x) = 1 := fun v w x h => Units.ext (ev_update_ne h 1 x.val)
  have hj : ∀ v ∈ S, ∀ x, μ (localIdeleEmbedding₂ v x) = l (localIdeleEmbedding₂ v x) := fun v hv x => hμ _ fun w hw => e2 _ _ _ (by rintro rfl; exact hw hv)
  have hc : Continuous μ := by
    refine continuous_of_continuousAt_one μ (tendsto_const_nhds.congr' ?_)
    filter_upwards [ho.mem_nhds (one_mem _)] with x hx
    rw [map_one]; exact (MonoidHom.mem_ker.1 hx).symm
  refine ⟨⟨μ, hc, hp⟩, ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨N, N0, MonoidHom.ext hN⟩, fun x => ?_⟩,
    MonoidHom.ext fun a => ?_, fun v hv e => MonoidHom.ext fun a => ?_⟩
  · show μ _ = 1
    rw [hμ _ fun v _ => ideleComponent_infinite_eq_one₂ v x]
    exact (congrArg ξ (ideleComponent_infinite_eq_one₂ v₀ x)).trans (map_one _)
  · rw [Hecke.loc_apply]
    exact (hj _ h0 a).trans (congrArg ξ (e1 _ a))
  · rw [Hecke.loc_apply]
    exact (hj _ hv a).trans ((congrArg ξ (e2 _ _ a e.symm)).trans (map_one _))
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K}
theorem qne (v : AdelicSymplecticBasics.Pl K) : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
theorem ex_s (v : AdelicSymplecticBasics.Pl K) {c : ℂ} (h : c ≠ 0) : ∃ s : ℂ, (SymplecticTransfer.qv v : ℂ) ^ (-s) = c := by
  have : Complex.log (SymplecticTransfer.qv v) ≠ 0 := by
    rw [← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le]; exact_mod_cast (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ v)).ne'
  exact ⟨-(Complex.log c / Complex.log (SymplecticTransfer.qv v)), by
    rw [neg_neg, Complex.cpow_def_of_ne_zero (qne v), mul_div_cancel₀ _ this, Complex.exp_log h]⟩
theorem differentiable_eval_qpow₂ (P : ℂ[X]) : Differentiable ℂ (evq v P) :=
  P.differentiable.comp (differentiable_id.neg.const_cpow (.inl (qne v)))
theorem exists_evq_ne_zero {P : ℂ[X]} (h : P ≠ 0) : ∃ s, evq v P s ≠ 0 := by
  obtain ⟨c, hc⟩ := (P * X).exists_eval_ne_zero_of_natDegree_lt_card (mul_ne_zero h X_ne_zero)
    (Cardinal.natCast_lt_aleph0 |>.trans_le (Cardinal.aleph0_le_mk ℂ))
  rw [eval_mul, eval_X] at hc
  obtain ⟨s, e⟩ := ex_s v (right_ne_zero_of_mul hc)
  exact ⟨s, by rw [evq, e]; exact left_ne_zero_of_mul hc⟩
theorem meromorphic_eval_qpow {P : ℂ[X]} (h : P ≠ 0) : IsMeromorphicNowhereLocallyZero (evq v P) := (exists_evq_ne_zero h).elim fun _ e => isMeromorphicNowhereLocallyZero_of_entire (differentiable_eval_qpow₂ P) e
theorem isMeromorphicNowhereLocallyZero_of_rational {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} {f} : IsRationalInResiduePower v f → IsMeromorphicNowhereLocallyZero f :=
  fun ⟨_, _, a, b, e⟩ => ((meromorphic_eval_qpow a).div (meromorphic_eval_qpow b)).congr e.symm
theorem rat_const {k : Fld} [NumberField k] {v : AutomorphicTensorProduct.Pl k} {f} (r : IsRationalInResiduePower v f)
    (h : ∀ (z : ℂ) (n : ℕ), 0 < n → ((SymplecticTransfer.qv v : ℂ) ^ (-z)) ^ n = 1 → MeromorphicEq (fun s => f (s + z)) f) :
    ∃ c, c ≠ 0 ∧ MeromorphicEq f fun _ => c := by
  obtain ⟨A, B, a, b, e⟩ := r
  obtain ⟨s₀, h0⟩ := exists_evq_ne_zero (v := v) (mul_ne_zero a b)
  set X₀ := (SymplecticTransfer.qv v : ℂ) ^ (-s₀) with hX
  have x0 : X₀ ≠ 0 := fun h => qne v ((Complex.cpow_eq_zero_iff _ _).1 h).1
  rw [evq, eval_mul, ← hX] at h0
  have key : ∀ (ζ : ℂ) (n : ℕ), 0 < n → ζ ^ n = 1 → A.eval (ζ * X₀) * B.eval X₀ = A.eval X₀ * B.eval (ζ * X₀) := by
    intro ζ n n0 hζ
    obtain ⟨z, rfl⟩ := ex_s v (c := ζ) (by rintro rfl; simp [n0.ne'] at hζ)
    have e1 := ((e.shift z).symm.trans (h z n n0 hζ)).trans e
    have e2 : MeromorphicEq (fun s => evq v A (s + z) * evq v B s) fun s => evq v A s * evq v B (s + z) := by
      filter_upwards [e1, (meromorphic_eval_qpow (v := v) b).ne, ((meromorphic_eval_qpow (v := v) b).shift z).ne] with s h1 h2 h3
      exact (div_eq_div_iff h3 h2).1 h1
    have := congrFun (e2.eq_of_cont (((differentiable_eval_qpow₂ A).continuous.comp (continuous_id.add continuous_const)).mul (differentiable_eval_qpow₂ B).continuous)
      ((differentiable_eval_qpow₂ A).continuous.mul ((differentiable_eval_qpow₂ B).continuous.comp (continuous_id.add continuous_const)))) s₀
    simp only [evq, neg_add, Complex.cpow_add _ _ (qne v), ← hX] at this
    rwa [mul_comm X₀] at this
  have z : A * C (B.eval X₀) - C (A.eval X₀) * B = 0 := by
    refine eq_zero_of_infinite_isRoot _ ?_
    have p := fun n : ℕ => Complex.isPrimitiveRoot_exp (n + 1) n.succ_ne_zero
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => Complex.exp (2 * Real.pi * Complex.I / (n + 1 : ℕ)) * X₀) (fun n m e => ?_) fun n => ?_
    · have := p m
      rw [← mul_right_cancel₀ x0 e] at this
      exact Nat.succ_injective ((p n).unique this)
    · simpa [sub_eq_zero] using key _ _ n.succ_pos (p n).pow_eq_one
  refine ⟨A.eval X₀ / B.eval X₀, div_ne_zero (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0), e.trans ?_⟩
  filter_upwards [(meromorphic_eval_qpow (v := v) b).ne] with s h1
  rw [div_eq_div_iff h1 (right_ne_zero_of_mul h0)]
  have := congrArg (eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))) z
  simp only [eval_sub, eval_mul, eval_C, eval_zero] at this
  exact sub_eq_zero.1 this
end SupportCharacterSeparation
open SupportCharacterSeparation
theorem sep : Sep := by
  intro k _ S q R hq hR
  have c1 : ∀ v, Continuous (1 : Chr (ptV k v)) := fun _ => continuous_const
  have m1 : ∀ v ∈ S, IsMeromorphicNowhereLocallyZero (q v 1) := fun v hv => isMeromorphicNowhereLocallyZero_of_rational (hq v hv 1 (c1 v)).1
  have r1 : MeromorphicEq (fun s => ∏ v ∈ S, q v 1 s) R := by
    have := hR (Hecke.one k) ⟨IsOfFinOrder.one, fun _ => rfl⟩
    have e : ∀ v, (Hecke.one k).loc v = 1 := fun v => MonoidHom.ext fun a => by rw [Hecke.loc_apply]; rfl
    simpa only [e] using this
  have fin : ∀ v ∈ S, ∀ (ξ : Chr (ptV k v)) (n : ℕ), Continuous ξ → 0 < n → (∀ a, ξ a ^ n = 1) → MeromorphicEq (q v ξ) (q v 1) := by
    intro v hv ξ n c n0 hn
    obtain ⟨χ, f, e1, e2⟩ := exists_heckeChar_loc_eq_of_finiteOrder S hv c n0 hn
    refine MeromorphicEq.cancel_right (IsMeromorphicNowhereLocallyZero.prod (S.erase v) fun w hw => m1 w (Finset.mem_of_mem_erase hw)) ?_
    refine MeromorphicEq.trans (MeromorphicEq.of_eq fun s => ?_) (((hR χ f).trans r1.symm).trans (MeromorphicEq.of_eq fun s => ?_))
    · rw [← Finset.mul_prod_erase _ _ hv, e1]
      exact congrArg _ (Finset.prod_congr rfl fun w hw => by
        rw [e2 w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)])
    · rw [← Finset.mul_prod_erase _ _ hv]
  have ex : ∀ v, ∃ c : ℂ, v ∈ S → c ≠ 0 ∧ MeromorphicEq (q v 1) fun _ => c := fun v => by
    by_cases hv : v ∈ S
    · obtain ⟨c, h⟩ := rat_const (hq v hv 1 (c1 v)).1 fun z n n0 hz => by
        refine ((hq v hv 1 (c1 v)).2 z).symm.trans (fin v hv _ n ((c1 v).mul (nu_cont z)) n0 fun a => Units.ext ?_)
        show (((1 : ℂˣ) * E.om _ z a : ℂˣ) : ℂ) ^ n = 1
        rw [one_mul, E.coe_normQuasicharacter, show (-(E.F.od a : ℂ) * z) = (E.F.od a : ℂ) * (-z) by ring, Complex.cpow_int_mul,
          ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
          show ((ptV k v).q : ℂ) = (SymplecticTransfer.qv v : ℂ) by exact_mod_cast ClassFieldsTheory.H.residueCard_cast_eq (ptV k v), hz, one_zpow]
      exact ⟨c, fun _ => h⟩
    · exact ⟨0, fun h => (hv h).elim⟩
  choose c hc using ex
  refine ⟨c, fun v hv => ⟨(hc v hv).1, fun χ cχ => ?_⟩, r1.symm.trans (MeromorphicEq.prod S fun v hv => (hc v hv).2)⟩
  obtain ⟨s, ξ, n, n0, cξ, hn, rfl⟩ := fin_char cχ
  exact ((hq v hv ξ cξ).2 s).trans (((fin v hv ξ n cξ n0 hn).trans (hc v hv).2).shift s)
theorem supportCharsFromGamma_holds : SupportCharsFromGamma := by
  intro x ψ S T T' c G cS cT cT' c0 h χ cχ
  have c1 : AllCuspidal ({ch 1} : Multiset (Cl x)) := fun a ha => by
    rw [Multiset.mem_singleton.1 ha]; exact cuspidal_charClass continuous_const
  obtain ⟨a1, a2, -⟩ := divLoc x ψ _ _ G (cS.tw cχ) c1
  obtain ⟨b1, b2, -⟩ := divLoc x ψ _ _ G (cT.tw cχ) cT'
  have := eq_of_sub_shift_eq_of_bounded_support a2 b2 fun s => by
    have e := (h χ cχ).order s
    rw [(isMeromorphicNowhereLocallyZero_const c0).order_mul (meromorphic_gamM_of_cuspidal G (cT.tw cχ) cT'), a1, b1, meromorphicOrderAt_const, if_neg c0, zero_add] at e
    exact_mod_cast e
  rw [← congrFun this 0, rankinSelbergPoleOrder_zero, classScalarProduct_comm, Multiset.map_singleton, scalarProduct_singleton_left, classDual_character,
    ← Multiset.count_map_eq_count' _ _ (tw_inj χ), twist_charClass]
  congr 2
  ext a; simp
end BaseChangeAndInduction
end
end
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SupportCharacterSeparation
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalCoefficients.Loc (al WeilGroupRankOne.weil WeilGroupRankOne.rc WeilGroupRankOne.psi)
open LocalCoefficients.BaseChangeRankOne (nmP nmP_coe_eq_norm continuous_nmP)
variable {x y : Pt} {ω : Chr x} {f : ℕ} {τ : ℂ}
theorem qc (x : Pt) : (x.q : ℂ) = (SymplecticTransfer.qv x.v : ℂ) := by exact_mod_cast ClassFieldsTheory.H.residueCard_cast_eq x
abbrev tt (x : Pt) (ω : Chr x) : ℂ := tate x ω (psi x) (sd x (psi x))
def g1 (x : Pt) (ω : Chr x) : ℂ := tt x ω * (1 - al ω) / (1 - al ω⁻¹ * (SymplecticTransfer.qv x.v : ℂ)⁻¹)
theorem nu_unif (s) : (nu x s (SymplecticTransfer.unif x.v) : ℂ) = (SymplecticTransfer.qv x.v : ℂ) ^ (-s) := by
  rw [E.coe_normQuasicharacter, show E.F.od (SymplecticTransfer.unif x.v) = 1 from LocalCoefficients.Loc.od_uniformizer x, qc]; simp
theorem nu_eq {z z' : ℂ} (h : (SymplecticTransfer.qv x.v : ℂ) ^ (-z) = (SymplecticTransfer.qv x.v : ℂ) ^ (-z')) : nu x z = nu x z' :=
  MonoidHom.ext fun a => Units.ext (by
    rw [E.coe_normQuasicharacter, E.coe_normQuasicharacter, neg_mul_comm, neg_mul_comm, Complex.cpow_int_mul, Complex.cpow_int_mul, qc, h])
theorem al_mul_nu (s) : al (ω * nu x s) = al ω * (SymplecticTransfer.qv x.v : ℂ) ^ (-s) := by
  rw [al, al, E.conductor_mul_normQuasicharacter]
  split_ifs
  · rw [← nu_unif]; rfl
  · simp
theorem inv_nu (s) : (ω * nu x s)⁻¹ = ω⁻¹ * nu x (-s) := by
  rw [nu_neg]; exact MonoidHom.ext fun a => mul_inv _ _
theorem gamma_charClass_charClass {χ χ' : Chr x} (c : Continuous χ) (c' : Continuous χ') (s) :
    gam (ch χ) (ch χ') (psi x) s = g1 x (χ * χ' * nu x s) := by
  have G := (WeilGroupRankOne.psi.std x).2
  obtain ⟨P, Pd, ε, d⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G (cuspidal_charClass c).pos (cuspidal_charClass c').pos ((cuspidal_charClass c).gp G) ((cuspidal_charClass c').gp G)
  have t := (LocalCoefficients.tate11 x χ χ' _ _ _ c c' Lc.RIso.refl Lc.RIso.refl G).2 _ _ _ (d.any (good_chr c) (good_chr c'))
  have o : Continuous (χ * χ' : Chr x) := c.mul c'
  generalize χ * χ' = ω at o t
  rw [d.gam G]
  show ε s * evq x.v P s / evq x.v Pd (1 - s) = _
  rw [(t s).1, (t s).2.2, (t (1 - s)).2.1, LocalCoefficients.Loc.linv o, LocalCoefficients.Loc.linv (show Continuous ⇑ω⁻¹ from o.inv),
    LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 o G, g1, tt, E.tate_mul_normQuasicharacter, AutomorphicRepresentationsGL.Lc.zpow_cpow (ClassFieldsTheory.H.q_pos x), ClassFieldsTheory.H.residueCard_cast_eq, ← Complex.cpow_int_mul,
    al_mul_nu, inv_nu, al_mul_nu, mul_assoc (al ω⁻¹), ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ (qne _)]
  congr 4
  · push_cast; ring
  · ring
theorem localNorm_reciprocity (l : x.IsLocalExtension y) (w : y.W) (h : w.1 ∈ x.W) : nmP x y l.1 (weilReciprocityMap y w) = weilReciprocityMap x ⟨w, h⟩ :=
  Units.ext ((nmP_coe_eq_norm l _).trans (WeilGroupRankOne.rc.norm x y l ⟨w, h⟩ w rfl).symm)
theorem absValuePow_comp_localNorm (l : x.IsLocalExtension y) (z) : (nu x z).comp (nmP x y l.1) = nu y z := MonoidHom.ext fun b => Units.ext (by
  obtain ⟨s, f, -, q, d, -⟩ := WeilGroupRankOne.weil.sub x y l
  obtain ⟨w, rfl⟩ := WeilGroupRankOne.rc.surj y b
  rw [MonoidHom.comp_apply, localNorm_reciprocity l w (s.le w.2).1, ClassFieldsTheory.X.om_recL_eq_nrm ClassFieldsTheory.classFieldTheory_of_reciprocity, ClassFieldsTheory.X.om_recL_eq_nrm ClassFieldsTheory.classFieldTheory_of_reciprocity, nrm, nrm, d _ w.2]
  show _ = (y.q : ℂ) ^ _
  rw [q, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
  congr 1; push_cast; ring)
structure IsUnramifiedOfDegree (x y : Pt) (f : ℕ) : Prop where
  le : x.IsLocalExtension y
  i : LocalInertiaGroup x.k x.P ≤ Gal y.k
  q : y.q = x.q ^ f
variable (u : IsUnramifiedOfDegree x y f)
include u
theorem IsUnramifiedOfDegree.sub : 0 < f ∧ y.W.relIndex x.W = f ∧ (∀ g ∈ y.W, g ∈ x.W ∧ deg x.k x.P g = f * deg y.k y.P g) ∧
    ∀ g ∈ x.W, (f : ℤ) ∣ deg x.k x.P g → g ∈ y.W := by
  obtain ⟨s, f', f0, q, d, -, r⟩ := WeilGroupRankOne.weil.sub x y u.le
  obtain rfl : f' = f := Nat.pow_right_injective (WeilGroupRankOne.weil.phi x).2.2.1 (q.symm.trans u.q)
  have W := WeilGroupRankOne.weil
  refine ⟨f0, ?_, fun g h => ⟨(s.le h).1, d g h⟩, ?_⟩
  · rw [r, Subgroup.relIndex_eq_one.2 (show LocalInertiaGroup x.k x.P ≤ LocalInertiaGroup y.k y.P from fun g h => ⟨u.le.2 ▸ h.1, u.i h⟩), one_mul]
  · rintro g h ⟨m, e⟩
    obtain ⟨w, hw⟩ := WeilGroupRankOne.rc.surj y (SymplecticTransfer.unif y.v ^ (-m))
    have dw : deg y.k y.P w = m := by
      have := LocalCoefficients.Loc.od_recL_eq_neg_deg w
      rw [hw, WeilDeligneTheory.F.completion_ord_zpow, LocalCoefficients.Loc.od_uniformizer] at this
      omega
    have wx := (s.le w.2).1
    have h1 : (w : G)⁻¹ * g ∈ x.W := mul_mem (inv_mem wx) h
    have := W.mul x _ wx _ h1
    rw [mul_inv_cancel_left, d _ w.2, dw, e] at this
    have : (w : G)⁻¹ * g ∈ y.W := s.ge ⟨h1, u.i (((W.ker x _ h1).1).1 (by omega))⟩
    simpa using mul_mem w.2 this
theorem IsUnramifiedOfDegree.ind (hτ : IsPrimitiveRoot ((SymplecticTransfer.qv x.v : ℂ) ^ (-τ)) f) (ω : Chr x) :
    induceCharacter x.W y.W (chQ y (ω.comp (nmP x y u.le.1))) = ∑ j ∈ Finset.range f, chQ x (ω * nu x (j * τ)) := by
  obtain ⟨f0, r, a, b⟩ := u.sub
  have W := WeilGroupRankOne.weil
  funext g
  rw [Finset.sum_apply]
  by_cases h : g ∈ x.W
  swap
  · rw [induceCharacter, subgroupExtendByZero_of_not_mem _ h]; exact (Finset.sum_eq_zero fun j _ => subgroupExtendByZero_of_not_mem _ h).symm
  lift g to x.W using h
  have fi := ClassFieldsTheory.D.weilGroup_subgroupOf_finiteIndex u.le
  have := Fintype.ofFinite (x.W ⧸ y.W.subgroupOf x.W)
  have e1 : ∀ c : x.W, chQ y (ω.comp (nmP x y u.le.1)) (c⁻¹ * g * c : x.W) =
      if (f : ℤ) ∣ deg x.k x.P g then (ω (weilReciprocityMap x g) : ℂ) else 0 := fun c => by
    have e0 : weilReciprocityMap x (c⁻¹ * g * c) = weilReciprocityMap x g := by rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
    have dg : deg x.k x.P (c⁻¹ * g * c : x.W) = deg x.k x.P g := neg_injective (by
      rw [← LocalCoefficients.Loc.od_recL_eq_neg_deg, ← LocalCoefficients.Loc.od_recL_eq_neg_deg, e0])
    split_ifs with d
    · have m := b _ (c⁻¹ * g * c).2 (dg ▸ d)
      rw [chQ, subgroupExtendByZero_of_mem₂ _ m, MonoidHom.comp_apply, localNorm_reciprocity u.le _ (c⁻¹ * g * c).2, ← e0]
    · exact subgroupExtendByZero_of_not_mem _ fun m => d (dg ▸ ⟨_, (a _ m).2⟩)
  have e2 : ∀ j : ℕ, chQ x (ω * nu x (j * τ)) g = ω (weilReciprocityMap x g) * (((SymplecticTransfer.qv x.v : ℂ) ^ (-τ)) ^ (-deg x.k x.P g)) ^ j := fun j => by
    rw [chQ, subgroupExtendByZero_coe, MonoidHom.mul_apply, Units.val_mul, ClassFieldsTheory.X.om_recL_eq_nrm ClassFieldsTheory.classFieldTheory_of_reciprocity, nrm, ← Complex.cpow_int_mul,
      ← Complex.cpow_nat_mul, ← qc]
    congr 2; push_cast; ring
  rw [induceCharacter, subgroupExtendByZero_coe, finsum_eq_sum_of_fintype]
  simp only [e1, e2]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index, ← Subgroup.relIndex, r, ← Finset.mul_sum]
  split_ifs with d
  · rw [(hτ.zpow_eq_one_iff_dvd _).2 (dvd_neg.2 d)]; simp [mul_comm]
  · rw [geom_sum_eq fun e => d (dvd_neg.1 ((hτ.zpow_eq_one_iff_dvd _).1 e)), ← zpow_natCast, ← zpow_mul, mul_comm _ (f : ℤ),
      zpow_mul, zpow_natCast, hτ.pow_eq_one]
    simp
omit u in
theorem tt_nu (h : nPsi x (psi x) = 0) (z) : tt x (1 * nu x z) = 1 := by
  have c0 : cond x (1 : Chr x) = 0 := (ClassFieldsTheory.H.cond_zero continuous_const).2 fun _ _ => rfl
  rw [tt, E.tate_mul_normQuasicharacter, c0, h, tate, if_pos c0, h, (WeilGroupRankOne.psi.sd x _ (WeilGroupRankOne.psi.std x).2).2, h]; simp
theorem IsUnramifiedOfDegree.tt (hτ : IsPrimitiveRoot ((SymplecticTransfer.qv x.v : ℂ) ^ (-τ)) f) (h : nPsi x (psi x) = 0) (h' : nPsi y (psi y) = 0)
    (c : Continuous ω) : tt y (ω.comp (nmP x y u.le.1)) = ∏ j ∈ Finset.range f, tt x (ω * nu x (j * τ)) := by
  have I := E.isEps ClassFieldsTheory.deligne41
  have G := (WeilGroupRankOne.psi.std x).2
  have G' := (WeilGroupRankOne.psi.std y).2
  have m := (WeilGroupRankOne.psi.sd x _ G).1
  have m' := (WeilGroupRankOne.psi.sd y _ G').1
  have k : ∀ {ω : Chr x}, Continuous ω → deligneEpsilon x (psi x) (sd x (psi x)) (induceCharacter x.W y.W (chQ y (ω.comp (nmP x y u.le.1)))) =
      ∏ j ∈ Finset.range f, SupportCharacterSeparation.tt x (ω * nu x (j * τ)) := fun {ω} c => by
    rw [u.ind hτ, E.e_sum ClassFieldsTheory.deligne41 G m _ fun j _ => ⟨1, ClassFieldsTheory.X.isCh_one_chQ_of_continuous ClassFieldsTheory.classFieldTheory_of_reciprocity (c.mul (nu_cont _))⟩]
    exact Finset.prod_congr rfl fun j _ => I.one _ _ _ _ G m (c.mul (nu_cont _))
  have c1 : Continuous (1 : Chr x) := continuous_const
  have n := continuous_nmP u.le
  have := I.ind x y _ _ _ _ 1 _ _ u.le G (WeilGroupRankOne.psi.tr x y u.le) m m' (ClassFieldsTheory.X.isCh_one_chQ_of_continuous ClassFieldsTheory.classFieldTheory_of_reciprocity (χ := ω.comp _) (c.comp n))
    (ClassFieldsTheory.X.isCh_one_chQ_of_continuous ClassFieldsTheory.classFieldTheory_of_reciprocity (χ := (1 : Chr x).comp (nmP x y u.le.1)) (c1.comp n))
  rw [k c, k c1, I.one _ _ _ _ G' m' (c1.comp n), I.one _ _ _ _ G' m' (c.comp n)] at this
  have e := tt_nu h' 0
  rw [nu_zero, show (1 * 1 : Chr y) = (1 : Chr x).comp (nmP x y u.le.1) from MonoidHom.ext fun _ => mul_one _] at e
  rw [show tate y ((1 : Chr x).comp _) _ _ = 1 from e, Finset.prod_eq_one (fun j _ => tt_nu h _), mul_one, one_mul] at this
  exact this.symm
theorem IsUnramifiedOfDegree.al (c : Continuous ω) : al (ω.comp (nmP x y u.le.1)) = al ω ^ f := by
  obtain ⟨f0, -, a, b⟩ := u.sub
  have n := continuous_nmP u.le
  by_cases h : cond x ω = 0
  · obtain ⟨z, e⟩ := ClassFieldsTheory.D.exists_normCharacter_eq_zpow x (ω (SymplecticTransfer.unif x.v))
    have : ω = 1 * nu x z := MonoidHom.ext fun t =>
      (ClassFieldsTheory.H.unr_eq ((ClassFieldsTheory.H.cond_zero c).1 h) (LocalCoefficients.Loc.od_uniformizer x) t).trans ((e t).symm.trans (one_mul _).symm)
    subst this
    have c0 : ∀ x : Pt, LocalCoefficients.Loc.al (1 : Chr x) = 1 := fun x => by
      rw [LocalCoefficients.Loc.al, if_pos ((ClassFieldsTheory.H.cond_zero continuous_const).2 fun _ _ => rfl)]; rfl
    rw [show (1 * nu x z).comp (nmP x y u.le.1) = 1 * nu y z by rw [← absValuePow_comp_localNorm u.le]; rfl, al_mul_nu, al_mul_nu, c0, c0, one_mul, one_mul,
      ← qc, ← qc, u.q, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  · rw [LocalCoefficients.Loc.al, LocalCoefficients.Loc.al, if_neg h, zero_pow f0.ne', if_neg]
    refine fun h' => h ((ClassFieldsTheory.H.cond_zero c).2 fun t ht => ?_)
    obtain ⟨w, rfl⟩ := WeilGroupRankOne.rc.surj x t
    have d : deg x.k x.P w = 0 := neg_eq_zero.1 ((LocalCoefficients.Loc.od_recL_eq_neg_deg w).symm.trans ht)
    have m := b _ w.2 (d ▸ dvd_zero _)
    have := (ClassFieldsTheory.H.cond_zero (c.comp n : Continuous (ω.comp _))).1 h' (weilReciprocityMap y ⟨w, m⟩) (by
      have := (a _ m).2
      rw [d, eq_comm, mul_eq_zero] at this
      rw [WeilDeligneTheory.F.mem_completionUnits_iff_ord, LocalCoefficients.Loc.od_recL_eq_neg_deg, this.resolve_left (by exact_mod_cast f0.ne'), neg_zero])
    rwa [MonoidHom.comp_apply, localNorm_reciprocity u.le _ w.2] at this
omit u in
theorem prod_root {ζ : ℂ} (h : IsPrimitiveRoot ζ f) (f0 : 0 < f) (a : ℂ) :
    ∏ j ∈ Finset.range f, (1 - a * ζ ^ j) = 1 - a ^ f := by
  have := congrArg (eval 1) (X_pow_sub_C_eq_prod h f0 (α := a) rfl)
  simpa [eval_prod, mul_comm] using this.symm
theorem IsUnramifiedOfDegree.g1 (hτ : IsPrimitiveRoot ((SymplecticTransfer.qv x.v : ℂ) ^ (-τ)) f) (h : nPsi x (psi x) = 0) (h' : nPsi y (psi y) = 0)
    (c : Continuous ω) : g1 y (ω.comp (nmP x y u.le.1)) = ∏ j ∈ Finset.range f, g1 x (ω * nu x (j * τ)) := by
  have f0 := u.sub.1
  simp only [SupportCharacterSeparation.g1, Finset.prod_div_distrib, Finset.prod_mul_distrib, inv_nu, al_mul_nu]
  rw [u.tt hτ h h' c, u.al c, show (ω.comp (nmP x y u.le.1))⁻¹ = ω⁻¹.comp _ from rfl, u.al (ω := ω⁻¹) c.inv,
    ← prod_root hτ f0, ← qc y, u.q, Nat.cast_pow, qc, ← inv_pow, ← mul_pow, ← prod_root hτ.inv f0]
  congr 2
  · exact Finset.prod_congr rfl fun j _ => by rw [← Complex.cpow_nat_mul, mul_neg]
  · funext j
    rw [mul_right_comm, ← Complex.cpow_neg, ← Complex.cpow_nat_mul]; simp
end BaseChangeAndInduction.SupportCharacterSeparation
end
end
