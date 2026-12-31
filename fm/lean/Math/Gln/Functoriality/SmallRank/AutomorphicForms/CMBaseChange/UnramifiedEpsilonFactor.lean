import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.LocalFactorsOfPairs
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalCoefficients.Loc (al WeilGroupRankOne.weil WeilGroupRankOne.rc WeilGroupRankOne.psi)
open LocalCoefficients.BaseChangeRankOne (nmP nmP_coe_eq_norm continuous_nmP)
open BaseChangeAndInduction.SupportCharacterSeparation
variable {x y : Pt} {ω : Chr x} {f : ℕ} {τ : ℂ}
theorem epsilon_character_ne_zero (c : Continuous ω) : tt x ω ≠ 0 := by
  have G := (WeilGroupRankOne.psi.std x).2
  have c1 : Continuous (1 : Chr x) := continuous_const
  obtain ⟨P, Pd, ε, d⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G (cuspidal_charClass c).pos (cuspidal_charClass c1).pos ((cuspidal_charClass c).gp G) ((cuspidal_charClass c1).gp G)
  have L := d.any (good_chr c) (good_chr c1)
  have t := (LocalCoefficients.tate11 x ω 1 _ _ _ c c1 Lc.RIso.refl Lc.RIso.refl G).2 _ _ _ L
  have ig := BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (cuspidal_charClass c).pos ((cuspidal_charClass c).gp G)
  have ig1 := BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (cuspidal_charClass c1).pos ((cuspidal_charClass c1).gp G)
  have m := LocalHarmonicAnalysis.Ja.mono_LE (good_chr c) (good_chr c1) G.1 G.2 ig.2.2 ig1.2.2 L
  intro h
  have e : ω * 1 = ω := MonoidHom.ext fun _ => mul_one _
  have e2 := (t 0).2.2
  rw [e, LocalCoefficients.Loc.eps ClassFieldsTheory.deligne41 c G] at e2
  exact m.ne 0 (e2.trans (by rw [show tate x ω (psi x) (sd x (psi x)) = 0 from h, zero_mul]))
theorem epsilonFactor_identity_of_unramified (u : IsUnramifiedOfDegree x y f) (hτ : IsPrimitiveRoot ((SymplecticTransfer.qv x.v : ℂ) ^ (-τ)) f) (c : Continuous ω) :
    (∏ j ∈ Finset.range f, tt x (ω * nu x (j * τ))) * tt y ((1 : Chr x).comp (nmP x y u.le.1)) =
      (∏ j ∈ Finset.range f, tt x (1 * nu x (j * τ))) * tt y (ω.comp (nmP x y u.le.1)) := by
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
  exact this
theorem exists_isPrimitiveRoot_cpow_neg (u : IsUnramifiedOfDegree x y f) : ∃ τ : ℂ, IsPrimitiveRoot ((SymplecticTransfer.qv x.v : ℂ) ^ (-τ)) f := by
  have f0 := u.sub.1
  have p := Complex.isPrimitiveRoot_exp _ f0.ne'
  obtain ⟨τ, e⟩ := ex_s x.v (p.ne_zero f0.ne')
  exact ⟨τ, e ▸ p⟩
theorem one_lt_residueCard (x : Pt) : 1 < (x.q : ℝ) := by
  have := SymplecticTransfer.one_lt_residueCard₇ x.v
  rw [show (x.q : ℝ) = SymplecticTransfer.qv x.v by exact_mod_cast ClassFieldsTheory.H.residueCard_cast_eq x]; exact this
theorem conductor_comp_norm_add_level_eq (u : IsUnramifiedOfDegree x y f) (c : Continuous ω) :
    (cond y (ω.comp (nmP x y u.le.1)) : ℤ) + nPsi y (psi y) = cond x ω + nPsi x (psi x) := by
  obtain ⟨τ, hτ⟩ := exists_isPrimitiveRoot_cpow_neg u
  have f0 := u.sub.1
  have n := continuous_nmP u.le
  have c1 : Continuous (1 : Chr x) := continuous_const
  have cs : Continuous (ω * nu x 1 : Chr x) := c.mul (nu_cont _)
  have A := epsilonFactor_identity_of_unramified u hτ c
  have B := epsilonFactor_identity_of_unramified u hτ cs
  have e1 : (ω * nu x 1).comp (nmP x y u.le.1) = ω.comp (nmP x y u.le.1) * nu y 1 := by
    rw [← absValuePow_comp_localNorm u.le]; rfl
  have e2 : ∀ j : ℕ, tt x (ω * nu x 1 * nu x (j * τ)) = tt x (ω * nu x (j * τ)) *
      ((((x.q : ℝ) ^ (-(cond x ω + nPsi x (psi x) : ℤ)) : ℝ) : ℂ)) := fun j => by
    rw [show ω * nu x 1 * nu x (j * τ) = ω * nu x (j * τ) * nu x 1 from MonoidHom.ext fun a => by
      simp only [MonoidHom.mul_apply]; ac_rfl, tt, E.tate_mul_normQuasicharacter, E.conductor_mul_normQuasicharacter, Complex.cpow_one]
  have e3 : tt y (ω.comp (nmP x y u.le.1) * nu y 1) = tt y (ω.comp (nmP x y u.le.1)) *
      ((((y.q : ℝ) ^ (-(cond y (ω.comp (nmP x y u.le.1)) + nPsi y (psi y) : ℤ)) : ℝ) : ℂ)) := by
    rw [tt, E.tate_mul_normQuasicharacter, Complex.cpow_one]
  simp only [e2, e1, e3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at B
  have Z : (∏ j ∈ Finset.range f, tt x (1 * nu x (j * τ))) * tt y (ω.comp (nmP x y u.le.1)) ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => epsilon_character_ne_zero (c1.mul (nu_cont _))) (epsilon_character_ne_zero (c.comp n))
  set T := tt y ((1 : Chr x).comp (nmP x y u.le.1))
  have C : (((((x.q : ℝ) ^ (-(cond x ω + nPsi x (psi x) : ℤ)) : ℝ) : ℂ)) ^ f) =
      ((((y.q : ℝ) ^ (-(cond y (ω.comp (nmP x y u.le.1)) + nPsi y (psi y) : ℤ)) : ℝ) : ℂ)) := by
    apply mul_left_cancel₀ Z
    rw [← A]
    linear_combination B - ((((y.q : ℝ) ^ (-(cond y (ω.comp (nmP x y u.le.1)) + nPsi y (psi y) : ℤ)) : ℝ) : ℂ)) * A
  have C' : ((x.q : ℝ) ^ (-(cond x ω + nPsi x (psi x) : ℤ))) ^ f =
      (y.q : ℝ) ^ (-(cond y (ω.comp (nmP x y u.le.1)) + nPsi y (psi y) : ℤ)) := by exact_mod_cast C
  rw [u.q, Nat.cast_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at C'
  have q1 := one_lt_residueCard x
  have := zpow_right_injective₀ (by linarith) q1.ne' C'
  have f1 : (f : ℤ) ≠ 0 := by exact_mod_cast f0.ne'
  apply mul_left_cancel₀ f1
  linarith
theorem conductor_comp_norm_of_unramified (u : IsUnramifiedOfDegree x y f) (c : Continuous ω) : cond y (ω.comp (nmP x y u.le.1)) = cond x ω := by
  have a := conductor_comp_norm_add_level_eq u c
  have k1 : Continuous (1 : Chr x) := continuous_const
  have b := conductor_comp_norm_add_level_eq u k1
  have c0 : cond x (1 : Chr x) = 0 := (ClassFieldsTheory.H.cond_zero continuous_const).2 fun _ _ => rfl
  have c1 : cond y ((1 : Chr x).comp (nmP x y u.le.1)) = 0 := (ClassFieldsTheory.H.cond_zero continuous_const).2 fun _ _ => rfl
  rw [c0, c1] at b
  omega
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalCoefficients.BaseChangeRankOne (nmP)
open LocalCoefficients.Loc (WeilGroupRankOne.psi)
open BaseChangeAndInduction.SupportCharacterSeparation
variable {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K}
theorem un_ptU_ptV_of_unr (hU : Unr k K) (w : AutomorphicTensorProduct.Pl K) : IsUnramifiedOfDegree (ptU h w) (ptV K w) (fd h w) :=
  ⟨pointUnder_le h w, fun g m => hU _ (ptV K w).max ⟨m.1, m.2⟩, by rw [ClassFieldsTheory.H.q_eq, ClassFieldsTheory.H.q_eq]; exact absNorm_eq_absNorm_placeUnder_pow₂ h w⟩
theorem conductor_compNorm_of_everywhere_unramified (hU : Unr k K) (w : AutomorphicTensorProduct.Pl K) {μ : Chr (ptV k (und h w))} (c : Continuous μ) :
    cond (ptV K w) (cN h w μ) = cond (ptV k (und h w)) μ := conductor_comp_norm_of_unramified (x := ptU h w) (y := ptV K w) (un_ptU_ptV_of_unr hU w) (ω := μ) c
theorem isPrimitiveRoot_unramifiedShift_of_pos (v : AutomorphicTensorProduct.Pl k) {f : ℕ} (f0 : 0 < f) : IsPrimitiveRoot ((SymplecticTransfer.qv v : ℂ) ^ (-(sh v f 1))) f := by
  have p := (Complex.isPrimitiveRoot_exp f f0.ne').inv
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := qne v
  have l0 : (Real.log (SymplecticTransfer.qv v) : ℂ) ≠ 0 := by
    have := Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ v)
    exact_mod_cast this.ne'
  have f1 : (f : ℂ) ≠ 0 := by exact_mod_cast f0.ne'
  have e : (SymplecticTransfer.qv v : ℂ) ^ (-(sh v f 1)) = (Complex.exp (2 * Real.pi * Complex.I / f))⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero q0, ← Complex.ofReal_log (SymplecticTransfer.residueCard_pos₃ v).le, ← Complex.exp_neg, sh]
    congr 1
    field_simp
    simp
  rw [e]; exact p
theorem unramifiedShift_eq_natCast_mul (v : AutomorphicTensorProduct.Pl k) (f j : ℕ) : sh v f j = j * sh v f 1 := by
  simp only [sh]; push_cast; ring
theorem gamma_normChar_eq_prod (hU : Unr k K) (w : AutomorphicTensorProduct.Pl K) (n0 : nPsi (ptV k (und h w)) (ψv (und h w)) = 0) (n1 : nPsi (ptV K w) (ψv w) = 0)
    {ω : Chr (ptV k (und h w))} (c : Continuous ω) :
    g1 (ptV K w) (cN h w ω) = ∏ j ∈ Finset.range (fd h w), g1 (ptV k (und h w)) (ω * nu _ (sh (und h w) (fd h w) j)) := by
  have u := un_ptU_ptV_of_unr (h := h) hU w
  refine (IsUnramifiedOfDegree.g1 (x := ptU h w) (y := ptV K w) u (ω := ω) (τ := sh (und h w) (fd h w) 1) (isPrimitiveRoot_unramifiedShift_of_pos _ (fd_pos h w)) n0 n1 c).trans (Finset.prod_congr rfl fun j _ => ?_)
  rw [unramifiedShift_eq_natCast_mul _ _ j]
  exact (g1_U _).trans (by rw [nu_U])
variable {E : Fld} [NumberField E]
theorem gam_ch_eq_g1 (u : AutomorphicTensorProduct.Pl E) {χ : Chr (ptV E u)} (c : Continuous χ) (s : ℂ) :
    gam (ch χ) (ch 1) (ψv u) s = g1 (ptV E u) (χ * nu _ s) := by
  have c1 : Continuous (1 : Chr (ptV E u)) := continuous_const
  rw [show gam (ch χ) (ch 1) (ψv u) s = g1 (ptV E u) (χ * 1 * nu _ s) from gamma_charClass_charClass c c1 s]
  congr 2
  exact MonoidHom.ext fun _ => mul_one _
theorem mer_gam_ch (u : AutomorphicTensorProduct.Pl E) {χ : Chr (ptV E u)} (c : Continuous χ) : IsMeromorphicNowhereLocallyZero (gam (ch χ) (ch 1) (ψv u)) := by
  have c1 : Continuous (1 : Chr (ptV E u)) := continuous_const
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good u
  exact BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_gamma G (cuspidal_charClass c).pos (cuspidal_charClass c1).pos ((cuspidal_charClass c).gp G) ((cuspidal_charClass c1).gp G)
theorem gamma_trivial_isobaric_eq (u : AutomorphicTensorProduct.Pl E) (χ : Chr (ptV E u)) (s : ℂ) : isobaricTwistedLocalGamma (oneI E) (oneI E) u χ s = gam (ch χ) (ch 1) (ψv u) s := by
  have e : χ * 1 = χ := MonoidHom.ext fun _ => mul_one _
  simp only [isobaricTwistedLocalGamma, isobaricSupport_one, multisetGammaFactor, Multiset.map_singleton, Multiset.prod_singleton, twist_charClass, e]
theorem gammaFactor_stability_trivial_form (I : In) (A : Isob E) (u : AutomorphicTensorProduct.Pl E) (m : ℕ) (hr : rank A = m + 1) :
    ∃ N, ∀ μ : Chr (ptV E u), Continuous μ → Even (cond (ptV E u) μ) → N ≤ cond (ptV E u) μ →
      MeromorphicEq (isobaricTwistedLocalGamma A (oneI E) u μ) fun s => gam (ch (μ * ccM (isobaricSupport A u))) (ch 1) (ψv u) s * gam (ch μ) (ch 1) (ψv u) s ^ m := by
  have kω : Continuous (ccM (isobaricSupport A u)) := continuous_multisetCentralChar (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global I.glob A u)
  have k1 : Continuous (1 : Chr (ptV E u)) := continuous_const
  have C1 : AllCuspidal ({ch 1} : Multiset (Cl (ptV E u))) := fun a m => by rw [Multiset.mem_singleton.1 m]; exact cuspidal_charClass k1
  obtain ⟨N, hN⟩ := I.stab (ptV E u) (ψv u) (isobaricSupport A u) (ch (ccM (isobaricSupport A u)) ::ₘ Multiset.replicate m (ch 1)) 1
    (multisetGammaFactor {ch 1} {ch 1} (ψv u)) (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good u) (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global I.glob A u)
    (fun a m => by
      rcases Multiset.mem_cons.1 m with rfl | m
      · exact cuspidal_charClass kω
      · rw [Multiset.eq_of_mem_replicate m]; exact cuspidal_charClass k1)
    (by
      have e1 := dim_charClass kω
      have e2 := dim_charClass k1
      rw [BaseChangeAndInduction.LocalBaseChange₃.rank_isobaricSupport_eq_rank I.glob, hr]
      simp only [rk, Multiset.map_cons, Multiset.map_replicate, Multiset.sum_cons, Multiset.sum_replicate, e1, e2]
      simp; omega)
    (by
      have e1 := centralChar_charClass kω
      have e2 := centralChar_charClass k1
      simp only [ccM, Multiset.map_cons, Multiset.map_replicate, Multiset.prod_cons, Multiset.prod_replicate]
      rw [e2]
      exact ((congrArg₂ (· * ·) e1 (one_pow _)).trans (mul_one _)).symm)
  refine ⟨N, fun μ c ev le => MeromorphicEq.trans (MeromorphicEq.trans ?_ (hN μ c ev le {ch 1} C1 ?_ ⟨1, 0, MeromorphicEq.of_eq fun s => ?_⟩).1) (MeromorphicEq.of_eq fun s => ?_)⟩
  · exact MeromorphicEq.of_eq fun s => by simp only [isobaricTwistedLocalGamma, isobaricSupport_one]
  · simp [rk, dim_charClass k1]
  · simp
  · have e : μ * 1 = μ := MonoidHom.ext fun _ => mul_one _
    simp only [multisetGammaFactor, Multiset.map_cons, Multiset.map_replicate, Multiset.map_singleton, Multiset.prod_singleton,
      Multiset.prod_cons, Multiset.prod_replicate, twist_charClass, e]
theorem isobaric_eq_zero_of_rank_eq_zero {A : Isob E} (h : rank A = 0) : A = 0 := Multiset.eq_zero_of_forall_notMem fun π hπ => by
  have a := Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk hπ)
  have e : (A.map CF.rk).sum = 0 := h
  exact Nat.lt_irrefl _ (lt_of_lt_of_le π.2 (a.trans e.le))
theorem const_eq_pow_succ_of_proportional {lam c P1 P2 G1 G2 : ℂ} (m : ℕ) (a : G1 * G2 ^ m = c * (P1 * P2 ^ m)) (l1 : G1 = lam * P1) (l2 : G2 = lam * P2)
    (n1 : G1 ≠ 0) (n2 : G2 ≠ 0) : c = lam ^ (m + 1) := by
  have p1 : P1 ≠ 0 := fun e => n1 (by rw [l1, e, mul_zero])
  have p2 : P2 ≠ 0 := fun e => n2 (by rw [l2, e, mul_zero])
  apply mul_right_cancel₀ (mul_ne_zero p1 (pow_ne_zero m p2))
  rw [← a, l1, l2]
  ring
theorem nBc (I : In) : NBc := by
  intro k K _ _ h hU lam hl
  refine ⟨?_, ?_⟩
  · filter_upwards [WeilGroupRankOne.psi.ae K, eventually_placeUnder (h := h) (WeilGroupRankOne.psi.ae k)] with w n1 n0
    have c1 : Continuous (1 : Chr (ptV k (und h w))) := continuous_const
    have k1 : Continuous (cN h w (1 : Chr (ptV k (und h w)))) := continuous_compNorm rfl c1
    have L := (hl w).2 1 c1
    have R : ∀ s, gam (ch (cN h w (1 : Chr (ptV k (und h w))))) (ch 1) (ψv w) s =
        ∏ j ∈ Finset.range (fd h w), gam (ch (1 : Chr (ptV k (und h w)))) (ch 1) (ψv (und h w)) (s + sh (und h w) (fd h w) j) := fun s => by
      have cs : Continuous ((1 : Chr (ptV k (und h w))) * nu _ s : Chr (ptV k (und h w))) := c1.mul (nu_cont s)
      have g := gamma_normChar_eq_prod hU w n0 n1 cs
      rw [gam_ch_eq_g1 w k1, ← characterCompNorm_nu (h := h) rfl, ← compNorm_mul₂, g]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [gam_ch_eq_g1 _ c1, nu_add]
      congr 1
      exact MonoidHom.ext fun a => mul_assoc _ _ _
    obtain ⟨s, a, b⟩ := (ev_cod.1 (L.and (mer_gam_ch w k1).ne) 0).exists
    simp only [gamma_trivial_isobaric_eq] at a
    rw [← R] at a
    exact (mul_right_cancel₀ b ((one_mul _).trans a)).symm
  · intro A A' w c uA uA' hw hc
    have rr : rank A' = rank A := ((I.wops k K h A A A' A').2 hw).2.1
    cases hr : rank A with
    | zero =>
      obtain rfl := isobaric_eq_zero_of_rank_eq_zero hr
      obtain rfl := isobaric_eq_zero_of_rank_eq_zero (rr.trans hr)
      have c1 : Continuous (1 : Chr (ptV k (und h w))) := continuous_const
      obtain ⟨s, a⟩ := (ev_cod.1 (hc.2 1 c1) 0).exists
      simpa [isobaricTwistedLocalGamma, isobaricSupport, multisetGammaFactor] using a.symm
    | succ m =>
      obtain ⟨N, hN⟩ := gammaFactor_stability_trivial_form I A (und h w) m hr
      obtain ⟨N', hN'⟩ := gammaFactor_stability_trivial_form I A' w m (rr.trans hr)
      obtain ⟨μ, cμ, -, ev, le⟩ := AutomorphicTensorProduct.TensorLocalData.ex_even (ptV k (und h w)) (max N N')
      have cd := conductor_compNorm_of_everywhere_unramified hU w cμ
      have cω : Continuous (ccM (isobaricSupport A (und h w))) := continuous_multisetCentralChar (BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global I.glob A _)
      have cμ' : Continuous (cN h w μ) := continuous_compNorm rfl cμ
      have cm : Continuous (μ * ccM (isobaricSupport A (und h w)) : Chr (ptV k (und h w))) := cμ.mul cω
      have cm' : Continuous (cN h w (μ * ccM (isobaricSupport A (und h w)))) := continuous_compNorm rfl cm
      have E1 := hN μ cμ ev ((le_max_left _ _).trans le)
      have E2 := hN' (cN h w μ) cμ' (cd ▸ ev) (cd ▸ (le_max_right _ _).trans le)
      rw [BaseChangeAndInduction.LocalBaseChange₃.centralCharacter_weakBaseChange I.glob hw w, ← compNorm_mul₂] at E2
      have E1' := MeromorphicEq.prod (Finset.range (fd h w)) fun j _ => E1.shift (sh (und h w) (fd h w) j)
      obtain ⟨s, a, b, d, l1, l2, n1, n2⟩ := (ev_cod.1 (E2.and ((hc.2 μ cμ).and (E1'.and (((hl w).2 _ cm).and
        (((hl w).2 _ cμ).and ((mer_gam_ch w cm').ne.and (mer_gam_ch w cμ').ne)))))) 0).exists
      simp only [gamma_trivial_isobaric_eq] at l1 l2
      beta_reduce at a b d
      rw [d, Finset.prod_mul_distrib, Finset.prod_pow] at b
      exact const_eq_pow_succ_of_proportional m (a.symm.trans b) l1 l2 n1 n2
end CMBaseChange
end
end
