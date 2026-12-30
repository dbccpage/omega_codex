import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SplitPlaces
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

theorem unr_hecke {K : CharactersWithLocalConditions.Fld} [NumberField K] {ψ : Hecke K} {v : AutomorphicTensorProduct.Pl K} (h : ψ.Unr v) :
    ∃ z, lch ψ v = nu (ptV K v) z := unr_of fun u hu => h u (by
  have := LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od (x := ptV K v) u
  rw [F.mem_completionUnits_iff_ord.1 hu, neg_zero, zpow_zero] at this; exact this)

theorem v0_factor {x : Pt} {θ μ : Chr x} (hθ : Continuous θ) {r : ℂ} (hμ : μ = nu x r) (z : ℂ) :
    gam (ch μ) (ch (θ * nu x z)) (psi x) = fun s' => gam (ch θ) (ch 1) (psi x) (s' + (z + r)) := by
  have G := WeilDeligneTheory.F.psi_good x
  have c1 : Cu (ch (1 : Chr x)) := cuspidal_charClass continuous_const
  have cμ : Cu (ch μ) := cuspidal_charClass (by rw [hμ]; exact nu_cont r)
  have hc : Continuous (θ * nu x z) := cont_mul hθ (nu_cont z)
  have e1 : ch (θ * nu x z) = tw (θ * nu x z) (ch 1) := by
    rw [twist_charClass]; exact congrArg ch (mul_one (θ * nu x z)).symm
  have e2 : θ * nu x z * nu x r = nu x (z + r) * θ := by
    rw [nu_add, mul_comm (nu x z * nu x r) θ, mul_assoc θ (nu x z) (nu x r)]
  rw [e1, ← gam_tw_move G hc cμ.pos c1.pos (cμ.gp G) (c1.gp G), twist_charClass, hμ, e2, ← twist_charClass,
    gam_nu G (z + r) (cuspidal_charClass hθ).pos c1.pos ((cuspidal_charClass hθ).gp G) (c1.gp G)]

theorem lp_v0 {x : Pt} {θ μ : Chr x} (hθ : Continuous θ) (hr : ∀ z, θ ≠ nu x z) {r : ℂ} (hμ : μ = nu x r) (z : ℂ) :
    AutomorphicTensorProduct.InverseLocalLPolynomial (psi x) (ch μ) (ch (θ * nu x z)) = 1 := by
  have G := WeilDeligneTheory.F.psi_good x
  have c1 : Cu (ch (1 : Chr x)) := cuspidal_charClass continuous_const
  have cμ : Cu (ch μ) := cuspidal_charClass (by rw [hμ]; exact nu_cont r)
  have hc : Continuous (θ * nu x z) := cont_mul hθ (nu_cont z)
  have e1 : ch (θ * nu x z) = tw (θ * nu x z) (ch 1) := by
    rw [twist_charClass]; exact congrArg ch (mul_one (θ * nu x z)).symm
  rw [e1, ← AutomorphicTensorProduct.lp_tw_move G cμ.pos c1.pos (cμ.gp G) (c1.gp G) hc, twist_charClass, hμ]
  refine lp_ram G (cont_mul hc (nu_cont r)) fun y e => hr (y - z - r) ?_
  have e' : θ * (nu x z * nu x r) = nu x y := (mul_assoc θ (nu x z) (nu x r)).symm.trans e
  have e'' : θ = nu x y * (nu x z * nu x r)⁻¹ := @eq_mul_inv_of_mul_eq (Chr x) _ _ _ _ e'
  rw [e'', ← nu_add, ← nu_neg, ← nu_add]; congr 1; ring

variable [Fact AutomorphicRepresentationsGL.CharCusp] {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem cpow_split (q : ℂ) (hq : q ≠ 0) (n : ℤ) (a z r : ℂ) :
    q ^ (-(n * (a + (z + r)))) = q ^ (-(n * z)) * ((q ^ (-r)) * q ^ (-a)) ^ n := by
  rw [mul_zpow, ← Complex.cpow_int_mul, ← Complex.cpow_int_mul, ← Complex.cpow_add _ _ hq,
    ← Complex.cpow_add _ _ hq]
  congr 1; ring

theorem v0_place (hG : Glob) (hE : LocalExponentBounds) (hP : AutomorphicTensorProduct.Places) (C : CycExt k k' 2 s σ η)
    (hU : ∀ v w e e', IsSplitCompletionIso (incl C.le) v w e → IsSplitCompletionIso (incl C.le) v w e' → e' = e)
    {π : Cusp k (Fin 2)} (hu : π.Unitary) {θ : Hecke k'} (hθ : UH θ) {v₀ : AutomorphicTensorProduct.Pl k} (hv₀ : SplitIn C.le v₀)
    (hs₀ : (π.loc v₀).Sph) (hram : ∀ w, und C.le w = v₀ → ∀ z, lch θ w ≠ nu (ptV k' w) z) :
    ∃ (K : ℂ) (F : AutomorphicTensorProduct.Pl k' → ℤ), ∀ (μ : Hecke k') (Sg : Cusp k (Fin 2)), UH μ → (∀ w, und C.le w = v₀ → μ.Unr w) →
      ExactInductionAtSplit C.le {cf (θ.hmul μ).cusp one_pos} {cf Sg two_pos} →
      (∀ s', evq v₀ (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v₀) (localComponentClass Sg v₀) (localComponentClass π v₀)) s' = 1) ∧
      (∀ s', evq v₀ (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v₀) (mirrorClass (localComponentClass Sg v₀)) (mirrorClass (localComponentClass π v₀))) s' = 1) ∧
      MeromorphicEq (gam (localComponentClass Sg v₀) (localComponentClass π v₀) (ψv v₀))
        (fun s' => K * ∏ w ∈ ov C.le v₀, ((μ.loc w (SymplecticTransfer.unif w) : ℂ) * (SymplecticTransfer.qv w : ℂ) ^ (-s')) ^ F w) := by
  obtain ⟨Z, hZ, hb, -⟩ := sph_supp hG hE hu hs₀
  have hex : ∀ w : AutomorphicTensorProduct.Pl k', ∃ (c : ℂ) (n : ℤ), und C.le w = v₀ →
      ∀ s', gam (ch (lch θ w)) (ch 1) (ψv w) s' = c * (SymplecticTransfer.qv w : ℂ) ^ (-(n * s')) := fun w => by
    by_cases h : und C.le w = v₀
    · obtain ⟨c, n, -, he⟩ := gam_ram (WeilDeligneTheory.F.psi_good (ptV k' w)) (continuous_heckeChar_localChar θ w) (hram w h)
      exact ⟨c, n, fun _ => he⟩
    · exact ⟨1, 0, fun h' => absurd h' h⟩
  choose cw nw hcw using hex
  refine ⟨∏ w ∈ ov C.le v₀, (Z.map fun z => cw w * (SymplecticTransfer.qv w : ℂ) ^ (-((nw w : ℂ) * z))).prod,
    fun w => (Z.card : ℤ) * nw w, fun μ Sg hμ hμu hX => ?_⟩
  have hr : ∀ w, und C.le w = v₀ → ∃ r, lch μ w = nu (ptV k' w) r := fun w h => unr_hecke (hμu w h)
  have hDw : ∀ w ∈ ov C.le v₀, TwistedBaseChangeLocalDatum C.le π θ w = Z.map fun z => ch (lch θ w * nu (ptV k' w) z) := fun w hw => by
    have h := mem_placesOver₆.1 hw; subst h; exact Dw_eq_map_of_supp_eq_unramified hs₀ hZ
  refine ⟨fun s' => ?_, fun s' => ?_, ?_⟩
  · rw [← split_place_L hG hE hP C hU hu hθ hμ hX hv₀ s']
    refine Finset.prod_eq_one fun w hw => ?_
    rw [hDw w hw, Multiset.map_map]
    obtain ⟨r, hr'⟩ := hr w (mem_placesOver₆.1 hw)
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    simp only [Function.comp]
    rw [lp_v0 (continuous_heckeChar_localChar θ w) (hram w (mem_placesOver₆.1 hw)) hr' z]; simp [evq]
  · rw [← dualL_prod_split_place hG hE hP C hU hu hθ hμ hX hv₀ s']
    refine Finset.prod_eq_one fun w hw => ?_
    rw [hDw w hw, Multiset.map_map]
    obtain ⟨r, hr'⟩ := hr w (mem_placesOver₆.1 hw)
    refine Multiset.prod_eq_one fun x hx => ?_
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx
    simp only [Function.comp]
    rw [classDual_character, classDual_character, mul_inv (lch θ w) (nu (ptV k' w) z), ← nu_neg,
      lp_v0 (cont_inv' (continuous_heckeChar_localChar θ w)) (ram_inv (hram w (mem_placesOver₆.1 hw))) (r := -r) (by rw [hr', nu_neg]) (-z)]
    simp [evq]
  · refine (split_place_gam hG hE hP C hU hu hX hv₀).symm.trans (MeromorphicEq.of_eq fun s' => ?_)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w hw => ?_
    obtain ⟨r, hr'⟩ := hr w (mem_placesOver₆.1 hw)
    have hq : ((SymplecticTransfer.qv w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ w).ne'
    rw [hDw w hw, Multiset.map_map]
    have hmu : (μ.loc w (SymplecticTransfer.unif w) : ℂ) = ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-r) := by
      have := nu_unif (x := ptV k' w) r
      rw [← hr'] at this; exact this
    have e1 : ∀ z, gam (ch (lch μ w)) (ch (lch θ w * nu (ptV k' w) z)) (ψv w) s' =
        cw w * ((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-((nw w : ℂ) * z)) * (((μ.loc w (SymplecticTransfer.unif w) : ℂ) * (SymplecticTransfer.qv w : ℂ) ^ (-s')) ^ nw w) := by
      intro z
      rw [v0_factor (continuous_heckeChar_localChar θ w) hr' z]
      simp only []
      rw [hcw w (mem_placesOver₆.1 hw), mul_assoc, cpow_split _ hq, hmu]
    simp only [Function.comp, e1]
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, ← zpow_natCast, ← zpow_mul,
      mul_comm (nw w)]
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open AutomorphicRepresentationsGL.Ld (IsNormPreservingLocalIso pψ)

variable [Fact AutomorphicRepresentationsGL.CharCusp] {k k' : Fld} [NumberField k] [NumberField k'] {s : G} {σ : k' ≃+* k'} {η : Hecke k}

theorem ae_unr (hG : Glob) {K : Fld} [NumberField K] (χ : Hecke K) :
    ∀ᶠ v in cofinite, ∃ z, lch χ v = nu (ptV K v) z := by
  have hae : ∀ᶠ u in cofinite, (χ.cusp.loc u).Sph := by
    by_cases hne : Nonempty (AutomorphicTensorProduct.Pl K)
    · obtain ⟨v⟩ := hne
      exact (hG _ 1 χ.cusp v one_pos).2.2.2.2.2.2.2.2.2.2.2.2
    · exact Filter.Eventually.of_forall fun x => (hne ⟨x⟩).elim
  refine hae.mono fun v hs => ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, h10, -⟩ := hG K 1 χ.cusp v one_pos
  obtain ⟨-, Z, -, hZ⟩ := h10 hs
  rw [BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂, (cuspidal_charClass (continuous_heckeChar_localChar χ v)).supp] at hZ
  obtain ⟨z, hz⟩ : ∃ z ∈ Z, ch (nu (ptV K v) z) = ch (lch χ v) := by
    have : ch (lch χ v) ∈ Z.map (fun z => ch (nu (ptV K v) z)) := hZ ▸ Multiset.mem_singleton_self _
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 this; exact ⟨z, hz, e⟩
  exact ⟨z, (charClass_injective hz.2).symm⟩

theorem gammaData_of_localFactors {S : Finset (AutomorphicTensorProduct.Pl k')} (φ : CD S 2) (μ : Hecke k') {P Pd ε} (h : φ.LE μ.cusp P Pd ε) {w : AutomorphicTensorProduct.Pl k'}
    (hw : w ∉ S) {a} (ha : a ∈ φ.D w) : BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv w) (ch (lch μ w)) a (P w a) (Pd w a) (ε w a) := by
  have G := WeilDeligneTheory.F.psi_good (ptV k' w)
  have cμ := cuspidal_charClass (continuous_heckeChar_localChar μ w)
  have e : cl (x := ptV k' w) (μ.cusp.loc w) = ch (lch μ w) := BaseChangeAndInduction.Ar.localComponentClass_heckeChar₂ μ w
  have g := (φ.gen w hw).1 a ha
  exact ⟨_, _, μ.cusp.loc w, a.out.2, BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (by rw [e]; exact cμ.pos) (by rw [e]; exact cμ.gp G),
    BaseChangeAndInduction.G.irreducibleGeneric_of_generic_class (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact g.1) (by rw [LocalHarmonicAnalysis.LinkedSegments.cl_out]; exact g.2), e, LocalHarmonicAnalysis.LinkedSegments.cl_out a, h w hw a ha⟩

theorem eps_of' {x : Pt} {P Pd : ℂ[X]} (hP : P.eval 0 = 1) (hPd : Pd.eval 0 = 1) {ε ε' : ℂ → ℂ} (hε : Continuous ε)
    (hε' : Continuous ε') (c : ℂ)
    (h : MeromorphicEq (fun s => ε s * evq x.v P s / evq x.v Pd (1 - s)) fun s => c * (ε' s * evq x.v P s / evq x.v Pd (1 - s))) :
    ∀ s, ε s = c * ε' s := by
  have e : MeromorphicEq ε fun s => c * ε' s := by
    refine (h.and ((BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := x) hP).ne.and (eventually_evq_one_sub_ne_zero (x := x) hPd))).mono fun s ⟨hs, h1, h2⟩ => ?_
    have : ε s * (evq x.v P s / evq x.v Pd (1 - s)) = c * ε' s * (evq x.v P s / evq x.v Pd (1 - s)) := by
      simp only at hs; rw [mul_div_assoc, mul_div_assoc] at hs; rw [hs, mul_assoc]
    exact mul_right_cancel₀ (div_ne_zero h1 h2) this
  exact congrFun (e.eq_of_cont hε (continuous_const.mul hε'))

theorem cont_eps {w : AutomorphicTensorProduct.Pl k'} {D : Multiset (Cl (ptV k' w))} {b} {P Pd : Cl (ptV k' w) → ℂ[X]} {ε : Cl (ptV k' w) → ℂ → ℂ}
    (h : ∀ a ∈ D, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv w) b a (P a) (Pd a) (ε a)) : Continuous fun s' => (D.map fun a => ε a s').prod :=
  continuous_multiset_prod D fun a ha => mono_cont (x := ptV k' w) ((h a ha).mono (WeilDeligneTheory.F.psi_good _))

theorem eps_place {W : Finset (AutomorphicTensorProduct.Pl k')} {D : ∀ w, Multiset (Cl (ptV k' w))} {b : ∀ w, Cl (ptV k' w)}
    {P Pd : ∀ w, Cl (ptV k' w) → ℂ[X]} {ε : ∀ w, Cl (ptV k' w) → ℂ → ℂ}
    (h : ∀ w ∈ W, ∀ a ∈ D w, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv w) (b w) a (P w a) (Pd w a) (ε w a))
    {v : AutomorphicTensorProduct.Pl k} {A B : Cl (ptV k v)} (hA : 0 < dm A) (hB : 0 < dm B) (kA : IsGenericClass (ψv v) A) (kB : IsGenericClass (ψv v) B) (κ : ℂ)
    (hL : ∀ s', ∏ w ∈ W, ((D w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (b w) a) s').prod = evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) A B) s')
    (hLd : ∀ s', ∏ w ∈ W, ((D w).map fun a => evq w (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv w) (mirrorClass (b w)) (mirrorClass a)) s').prod =
      evq v (AutomorphicTensorProduct.InverseLocalLPolynomial (ψv v) (mirrorClass A) (mirrorClass B)) s')
    (hγ : MeromorphicEq (fun s' => ∏ w ∈ W, ((D w).map fun a => gam (b w) a (ψv w) s').prod) fun s' => κ * gam A B (ψv v) s') :
    ∀ s', ∏ w ∈ W, ((D w).map fun a => ε w a s').prod = κ * Ep (ψv v) A B s' := by
  have G := WeilDeligneTheory.F.psi_good (ptV k v)
  have d := gammaData_classEpsilonFactor G hA hB kA kB
  refine eps_of' (x := ptV k v) d.one.1 d.one.2 (continuous_finsetProd _ fun w hw => cont_eps (h w hw))
    (mono_cont (d.mono G)) κ (MeromorphicEq.trans (MeromorphicEq.of_eq fun s' => ?_) (hγ.trans (MeromorphicEq.of_eq fun s' => by rw [d.gam G])))
  show _ * evq v _ s' / evq v _ (1 - s') = _
  rw [← hL, ← hLd, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun w hw => ?_
  rw [← Multiset.prod_map_mul, ← Multiset.prod_map_div]
  refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
  have Gw := WeilDeligneTheory.F.psi_good (ptV k' w)
  rw [(h w hw a ha).gam Gw, AutomorphicTensorProduct.lp_eq Gw (h w hw a ha), AutomorphicTensorProduct.lp_dual Gw (h w hw a ha)]; rfl

theorem regroup (h : k ≤ k') {S : Finset (AutomorphicTensorProduct.Pl k')} {v₀ : AutomorphicTensorProduct.Pl k} (hS : ∀ w, w ∈ S ↔ und h w = v₀)
    {g : AutomorphicTensorProduct.Pl k' → ℂ} {L : AutomorphicTensorProduct.Pl k → ℂ} {E : ℂ} (h0 : L v₀ = 1) (hL : ∀ v, v ≠ v₀ → ∏ w ∈ ov h v, g w = L v)
    (hm : Multipliable fun w : {w // w ∉ S} => (g w)⁻¹) (hE : HasProd (fun v => (L v)⁻¹) E) :
    HasProd (fun w : {w // w ∉ S} => (g w)⁻¹) E := by
  refine BaseChangeAndInduction.Ai.hasProd_ungroup (fun w : {w // w ∉ S} => und h w.1) (fun v => (ov h v).subtype (· ∉ S))
    (fun w v => by rw [Finset.mem_subtype, mem_placesOver₆]) hm ?_
  convert hE using 2 with v
  rw [Finset.prod_subtype_eq_prod_filter (f := fun w => (g w)⁻¹)]
  by_cases hv : v = v₀
  · rw [Finset.filter_false_of_mem fun w hw hn => hn ((hS w).2 ((mem_placesOver₆.1 hw).trans hv)), hv, h0]; simp
  · rw [Finset.filter_true_of_mem (p := (· ∉ S)) fun w hw hn => hv ((mem_placesOver₆.1 hw).symm.trans ((hS w).1 hn)), Finset.prod_inv_distrib, hL v hv]
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
