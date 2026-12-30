import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.InducedCuspForm
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.ConverseTheorem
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

variable {x : Pt} {ψ : AddChar x.K Circle}

theorem thc_ch_one : mirrorClass (ch (1 : Chr x)) = ch 1 := by rw [classDual_character]; congr 1

theorem lp_ram (G : GoodPsi x ψ) {χ : Chr x} (hc : Continuous χ) (hr : ∀ z, χ ≠ nu x z) :
    AutomorphicTensorProduct.InverseLocalLPolynomial ψ (ch χ) (ch 1) = 1 := by
  have c1 : Cu (ch (1 : Chr x)) := cuspidal_charClass continuous_const
  have c0 : Cu (ch χ) := cuspidal_charClass hc
  refine BaseChangeAndInduction.G.one_of (x := x) (AutomorphicTensorProduct.lp_one G c0.pos c1.pos (c0.gp G) (c1.gp G)) fun s h0 => ?_
  have hne := AutomorphicTensorProduct.ne0 (AutomorphicTensorProduct.lp_one G c0.pos c1.pos (c0.gp G) (c1.gp G))
  rw [AutomorphicTensorProduct.evq_eq_zero_iff_rootMultiplicity_ne_zero hne, AutomorphicTensorProduct.rootMultiplicity_lPolynomial_cuspidal G c0 c1] at h0
  apply h0
  simp only [FF, Multiset.map_singleton, scalarProduct_singleton_left, Multiset.count_singleton, thc_ch_one, twist_charClass]
  rw [if_neg]
  intro e
  have e' : nu x s * χ = 1 := charClass_injective e
  have e'' : χ = (nu x s)⁻¹ := @eq_inv_of_mul_eq_one_right (Chr x) _ _ _ e'
  exact hr (-s) (by rw [nu_neg]; exact e'')

theorem ram_inv {χ : Chr x} (hr : ∀ z, χ ≠ nu x z) : ∀ z, χ⁻¹ ≠ nu x z := fun z e =>
  hr (-z) (by rw [nu_neg, ← e]; exact (inv_inv χ).symm)

theorem gam_ram (G : GoodPsi x ψ) {χ : Chr x} (hc : Continuous χ) (hr : ∀ z, χ ≠ nu x z) :
    ∃ (c : ℂ) (n : ℤ), c ≠ 0 ∧ ∀ s, gam (ch χ) (ch 1) ψ s = c * (SymplecticTransfer.qv x.v : ℂ) ^ (-(n * s)) := by
  have c1 : Cu (ch (1 : Chr x)) := cuspidal_charClass continuous_const
  have c0 : Cu (ch χ) := cuspidal_charClass hc
  obtain ⟨ε, hd⟩ := AutomorphicTensorProduct.lp_spec' G c0.pos c1.pos (c0.gp G) (c1.gp G)
  obtain ⟨c, n, c0', he⟩ := hd.mono G
  refine ⟨c, n, c0', fun s => ?_⟩
  rw [hd.gam G, lp_ram G hc hr, classDual_character, thc_ch_one, lp_ram G (hc.inv) (ram_inv hr)]
  simp [evq, he s]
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

variable {x y : Pt} {c : y.K ≃+* x.K}

theorem gammaData_pull (h : IsNormPreservingLocalIso c) {ψ : AddChar x.K Circle} {a b : Cl x} {P Pd : ℂ[X]} {ε : ℂ → ℂ} (d : BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε) :
    BaseChangeAndInduction.G.IsClassRankinSelbergData (pψ c ψ) (pull c.toRingHom a) (pull c.toRingHom b) P Pd ε := by
  obtain ⟨n, m, ρ, ρ', ⟨n0, g, w⟩, ⟨m0, g', w'⟩, rfl, rfl, L⟩ := d
  refine ⟨n, m, AutomorphicRepresentationsGL.Ld.pull c ρ, AutomorphicRepresentationsGL.Ld.pull c ρ', ⟨n0, (good_pull_iff h).2 g, generic_pull w⟩,
    ⟨m0, (good_pull_iff h).2 g', generic_pull w'⟩, ?_, ?_, (le_pull_iff h).2 L⟩
  · rw [pull_cl, pullbackRep_eq_pull]
  · rw [pull_cl, pullbackRep_eq_pull]

theorem lp_pull (h : IsNormPreservingLocalIso c) {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {a b : Cl x} (ha : 0 < dm a) (hb : 0 < dm b)
    (ka : IsGenericClass ψ a) (kb : IsGenericClass ψ b) : AutomorphicTensorProduct.InverseLocalLPolynomial (pψ c ψ) (pull c.toRingHom a) (pull c.toRingHom b) = AutomorphicTensorProduct.InverseLocalLPolynomial ψ a b := by
  obtain ⟨ε, d⟩ := AutomorphicTensorProduct.lp_spec' G ha hb ka kb
  exact AutomorphicTensorProduct.lp_eq (goodPsi_pull h G) (gammaData_pull h d)

theorem irreducible_product_chars_of_small_exponent {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) (X : Multiset (Chr x))
    (hc : ∀ χ ∈ X, Continuous χ) (hb : ∀ χ ∈ X, ∃ t : ℝ, |t| < 1 / 2 ∧ ∀ u, ‖(χ u : ℂ)‖ = ‖(u : x.K)‖ ^ t) :
    IrrM ψ (X.map ch) := by
  refine AutomorphicTensorProduct.irreducible_multiset_of_small_segments G (fun a ha => ?_) fun a ha => ?_
  · obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 ha
    exact ⟨(cuspidal_charClass (hc χ hχ)).pos, (cuspidal_charClass (hc χ hχ)).gp G⟩
  · obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 ha
    have cu := cuspidal_charClass (hc χ hχ)
    obtain ⟨t, ht, hn⟩ := hb χ hχ
    refine ⟨{(ch χ, 0)}, by simpa [AutomorphicTensorProduct.segmentClass_zero cu] using AutomorphicTensorProduct.isUnlinkedSegmentProduct_qs_singleton (p := (ch χ, 0)) cu, AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.2 fun p hp => ?_⟩
    rw [Multiset.mem_singleton] at hp; subst hp
    refine ⟨cu, ?_⟩
    rw [AutomorphicTensorProduct.Ex.nx cu.pos (t := t) fun u => by rw [centralChar_charClass (hc χ hχ), dim_charClass (hc χ hχ), hn]; simp]
    exact ht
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

variable {X Y : Pt} {c : Y.K ≃+* X.K} {ψ : AddChar X.K Circle}

theorem lp_factor (h : IsNormPreservingLocalIso c) (G : GoodPsi X ψ) {μ θ : Chr X} (hμ : Continuous μ) (hθ : Continuous θ) {b : Cl X}
    (hb : 0 < dm b) (kb : IsGenericClass ψ b) :
    AutomorphicTensorProduct.InverseLocalLPolynomial ψ (ch μ) (tw θ b) = AutomorphicTensorProduct.InverseLocalLPolynomial (pψ c ψ) (pull c.toRingHom (ch (θ * μ))) (pull c.toRingHom b) := by
  have cμ := cuspidal_charClass hμ
  rw [← AutomorphicTensorProduct.lp_tw_move G cμ.pos hb (cμ.gp G) kb hθ, twist_charClass,
    lp_pull h G (cuspidal_charClass (hθ.mul hμ)).pos hb ((cuspidal_charClass (hθ.mul hμ)).gp G) kb]

theorem gam_factor (h : IsNormPreservingLocalIso c) (G : GoodPsi X ψ) {μ θ : Chr X} (hμ : Continuous μ) (hθ : Continuous θ) {b : Cl X}
    (hb : 0 < dm b) (kb : IsGenericClass ψ b) :
    gam (ch μ) (tw θ b) ψ = gam (pull c.toRingHom (ch (θ * μ))) (pull c.toRingHom b) (pψ c ψ) := by
  have cμ := cuspidal_charClass hμ
  rw [← gam_tw_move G hθ cμ.pos hb (cμ.gp G) kb, twist_charClass,
    gam_pull h G (cuspidal_charClass (hθ.mul hμ)).pos hb ((cuspidal_charClass (hθ.mul hμ)).gp G) kb]

theorem sum_single {ι α : Type*} (W : Finset ι) (f : ι → α) : ∑ i ∈ W, ({f i} : Multiset α) = W.val.map f := by
  rw [Finset.sum_eq_multiset_sum]
  have := Multiset.sum_map_singleton (W.val.map f)
  rwa [Multiset.map_map] at this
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

variable {X Y : Pt} {c : Y.K ≃+* X.K} {ψ : AddChar X.K Circle} {ψ' : AddChar Y.K Circle}

theorem evalAtQ_multiset_prod {x : Pt} (M : Multiset ℂ[X]) (s : ℂ) : evq x.v M.prod s = (M.map fun P => evq x.v P s).prod := by
  simp only [evq, Polynomial.eval_multiset_prod]

theorem bind_supp_self {x : Pt} {a : Cl x} (ha : 0 < dm a) : (supp a).bind supp = supp a := by
  rw [Multiset.bind_congr (g := fun b => {b}) fun b hb => (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp ha b hb).supp, Multiset.bind_singleton,
    Multiset.map_id']

theorem cont_mul {x : Pt} {χ χ' : Chr x} (h : Continuous χ) (h' : Continuous χ') : Continuous (χ * χ') := by
  show Continuous fun u => χ u * χ' u; exact h.mul h'

theorem generic_support {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {a : Cl x} (ha : 0 < dm a) : AllClassesGenericPosDim ψ (supp a) :=
  fun b hb => ⟨(LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp ha b hb).pos, (LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp ha b hb).gp G⟩

theorem split_sph_L (h : IsNormPreservingLocalIso c) (G : GoodPsi X ψ) (G' : GoodPsi Y ψ') (hψ : pψ c ψ = ψ')
    (hnu : ∀ z, pull c.toRingHom (ch (nu X z)) = ch (nu Y z)) {μ θ : Chr X} (hμ : Continuous μ) (hθ : Continuous θ)
    {Z : Multiset ℂ} {a : Cl Y} (ha : 0 < dm a) (ka : IsGenericClass ψ' a) (hZ : supp a = Z.map fun z => ch (nu Y z))
    (hI : IrrM ψ' (supp a)) (s : ℂ) :
    (Z.map fun z => evq X.v (AutomorphicTensorProduct.InverseLocalLPolynomial ψ (ch μ) (ch (θ * nu X z))) s).prod =
      evq Y.v (AutomorphicTensorProduct.InverseLocalLPolynomial ψ' (pull c.toRingHom (ch (θ * μ))) a) s := by
  have hT := cuspidal_pull_class h (cuspidal_charClass (cont_mul hθ hμ))
  have e1 : ∀ z, evq X.v (AutomorphicTensorProduct.InverseLocalLPolynomial ψ (ch μ) (ch (θ * nu X z))) s =
      evq Y.v (AutomorphicTensorProduct.InverseLocalLPolynomial ψ' (pull c.toRingHom (ch (θ * μ))) (ch (nu Y z))) s := fun z => by
    rw [← twist_charClass, lp_factor h G hμ hθ (cuspidal_charClass (nu_cont z)).pos ((cuspidal_charClass (nu_cont z)).gp G), hψ, hnu, evq_eq_of_transport h]
  rw [Multiset.map_congr rfl fun z _ => e1 z, AutomorphicTensorProduct.lp_comm G' hT.pos ha (hT.gp G') ka,
    AutomorphicTensorProduct.lp_irr G' (generic_support G' ha) hI ha ka (bind_supp_self ha).symm hT.pos (hT.gp G'), AutomorphicTensorProduct.LpM, evalAtQ_multiset_prod, hZ]
  simp only [Multiset.map_map, Function.comp, Multiset.map_singleton, Multiset.prod_singleton]
  refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
  rw [AutomorphicTensorProduct.lp_comm G' hT.pos (cuspidal_charClass (nu_cont z)).pos (hT.gp G') ((cuspidal_charClass (nu_cont z)).gp G')]

theorem localL_split_nonspherical (h : IsNormPreservingLocalIso c) (G : GoodPsi X ψ) (hψ : pψ c ψ = ψ') {μ θ : Chr X} (hμ : Continuous μ)
    (hθ : Continuous θ) {a : Cl Y} (ha : 0 < dm a) (ka : IsGenericClass ψ' a) (s : ℂ) :
    evq X.v (AutomorphicTensorProduct.InverseLocalLPolynomial ψ (ch μ) (tw θ (pull c.symm.toRingHom a))) s =
      evq Y.v (AutomorphicTensorProduct.InverseLocalLPolynomial ψ' (pull c.toRingHom (ch (θ * μ))) a) s := by
  have kb : IsGenericClass ψ (pull c.symm.toRingHom a) := by
    have := generic_pull_class h.symm ka; rwa [← hψ, pψ_symm] at this
  rw [lp_factor h G hμ hθ (by rw [rank_pull_class h.symm]; exact ha) kb, pull_symm', hψ, evq_eq_of_transport h]

theorem comb_L (G' : GoodPsi Y ψ') {ι : Type*} (W : Finset ι) (T : ι → Cl Y) {a b : Cl Y}
    (ha : 0 < dm a) (ka : IsGenericClass ψ' a) (hb : 0 < dm b) (kb : IsGenericClass ψ' b) (hs : supp b = W.val.map T)
    (hI : IrrM ψ' (supp b)) (s : ℂ) :
    ∏ i ∈ W, evq Y.v (AutomorphicTensorProduct.InverseLocalLPolynomial ψ' (T i) a) s = evq Y.v (AutomorphicTensorProduct.InverseLocalLPolynomial ψ' b a) s := by
  rw [AutomorphicTensorProduct.lp_irr G' (generic_support G' hb) hI hb kb (bind_supp_self hb).symm ha ka, AutomorphicTensorProduct.LpM, evalAtQ_multiset_prod, hs]
  simp only [Multiset.map_map, Function.comp, Multiset.map_singleton, Multiset.prod_singleton]
  rfl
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

variable {X Y : Pt} {c : Y.K ≃+* X.K} {ψ : AddChar X.K Circle} {ψ' : AddChar Y.K Circle}

theorem split_sph_gam (h : IsNormPreservingLocalIso c) (G : GoodPsi X ψ) (G' : GoodPsi Y ψ') (hψ : pψ c ψ = ψ')
    (hnu : ∀ z, pull c.toRingHom (ch (nu X z)) = ch (nu Y z)) {μ θ : Chr X} (hμ : Continuous μ) (hθ : Continuous θ)
    {Z : Multiset ℂ} {a : Cl Y} (ha : 0 < dm a) (ka : IsGenericClass ψ' a) (hZ : supp a = Z.map fun z => ch (nu Y z)) :
    MeromorphicEq (fun s => (Z.map fun z => gam (ch μ) (ch (θ * nu X z)) ψ s).prod)
      (gam (pull c.toRingHom (ch (θ * μ))) a ψ') := by
  have hT := cuspidal_pull_class h (cuspidal_charClass (cont_mul hθ hμ))
  have e1 : ∀ z, gam (ch μ) (ch (θ * nu X z)) ψ = gam (pull c.toRingHom (ch (θ * μ))) (ch (nu Y z)) ψ' := fun z => by
    rw [← twist_charClass, gam_factor h G hμ hθ (cuspidal_charClass (nu_cont z)).pos ((cuspidal_charClass (nu_cont z)).gp G), hψ, hnu]
  refine MeromorphicEq.symm ((gam_supp G' hT.pos ha (hT.gp G') ka).trans (MeromorphicEq.of_eq fun s => ?_))
  rw [hT.supp, hZ]
  simp only [multisetGammaFactor, Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_map, Function.comp, e1]

theorem gammaFactor_twist_pull (h : IsNormPreservingLocalIso c) (G : GoodPsi X ψ) (hψ : pψ c ψ = ψ') {μ θ : Chr X} (hμ : Continuous μ)
    (hθ : Continuous θ) {a : Cl Y} (ha : 0 < dm a) (ka : IsGenericClass ψ' a) :
    gam (ch μ) (tw θ (pull c.symm.toRingHom a)) ψ = gam (pull c.toRingHom (ch (θ * μ))) a ψ' := by
  have kb : IsGenericClass ψ (pull c.symm.toRingHom a) := by
    have := generic_pull_class h.symm ka; rwa [← hψ, pψ_symm] at this
  rw [gam_factor h G hμ hθ (by rw [rank_pull_class h.symm]; exact ha) kb, pull_symm', hψ]

theorem comb_gam (G' : GoodPsi Y ψ') {ι : Type*} (W : Finset ι) (T : ι → Cl Y) {a b : Cl Y}
    (ha : 0 < dm a) (ka : IsGenericClass ψ' a) (hb : 0 < dm b) (kb : IsGenericClass ψ' b) (hs : supp b = W.val.map T) :
    MeromorphicEq (fun s => ∏ i ∈ W, gam (T i) a ψ' s) (gam b a ψ') := by
  refine MeromorphicEq.symm ((gam_supp_left G' hb ha kb ka).trans (MeromorphicEq.of_eq fun s => ?_))
  rw [hs]
  simp only [multisetGammaFactor, Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_map, Function.comp]
  rfl
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter Complex Polynomial Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)

variable {x : Pt}

theorem eventually_evq_one_sub_ne_zero {P : ℂ[X]} (h : P.eval 0 = 1) : ∀ᶠ s in codiscrete ℂ, evq x.v P (1 - s) ≠ 0 := by
  let φ : ℂ ≃ₜ ℂ := (Homeomorph.subLeft (1 : ℂ))
  exact (cod_homeo φ).eventually (BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := x) h).ne

theorem mono_cont {ε : ℂ → ℂ} (h : LocalHarmonicAnalysis.Ja.Mono x.v ε) : Continuous ε := (BaseChangeAndInduction.G.mono_diff h).continuous

theorem eps_of {P Pd : ℂ[X]} (hP : P.eval 0 = 1) (hPd : Pd.eval 0 = 1) {ε ε' : ℂ → ℂ} (hε : LocalHarmonicAnalysis.Ja.Mono x.v ε)
    (hε' : LocalHarmonicAnalysis.Ja.Mono x.v ε') (c : ℂ)
    (h : MeromorphicEq (fun s => ε s * evq x.v P s / evq x.v Pd (1 - s)) fun s => c * (ε' s * evq x.v P s / evq x.v Pd (1 - s))) :
    ∀ s, ε s = c * ε' s := by
  have e : MeromorphicEq ε fun s => c * ε' s := by
    refine (h.and ((BaseChangeAndInduction.G.isMeromorphicNowhereLocallyZero_evalQPow (x := x) hP).ne.and (eventually_evq_one_sub_ne_zero (x := x) hPd))).mono fun s ⟨hs, h1, h2⟩ => ?_
    have h3 : evq x.v P s / evq x.v Pd (1 - s) ≠ 0 := div_ne_zero h1 h2
    have : ε s * (evq x.v P s / evq x.v Pd (1 - s)) = c * ε' s * (evq x.v P s / evq x.v Pd (1 - s)) := by
      simp only at hs; rw [mul_div_assoc, mul_div_assoc] at hs; rw [hs, mul_assoc]
    exact mul_right_cancel₀ h3 this
  exact congrFun (e.eq_of_cont (mono_cont hε) (continuous_const.mul (mono_cont hε'))) 
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
section
open NumberField Filter Complex Polynomial Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace BaseChangeAndInduction.QuadraticBaseChangeDatum
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct

variable {k k' : Fld} [NumberField k] [NumberField k']

theorem finprod_regroup (h : k ≤ k') (S : Finset (AutomorphicTensorProduct.Pl k')) (v₀ : AutomorphicTensorProduct.Pl k) (hS : ∀ w, w ∈ S ↔ und h w = v₀)
    (F : Finset (AutomorphicTensorProduct.Pl k)) (g : AutomorphicTensorProduct.Pl k' → ℂ) (hg : ∀ w, und h w ∉ F → g w = 1) :
    ∏ᶠ w : {w // w ∉ S}, g w = ∏ v ∈ F.erase v₀, ∏ w ∈ ov h v, g w := by
  set Wf : Finset (AutomorphicTensorProduct.Pl k') := (F.erase v₀).biUnion (ov h) with hWf
  have hdisj : (↑(F.erase v₀) : Set (AutomorphicTensorProduct.Pl k)).PairwiseDisjoint (ov h) := by
    intro v _ v' _ hvv'
    refine Finset.disjoint_left.2 fun w hw hw' => hvv' ?_
    rw [mem_placesOver₆] at hw hw'; rw [← hw, ← hw']
  rw [← Finset.prod_biUnion hdisj]
  have hsub : ∀ w ∈ Wf, w ∉ S := fun w hw => by
    obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 hw
    rw [hS, mem_placesOver₆.1 hw]; exact (Finset.mem_erase.1 hv).1
  rw [finprod_eq_prod_of_mulSupport_subset (s := Wf.subtype (fun w => w ∉ S))]
  · rw [Finset.prod_subtype_eq_prod_filter, Finset.filter_true_of_mem hsub]
  · intro w hw
    rw [Function.mem_mulSupport] at hw
    rw [Finset.mem_coe, Finset.mem_subtype, hWf, Finset.mem_biUnion]
    refine ⟨und h w.1, Finset.mem_erase.2 ⟨fun e => w.2 ((hS _).2 e), ?_⟩, mem_placesOver₆.2 rfl⟩
    by_contra hF; exact hw (hg _ hF)

theorem ev_ne' {bb : ℂ → ℂ} (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0) (z : ℂ) : ∀ᶠ u in 𝓝[≠] z, bb u ≠ 0 := by
  rcases (hb.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso; apply hb0
    have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := bb) (U := Set.univ)
      (fun w _ => hb.analyticAt w) isPreconnected_univ (Set.mem_univ z) h
    funext w; exact this (Set.mem_univ w)
  · exact h

theorem eq_of_ne_zero {f g bb : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hb : Differentiable ℂ bb) (hb0 : bb ≠ 0) (h : ∀ s ∈ U, bb s ≠ 0 → f s = g s) : ∀ s ∈ U, f s = g s := by
  intro s hs
  have hev : ∀ᶠ u in 𝓝[≠] s, f u = g u := by
    filter_upwards [ev_ne' hb hb0 s, nhdsWithin_le_nhds (hU.mem_nhds hs)] with u hu hu' using h u hu' hu
  have h1 := ((hf.continuousAt (hU.mem_nhds hs)).tendsto).mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
  have h2 := ((hg.continuousAt (hU.mem_nhds hs)).tendsto).mono_left (nhdsWithin_le_nhds (s := {s}ᶜ))
  exact tendsto_nhds_unique (h1.congr' hev) h2

theorem functionalEquation_on_strip (h : k ≤ k') (S : Finset (AutomorphicTensorProduct.Pl k')) (v₀ : AutomorphicTensorProduct.Pl k) (hS : ∀ w, w ∈ S ↔ und h w = v₀)
    (E Ed a b γ : ℂ → ℂ) (εS : AutomorphicTensorProduct.Pl k → ℂ → ℂ) (εD : AutomorphicTensorProduct.Pl k' → ℂ → ℂ) (κ : AutomorphicTensorProduct.Pl k → ℂ)
    (hE : Continuous E) (hEd : Continuous Ed) (hbd : Differentiable ℂ b) (hb0 : b ≠ 0)
    (hκ0 : ∀ v, κ v ≠ 0) (hκv : κ v₀ = 1) (F : Finset (AutomorphicTensorProduct.Pl k)) (hF0 : v₀ ∈ F) (hFκ : ∀ v ∉ F, κ v = 1)
    (hFD : ∀ w, und h w ∉ F → εD w = 1) (hεD : ∀ w, Continuous (εD w)) (hεS : Continuous (εS v₀))
    (hFE : ∀ s, E s * b s = a s * (∏ᶠ v, εS v s) * Ed (1 - s))
    (hloc : ∀ v, v ≠ v₀ → ∀ s, ∏ w ∈ ov h v, εD w s = κ v * εS v s)
    (U : Set ℂ) (hU : IsOpen U) (hγ : ContinuousOn γ U) (hA : ∀ s ∈ U, a s = b s * (∏ᶠ v, κ v) * γ s) :
    ∀ s ∈ U, E s = γ s * εS v₀ s * (∏ᶠ w : {w // w ∉ S}, εD w s) * Ed (1 - s) := by
  have hS' : ∀ v, v ≠ v₀ → ∀ s, εS v s = (κ v)⁻¹ * ∏ w ∈ ov h v, εD w s := fun v hv s => by
    rw [hloc v hv s, ← mul_assoc, inv_mul_cancel₀ (hκ0 v), one_mul]
  have hSF : ∀ v ∉ F, ∀ s, εS v s = 1 := fun v hv s => by
    have hv0 : v ≠ v₀ := fun e => hv (e ▸ hF0)
    rw [hS' v hv0, hFκ v hv, inv_one, one_mul]
    exact Finset.prod_eq_one fun w hw => by rw [hFD w (by rwa [mem_placesOver₆.1 hw])]; rfl
  have hPi : ∀ s, ∏ᶠ v, εS v s = εS v₀ s * ∏ v ∈ F.erase v₀, ((κ v)⁻¹ * ∏ w ∈ ov h v, εD w s) := fun s => by
    rw [finprod_eq_prod_of_mulSupport_subset (s := F) _ fun v hv => by
      by_contra hF; exact hv (hSF v hF s), ← Finset.mul_prod_erase F _ hF0]
    exact congrArg _ (Finset.prod_congr rfl fun v hv => hS' v (Finset.mem_erase.1 hv).1 s)
  have hK : ∏ᶠ v, κ v = ∏ v ∈ F.erase v₀, κ v := by
    rw [finprod_eq_prod_of_mulSupport_subset (s := F) _ fun v hv => by
      by_contra hF; exact hv (hFκ v hF), ← Finset.mul_prod_erase F _ hF0, hκv, one_mul]
  have hK0 : ∏ v ∈ F.erase v₀, κ v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => hκ0 v
  have hD : ∀ s, ∏ᶠ w : {w // w ∉ S}, εD w s = ∏ v ∈ F.erase v₀, ∏ w ∈ ov h v, εD w s := fun s =>
    finprod_regroup h S v₀ hS F (fun w => εD w s) fun w hw => by rw [hFD w hw]; rfl
  have hR : ContinuousOn (fun s => γ s * εS v₀ s * (∏ᶠ w : {w // w ∉ S}, εD w s) * Ed (1 - s)) U := by
    simp only [hD]
    refine ((hγ.mul hεS.continuousOn).mul ?_).mul ((hEd.comp (continuous_const.sub continuous_id)).continuousOn)
    exact (continuous_finset_prod _ fun v _ => continuous_finset_prod _ fun w _ => hεD w).continuousOn
  refine eq_of_ne_zero hU hE.continuousOn hR hbd hb0 fun s hs hb => ?_
  have e1 := hFE s
  rw [hA s hs, hPi s, hK, Finset.prod_mul_distrib, Finset.prod_inv_distrib] at e1
  rw [hD s]
  have e2 : E s * b s = (γ s * εS v₀ s * (∏ v ∈ F.erase v₀, ∏ w ∈ ov h v, εD w s) * Ed (1 - s)) * b s := by
    rw [e1]; field_simp
  exact mul_right_cancel₀ hb e2
end BaseChangeAndInduction.QuadraticBaseChangeDatum
end
end
