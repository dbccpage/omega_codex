import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.SplitConstant
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.NonsplitLocalIdentities
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.SupportCharacterSeparation
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CompletelySplitPlaces₂
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem gam_w (gl : Glob) {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} (hv : SplitIn h v) (τ : CF k') {w : AutomorphicTensorProduct.Pl k'} (hu : und h w = v)
    {e : (ptV k v).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso (incl h) v w e) :
    MeromorphicEq (gam (localComponentClass τ.f w) (ch 1) (ψv w)) (multisetGammaFactor ((supp (localComponentClass τ.f w)).map (pull e.toRingHom)) {ch 1} (ψv v)) := by
  obtain ⟨-, -, G, dT, gT, -⟩ := gl _ _ τ.f w τ.2
  have pT : 0 < dm (localComponentClass τ.f w) := dT.symm ▸ τ.2
  have ts : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := splE_incl he (residueDegree_eq_one_and_exists_iso_of_splitIn hv hu).1
  have c1 : Continuous (1 : Chr (ptV k' w)) := continuous_const
  have key := multisetGammaFactor_pull ts G (S := supp (localComponentClass τ.f w)) (T := {ch (1 : Chr (ptV k' w))})
    (fun a m => ⟨(allCuspidal_support pT a m).pos, (allCuspidal_support pT a m).gp G⟩)
    (fun a m => by
      rw [Multiset.mem_singleton.1 m]; exact ⟨(cuspidal_charClass c1).pos, (cuspidal_charClass c1).gp G⟩)
  have q : pull e.toRingHom (ch (1 : Chr (ptV k' w))) = ch (1 : Chr (ptV k v)) := by
    rw [pull_character_class]; rfl
  rw [Multiset.map_singleton, q, SplitPlaceConstant.psi_pull he] at key
  rw [key]
  exact gam_supp_left G pT (cuspidal_charClass c1).pos gT ((cuspidal_charClass c1).gp G)
theorem const_split (gl : Glob) {h : k ≤ k'} {τ : CF k'} {A : Isob k} (hE : ExactInductionAtSplit h {τ} A) {v : AutomorphicTensorProduct.Pl k} {c : ℂ}
    (hv : SplitIn h v) (H : MeromorphicEq (fun s => ∏ w ∈ ov h v, gam (localComponentClass τ.f w) (ch (cN h w (1 : Chr (ptV k v)))) (ψv w) s)
      fun s => c * (A.map fun π => gam (localComponentClass π.f v) (ch 1) (ψv v) s).prod) : c = 1 := by
  have cN1 : ∀ w, cN h w (1 : Chr (ptV k v)) = 1 := fun _ => rfl
  simp only [cN1] at H
  have c1 : Continuous (1 : Chr (ptV k v)) := continuous_const
  have Gv : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
  have hx : ∀ w ∈ ov h v, ∃ e, IsSplitCompletionIso (incl h) v w e := fun w m => (residueDegree_eq_one_and_exists_iso_of_splitIn hv (BaseChangeAndInduction.mem_placesOver₆.1 m)).2
  have hs := CompositumBaseChange.localSupport_eq_sum_of_exactInductionAtSplit hE v hx
  simp only [isobaricSupport, Multiset.singleton_bind] at hs
  have pg : ∀ π : CF k, 0 < dm (localComponentClass π.f v) ∧ IsGenericClass (ψv v) (localComponentClass π.f v) := fun π => by
    obtain ⟨-, -, -, d, g, -⟩ := gl _ _ π.f v π.2
    exact ⟨d.symm ▸ π.2, g⟩
  have hg : IsMeromorphicNowhereLocallyZero fun z => (A.map fun π => gam (localComponentClass π.f v) (ch 1) (ψv v) z).prod := IsMeromorphicNowhereLocallyZero.mprod A fun π _ =>
    isMeromorphicNowhereLocallyZero_gamma Gv (pg π).1 (cuspidal_charClass c1).pos (pg π).2 ((cuspidal_charClass c1).gp Gv)
  have e1 : MeromorphicEq (fun z => (A.map fun π => gam (localComponentClass π.f v) (ch 1) (ψv v) z).prod)
      fun z => ∏ w ∈ ov h v, gam (localComponentClass τ.f w) (ch 1) (ψv w) z := by
    have e0 : MeromorphicEq (fun z => (A.map fun π => gam (localComponentClass π.f v) (ch 1) (ψv v) z).prod)
        (multisetGammaFactor (A.bind fun π => supp (localComponentClass π.f v)) {ch 1} (ψv v)) := by
      rw [show (A.bind fun π => supp (localComponentClass π.f v)) = (A.map fun π => supp (localComponentClass π.f v)).sum from rfl, multisetGamma_sum_left]
      exact MeromorphicEq.mprod _ fun π _ => gam_supp_left Gv (pg π).1 (cuspidal_charClass c1).pos (pg π).2 ((cuspidal_charClass c1).gp Gv)
    refine e0.trans ?_
    have e2 : multisetGammaFactor (A.bind fun π => supp (localComponentClass π.f v)) {ch 1} (ψv v) =
        fun z => ∏ w ∈ ov h v, multisetGammaFactor ((supp (localComponentClass τ.f w)).map (CompositumBaseChange.pOf h v w)) {ch 1} (ψv v) z := by
      rw [hs]
      exact multisetGamma_sum_left (ov h v).val fun w => (supp (localComponentClass τ.f w)).map (CompositumBaseChange.pOf h v w)
    rw [e2]
    refine MeromorphicEq.symm (MeromorphicEq.prod _ fun w m => ?_)
    obtain ⟨e, he⟩ := hx w m
    rw [CompositumBaseChange.pOf_eq he]
    exact gam_w gl hv τ (BaseChangeAndInduction.mem_placesOver₆.1 m) he
  have e4 : MeromorphicEq (fun z => (1 : ℂ) * (A.map fun π => gam (localComponentClass π.f v) (ch 1) (ψv v) z).prod)
      fun z => c * (A.map fun π => gam (localComponentClass π.f v) (ch 1) (ψv v) z).prod := by
    simpa using e1.trans H
  have := MeromorphicEq.cancel_right (f := fun _ => (1 : ℂ)) (g := fun _ => c) hg e4
  exact (congrFun (this.eq_of_cont continuous_const continuous_const) 0).symm
end CompletelySplitPlaces₂
theorem g1g (hIn : AutomorphicTensorProduct.In) : G1g := by
  intro F K _ _ h τ A u uA W X
  have L := hIn.gammaComparisonOverExtensions₂
  have gl := hIn.glob
  have e : Finset.univ.val.map (fun i : A.ToType => (i : CF F)) = A := Multiset.map_univ_coe A
  have p : ∀ f : CF F → ℂ, (A.map f).prod = ∏ i : A.ToType, f i := fun f => by
    rw [← e, Multiset.map_map, e]; rfl
  obtain ⟨c, c0, c1, c2, c3⟩ := finprod_const_mul_archimedean_gamma_eq L gl h τ (fun i : A.ToType => (i : CF F)) u (fun i => uA _ Multiset.coe_mem) (e.symm ▸ W)
  have c2' : ∀ v (χ : Chr (ptV F v)), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov h v, gam (localComponentClass τ.f w) (ch (cN h w χ)) (ψv w) s)
      fun s => c v * (A.map fun π => gam (localComponentClass π.f v) (ch χ) (ψv v) s).prod := by
    simpa only [p] using c2
  refine ⟨c, u, uA, W, X, c0, c1, fun v hv => CompletelySplitPlaces₂.const_split gl X hv (c2' v 1 continuous_const), c2', fun χ x y x' y' uχ H H' s => ?_⟩
  simp only [p]
  exact c3 χ x y _ _ uχ H (fun i => H' _ Multiset.coe_mem) s
end TotallyRealFunctoriality
end
end
section
open NumberField Filter
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.SupportCharacterSeparation Polynomial
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La Xs isLaurentPolynomialIn_eval isLaurentPolynomialIn_const)
namespace CompletelySplitPlaces₂
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem local_factors_eq_finite_extension (gl : Glob) (ex : LocalExponentBounds) (h : k ≤ k') (v : AutomorphicTensorProduct.Pl k) (τ : CF k') (A : Isob k) (c : ℂ) (c0 : c ≠ 0)
    (u : τ.f.Unitary) (uA : AutomorphicTensorProduct.Unit A)
    (H : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov h v, gam (localComponentClass τ.f w) (ch (cN h w χ)) (ψv w) s)
      fun s => c * (A.map fun π => gam (localComponentClass π.f v) (ch χ) (ψv v) s).prod)
    (χ : Chr (ptV k v)) (P Pd : AutomorphicTensorProduct.Pl k' → ℂ[X]) (ε : AutomorphicTensorProduct.Pl k' → ℂ → ℂ) (Q Qd : CF k → ℂ[X]) (ε' : CF k → ℂ → ℂ)
    (cχ : Continuous χ)
    (L : ∀ w ∈ ov h v, HasPairLAndEpsilonFactors (τ.f.loc w) (LocalCoefficients.chr (ptV k' w) (cN h w χ)) (ψv w) (P w) (Pd w) (ε w))
    (L' : ∀ π ∈ A, HasPairLAndEpsilonFactors (π.f.loc v) (LocalCoefficients.chr (ptV k v) χ) (ψv v) (Q π) (Qd π) (ε' π)) :
    (∀ s, ∏ w ∈ ov h v, evq w (P w) s = (A.map fun π => evq v (Q π) s).prod) ∧
    (∀ s, ∏ w ∈ ov h v, evq w (Pd w) s = (A.map fun π => evq v (Qd π) s).prod) ∧
    ∀ s, ∏ w ∈ ov h v, ε w s = c * (A.map fun π => ε' π s).prod := by
  have H := H χ cχ
  have hu : ∀ w ∈ ov h v, und h w = v := fun w m => BaseChangeAndInduction.mem_placesOver₆.1 m
  have D := fun w (m : w ∈ ov h v) => (localData_iff_classRankinSelbergData gl (continuous_compNorm (hu w m) cχ)).1 (L w m)
  have D' := fun π m => (localData_iff_classRankinSelbergData gl cχ).1 (L' π m)
  have g := fun w : AutomorphicTensorProduct.Pl k' => (pos gl τ w).2.2
  obtain ⟨z, ξ, n, n0, cξ, hn, rfl⟩ := fin_char cχ
  have uξ : ∀ a, ‖(ξ a : ℂ)‖ = 1 := fun a => Complex.norm_eq_one_of_pow_eq_one (n := n)
    (by rw [← Units.val_pow_eq_pow_val, hn]; rfl) n0.ne'
  have Z := fun w (m : w ∈ ov h v) => zeros gl ex u (continuous_compNorm (hu w m) cξ) (norm_characterCompNorm_eq_one uξ) (z := z)
    (by rw [← BaseChangeAndInduction.SupportCharacterSeparation.compNorm_absValuePow (hu w m), ← compNorm_mul₂]; exact D w m)
  have Z' := fun π m => zeros gl ex (uA π m) cξ uξ (D' π m)
  have x : ∀ w ∈ ov h v, ∀ R s, evq v (expand ℂ (fd h w) R) s = evq w R s := fun w m R s => by
    obtain rfl := hu w m
    simp only [evq, expand_eval, qv_cpow_eq_qv_placeUnder_cpow_pow h w]
  have xx : ∀ (R : AutomorphicTensorProduct.Pl k' → ℂ[X]) s, evq v (∏ w ∈ ov h v, expand ℂ (fd h w) (R w)) s = ∏ w ∈ ov h v, evq w (R w) s :=
    fun R s => by
      rw [evq, eval_prod]
      exact Finset.prod_congr rfl fun w m => x w m _ s
  have y : ∀ (R : CF k → ℂ[X]) s, evq v (A.map R).prod s = (A.map fun π => evq v (R π) s).prod := fun R s => by
    simp only [evq, eval_multiset_prod, Multiset.map_map, Function.comp]
  have x0 : ∀ R : AutomorphicTensorProduct.Pl k' → ℂ[X], (∀ w ∈ ov h v, (R w).eval 0 = 1) → (∏ w ∈ ov h v, expand ℂ (fd h w) (R w)).eval 0 = 1 :=
    fun R hR => by
      rw [eval_prod]
      exact Finset.prod_eq_one fun w m => by rw [expand_eval, zero_pow (AutomorphicTensorProduct.fd_pos _ w).ne', hR w m]
  have y0 : ∀ R : CF k → ℂ[X], (∀ π ∈ A, (R π).eval 0 = 1) → (A.map R).prod.eval 0 = 1 := fun R hR => by
    rw [eval_multiset_prod, Multiset.map_map]; exact Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 hR)
  have mw : ∀ w ∈ ov h v, LocalHarmonicAnalysis.Ja.Mono v (ε w) := fun w m => by
    obtain ⟨a, f, a0, e⟩ := (G.IsClassRankinSelbergData.mono (g w) (D w m) :)
    obtain rfl := hu w m
    refine ⟨a, fd h w * f, a0, fun s => (e s).trans ?_⟩
    refine congrArg _ ((qv_cpow_eq_qv_placeUnder_cpow_pow h w _).trans ?_)
    rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
  have m1 : LocalHarmonicAnalysis.Ja.Mono v fun s => ∏ w ∈ ov h v, ε w s := BaseChangeAndInduction.GL2ConverseAnalysis.mono_mprod (ov h v).val mw
  have m2 : ∀ B : Isob k, (∀ π ∈ B, LocalHarmonicAnalysis.Ja.Mono v (ε' π)) → LocalHarmonicAnalysis.Ja.Mono v fun s => c * (B.map fun π => ε' π s).prod := fun B hB => by
    obtain ⟨a, f, a0, e⟩ := BaseChangeAndInduction.GL2ConverseAnalysis.mono_mprod B hB
    exact ⟨c * a, f, mul_ne_zero c0 a0, fun s => (congrArg (c * ·) (e s)).trans (mul_assoc _ _ _).symm⟩
  have m3 := m2 A fun π m => (G.IsClassRankinSelbergData.mono (pos gl π v).2.2 (D' π m) :)
  obtain ⟨r1, r2, r3⟩ := read_off (v := v) (1 / 2 - z.re) (laurent_mono m1) (laurent_mono m3) m1.ne m3.ne
    (G.mono_diff (x := ptV k v) m1).continuous (G.mono_diff (x := ptV k v) m3).continuous
    (x0 P fun w m => (D w m).one.1) (x0 Pd fun w m => (D w m).one.2) (y0 Q fun π m => (D' π m).one.1) (y0 Qd fun π m => (D' π m).one.2)
    (fun s hs => ⟨xx P s ▸ Finset.prod_ne_zero_iff.2 fun w m => (Z w m s).1 hs, y Q s ▸ Multiset.prod_ne_zero fun m => by
      obtain ⟨π, m, e⟩ := Multiset.mem_map.1 m; exact (Z' π m s).1 hs e⟩)
    (fun s hs => ⟨xx Pd _ ▸ Finset.prod_ne_zero_iff.2 fun w m => (Z w m s).2 hs, y Qd _ ▸ Multiset.prod_ne_zero fun m => by
      obtain ⟨π, m, e⟩ := Multiset.mem_map.1 m; exact (Z' π m s).2 hs e⟩) (by
      refine (MeromorphicEq.of_eq fun s => ?_).trans (H.trans (MeromorphicEq.of_eq fun s => ?_))
      · rw [xx, xx, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun w m => (congrFun (G.IsClassRankinSelbergData.gam (g w) (D w m)) s).symm
      · rw [y, y, mul_assoc, mul_div_assoc, ← Multiset.prod_map_mul, ← Multiset.prod_map_div]
        exact congrArg (c * ·.prod) (Multiset.map_congr rfl fun π m => congrFun (G.IsClassRankinSelbergData.gam (pos gl π v).2.2 (D' π m)) s))
  exact ⟨fun s => by rw [← xx, r1, y], fun s => by rw [← xx, r2, y], congrFun r3⟩
end CompletelySplitPlaces₂
end TotallyRealFunctoriality
end
end
section
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealFunctoriality
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃ BaseChangeAndInduction.SupportCharacterSeparation
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
namespace CompletelySplitPlaces₂
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem finset_prod_multiset_map_prod_comm {I J : Type*} (s : Finset I) (t : Multiset J) (f : I → J → ℂ) :
    ∏ i ∈ s, (t.map (f i)).prod = (t.map fun j => ∏ i ∈ s, f i j).prod := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp [Finset.prod_mul_distrib, ih]
theorem loc_sph (gl : Glob) (ex : LocalExponentBounds) {h : k ≤ k'} (τ : CF k') (A : Isob k) (c : ℂ) (c0 : c ≠ 0) (uτ : τ.f.Unitary)
    (uA : AutomorphicTensorProduct.Unit A) (a : CF k) (ua : a.f.Unitary) (u : AutomorphicTensorProduct.Pl k) (hs : (a.f.loc u).Sph)
    (H : ∀ χ : Chr (ptV k u), Continuous χ → MeromorphicEq (fun s => ∏ w ∈ ov h u, gam (localComponentClass τ.f w) (ch (cN h w χ)) (ψv w) s)
      fun s => c * (A.map fun π => gam (localComponentClass π.f u) (ch χ) (ψv u) s).prod)
    (P Pd : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ[X]) (ε : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ → ℂ)
    (Q Qd : CF k → ℂ[X]) (ε' : CF k → ℂ → ℂ)
    (hL : ∀ w ∈ ov h u, ∀ d ∈ CyclicBaseChange₃.BaseChangeLocalDatum h a w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.f.loc w) d.out.2 (ψv w) (P w d) (Pd w d) (ε w d))
    (hQ : ∀ σ ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc u) (a.f.loc u) (ψv u) (Q σ) (Qd σ) (ε' σ)) (z : ℂ) :
    ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => evq w (P w d) z).prod = (A.map fun σ => evq u (Q σ) z).prod ∧
    ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => evq w (Pd w d) z).prod = (A.map fun σ => evq u (Qd σ) z).prod ∧
    ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => ε w d z).prod = c ^ a.rk * (A.map fun σ => ε' σ z).prod := by
  have Gu : GoodPsi (ptV k u) (ψv u) := WeilDeligneTheory.F.psi_good _
  set D : Multiset (Cl (ptV k u)) := (Zs a u).map fun z => ch (nu _ z) with hDd
  have hD : ∀ w ∈ ov h u, CyclicBaseChange₃.BaseChangeLocalDatum h a w = (Zs a u).map fun z => ch (nu (ptV k' w) z) := fun w m => by
    have e := BaseChangeAndInduction.mem_placesOver₆.1 m
    rw [CyclicBaseChange₃.BaseChangeLocalDatum, if_pos (e.symm ▸ hs), e]
  have hgen : AllClassesGenericPosDim (ψv u) D := fun b m => by
    obtain ⟨z', -, rfl⟩ := Multiset.mem_map.1 m
    exact ⟨(cuspidal_charClass (nu_cont z')).pos, (cuspidal_charClass (nu_cont z')).gp Gu⟩
  have irr : IrrM (ψv u) D := irreducible_multiset_of_small_segments Gu hgen fun b m => by
    obtain ⟨z', m', rfl⟩ := Multiset.mem_map.1 m
    exact NonsplitLocalIdentities.exists_small_segments_ch_nu Gu (abs_re_formUnramifiedExponents_lt_half gl ex a ua u hs z' m')
  have sp : supp (localComponentClass a.f u) = D.bind supp := by
    have : D.bind supp = D.bind fun b => {b} := Multiset.bind_congr fun b m => by
      obtain ⟨z', -, rfl⟩ := Multiset.mem_map.1 m
      exact (cuspidal_charClass (nu_cont z')).supp
    rw [this, Multiset.bind_singleton, Multiset.map_id', (formUnramifiedExponents_spec gl a u hs).2]
  have ex1 : ∀ σ : CF k, σ ∈ A → ∀ b ∈ D, ∃ P' Pd' ε'', BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv u) (localComponentClass σ.f u) b P' Pd' ε'' := fun σ _ b m =>
    BaseChangeAndInduction.G.exists_classRankinSelbergData Gu (pos gl σ u).1 (hgen b m).1 (pos gl σ u).2.1 (hgen b m).2
  choose! Qs Qds εs hQs using ex1
  have E := fun σ (m : σ ∈ A) => GL2ConverseAnalysis.gammaData_irreducible_product Gu hgen irr sp (hQs σ m) ((NonsplitLocalIdentities.gammaData_localComponentClass_pair gl σ a u (hQ σ m)).symm Gu)
  have key : ∀ z' ∈ Zs a u, (∀ s, ∏ w ∈ ov h u, evq w (P w (ch (nu _ z'))) s = (A.map fun σ => evq u (Qs σ (ch (nu _ z'))) s).prod) ∧
      (∀ s, ∏ w ∈ ov h u, evq w (Pd w (ch (nu _ z'))) s = (A.map fun σ => evq u (Qds σ (ch (nu _ z'))) s).prod) ∧
      ∀ s, ∏ w ∈ ov h u, ε w (ch (nu _ z')) s = c * (A.map fun σ => εs σ (ch (nu _ z')) s).prod := fun z' m => by
    have mD : ch (nu _ z') ∈ D := Multiset.mem_map_of_mem _ m
    have cχ : Continuous (nu (ptV k u) z') := nu_cont z'
    refine local_factors_eq_finite_extension gl ex h u τ A c c0 uτ uA H (nu _ z') (fun w => P w (ch (nu _ z'))) (fun w => Pd w (ch (nu _ z')))
      (fun w => ε w (ch (nu _ z'))) (fun σ => Qs σ (ch (nu _ z'))) (fun σ => Qds σ (ch (nu _ z')))
      (fun σ => εs σ (ch (nu _ z'))) cχ (fun w mw => ?_) (fun σ mσ => (localData_iff_classRankinSelbergData gl cχ).2 (hQs σ mσ _ mD))
    have mW : ch (nu (ptV k' w) z') ∈ CyclicBaseChange₃.BaseChangeLocalDatum h a w := hD w mw ▸ Multiset.mem_map_of_mem (fun z => ch (nu (ptV k' w) z)) m
    have Gw := (pos gl τ w).2.2
    have cu' := cuspidal_charClass (nu_cont z' (x := ptV k' w))
    have gd' := NonsplitLocalIdentities.gammaData_of_lEpsilon_representative gl τ w cu'.pos (cu'.gp Gw) (hL w mw _ mW)
    exact (localData_iff_classRankinSelbergData gl (continuous_compNorm (BaseChangeAndInduction.mem_placesOver₆.1 mw) cχ)).2 (by rw [BaseChangeAndInduction.SupportCharacterSeparation.compNorm_absValuePow (BaseChangeAndInduction.mem_placesOver₆.1 mw)]; exact gd')
  have hc : Multiset.card (Zs a u) = a.rk := by
    obtain ⟨-, -, -, hdm, -⟩ := gl k a.rk a.f u a.2
    rw [← rank_map_unramifiedChar (x := ptV k u), ← (formUnramifiedExponents_spec gl a u hs).2, rk_supp (by rw [hdm]; exact a.2), hdm]
  have fin : ∀ (R : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ[X]) (S : CF k → ℂ[X]) (T : CF k → Cl (ptV k u) → ℂ[X]),
      (∀ σ ∈ A, S σ = (D.map (T σ)).prod) →
      (∀ z' ∈ Zs a u, ∀ s, ∏ w ∈ ov h u, evq w (R w (ch (nu _ z'))) s = (A.map fun σ => evq u (T σ (ch (nu _ z'))) s).prod) →
      ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => evq w (R w d) z).prod = (A.map fun σ => evq u (S σ) z).prod := fun R S T h1 h2 => by
    have e0 : ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => evq w (R w d) z).prod =
        ∏ w ∈ ov h u, ((Zs a u).map fun z' => evq w (R w (ch (nu _ z'))) z).prod :=
      Finset.prod_congr rfl fun w m => by rw [hD w m, Multiset.map_map]; rfl
    rw [e0, finset_prod_multiset_map_prod_comm (ov h u) (Zs a u) fun w z' => evq w (R w (ch (nu _ z'))) z, Multiset.map_congr rfl fun z' m => h2 z' m z]
    have e1 : A.map (fun σ => evq u (S σ) z) = A.map fun σ => ((Zs a u).map fun z' => evq u (T σ (ch (nu _ z'))) z).prod :=
      Multiset.map_congr rfl fun σ m => by rw [h1 σ m, GL2ConverseAnalysis.evq_multiset_prod₂, hDd, Multiset.map_map]; rfl
    rw [e1, Multiset.prod_map_prod_map]
  refine ⟨fin P Q Qs (fun σ m => (E σ m).1) fun z' m => (key z' m).1, fin Pd Qd Qds (fun σ m => (E σ m).2.1) fun z' m => (key z' m).2.1, ?_⟩
  have e0 : ∏ w ∈ ov h u, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun d => ε w d z).prod =
      ∏ w ∈ ov h u, ((Zs a u).map fun z' => ε w (ch (nu _ z')) z).prod :=
    Finset.prod_congr rfl fun w m => by rw [hD w m, Multiset.map_map]; rfl
  rw [e0, finset_prod_multiset_map_prod_comm (ov h u) (Zs a u) fun w z' => ε w (ch (nu _ z')) z, Multiset.map_congr rfl fun z' m => (key z' m).2.2 z,
    Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hc]
  have e1 : A.map (fun σ => ε' σ z) = A.map fun σ => ((Zs a u).map fun z' => εs σ (ch (nu _ z')) z).prod :=
    Multiset.map_congr rfl fun σ m => by rw [(E σ m).2.2]; beta_reduce; rw [hDd, Multiset.map_map]; rfl
  rw [e1, Multiset.prod_map_prod_map]
end CompletelySplitPlaces₂
end TotallyRealFunctoriality
end
end
