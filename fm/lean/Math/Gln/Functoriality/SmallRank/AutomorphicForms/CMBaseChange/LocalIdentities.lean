import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.ExactnessStatement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.LocalIdentities
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
section
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open BaseChangeAndInduction.G BaseChangeAndInduction.SupportCharacterSeparation BaseChangeAndInduction.InductionLocalClassLemmas
variable {k K : Fld} [NumberField k] [NumberField K]
theorem sh_re (v : AutomorphicTensorProduct.Pl k) (f j : ℕ) : (sh v f j).re = 0 := by
  have e : sh v f j = ((2 * Real.pi * j / (f * Real.log (SymplecticTransfer.qv v)) : ℝ) : ℂ) * Complex.I := by
    simp only [sh]; push_cast; ring
  rw [e, Complex.re_ofReal_mul]; simp
theorem gammaFactor_trivial_form_eq_character (gl : Glob) (π : CF k) (v : AutomorphicTensorProduct.Pl k) {χ : Chr (ptV k v)} (c : Continuous χ) :
    MeromorphicEq (isobaricTwistedLocalGamma {π} (oneI k) v χ) (gam (localComponentClass π.f v) (ch χ) (ψv v)) := by
  obtain ⟨a1, a2, g⟩ := pos gl π v
  have c1 : Cu (ch (1 : Chr (ptV k v))) := cuspidal_charClass continuous_const
  have a3 : 0 < dm (tw χ (localComponentClass π.f v)) := by rwa [rank_class_twist c]
  have e : isobaricTwistedLocalGamma {π} (oneI k) v χ = multisetGammaFactor (supp (tw χ (localComponentClass π.f v))) {ch 1} (ψv v) := by
    rw [isobaricTwistedLocalGamma, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_singleton₅, AutomorphicTensorProduct.TowerSupportLifts.isobaric_support_trivial, supp_tw c a1]
  rw [e]
  refine (gam_supp_left g a3 c1.pos (a2.tw c) (c1.gp g)).symm.trans (MeromorphicEq.of_eq fun s => ?_)
  rw [gam_tw_move g c a1 c1.pos a2 (c1.gp g), twist_charClass, show χ * (1 : Chr (ptV k v)) = χ from MonoidHom.ext fun _ => mul_one _]
theorem gammaFactor_unramifiedTwist_add (gl : Glob) (π : CF k) (v : AutomorphicTensorProduct.Pl k) (z y : ℂ) :
    gam (localComponentClass π.f v) (ch (nu _ (z + y))) (ψv v) = fun s => gam (localComponentClass π.f v) (ch (nu _ z)) (ψv v) (s + y) := by
  obtain ⟨a1, a2, g⟩ := pos gl π v
  have c1 : Cu (ch (nu (ptV k v) z)) := cuspidal_charClass (nu_cont z)
  have e : ch (nu (ptV k v) (z + y)) = tw (nu _ y) (ch (nu _ z)) := by
    rw [twist_charClass, nu_add]
    exact congrArg ch (MonoidHom.ext fun _ => mul_comm _ _)
  rw [e, ← gam_tw_move g (nu_cont y) a1 c1.pos a2 (c1.gp g), gam_nu g y a1 c1.pos a2 (c1.gp g)]
theorem monomial_const_mul_prod {v : AutomorphicTensorProduct.Pl k} {c : ℂ} (c0 : c ≠ 0) (t : Finset ℕ) (ε : ℕ → ℂ → ℂ) (h : ∀ j ∈ t, LocalHarmonicAnalysis.Ja.Mono v (ε j)) :
    LocalHarmonicAnalysis.Ja.Mono v fun s => c * ∏ j ∈ t, ε j s := by
  induction t using Finset.induction_on with
  | empty => exact ⟨c, 0, c0, by simp⟩
  | insert i t hi ih =>
    obtain ⟨a, f, a0, e⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨b, f', b0, e'⟩ := ih fun j m => h j (Finset.mem_insert_of_mem m)
    refine ⟨a * b, f + f', mul_ne_zero a0 b0, fun s => ?_⟩
    beta_reduce at e' ⊢
    rw [Finset.prod_insert hi, mul_left_comm, e', e, Int.cast_add, add_mul, qPow_neg_add]; ring
theorem lFactor_epsilonFactor_shift_identity (gl : Glob) (ex : LocalExponentBounds) {h : k ≤ K} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl K} (e : und h w = v) {τ : CF k} {T : CF K}
    (uτ : τ.f.Unitary) (uT : T.f.Unitary) {c : ℂ} (c0 : c ≠ 0) {z : ℂ}
    (H : MeromorphicEq (gam (localComponentClass T.f w) (ch (nu _ z)) (ψv w))
      fun s => c * ∏ j ∈ Finset.range (fd h w), gam (localComponentClass τ.f v) (ch (nu _ (z + sh v (fd h w) j))) (ψv v) s)
    {P Pd : ℂ[X]} {ε : ℂ → ℂ} (D : BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv w) (localComponentClass T.f w) (ch (nu _ z)) P Pd ε)
    {Q Qd : ℕ → ℂ[X]} {ε' : ℕ → ℂ → ℂ}
    (D' : ∀ j < fd h w, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass τ.f v) (ch (nu _ (z + sh v (fd h w) j))) (Q j) (Qd j) (ε' j)) :
    (∀ s, evq w P s = ∏ j ∈ Finset.range (fd h w), evq v (Q j) s) ∧
    (∀ s, evq w Pd s = ∏ j ∈ Finset.range (fd h w), evq v (Qd j) s) ∧
    ∀ s, ε s = c * ∏ j ∈ Finset.range (fd h w), ε' j s := by
  have g := (pos gl T w).2.2
  have gv := (pos gl τ v).2.2
  set f := fd h w with hf
  have om : ∀ {x : Pt} (χ : Chr x), (1 : Chr x) * χ = χ := fun χ => MonoidHom.ext fun _ => one_mul _
  have Z := zeros gl ex uT (ξ := 1) continuous_const (fun a => by simp) (z := z) (by rw [om]; exact D)
  have Z' := fun j (hj : j < f) => zeros gl ex uτ (ξ := 1) continuous_const (fun a => by simp)
    (z := z + sh v f j) (by rw [om]; exact D' j hj)
  have re : ∀ j, (z + sh v f j).re = z.re := fun j => by rw [Complex.add_re, sh_re, add_zero]
  simp only [re] at Z'
  have x : ∀ R s, evq v (expand ℂ f R) s = evq w R s := fun R s => by
    subst e; simp only [evq, expand_eval, qv_cpow_eq_qv_placeUnder_cpow_pow h w, hf]
  have y : ∀ (R : ℕ → ℂ[X]) s, evq v (∏ j ∈ Finset.range f, R j) s = ∏ j ∈ Finset.range f, evq v (R j) s := fun R s => by
    simp only [evq, eval_prod]
  have x0 : ∀ R : ℂ[X], R.eval 0 = 1 → (expand ℂ f R).eval 0 = 1 := fun R h' => by
    rw [expand_eval, zero_pow (by rw [hf]; exact (AutomorphicTensorProduct.fd_pos _ w).ne'), h']
  have y0 : ∀ R : ℕ → ℂ[X], (∀ j < f, (R j).eval 0 = 1) → (∏ j ∈ Finset.range f, R j).eval 0 = 1 := fun R h' => by
    rw [eval_prod]; exact Finset.prod_eq_one fun j m => h' j (Finset.mem_range.1 m)
  have m1 : LocalHarmonicAnalysis.Ja.Mono v ε := by
    obtain ⟨a, f', a0, h'⟩ := (IsClassRankinSelbergData.mono g D :)
    refine ⟨a, f * f', a0, fun s => (h' s).trans ?_⟩
    subst e
    refine congrArg _ ((qv_cpow_eq_qv_placeUnder_cpow_pow h w _).trans ?_)
    rw [← Complex.cpow_nat_mul]; congr 1; push_cast; ring
  have m3 := monomial_const_mul_prod (v := v) c0 (Finset.range f) ε' fun j m => (IsClassRankinSelbergData.mono gv (D' j (Finset.mem_range.1 m)) :)
  have ne : ∀ {s} {R : ℕ → ℂ[X]}, (∀ j < f, evq v (R j) s ≠ 0) → evq v (∏ j ∈ Finset.range f, R j) s ≠ 0 := fun {s R} h' => by
    rw [y]; exact Finset.prod_ne_zero_iff.2 fun j m => h' j (Finset.mem_range.1 m)
  obtain ⟨r1, r2, r3⟩ := read_off (v := v) (1 / 2 - z.re) (laurent_mono m1) (laurent_mono m3) m1.ne m3.ne
    (mono_diff (x := ptV k v) m1).continuous (mono_diff (x := ptV k v) m3).continuous
    (x0 P D.one.1) (x0 Pd D.one.2) (y0 Q fun j m => (D' j m).one.1) (y0 Qd fun j m => (D' j m).one.2)
    (fun s h' => ⟨x P s ▸ (Z s).1 h', ne fun j m => (Z' j m s).1 h'⟩)
    (fun s h' => ⟨x Pd _ ▸ (Z s).2 h', ne fun j m => (Z' j m s).2 h'⟩) (by
      refine (MeromorphicEq.of_eq fun s => ?_).trans (H.trans (MeromorphicEq.of_eq fun s => ?_))
      · rw [x, x]; exact (congrFun (IsClassRankinSelbergData.gam g D) s).symm
      · rw [y, y, mul_assoc, mul_div_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
        exact congrArg (c * ·) (Finset.prod_congr rfl fun j m =>
          congrFun (IsClassRankinSelbergData.gam gv (D' j (Finset.mem_range.1 m))) s))
  exact ⟨fun s => by rw [← x, r1, y], fun s => by rw [← x, r2, y], congrFun r3⟩
def localInductionDatum (h : k ≤ K) (b : CF K) (w : AutomorphicTensorProduct.Pl K) : Multiset (Cl (ptV k (und h w))) :=
  (Ai.Zs (localComponentClass b.f w)).bind fun z => (Finset.range (fd h w)).val.map fun j => ch (nu _ (z + sh (und h w) (fd h w) j))
theorem localInductionDatum_identities (gl : Glob) (ex' : LocalExponentBounds) {h : k ≤ K} (w : AutomorphicTensorProduct.Pl K) {τ : CF k} {T : CF K} (uτ : τ.f.Unitary) (uT : T.f.Unitary)
    {c : ℂ} (H : NRc h {τ} (oneI k) {T} (oneI K) w c) (b : CF K) (hs : (b.f.loc w).Sph) {Q Qd : ℂ[X]} {ηK : ℂ → ℂ}
    {Pf Pdf : Cl (ptV k (und h w)) → ℂ[X]} {εf : Cl (ptV k (und h w)) → ℂ → ℂ}
    (L : ∀ a ∈ localInductionDatum h b w, HasPairLAndEpsilonFactors (τ.f.loc (und h w)) a.out.2 (ψv (und h w)) (Pf a) (Pdf a) (εf a))
    (J : HasPairLAndEpsilonFactors (T.f.loc w) (b.f.loc w) (ψv w) Q Qd ηK) (t : ℂ) :
    ((localInductionDatum h b w).map fun a => evq (und h w) (Pf a) t).prod = evq w Q t ∧
    ((localInductionDatum h b w).map fun a => evq (und h w) (Pdf a) t).prod = evq w Qd t ∧
    c ^ b.rk * ((localInductionDatum h b w).map fun a => εf a t).prod = ηK t := by
  set Z := Ai.Zs (localComponentClass b.f w) with hZ
  obtain ⟨c0, H⟩ := H
  have eD : localInductionDatum h b w = Z.bind fun z => (Finset.range (fd h w)).val.map fun j : ℕ => ch (nu _ (z + sh (und h w) (fd h w) j)) := rfl
  obtain ⟨gT, -, G, dT, pT, -⟩ := gl _ _ T.f w T.2
  have pT0 : 0 < dm (localComponentClass T.f w) := dT.symm ▸ T.2
  have eS : supp (localComponentClass b.f w) = Z.map fun z => ch (nu _ z) := support_eq_map_inductionExponents gl b w hs
  obtain ⟨-, -, -, dB, -⟩ := gl _ _ b.f w b.2
  have pB : 0 < dm (localComponentClass b.f w) := dB.symm ▸ b.2
  have ex : ∀ a : Cl (ptV K w), ∃ (P Pd : ℂ[X]) (e : ℂ → ℂ), (0 < dm a ∧ IsGenericClass (ψv w) a) →
      BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv w) (localComponentClass T.f w) a P Pd e := fun a => by
    by_cases h' : 0 < dm a ∧ IsGenericClass (ψv w) a
    · obtain ⟨P, Pd, e, q⟩ := exists_classRankinSelbergData G pT0 h'.1 pT h'.2
      exact ⟨P, Pd, e, fun _ => q⟩
    · exact ⟨0, 0, 0, fun h'' => absurd h'' h'⟩
  choose R Rd re hR using ex
  have q := (classRankinSelbergData_cuspForm_pair gl T.f T.2 b.f b.2 w J).symm G
  obtain ⟨r1, r2, r3⟩ := BaseChangeAndInduction.GL2ConverseAnalysis.gammaData_irreducible_product G (generic_of_mem_support_localComponentClass gl b w) (irr_sph gl b w hs) (bind_cu' (allCuspidal_support pB)).symm
    (fun a m => hR a (generic_of_mem_support_localComponentClass gl b w a m)) q
  have gv := (pos gl τ (und h w)).2.2
  have per : ∀ z ∈ Z, (∀ t, evq w (R (ch (nu _ z))) t = ∏ j ∈ Finset.range (fd h w), evq (und h w) (Pf (ch (nu _ (z + sh (und h w) (fd h w) j)))) t) ∧
      (∀ t, evq w (Rd (ch (nu _ z))) t = ∏ j ∈ Finset.range (fd h w), evq (und h w) (Pdf (ch (nu _ (z + sh (und h w) (fd h w) j)))) t) ∧
      ∀ t, re (ch (nu _ z)) t = c * ∏ j ∈ Finset.range (fd h w), εf (ch (nu _ (z + sh (und h w) (fd h w) j))) t := fun z hz => by
    have hm : ch (nu (ptV K w) z) ∈ supp (localComponentClass b.f w) := by
      rw [eS]; exact Multiset.mem_map_of_mem (fun z => ch (nu _ z)) hz
    have hc := hR _ (generic_of_mem_support_localComponentClass gl b w _ hm)
    have mj : ∀ j < (fd h w), ch (nu (ptV k (und h w)) (z + sh (und h w) (fd h w) j)) ∈ localInductionDatum h b w := fun j hj => by
      rw [eD]
      exact Multiset.mem_bind.2 ⟨z, hz, Multiset.mem_map.2 ⟨j, Finset.mem_range.2 hj, rfl⟩⟩
    have Hz : MeromorphicEq (gam (localComponentClass T.f w) (ch (nu _ z)) (ψv w))
        fun s => c * ∏ j ∈ Finset.range (fd h w), gam (localComponentClass τ.f (und h w)) (ch (nu _ (z + sh (und h w) (fd h w) j))) (ψv (und h w)) s := by
      have H1 := H (nu _ z) (nu_cont z)
      rw [characterCompNorm_nu rfl] at H1
      refine (gammaFactor_trivial_form_eq_character gl T w (nu_cont z)).symm.trans (H1.trans ?_)
      refine (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => c)) (MeromorphicEq.prod _ fun j _ => (gammaFactor_trivial_form_eq_character gl τ (und h w) (nu_cont z)).shift _)).trans
        (MeromorphicEq.of_eq fun s => ?_)
      refine congrArg (c * ·) (Finset.prod_congr rfl fun j _ => ?_)
      rw [gammaFactor_unramifiedTwist_add gl τ (und h w) z]
    exact lFactor_epsilonFactor_shift_identity gl ex' rfl uτ uT c0 Hz hc (Q := fun j => Pf (ch (nu _ (z + sh (und h w) (fd h w) j))))
      (Qd := fun j => Pdf (ch (nu _ (z + sh (und h w) (fd h w) j)))) (ε' := fun j => εf (ch (nu _ (z + sh (und h w) (fd h w) j))))
      fun j hj => classRankinSelbergData_localComponentClass gl τ.f τ.2 (und h w) (cuspidal_charClass (nu_cont _)).pos ((cuspidal_charClass (nu_cont _)).gp gv) (L _ (mj j hj))
  have bp : ∀ F : Cl (ptV k (und h w)) → ℂ, ((localInductionDatum h b w).map F).prod =
      (Z.map fun z => ∏ j ∈ Finset.range (fd h w), F (ch (nu _ (z + sh (und h w) (fd h w) j)))).prod := fun F => by
    rw [eD, Multiset.map_bind, Multiset.prod_bind]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    rw [Multiset.map_map]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [bp, r1, eS, Multiset.map_map, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    exact congrArg _ (Multiset.map_congr rfl fun z hz => ((per z hz).1 t).symm)
  · rw [bp, r2, eS, Multiset.map_map, BaseChangeAndInduction.GL2ConverseAnalysis.evq_multiset_prod₂]
    exact congrArg _ (Multiset.map_congr rfl fun z hz => ((per z hz).2.1 t).symm)
  · have r3' : ηK t = (Z.map fun z => c * ∏ j ∈ Finset.range (fd h w), εf (ch (nu _ (z + sh (und h w) (fd h w) j))) t).prod := by
      rw [r3]
      simp only [eS, Multiset.map_map, Function.comp_def]
      exact congrArg _ (Multiset.map_congr rfl fun z hz => (per z hz).2.2 t)
    have cz : Z.card = b.rk := card_inductionExponents gl b w hs
    rw [bp, r3', Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, cz]
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem induction_local_identities : InductionLocalFactorsOutside := by
  intro k K _ _ h b τ T v c ub uτ uT hw PK PdK εK J P Pd ε L s
  have gl : Glob := BaseChangeAndInduction.Main.glob
  have ex : LocalExponentBounds := BaseChangeAndInduction.Main.exponentBounds_holds
  have per : ∀ w ∈ ov h v,
      (((Ai.Zs (localComponentClass b.f w)).bind fun z => (Finset.range (fd h w)).val.map fun j => ch (nu (ptV k v) (z + sh v (fd h w) j))).map
        fun a => evq v (P a) s).prod = evq w (PK w) s ∧
      (((Ai.Zs (localComponentClass b.f w)).bind fun z => (Finset.range (fd h w)).val.map fun j => ch (nu (ptV k v) (z + sh v (fd h w) j))).map
        fun a => evq v (Pd a) s).prod = evq w (PdK w) s ∧
      c w ^ b.rk * (((Ai.Zs (localComponentClass b.f w)).bind fun z => (Finset.range (fd h w)).val.map fun j =>
        ch (nu (ptV k v) (z + sh v (fd h w) j))).map fun a => ε a s).prod = εK w s := fun w m => by
    have hu : und h w = v := BaseChangeAndInduction.mem_placesOver₆.1 m
    subst hu
    exact localInductionDatum_identities gl ex w uτ uT (T := cf T τ.2) (hw w m).2 b (hw w m).1
      (fun a ha => L a (Multiset.mem_sum.2 ⟨w, m, ha⟩)) (J w) s
  refine ⟨?_, ?_, ?_⟩
  · rw [UnramifiedInductionDatum, BaseChangeAndInduction.InductionLocalClassLemmas.sum_map_prod]
    exact Finset.prod_congr rfl fun w m => (per w m).1
  · rw [UnramifiedInductionDatum, BaseChangeAndInduction.InductionLocalClassLemmas.sum_map_prod]
    exact Finset.prod_congr rfl fun w m => (per w m).2.1
  · rw [UnramifiedInductionDatum, BaseChangeAndInduction.InductionLocalClassLemmas.sum_map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w m => (per w m).2.2
theorem induction_local_identities_of_transitivity (_ : In) (_ : NRt) : InductionLocalFactorsOutside := induction_local_identities
end CMBaseChange
end
end
