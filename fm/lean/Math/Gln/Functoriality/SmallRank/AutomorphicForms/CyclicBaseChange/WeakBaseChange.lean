import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.Statement02
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.GeneralBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.FunctionalEquation
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.QuadraticSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.TemperednessDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.SupercuspidalTypeTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.ExactnessDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.GammaFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.SplitLocalIdentities
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA TwS WhittakerFamily ArchFE GoodAt IsExactInductionWithConstants QuadraticTowerSquare ConverseTheoremSupercuspidalTwists SplitPlacesInExtension G1g BaseChangeLocalFactors)
namespace EA

section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem isTotallyComplex_mono₂ (h : k ≤ k') (tc : IsTotallyComplex k) : IsTotallyComplex k' := ⟨fun w => by
  by_contra hw
  have r := InfinitePlace.not_isComplex_iff_isReal.1 hw
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (w.comap (incl h))) (r.comap _)⟩
theorem spl_mid {N : Fld} [NumberField N] (h : k ≤ k') (hN : k' ≤ N) {p : AutomorphicTensorProduct.Pl Q0} (sp : SplitIn (rationals_le N) p)
    {v : AutomorphicTensorProduct.Pl k} (hv : und (rationals_le k) v = p) : SplitIn h v :=
  TotallyRealFunctoriality.QuadraticStepLifting.spl_up (rationals_le N) (rationals_le k) h (inf_le_left.trans (Gal_anti hN)) sp hv
theorem mem_placesOverPair_of_under_eq_left {p p' : AutomorphicTensorProduct.Pl Q0} {v : AutomorphicTensorProduct.Pl k} (hv : und (rationals_le k) v = p) : v ∈ ov2 k p p' :=
  Finset.mem_union_left _ (BaseChangeAndInduction.mem_placesOver₆.2 hv)
theorem mem_placesOverPair_of_under_eq_right {p p' : AutomorphicTensorProduct.Pl Q0} {v : AutomorphicTensorProduct.Pl k} (hv : und (rationals_le k) v = p') : v ∈ ov2 k p p' :=
  Finset.mem_union_right _ (BaseChangeAndInduction.mem_placesOver₆.2 hv)
theorem under_mem_placesOverPair_of_mem (h : k ≤ k') {p p' : AutomorphicTensorProduct.Pl Q0} {w : AutomorphicTensorProduct.Pl k'} (hw : w ∈ ov2 k' p p') : und h w ∈ ov2 k p p' := by
  have e : und (rationals_le k') w = und (rationals_le k) (und h w) := BaseChangeAndInduction.placeUnder_trans₂ (rationals_le k) h w
  rcases Finset.mem_union.1 hw with a | a
  · exact mem_placesOverPair_of_under_eq_left (e.symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 a))
  · exact mem_placesOverPair_of_under_eq_right (e.symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 a))
theorem splitIn_of_splitIn_of_mem_placesOverPair {N : Fld} [NumberField N] (h : k ≤ k') (hN : k' ≤ N) {p p' : AutomorphicTensorProduct.Pl Q0} (sp : SplitIn (rationals_le N) p)
    (sp' : SplitIn (rationals_le N) p') {v : AutomorphicTensorProduct.Pl k} (hv : v ∈ ov2 k p p') : SplitIn h v := by
  rcases Finset.mem_union.1 hv with a | a
  · exact spl_mid h hN sp (BaseChangeAndInduction.mem_placesOver₆.1 a)
  · exact spl_mid h hN sp' (BaseChangeAndInduction.mem_placesOver₆.1 a)
open SimpleTraceFormula.SpectralComparison in
theorem simpleSupercuspidal_ne (v : AutomorphicTensorProduct.Pl k) {n : ℕ} (hn : 0 < n) : Nonempty (SimpleTraceFormula.SimpleSupercuspidalType v n) :=
  (SimpleTraceFormula.simpleSupercuspidal_types k v n (SimpleTraceFormula.SpectralComparison.mv n v) hn).1
theorem rk_bind {x : Pt} {ι : Type*} (A : Multiset ι) (f : ι → Multiset (Cl x)) :
    rk (A.bind f) = (A.map fun a => rk (f a)).sum := by
  induction A using Multiset.induction_on with
  | empty => simp [rk]
  | cons a A ih =>
    simp only [Multiset.cons_bind, Multiset.map_cons, Multiset.sum_cons, ← ih]
    simp [rk]
theorem sph_ev (hG : Glob) (A : Isob k) : ∀ᶠ v in cofinite, SphI A v :=
  ((Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG π).mono fun v hv π hπ =>
    hv π (Multiset.mem_toFinset.2 hπ)
theorem isobaricBaseChangeDatum_generic_and_rank (hG : Glob) (h1 : SplitPlacesInExtension) (h : k ≤ k') (A : Isob k) (w : AutomorphicTensorProduct.Pl k') (hw : IsSplitOrSphericalAt h A (und h w)) :
    (∀ c ∈ DwI h A w, 0 < dm c ∧ IsGenericClass (ψv w) c) ∧ rk (DwI h A w) = rank A := by
  have H : ∀ a ∈ A, _ := fun a ha => TotallyRealFunctoriality.NonGaloisBaseChange.localDatum_gen' hG h1 h a w (hw.elim Or.inr (fun s => Or.inl (s a ha)))
  constructor
  · intro c hc
    obtain ⟨a, ha, hca⟩ := Multiset.mem_bind.1 hc
    exact (H a ha).1 c hca
  · rw [DwI, rk_bind, rank]
    exact congrArg _ (Multiset.map_congr rfl fun a ha => (H a ha).2)
theorem eventually_isobaricBaseChangeDatum_unramified (hG : Glob) (hE : LocalExponentBounds) (h : k ≤ k') (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) :
    ∃ b : ℝ, ∀ᶠ w in cofinite, ∀ c ∈ DwI h A w, ∃ z : ℂ, |z.re| ≤ b ∧ c = ch (nu _ z) := by
  refine ⟨1, ?_⟩
  filter_upwards [eventually_placeUnder (h := h) (sph_ev hG A)] with w hw c hc
  obtain ⟨a, ha, hc⟩ := Multiset.mem_bind.1 hc
  rw [CyclicBaseChange₃.BaseChangeLocalDatum, if_pos (hw a ha)] at hc
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hc
  exact ⟨z, (abs_re_formUnramifiedExponents_lt_half hG hE a (uA a ha) _ (hw a ha) z hz).le.trans (by norm_num), rfl⟩
def isobaricConverseDatum (hG : Glob) (hE : LocalExponentBounds) (h1 : SplitPlacesInExtension) (h : k ≤ k') (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) {N : ℕ} (hr : rank A = N)
    (S : Finset (AutomorphicTensorProduct.Pl k')) (hS : ∀ w ∉ S, IsSplitOrSphericalAt h A (und h w)) : CD S N where
  D := DwI h A
  gen := fun w hw => let g := isobaricBaseChangeDatum_generic_and_rank hG h1 h A w (hS w hw); ⟨g.1, g.2.trans hr⟩
  unr := eventually_isobaricBaseChangeDatum_unramified hG hE h A uA
def cuspidalConverseDatum (hG : Glob) (hE : LocalExponentBounds) (h1 : SplitPlacesInExtension) (h : k ≤ k') (a : CF k) (ua : a.f.Unitary)
    (S : Finset (AutomorphicTensorProduct.Pl k')) (hS : ∀ w ∉ S, (a.f.loc (und h w)).Sph ∨ SplitIn h (und h w)) : CD S a.rk where
  D := CyclicBaseChange₃.BaseChangeLocalDatum h a
  gen := fun w hw => TotallyRealFunctoriality.NonGaloisBaseChange.localDatum_gen' hG h1 h a w (hS w hw)
  unr := baseChangeLocalDatum_eventually_unramified hG hE h a ua
theorem weakBaseChange_of_converse (hG : Glob) (h : k ≤ k') (A : Isob k) (A' : Isob k') (S' : Finset (AutomorphicTensorProduct.Pl k'))
    (hc : ∀ w ∉ S', isobaricSupport A' w = (DwI h A w).bind supp ∧ (UnrS (DwI h A w) → SphI A' w)) : WBC h A A' := by
  filter_upwards [eventually_placeUnder (h := h) (sph_ev hG A), S'.finite_toSet.eventually_cofinite_notMem] with w hsph hwS
  obtain ⟨h1, h2⟩ := hc w hwS
  have hDw : DwI h A w = (A.bind fun π => Zs π (und h w)).map (fun z => ch (nu _ z)) := by
    rw [DwI, Multiset.map_bind]
    exact Multiset.bind_congr fun a ha => by rw [CyclicBaseChange₃.BaseChangeLocalDatum, if_pos (hsph a ha)]
  rw [hDw] at h1 h2
  have hsI : SphI A' w := h2 fun c hc => by
    obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hc
    exact ⟨z, rfl⟩
  obtain ⟨e1, e2⟩ := satake_and_support_eq_formUnramifiedExponents hG A' w hsI
  rw [bind_support_map_unramifiedChar, e2] at h1
  have e3 := CuspFormLocalComponents₂.map_qPow_eq_of_map_charClass_eq h1
  rw [qv_ptV_v_eq_qv] at e3
  rw [e1, e3, (satake_and_support_eq_formUnramifiedExponents hG A (und h w) hsph).1, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp_apply]
  rw [cpow_pow_q (SymplecticTransfer.residueCard_pos₃ _), ← qv_eq_qv_placeUnder_pow_residueDegree]
theorem baseChangeDatum_bind_supp_of_split (hG : Glob) {h : k ≤ k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} {e} (hs : IsSplitCompletionIso (incl h) v w e) (a : CF k) :
    (CyclicBaseChange₃.BaseChangeLocalDatum h a w).bind supp = (supp (localComponentClass a.f v)).map (pull e.symm.toRingHom) := by
  have hv := placeUnder_eq_of_splE hs
  subst hv
  have hT : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e.symm := (splE_incl hs (TotallyRealFunctoriality.NonGaloisBaseChange.residueDegree_eq_one_of_splitIso hs)).symm
  obtain ⟨-, -, -, hdm, -⟩ := hG k a.rk a.f (und h w) a.2
  have p0 : 0 < dm (localComponentClass a.f (und h w)) := by rw [hdm]; exact a.2
  unfold CyclicBaseChange₃.BaseChangeLocalDatum
  split_ifs with hsph hh
  · rw [bind_support_map_unramifiedChar, (formUnramifiedExponents_spec hG a _ hsph).2, Multiset.map_map]
    refine Multiset.map_congr rfl fun z _ => ?_
    show ch (nu _ z) = pull e.symm.toRingHom (ch (nu _ z))
    rw [pull_character_class, nu_pull hT]
  · have he : hh.choose = e := RingEquiv.toRingHom_injective (WeilDeligneTheory.F.Ex.uniq hh.choose_spec hs)
    rw [he, Multiset.singleton_bind, supp_pull hT p0]
  · exact absurd ⟨e, hs⟩ hh
theorem exactOutside_of_converse (hG : Glob) (h : k ≤ k') (A : Isob k) (A' : Isob k') (S' : Finset (AutomorphicTensorProduct.Pl k'))
    (hc : ∀ w ∉ S', isobaricSupport A' w = (DwI h A w).bind supp ∧ (UnrS (DwI h A w) → SphI A' w)) (X : Set (AutomorphicTensorProduct.Pl k))
    (hX : ∀ v w e, v ∉ X → IsSplitCompletionIso (incl h) v w e → w ∉ S') : ExOut h A A' X := by
  intro v w e hvX hs
  rw [(hc w (hX v w e hvX hs)).1, DwI, Multiset.bind_assoc, isobaricSupport, Multiset.map_bind]
  exact Multiset.bind_congr fun a _ => baseChangeDatum_bind_supp_of_split hG hs a
end
end EA
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA TwS WhittakerFamily ArchFE GoodAt IsExactInductionWithConstants QuadraticTowerSquare ConverseTheoremSupercuspidalTwists SplitPlacesInExtension G1g BaseChangeLocalFactors)
namespace EA

section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem prod_pairs {ι κ M : Type*} [CommMonoid M] (X : Multiset ι) (A : Multiset κ) (g : ι × κ → M) :
    ((X ×ˢ A).map g).prod = (X.map fun σ => (A.map fun a => g (σ, a)).prod).prod := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons σ X ih =>
    rw [Multiset.cons_product, Multiset.map_add, Multiset.prod_add, ih, Multiset.map_map, Multiset.map_cons, Multiset.prod_cons]
    rfl
theorem ksP (M : Multiset (CF k × CF k)) (x y : CF k × CF k → ℂ → ℂ) (P Pd : CF k × CF k → AutomorphicTensorProduct.Pl k → Polynomial ℂ)
    (ε : CF k × CF k → AutomorphicTensorProduct.Pl k → ℂ → ℂ) :
    (∀ p ∈ M, p.1.f.Unitary ∧ p.2.f.Unitary ∧ (∀ t, ¬ RankinSelbergTheory.Du p.1.f p.2.f t) ∧ RankinSelbergTheory.Gam p.1.f p.2.f (x p) (y p) ∧
      RankinSelbergTheory.AreFiniteLocalFactors p.1.f p.2.f (P p) (Pd p) (ε p)) →
    ∃ (f fd : ℂ → ℂ) (F₀ : Finset (AutomorphicTensorProduct.Pl k)), Differentiable ℂ f ∧ RankinSelbergTheory.Poly f ∧ Differentiable ℂ fd ∧ RankinSelbergTheory.Poly fd ∧
      (∀ s : ℂ, 2 ≤ s.re → HasProd (fun u => (evq u ((M.map fun p => P p u).prod) s)⁻¹) (f s) ∧
        HasProd (fun u => (evq u ((M.map fun p => Pd p u).prod) s)⁻¹) (fd s)) ∧
      (∀ᶠ s in codiscrete ℂ, f s = (M.map fun p => x p s / y p s).prod *
        (∏ᶠ u, (M.map fun p => ε p u s).prod) * fd (1 - s)) ∧
      (∀ u ∉ F₀, ∀ s, (M.map fun p => ε p u s).prod = 1) ∧
      (∀ u, Continuous fun s => (M.map fun p => ε p u s).prod) := by
  induction M using Multiset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 1, fun _ => 1, ∅, differentiable_const _, fun a b => ⟨1, 0, fun s _ _ => by simp⟩,
      differentiable_const _, fun a b => ⟨1, 0, fun s _ _ => by simp⟩, fun s _ => ?_, .of_forall fun s => by simp,
      by simp, by simp [continuous_const]⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, TotallyRealFunctoriality.NonGaloisBaseChange.evalResidueCardPow_one, inv_one]
    exact ⟨hasProd_one, hasProd_one⟩
  | cons p M ih =>
    intro H
    obtain ⟨u1, u2, hD, hg, hJ⟩ := H p (Multiset.mem_cons_self p M)
    obtain ⟨f', fd', F', a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih fun q hq => H q (Multiset.mem_cons_of_mem hq)
    obtain ⟨f, fd, b1, b2, b3, b4, b5, b6, fe⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.fe2 RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.part RankinSelbergTheory.Main.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds p.1.2 p.2.2
      u1 u2 hJ hD hg
    obtain ⟨F₁, hF, hc⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.eps_fin RankinSelbergTheory.Main.sha p.1.2 p.2.2 hJ
    obtain ⟨z, hz⟩ := Function.ne_iff.1 hg.2.2.2.1
    have hy0 := (isMeromorphicNowhereLocallyZero_of_entire hg.2.1 hz).ne
    refine ⟨fun s => f s * f' s, fun s => fd s * fd' s, F₁ ∪ F', b1.mul a1, BaseChangeAndInduction.Cv.poly_mul b2 a2, b3.mul a3,
      BaseChangeAndInduction.Cv.poly_mul b4 a4, fun s hs => ?_, ?_, ?_, ?_⟩
    · obtain ⟨c1, c2⟩ := a5 s hs
      simp only [Multiset.map_cons, Multiset.prod_cons, TotallyRealFunctoriality.NonGaloisBaseChange.evalAtResiduePow_mul, mul_inv]
      exact ⟨(b5 s (by linarith)).mul c1, (b6 s (by linarith)).mul c2⟩
    · filter_upwards [a6, hy0] with s e1 e3
      have hf1 : (Function.mulSupport fun u => ε p u s).Finite := F₁.finite_toSet.subset fun u hu => by
        by_contra hc'
        exact hu (show ε p u s = 1 by rw [hF u (by simpa using hc')]; rfl)
      have hf2 : (Function.mulSupport fun u => (M.map fun q => ε q u s).prod).Finite :=
        F'.finite_toSet.subset fun u hu => by
          by_contra hc'
          exact hu (a7 u (by simpa using hc') _)
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [finprod_mul_distrib hf1 hf2, e1]
      have e4 := fe (1 - s)
      rw [sub_sub_cancel] at e4
      have e5 : f s = x p s / y p s * (∏ᶠ u, ε p u s) * fd (1 - s) := by
        field_simp
        linear_combination e4
      rw [e5]; ring
    · intro u hu s
      have h1 : u ∉ F₁ := fun h' => hu (Finset.mem_union_left _ h')
      have h2 : u ∉ F' := fun h' => hu (Finset.mem_union_right _ h')
      simp only [Multiset.map_cons, Multiset.prod_cons]
      rw [hF u h1, a7 u h2 s, mul_one]
      rfl
    · intro u
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (hc u).mul (a8 u)
theorem functional_equation_over_extension (h : k ≤ k') {Sk : Finset (AutomorphicTensorProduct.Pl k)} {S' : Finset (AutomorphicTensorProduct.Pl k')} (hS' : ∀ w, w ∈ S' ↔ und h w ∈ Sk)
    {f fd G g : ℂ → ℂ} (F : Finset (AutomorphicTensorProduct.Pl k)) {εK : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {c C₁ : AutomorphicTensorProduct.Pl k → ℂ} {m : ℕ} {C₀ : ℂ}
    {Y : AutomorphicTensorProduct.Pl k → ℂ → ℂ} {eW : AutomorphicTensorProduct.Pl k' → ℂ → ℂ} {α : ℝ}
    (hf : Differentiable ℂ f) (hfd : Differentiable ℂ fd)
    (hFE : ∀ᶠ s in codiscrete ℂ, f s = G s * (∏ᶠ u, εK u s) * fd (1 - s))
    (hε : ∀ u ∉ F, ∀ s, εK u s = 1) (hεc : ∀ u, Continuous (εK u))
    (hc : ∀ᶠ v in cofinite, c v = 1)
    (hG : MeromorphicEq G fun s => (∏ᶠ v, c v) ^ m * C₀ * g s)
    (hgc : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s)
    (hS : ∀ v ∈ Sk, ∀ s, c v ^ m * εK v s = C₁ v * Y v s)
    (hL : ∀ v ∉ Sk, ∀ s, ∏ w ∈ ov h v, eW w s = c v ^ m * εK v s)
    (hW : {w | ∃ t, eW w t ≠ 1}.Finite) :
    ∀ s : ℂ, α < s.re → s.re < 1 - α → f s = (C₀ * ∏ u ∈ Sk, C₁ u) * (∏ u ∈ Sk, Y u s) * g s *
      (∏ᶠ w : {w // w ∉ S'}, eW w s) * fd (1 - s) := by
  have hcf : {v | c v ≠ 1}.Finite := Filter.eventually_cofinite.1 hc
  set B : Finset (AutomorphicTensorProduct.Pl k) := F ∪ Sk ∪ hcf.toFinset ∪ hW.toFinset.image (und h) with hB
  have hSB : Sk ⊆ B := fun u hu => by simp [hB, hu]
  have hFB : ∀ u, u ∉ B → u ∉ F := fun u hu hF => hu (by simp [hB, hF])
  have hCB : ∀ u, u ∉ B → c u = 1 := fun u hu => by
    by_contra hc'
    exact hu (by simp [hB, hc'])
  have hWB : ∀ w, und h w ∉ B → ∀ t, eW w t = 1 := fun w hw t => by
    by_contra hne
    exact hw (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hW.mem_toFinset.2 ⟨t, hne⟩)))
  have hSo : ∀ u ∉ Sk, ∀ w ∈ ov h u, w ∉ S' := fun u hu w hw hwS => hu (by rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact (hS' w).1 hwS)
  have e1 : ∀ t, ∏ᶠ w : {w // w ∉ S'}, eW w t = ∏ u ∈ B \ Sk, ∏ w ∈ ov h u, eW w t := by
    intro t
    have : (∏ᶠ w : {w // w ∉ S'}, eW w t) = ∏ᶠ w ∈ {w | w ∉ S'}, eW w t :=
      finprod_subtype_eq_finprod_cond (f := fun w => eW w t) (fun w => w ∉ S')
    rw [this, finprod_mem_eq_prod_of_subset (fun w => eW w t) (t := (B \ Sk).biUnion (ov h))]
    · rw [Finset.prod_biUnion (fun u _ u' _ hu => BaseChangeAndInduction.Ai.disjoint_ov_of_ne h u u' hu)]
    · rintro w ⟨hw2, hw1⟩
      simp only [Finset.coe_biUnion, Finset.coe_sdiff, Set.mem_iUnion, Finset.mem_coe, Set.mem_sdiff]
      have hwB : und h w ∈ B := by
        by_contra hB'
        exact hw1 (hWB w hB' t)
      exact ⟨und h w, ⟨hwB, fun hS'' => hw2 ((hS' w).2 hS'')⟩, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩
    · intro w hw
      simp only [Finset.coe_biUnion, Finset.coe_sdiff, Set.mem_iUnion, Finset.mem_coe, Set.mem_sdiff] at hw
      obtain ⟨u, ⟨-, hu⟩, hwu⟩ := hw
      exact hSo u hu w hwu
  have eC : ∏ᶠ v, c v = ∏ v ∈ B, c v := finprod_eq_prod_of_mulSupport_subset c fun v hv => by
    by_contra hvB
    exact hv (hCB v hvB)
  have eE : ∀ t, ∏ᶠ u, εK u t = ∏ u ∈ B, εK u t := fun t =>
    finprod_eq_prod_of_mulSupport_subset (fun u => εK u t) fun u hu => by
      by_contra hvB
      exact hu (hε u (hFB u hvB) t)
  have key : ∀ t, (∏ᶠ v, c v) ^ m * ∏ᶠ u, εK u t =
      (∏ u ∈ Sk, C₁ u) * (∏ u ∈ Sk, Y u t) * ∏ᶠ w : {w // w ∉ S'}, eW w t := by
    intro t
    rw [eC, eE, e1, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_sdiff hSB,
      Finset.prod_congr rfl fun u hu => hS u hu t, ← Finset.prod_mul_distrib,
      Finset.prod_congr (s₁ := B \ Sk) rfl fun u hu => hL u (Finset.mem_sdiff.1 hu).2 t, mul_comm]
  have hTc : Continuous fun t => ∏ᶠ u, εK u t := by
    have : (fun t => ∏ᶠ u, εK u t) = fun t => ∏ u ∈ B, εK u t := funext eE
    rw [this]
    exact continuous_finsetProd _ fun u _ => hεc u
  have hall : ∀ᶠ s in codiscrete ℂ, f s = C₀ * g s * ((∏ᶠ v, c v) ^ m * ∏ᶠ u, εK u s) * fd (1 - s) := by
    have hG' : ∀ᶠ s in codiscrete ℂ, G s = (∏ᶠ v, c v) ^ m * C₀ * g s := hG
    filter_upwards [hFE, hG'] with s a b
    rw [a, b]; ring
  intro s h1 h2
  have hl : Tendsto f (𝓝[≠] s) (𝓝 (f s)) := (hf.continuous.tendsto s).mono_left nhdsWithin_le_nhds
  have hr : Tendsto (fun u => C₀ * g u * ((∏ᶠ v, c v) ^ m * ∏ᶠ u', εK u' u) * fd (1 - u)) (𝓝[≠] s)
      (𝓝 (C₀ * g s * ((∏ᶠ v, c v) ^ m * ∏ᶠ u', εK u' s) * fd (1 - s))) := by
    have c1 : ContinuousAt (fun u => fd (1 - u)) s :=
      (hfd.continuous.comp (by fun_prop : Continuous fun u : ℂ => 1 - u)).continuousAt
    have c2 : ContinuousAt (fun u => C₀ * g u * ((∏ᶠ v, c v) ^ m * ∏ᶠ u', εK u' u) * fd (1 - u)) s :=
      ((continuousAt_const.mul (hgc s h1 h2)).mul (continuousAt_const.mul hTc.continuousAt)).mul c1
    exact c2.tendsto.mono_left nhdsWithin_le_nhds
  have hk := tendsto_nhds_unique hl (hr.congr' ((ev_cod.1 hall s).mono fun u hu => hu.symm))
  rw [hk, key s]; ring
end
end EA
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA TwS WhittakerFamily ArchFE GoodAt IsExactInductionWithConstants QuadraticTowerSquare ConverseTheoremSupercuspidalTwists SplitPlacesInExtension G1g BaseChangeLocalFactors)
namespace EA

section
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem twist_localComponentClass_of_dual {n m : ℕ} {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {t : ℝ} (hD : RankinSelbergTheory.Du π π' t) (v : AutomorphicTensorProduct.Pl k) :
    tw (nu _ ((t : ℂ) * Complex.I)) (localComponentClass π' v) = LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (localComponentClass π v) := by
  obtain ⟨e, h⟩ := hD
  subst e
  rw [← BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twAbs, h, BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_dual]
theorem not_dual_of_supercuspidal_induction (hG : Glob) (h1 : SplitPlacesInExtension) {n : ℕ} (hn2 : 2 ≤ n) (hn : 0 < n) {h : k ≤ k'} {ρ : Cusp k' (Fin n)} {X A : Isob k}
    (Ex : ExactInductionAtSplit h {cf ρ hn} X) {v : AutomorphicTensorProduct.Pl k} (hsp : SplitIn h v) (hsph : SphI A v)
    (hcu : ∀ w ∈ ov h v, Cu (localComponentClass ρ w)) : ∀ σ ∈ X, ∀ a ∈ A, ∀ t, ¬ RankinSelbergTheory.Du σ.f a.f t := by
  intro σ hσ a ha t hD
  have hsE : ∀ w ∈ ov h v, ∃ e, IsSplitCompletionIso (incl h) v w e := fun w hw => ((h1 k k' h).2.1 v hsp w (BaseChangeAndInduction.mem_placesOver₆.1 hw)).2
  have e := Ex v (TotallyRealFunctoriality.pp (incl h) v) fun w hw => by
    obtain ⟨e, he⟩ := hsE w hw
    exact ⟨e, he, TotallyRealFunctoriality.localPullback_eq_pull_of_split he⟩
  have p0 : 0 < dm (localComponentClass σ.f v) := BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos σ v
  obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero (supp_ne_zero p0)
  have hbX : b ∈ isobaricSupport X v := Multiset.mem_bind.2 ⟨σ, hσ, hb⟩
  rw [e] at hbX
  obtain ⟨w, hw, hbw⟩ := Multiset.mem_sum.1 hbX
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hbw
  have hcc : c = localComponentClass ρ w := by
    have : c ∈ supp (localComponentClass ρ w) := by simpa [isobaricSupport] using hc
    rw [(hcu w hw).supp] at this
    exact Multiset.mem_singleton.1 this
  obtain ⟨e', he'⟩ := hsE w hw
  have hT : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e' := splE_incl he' (TotallyRealFunctoriality.NonGaloisBaseChange.residueDegree_eq_one_of_splitIso he')
  have hd : dm (TotallyRealFunctoriality.pp (incl h) v w c) = n := by
    rw [TotallyRealFunctoriality.localPullback_eq_pull_of_split he', rank_pull_class hT, hcc]
    exact BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent ρ w
  have hth : LocalHarmonicAnalysis.ClassTwistDual.mirrorClass (TotallyRealFunctoriality.pp (incl h) v w c) ∈ supp (tw (nu _ ((t : ℂ) * Complex.I)) (localComponentClass a.f v)) := by
    rw [twist_localComponentClass_of_dual hD v, support_classDual p0]
    exact Multiset.mem_map_of_mem _ hb
  rw [supp_tw (nu_cont _) (BaseChangeAndInduction.CuspFormLocalComponents₂.rank_localComponent_pos a v), (formUnramifiedExponents_spec hG a v (hsph a ha)).2, Multiset.map_map] at hth
  obtain ⟨z, -, hz⟩ := Multiset.mem_map.1 hth
  have := congrArg dm hz
  simp only [Function.comp_apply] at this
  rw [rank_class_twist (nu_cont _), dim_charClass (nu_cont _), rank_classDual, hd] at this
  omega
theorem fib_prod {M : Type*} [CommMonoid M] (h : k ≤ k') (T : Finset (AutomorphicTensorProduct.Pl k')) (A : Isob k)
    (g : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → M) :
    ∏ w ∈ T, ((DwI h A w).map (g w)).prod = (A.map fun a => ∏ w ∈ T, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map (g w)).prod).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [DwI]
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ← ih, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [DwI, Multiset.cons_bind, Multiset.map_add, Multiset.prod_add]
    rfl
theorem pow_rank (A : Isob k) (c : ℂ) : (A.map fun a => c ^ a.rk).prod = c ^ rank A := by
  induction A using Multiset.induction_on with
  | empty => simp [rank]
  | cons a A ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, ih, rank, Multiset.sum_cons, pow_add]
theorem loc_sum (h3 : BaseChangeLocalFactors) {h : k ≤ k'} {τ : CF k'} {X A : Isob k} {c : AutomorphicTensorProduct.Pl k → ℂ} (I : IsExactInductionWithConstants h τ X c)
    (uA : AutomorphicTensorProduct.Unit A) {u : AutomorphicTensorProduct.Pl k} (hu : IsSplitOrSphericalAt h A u) (P Pd : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → Polynomial ℂ)
    (ε : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ → ℂ) (Q Qd : CF k × CF k → Polynomial ℂ) (ε' : CF k × CF k → ℂ → ℂ)
    (hl : ∀ w ∈ ov h u, ∀ a ∈ A, ∀ d ∈ CyclicBaseChange₃.BaseChangeLocalDatum h a w, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.f.loc w) d.out.2 (ψv w) (P w d) (Pd w d) (ε w d))
    (hJ : ∀ σ ∈ X, ∀ a ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc u) (a.f.loc u) (ψv u) (Q (σ, a)) (Qd (σ, a)) (ε' (σ, a))) (s : ℂ) :
    ∏ w ∈ ov h u, ((DwI h A w).map fun d => evq w (P w d) s).prod = evq u (((X ×ˢ A).map Q).prod) s ∧
    ∏ w ∈ ov h u, ((DwI h A w).map fun d => evq w (Pd w d) s).prod = evq u (((X ×ˢ A).map Qd).prod) s ∧
    ∏ w ∈ ov h u, ((DwI h A w).map fun d => ε w d s).prod = c u ^ rank A * ((X ×ˢ A).map fun p => ε' p s).prod := by
  have L := fun a (ha : a ∈ A) => h3 k k' h τ X c a I (uA a ha) u (hu.elim Or.inl fun q => Or.inr (q a ha)) P Pd ε
    (fun σ => Q (σ, a)) (fun σ => Qd (σ, a)) (fun σ => ε' (σ, a)) (fun w hw d hd => hl w hw a ha d hd)
    (fun σ hσ => hJ σ hσ a ha) s
  refine ⟨?_, ?_, ?_⟩
  · rw [fib_prod h _ A fun w d => evq w (P w d) s, Multiset.map_congr rfl fun a ha => (L a ha).1,
      TotallyRealFunctoriality.NonGaloisBaseChange.evalAtResiduePow_multiset_prod, prod_pairs X A fun p => evq u (Q p) s, Multiset.prod_map_prod_map]
  · rw [fib_prod h _ A fun w d => evq w (Pd w d) s, Multiset.map_congr rfl fun a ha => (L a ha).2.1,
      TotallyRealFunctoriality.NonGaloisBaseChange.evalAtResiduePow_multiset_prod, prod_pairs X A fun p => evq u (Qd p) s, Multiset.prod_map_prod_map]
  · rw [fib_prod h _ A fun w d => ε w d s, Multiset.map_congr rfl fun a ha => (L a ha).2.2,
      Multiset.prod_map_mul, pow_rank, prod_pairs X A fun p => ε' p s, Multiset.prod_map_prod_map]
theorem mult_bind {S' : Finset (AutomorphicTensorProduct.Pl k')} (h : k ≤ k') (A : Isob k) (g : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ)
    (H : ∀ a ∈ A, Multipliable fun w : {w // w ∉ S'} => ((CyclicBaseChange₃.BaseChangeLocalDatum h a w.1).map (g w.1)).prod⁻¹) :
    Multipliable fun w : {w // w ∉ S'} => ((DwI h A w.1).map (g w.1)).prod⁻¹ := by
  induction A using Multiset.induction_on with
  | empty => simpa [DwI] using multipliable_one
  | cons a A ih =>
    have e : (fun w : {w // w ∉ S'} => ((DwI h (a ::ₘ A) w.1).map (g w.1)).prod⁻¹) = fun w =>
        ((CyclicBaseChange₃.BaseChangeLocalDatum h a w.1).map (g w.1)).prod⁻¹ * ((DwI h A w.1).map (g w.1)).prod⁻¹ := by
      funext w
      rw [DwI, Multiset.cons_bind, Multiset.map_add, Multiset.prod_add, mul_inv]
      rfl
    rw [e]
    exact (H a (Multiset.mem_cons_self a A)).mul (ih fun b hb => H b (Multiset.mem_cons_of_mem hb))
theorem fin_bind (h : k ≤ k') (A : Isob k) (g : ∀ w : AutomorphicTensorProduct.Pl k', Cl (ptV k' w) → ℂ → ℂ)
    (H : ∀ a ∈ A, {w | ∃ t, ((CyclicBaseChange₃.BaseChangeLocalDatum h a w).map fun c => g w c t).prod ≠ 1}.Finite) :
    {w | ∃ t, ((DwI h A w).map fun c => g w c t).prod ≠ 1}.Finite := by
  induction A using Multiset.induction_on with
  | empty => simp [DwI]
  | cons a A ih =>
    refine ((H a (Multiset.mem_cons_self a A)).union (ih fun b hb => H b (Multiset.mem_cons_of_mem hb))).subset ?_
    rintro w ⟨t, ht⟩
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_exists, not_not] at hc
    apply ht
    rw [DwI, Multiset.cons_bind, Multiset.map_add, Multiset.prod_add]
    exact (congrArg₂ (· * ·) (hc.1 t) (hc.2 t)).trans (one_mul 1)
end
end EA
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA TwS WhittakerFamily ArchFE GoodAt IsExactInductionWithConstants QuadraticTowerSquare ConverseTheoremSupercuspidalTwists SplitPlacesInExtension G1g BaseChangeLocalFactors)
namespace EA

section
variable {k k' : Fld} [NumberField k] [NumberField k']
set_option maxHeartbeats 1000000 in
theorem nice_baseChangeDatum (hG : Glob) (hE : LocalExponentBounds) (h1 : SplitPlacesInExtension) (h2 : G1g) (h3 : BaseChangeLocalFactors) (hMD : DatumEulerProductMultipliable) {h : k ≤ k'} (hAI : AllAutomorphicInduction h)
    {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) {n : ℕ} (hn : 0 < n) (hr : rank A = n + 1)
    {Sk : Finset (AutomorphicTensorProduct.Pl k)} {S' : Finset (AutomorphicTensorProduct.Pl k')} (hS' : ∀ w, w ∈ S' ↔ und h w ∈ Sk)
    (hGd : ∀ v ∉ Sk, IsSplitOrSphericalAt h A v) (t : ∀ w : AutomorphicTensorProduct.Pl k', SimpleTraceFormula.SimpleSupercuspidalType w n) (φ : CD S' (n + 1)) (hφ : ∀ w, φ.D w = DwI h A w)
    {𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k' (n + 1) → ℂ)} {α : ℝ} {C₀ : ℂ} (hα0 : 0 ≤ α) (hα : α < 1 / 2) (hC₀ : C₀ ≠ 0)
    (harch : ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c G, IsExactInductionWithConstants h (cf τ hn) X c → TpA τ → IsIsobaricArchimedeanGamma X A G → ∃ g, ArchFE 𝒲 τ α g ∧
      (∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s) ∧ MeromorphicEq G fun s => (∏ᶠ v, c v) ^ (n + 1) * C₀ * g s)
    (hTp : ∀ ρ l, TwS S' t ρ l → TpA ρ)
    (hDu : ∀ ρ l, TwS S' t ρ l → ∀ X, ExactInductionAtSplit h {cf ρ hn} X → ∀ σ ∈ X, ∀ a ∈ A, ∀ t, ¬ RankinSelbergTheory.Du σ.f a.f t)
    (C₁ : AutomorphicTensorProduct.Pl k → ℂ) (hC₁ : ∀ v ∈ Sk, C₁ v ≠ 0) (f : AutomorphicTensorProduct.Pl k' → ℤ)
    (hM : ∀ v ∈ Sk, ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c (l : AutomorphicTensorProduct.Pl k' → ℂ), IsExactInductionWithConstants h (cf τ hn) X c →
      (∀ w ∈ ov h v, (t w).In (τ.loc w) (l w)) → ∀ (Q Qd : CF k → CF k → Polynomial ℂ) (ε : CF k → CF k → ℂ → ℂ),
      (∀ σ ∈ X, ∀ a ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc v) (a.f.loc v) (ψv v) (Q σ a) (Qd σ a) (ε σ a)) →
      (∀ σ ∈ X, ∀ a ∈ A, Q σ a = 1 ∧ Qd σ a = 1) ∧ ∀ s, c v ^ (n + 1) * (X.map fun σ => (A.map fun a => ε σ a s).prod).prod =
        C₁ v * ∏ w ∈ ov h v, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f w) :
    TotallyRealFunctoriality.IsNiceForAllTwists t φ 𝒲 3 := by
  refine ⟨C₀ * ∏ u ∈ Sk, C₁ u, f, mul_ne_zero hC₀ (Finset.prod_ne_zero_iff.2 hC₁), fun ρ l hT => ?_⟩
  have uρ := hT.1
  have tp := hTp ρ l hT
  obtain ⟨X, uX, WX, EX⟩ := hAI (cf ρ hn) uρ
  obtain ⟨c, I⟩ := h2 k k' h (cf ρ hn) X uρ uX WX EX
  have hDu' := hDu ρ l hT X EX
  have exG : ∀ p : CF k × CF k, ∃ x y, p.1.f.Unitary → p.2.f.Unitary → RankinSelbergTheory.Gam p.1.f p.2.f x y := fun p => by
    by_cases hσ : p.1.f.Unitary ∧ p.2.f.Unitary
    · obtain ⟨x, y, hxy⟩ := RankinSelbergTheory.Main.fe k p.1.rk p.2.rk p.1.f p.2.f p.1.2 p.2.2 hσ.1 hσ.2
      exact ⟨x, y, fun _ _ => hxy _ _ hσ.1 hσ.2 (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun a b => absurd ⟨a, b⟩ hσ⟩
  choose x y hxy using exG
  have exJ := fun p : CF k × CF k => Ai.localFactors_ex' hG p.1.f p.2.f p.1.2 p.2.2
  choose Q Qd ε' hJ using exJ
  have memM : ∀ p ∈ X ×ˢ A, p.1 ∈ X ∧ p.2 ∈ A := fun p hp => Multiset.mem_product.1 hp
  obtain ⟨E, Ed, F₀, d1, p1, d2, p2, hprod, fe, hF, hcε⟩ := ksP (X ×ˢ A) x y Q Qd ε' fun p hp =>
    ⟨uX _ (memM p hp).1, uA _ (memM p hp).2, hDu' _ (memM p hp).1 _ (memM p hp).2,
      hxy p (uX _ (memM p hp).1) (uA _ (memM p hp).2), hJ p⟩
  have gI : IsIsobaricArchimedeanGamma X A fun s => ((X ×ˢ A).map fun p => x p s / y p s).prod :=
    ⟨fun σ a => x (σ, a), fun σ a => y (σ, a), fun π hπ π' hπ' => hxy (π, π') (uX π hπ) (uA π' hπ'),
      funext fun s => prod_pairs X A _⟩
  obtain ⟨g, hgA, hgc, hgE⟩ := harch ρ X c _ I tp gI
  have hmono := fun v (hv : v ∈ Sk) => hM v hv ρ X c l I
    (fun w hw => hT.2 w ((hS' w).2 (by rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact hv)))
    (fun σ a => Q (σ, a) v) (fun σ a => Qd (σ, a) v) (fun σ a => ε' (σ, a) v) (fun σ _ a _ => hJ (σ, a) v)
  have hPK : ∀ u ∈ Sk, ((X ×ˢ A).map fun p => Q p u).prod = 1 ∧ ((X ×ˢ A).map fun p => Qd p u).prod = 1 := fun u hu => by
    have H := (hmono u hu).1
    constructor
    · refine Multiset.prod_eq_one fun P hP => ?_
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hP
      exact (H p.1 (memM p hp).1 p.2 (memM p hp).2).1
    · refine Multiset.prod_eq_one fun P hP => ?_
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hP
      exact (H p.1 (memM p hp).1 p.2 (memM p hp).2).2
  refine ⟨α, g, E, Ed, hα0, hα, hgA, d1, p1, d2, p2, fun P Pd ε hl => ?_⟩
  have hSo : ∀ u ∉ Sk, ∀ w ∈ ov h u, w ∉ S' := fun u hu w hw hwS => hu (by rw [← BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact (hS' w).1 hwS)
  have hloc := fun u (hu : u ∉ Sk) s => loc_sum h3 I uA (hGd u hu) P Pd ε (fun p => Q p u) (fun p => Qd p u)
    (fun p => ε' p u) (fun w hw a ha d hd => hl w (hSo u hu w hw) d (by rw [hφ]; exact Multiset.mem_bind.2 ⟨a, ha, hd⟩))
    (fun σ _ a _ => hJ (σ, a) u) s
  have hmd := fun a (ha : a ∈ A) =>
    hMD k k' h a (cf ρ hn) (uA a ha) uρ S' (cuspidalConverseDatum hG hE h1 h a (uA a ha) S' fun w hw =>
      (hGd _ fun hu => hw ((hS' w).2 hu)).elim Or.inr fun q => Or.inl (q a ha)) (fun _ => rfl) P Pd ε
      fun w hw d hd => hl w hw d (by rw [hφ]; exact Multiset.mem_bind.2 ⟨a, ha, hd⟩)
  have hMul : ∀ s : ℂ, 3 ≤ s.re →
      Multipliable (fun w : {w // w ∉ S'} => ((φ.D w.1).map fun d => evq w.1 (P w.1 d) s).prod⁻¹) ∧
      Multipliable (fun w : {w // w ∉ S'} => ((φ.D w.1).map fun d => evq w.1 (Pd w.1 d) s).prod⁻¹) := fun s hs => by
    simp only [hφ]
    exact ⟨mult_bind h A (fun w d => evq w (P w d) s) fun a ha => ((hmd a ha).1 s hs).1,
      mult_bind h A (fun w d => evq w (Pd w d) s) fun a ha => ((hmd a ha).1 s hs).2⟩
  have hfin : {w | ∃ t, ((φ.D w).map fun d => ε w d t).prod ≠ 1}.Finite := by
    simp only [hφ]
    exact fin_bind h A ε fun a ha => (hmd a ha).2
  refine ⟨fun s hs => ⟨?_, ?_⟩, ?_⟩
  · have g0 := BaseChangeAndInduction.Ai.hasProd_compl Sk (x := fun u => (evq u (((X ×ˢ A).map fun p => Q p u).prod) s)⁻¹)
      (fun u hu => by rw [(hPK u hu).1]; simp [evq]) (hprod s (by linarith)).1
    rw [Finset.prod_eq_one (fun u hu => by rw [(hPK u hu).1]; simp [evq]), mul_one] at g0
    refine hasProd_fib h hS' (X := fun w => ((φ.D w).map fun d => evq w (P w d) s).prod⁻¹) (hMul s hs).1
      (y := fun u => (evq u (((X ×ˢ A).map fun p => Q p u).prod) s)⁻¹) (fun u hu => ?_) g0
    rw [Finset.prod_inv_distrib]
    simp only [hφ]
    rw [(hloc u hu s).1]
  · have g0 := BaseChangeAndInduction.Ai.hasProd_compl Sk (x := fun u => (evq u (((X ×ˢ A).map fun p => Qd p u).prod) s)⁻¹)
      (fun u hu => by rw [(hPK u hu).2]; simp [evq]) (hprod s (by linarith)).2
    rw [Finset.prod_eq_one (fun u hu => by rw [(hPK u hu).2]; simp [evq]), mul_one] at g0
    refine hasProd_fib h hS' (X := fun w => ((φ.D w).map fun d => evq w (Pd w d) s).prod⁻¹) (hMul s hs).2
      (y := fun u => (evq u (((X ×ˢ A).map fun p => Qd p u).prod) s)⁻¹) (fun u hu => ?_) g0
    rw [Finset.prod_inv_distrib]
    simp only [hφ]
    rw [(hloc u hu s).2.1]
  · have H := functional_equation_over_extension h hS' F₀ (m := n + 1) (C₀ := C₀) (C₁ := C₁) (c := c) (g := g) (α := α)
      (Y := fun u s => ∏ w ∈ ov h u, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f w)
      (eW := fun w s => ((φ.D w).map fun d => ε w d s).prod) d1 d2 fe hF hcε I.2.2.2.2.2.1 hgE hgc
      (fun v hv s => by
        rw [prod_pairs X A fun p => ε' p v s]
        exact (hmono v hv).2 s)
      (fun v hv s => by
        simp only [hφ]
        rw [(hloc v hv s).2.2, hr]) hfin
    intro s a b
    rw [H s a b]
    have eS : S' = Sk.biUnion (ov h) := by
      ext w
      rw [hS', Finset.mem_biUnion]
      exact ⟨fun q => ⟨_, q, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩, fun ⟨u, hu, e⟩ => by rw [BaseChangeAndInduction.mem_placesOver₆.1 e]; exact hu⟩
    have eP : ∏ u ∈ S', (l u * (SymplecticTransfer.qv u : ℂ) ^ (-s)) ^ f u =
        ∏ u ∈ Sk, ∏ w ∈ ov h u, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f w := by
      rw [eS, Finset.prod_biUnion fun u _ u' _ hu => BaseChangeAndInduction.Ai.disjoint_ov_of_ne h u u' hu]
    rw [eP]
end
end EA
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA TwS WhittakerFamily ArchFE GoodAt IsExactInductionWithConstants QuadraticTowerSquare ConverseTheoremSupercuspidalTwists SplitPlacesInExtension G1g BaseChangeLocalFactors)
namespace EA

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
set_option maxHeartbeats 1000000 in
theorem one_sol (hIn : AutomorphicTensorProduct.In) (h1 : SplitPlacesInExtension) (h2 : G1g) (h3 : BaseChangeLocalFactors) (hc : ConverseTheoremSupercuspidalTwists) (hMo : BaseChangeMonomialFactors) (hI : BaseChangeLocalIrreducibility)
    (C : CycExt k k' d s σ η) (hd : d.Prime) (hyp : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k'))
    (hAr : ArchBAt C.le) (hAI : AllAutomorphicInduction C.le) {N : Fld} [NumberField N] (hN : k' ≤ N)
    (H : ∀ p p' : AutomorphicTensorProduct.Pl Q0, p ≠ p' → SplitIn (rationals_le N) p → SplitIn (rationals_le N) p' → ∀ (n : ℕ) (ρ : Cusp k' (Fin n)) t l, 2 ≤ n →
      IsTotallyComplex k' ∨ Odd n → TwS (ov2 k' p p') t ρ l → TpA ρ)
    {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) {n : ℕ} (hn2 : 2 ≤ n) (hr : rank A = n + 1) {p p' : AutomorphicTensorProduct.Pl Q0} (ne : p ≠ p')
    (sp : SplitIn (rationals_le N) p) (sp' : SplitIn (rationals_le N) p') (hsph : ∀ v ∈ ov2 k p p', SphI A v) :
    ∃ A' : Isob k', AutomorphicTensorProduct.Unit A' ∧ WBC C.le A A' ∧ ExOut C.le A A' (↑(ov2 k p p') : Set (AutomorphicTensorProduct.Pl k)) := by
  have hG := hIn.glob
  have hE := hIn.exp
  have hn : 0 < n := by omega
  have tc' : IsTotallyComplex k' := hyp.elim (isTotallyComplex_mono₂ C.le) (·.2)
  obtain ⟨ω, 𝒲, α, C₀, uω, fw, hα0, hα, hC₀, hcc, harch⟩ := hAr A n hn uA hr
  have hfin : {v | ¬ IsSplitOrSphericalAt C.le A v}.Finite := Filter.eventually_cofinite.1 ((sph_ev hG A).mono fun v hv => Or.inr hv)
  set Sk : Finset (AutomorphicTensorProduct.Pl k) := ov2 k p p' ∪ hfin.toFinset with hSk
  set S' : Finset (AutomorphicTensorProduct.Pl k') := Sk.biUnion (ov C.le) with hS'd
  have memS : ∀ w, w ∈ S' ↔ und C.le w ∈ Sk := fun w => by
    simp only [hS'd, Finset.mem_biUnion, BaseChangeAndInduction.mem_placesOver₆]
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ hu, fun hw => ⟨_, hw, rfl⟩⟩
  have hGd : ∀ v ∉ Sk, IsSplitOrSphericalAt C.le A v := fun v hv => by
    by_contra hc'
    exact hv (Finset.mem_union_right _ (hfin.mem_toFinset.2 hc'))
  have hMS : ∀ v ∈ Sk, SplitIn C.le v → SphI A v := fun v hv hs => by
    rcases Finset.mem_union.1 hv with a | a
    · exact hsph v a
    · exact absurd (Or.inl hs) (hfin.mem_toFinset.1 a)
  haveI : Nonempty (∀ w : AutomorphicTensorProduct.Pl k', SimpleTraceFormula.SimpleSupercuspidalType w n) := ⟨fun w => (simpleSupercuspidal_ne w hn).some⟩
  have hmo := fun v (hv : v ∈ Sk) => hMo k k' d s σ η C hd hyp A n hn v uA hn2 hr (hMS v hv)
  choose! t C₁ f hC₁ hM using hmo
  let t' : ∀ w : AutomorphicTensorProduct.Pl k', SimpleTraceFormula.SimpleSupercuspidalType w n := fun w => t (und C.le w) w
  let f' : AutomorphicTensorProduct.Pl k' → ℤ := fun w => f (und C.le w) w
  have hgood : ∀ w ∉ S', IsSplitOrSphericalAt C.le A (und C.le w) := fun w hw => hGd _ fun hu => hw ((memS w).2 hu)
  let φ : CD S' (n + 1) := isobaricConverseDatum hG hE h1 C.le A uA hr S' hgood
  obtain ⟨v₀, hv₀⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ (rationals_le k) p
  have hvo : v₀ ∈ ov2 k p p' := mem_placesOverPair_of_under_eq_left hv₀
  obtain ⟨w₀, hw₀⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ C.le v₀
  have hTp : ∀ ρ l, TwS S' t' ρ l → TpA ρ := fun ρ l tw => H p p' ne sp sp' n ρ t' l hn2 (Or.inl tc')
    ⟨tw.1, fun w hw => tw.2 w ((memS w).2 (Finset.mem_union_left _ (under_mem_placesOverPair_of_mem C.le hw)))⟩
  have hDu : ∀ ρ l, TwS S' t' ρ l → ∀ X, ExactInductionAtSplit C.le {cf ρ hn} X → ∀ σ ∈ X, ∀ a ∈ A, ∀ t, ¬ RankinSelbergTheory.Du σ.f a.f t :=
    fun ρ l tw X Ex => not_dual_of_supercuspidal_induction hG h1 hn2 hn Ex (splitIn_of_splitIn_of_mem_placesOverPair C.le hN sp sp' hvo) (hsph v₀ hvo) fun w hw =>
      ⟨_, _, TotallyRealFunctoriality.supercuspidal_of_simpleType hn (t' w) (hG _ _ ρ w hn).1 (tw.2 w ((memS w).2 (by
        rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]; exact Finset.mem_union_left _ hvo))), rfl⟩
  have hM' : ∀ v ∈ Sk, ∀ (τ : Cusp k' (Fin n)) (X : Isob k) c (l : AutomorphicTensorProduct.Pl k' → ℂ), IsExactInductionWithConstants C.le (cf τ hn) X c →
      (∀ w ∈ ov C.le v, (t' w).In (τ.loc w) (l w)) → ∀ (Q Qd : CF k → CF k → Polynomial ℂ) (ε : CF k → CF k → ℂ → ℂ),
      (∀ σ ∈ X, ∀ a ∈ A, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (σ.f.loc v) (a.f.loc v) (ψv v) (Q σ a) (Qd σ a) (ε σ a)) →
      (∀ σ ∈ X, ∀ a ∈ A, Q σ a = 1 ∧ Qd σ a = 1) ∧ ∀ s, c v ^ (n + 1) * (X.map fun σ => (A.map fun a => ε σ a s).prod).prod =
        C₁ v * ∏ w ∈ ov C.le v, (l w * (SymplecticTransfer.qv w : ℂ) ^ (-s)) ^ f' w := by
    intro v hv τ X c l I hin Q Qd ε hJ
    have R := hM v hv τ X c l I (fun w hw => by
      have q : (t (und C.le w) w).In (τ.loc w) (l w) := hin w hw
      rwa [BaseChangeAndInduction.mem_placesOver₆.1 hw] at q) Q Qd ε hJ
    refine ⟨R.1, fun s => ?_⟩
    rw [R.2 s]
    congr 1
    refine Finset.prod_congr rfl fun w hw => ?_
    have e : f' w = f v w := by
      show f (und C.le w) w = _
      rw [BaseChangeAndInduction.mem_placesOver₆.1 hw]
    rw [e]
  obtain ⟨A', -, hA'⟩ := hc k' n S' t' φ ω 𝒲 3 hn2 ⟨w₀, (memS w₀).2 (by rw [hw₀]; exact Finset.mem_union_left _ hvo)⟩ uω
    (fun w hw => ⟨hI k k' d s σ η C hd A w uA (hgood w hw), hcc w (hgood w hw)⟩) fw
    (nice_baseChangeDatum hG hE h1 h2 h3 (AutomorphicTensorProduct.baseChange_datum_multipliable hG hE) hAI uA hn hr memS hGd t' φ (fun _ => rfl) hα0 hα hC₀ harch hTp hDu C₁ hC₁ f' hM')
  have hcz : ∀ w ∉ S', isobaricSupport A' w = (DwI C.le A w).bind supp ∧ (UnrS (DwI C.le A w) → SphI A' w) := hA'
  have W := weakBaseChange_of_converse hG C.le A A' S' hcz
  refine ⟨A', (BaseChangeAndInduction.Main.uniW k k' d s σ η C hd A A').1 uA W, W, exactOutside_of_converse hG C.le A A' S' hcz _ fun v w e hv hs hwS => ?_⟩
  have hu := placeUnder_eq_of_splE hs
  have m := (memS w).1 hwS
  rw [hu] at m
  rcases Finset.mem_union.1 m with a | a
  · exact hv a
  · exact (hfin.mem_toFinset.1 a) (Or.inl (BaseChangeAndInduction.splitIn_of_completionEquiv C hd hs))
end
end EA
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
section
open NumberField Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.CyclicBaseChange₃
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open TotallyRealFunctoriality (TpA TwS WhittakerFamily ArchFE GoodAt IsExactInductionWithConstants QuadraticTowerSquare ConverseTheoremSupercuspidalTwists SplitPlacesInExtension G1g BaseChangeLocalFactors)
namespace EA

section
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
def addTwoTrivialCharacters (a : CF k) : Isob k := {a} + oneI k + oneI k
theorem rank_pad (a : CF k) : rank (addTwoTrivialCharacters a) = a.rk + 1 + 1 := by
  simp [rank, addTwoTrivialCharacters, oneI]
  rfl
theorem unit_pad {a : CF k} (ua : a.f.Unitary) : AutomorphicTensorProduct.Unit (addTwoTrivialCharacters a) := fun π hπ => by
  rcases Multiset.mem_add.1 hπ with h | h
  · rcases Multiset.mem_add.1 h with h | h
    · rw [Multiset.mem_singleton.1 h]; exact ua
    · exact AutomorphicTensorProduct.Ar.unit_one π h
  · exact AutomorphicTensorProduct.Ar.unit_one π h
theorem hasBaseChange_addTwoTrivialCharacters (hIn : AutomorphicTensorProduct.In) (h1 : SplitPlacesInExtension) (h2 : G1g) (h3 : BaseChangeLocalFactors) (hc : ConverseTheoremSupercuspidalTwists) (hMo : BaseChangeMonomialFactors) (hI : BaseChangeLocalIrreducibility)
    (C : CycExt k k' d s σ η) (hd : d.Prime) (hyp : IsTotallyComplex k ∨ (d = 2 ∧ IsTotallyComplex k'))
    (hAr : ArchBAt C.le) (hAI : AllAutomorphicInduction C.le) (hT : TemperedAtInfinityOfSupercuspidal k') (a : CF k) (ua : a.f.Unitary) : HasBaseChange C.le (addTwoTrivialCharacters a) := by
  obtain ⟨N, _, hN, H⟩ := hT
  have uA := unit_pad ua
  have hn2 : 2 ≤ a.rk + 1 := Nat.succ_le_succ a.2
  have hInf : {p : AutomorphicTensorProduct.Pl Q0 | SplitIn (rationals_le N) p ∧ ∀ v ∈ ov (rationals_le k) p, SphI (addTwoTrivialCharacters a) v}.Infinite := by
    have e1 := BaseChangeAndInduction.splInf_le (rationals_le N)
    have e2 : {p : AutomorphicTensorProduct.Pl Q0 | ¬ ∀ v ∈ ov (rationals_le k) p, SphI (addTwoTrivialCharacters a) v}.Finite :=
      Filter.eventually_cofinite.1 (BaseChangeAndInduction.eventually_iff_forall_placesOver.1 (sph_ev hIn.glob (addTwoTrivialCharacters a)))
    exact (e1.sdiff e2).mono fun p hp => ⟨hp.1, not_not.1 hp.2⟩
  obtain ⟨p₁, m₁, -⟩ := hInf.exists_notMem_finset ∅
  obtain ⟨p₂, m₂, n₂⟩ := hInf.exists_notMem_finset {p₁}
  obtain ⟨p₃, m₃, n₃⟩ := hInf.exists_notMem_finset {p₁, p₂}
  obtain ⟨p₄, m₄, n₄⟩ := hInf.exists_notMem_finset {p₁, p₂, p₃}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at n₂ n₃ n₄
  have hs : ∀ {p p' : AutomorphicTensorProduct.Pl Q0}, (∀ v ∈ ov (rationals_le k) p, SphI (addTwoTrivialCharacters a) v) → (∀ v ∈ ov (rationals_le k) p', SphI (addTwoTrivialCharacters a) v) →
      ∀ v ∈ ov2 k p p', SphI (addTwoTrivialCharacters a) v := fun x y v hv => (Finset.mem_union.1 hv).elim (x v) (y v)
  obtain ⟨A₁, u₁, w₁, e₁⟩ := one_sol hIn h1 h2 h3 hc hMo hI C hd hyp hAr hAI hN H uA hn2 (rank_pad a) (Ne.symm n₂) m₁.1 m₂.1
    (hs m₁.2 m₂.2)
  obtain ⟨A₂, u₂, w₂, e₂⟩ := one_sol hIn h1 h2 h3 hc hMo hI C hd hyp hAr hAI hN H uA hn2 (rank_pad a) (Ne.symm n₄.2.2) m₃.1 m₄.1
    (hs m₃.2 m₄.2)
  refine hasBaseChange_of_two hIn.smo (Set.disjoint_left.2 fun v x y => ?_) u₁ u₂ w₁ w₂ e₁ e₂
  have r₁ : und (rationals_le k) v = p₁ ∨ und (rationals_le k) v = p₂ := (Finset.mem_union.1 x).imp BaseChangeAndInduction.mem_placesOver₆.1 BaseChangeAndInduction.mem_placesOver₆.1
  have r₂ : und (rationals_le k) v = p₃ ∨ und (rationals_le k) v = p₄ := (Finset.mem_union.1 y).imp BaseChangeAndInduction.mem_placesOver₆.1 BaseChangeAndInduction.mem_placesOver₆.1
  rcases r₁ with r₁ | r₁ <;> rcases r₂ with r₂ | r₂
  · exact n₃.1 (r₂.symm.trans r₁)
  · exact n₄.1 (r₂.symm.trans r₁)
  · exact n₃.2 (r₂.symm.trans r₁)
  · exact n₄.2.1 (r₂.symm.trans r₁)
theorem isobaricInnerProduct_singleton (A : Isob k') (o : CF k') : ipI A {o} = A.count o := by
  induction A using Multiset.induction_on with
  | empty => simp [ipI]
  | cons a A ih =>
    have e : ipI (a ::ₘ A) {o} = ({o} : Isob k').count a + ipI A {o} := by simp [ipI]
    rw [e, ih, Multiset.count_singleton, Multiset.count_cons]
    by_cases h : a = o
    · subst h; simp; omega
    · simp [h, Ne.symm h]
theorem remove (hIn : AutomorphicTensorProduct.In) (C : CycExt k k' d s σ η) (hd : d.Prime) {a : CF k} (ua : a.f.Unitary)
    (H : HasBaseChange C.le (addTwoTrivialCharacters a)) : HasBaseChange C.le {a} := by
  obtain ⟨A', uA', W, X⟩ := H
  have w1 : WBC C.le (oneI k) (oneI k') := Eventually.of_forall fun w => by
    rw [AutomorphicTensorProduct.Ar.isobaricSatake_one hIn, AutomorphicTensorProduct.Ar.isobaricSatake_one hIn]
    simp
  have ip := ((hIn.p1 k k' d s σ η C hd (addTwoTrivialCharacters a) (oneI k) A' (oneI k') (unit_pad ua) AutomorphicTensorProduct.Ar.unit_one uA' AutomorphicTensorProduct.Ar.unit_one).1 W).2.2.1 w1
  have two : 2 ≤ ipI (addTwoTrivialCharacters a) (twistOrbitSum η d (oneI k)) := by
    refine le_trans ?_ (AutomorphicTensorProduct.TowerSupportLifts.innerProduct_mono_right _ (AutomorphicTensorProduct.TowerSupportLifts.le_twistOrbit hd _))
    simp [ipI, addTwoTrivialCharacters, oneI]
  rw [← ip, oneI, isobaricInnerProduct_singleton] at two
  obtain ⟨B, rfl⟩ := Multiset.le_iff_exists_add.1 (Multiset.le_count_iff_replicate_le.1 two)
  have rep : Multiset.replicate 2 (cf (Hecke.one k').cusp one_pos) = oneI k' + oneI k' := rfl
  rw [rep] at uA' W X
  have sI : ∀ (B₁ B₂ : Isob k') w, satI (B₁ + B₂) w = satI B₁ w + satI B₂ w := fun _ _ _ => Multiset.add_bind _ _ _
  have sI' : ∀ (B₁ B₂ : Isob k) w, satI (B₁ + B₂) w = satI B₁ w + satI B₂ w := fun _ _ _ => Multiset.add_bind _ _ _
  refine ⟨B, fun π hπ => uA' π (Multiset.mem_add.2 (Or.inr hπ)), ?_, fun v w e hs => ?_⟩
  · filter_upwards [W] with w hw
    rw [sI, sI, AutomorphicTensorProduct.Ar.isobaricSatake_one hIn, addTwoTrivialCharacters, sI', sI', AutomorphicTensorProduct.Ar.isobaricSatake_one hIn] at hw
    simp only [Multiset.map_add, Multiset.map_singleton, one_pow] at hw
    exact add_left_cancel (a := ({1} : Multiset ℂ) + {1}) (hw.trans (by rw [add_assoc, add_comm]))
  · have hw := X v w e hs
    have p1 : ∀ {x y : Pt} (f : y.K →+* x.K), pull f (ch (1 : Chr x)) = ch (1 : Chr y) := fun f => by
      rw [AutomorphicTensorProduct.InducedTypeExistence.pull_character, MonoidHom.one_comp]
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_add, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_add, AutomorphicTensorProduct.isobaricSupport_one, addTwoTrivialCharacters, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_add, BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricSupport_add, AutomorphicTensorProduct.isobaricSupport_one] at hw
    simp only [Multiset.map_add, Multiset.map_singleton, p1] at hw
    exact add_left_cancel (a := ({ch 1} : Multiset (Cl (ptV k' w))) + {ch 1}) (hw.trans (by rw [add_assoc, add_comm]))
end
end EA
theorem bco (hIn : AutomorphicTensorProduct.In) (hc : ConverseTheoremSupercuspidalTwists) (hMo : BaseChangeMonomialFactors) (hI : BaseChangeLocalIrreducibility) (hAc : ArchBaseChangeComplex) (hAm : ArchBaseChangeQuadratic) : BaseChangeOfAutomorphicInduction := by
  intro k k' _ _ d s σ η C hd hyp hT hAI a ua
  have hAr : ArchBAt C.le := by
    rcases hyp with t | ⟨e, t⟩
    · exact hAc k k' d s σ η C hd t
    · exact hAm k k' d s σ η C hd e t
  exact EA.remove hIn C hd ua (EA.hasBaseChange_addTwoTrivialCharacters hIn TotallyRealFunctoriality.split_places_finite_extension (TotallyRealFunctoriality.g1g hIn) (TotallyRealFunctoriality.local_identities_at_split_place hIn) hc hMo hI C hd hyp hAr hAI hT a ua)
end UnitaryConverseTheorem.SolubleBaseChangeInduction
end
end
