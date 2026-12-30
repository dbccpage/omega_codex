import Gln.Functoriality.AdmissibleClasses.TensorProducts.Descent
import Gln.Functoriality.AdmissibleClasses.TensorProducts.SplitPlaces
import Gln.Functoriality.AdmissibleClasses.TensorProducts.StrongMultiplicityOne
import Gln.Functoriality.AdmissibleClasses.IteratedClass.Separation
import Gln.Functoriality.AdmissibleClasses.IteratedClass.ClosureProperties
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FunctorialityAllFields.P
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction AdmissibleClasses AdmissibleClasses.T
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
section
open SolubleTowers (fQ HasTensorProducts IsTensorAt PrimeCyclicTowerLe Gd)
open SolubleTowers.S1
variable {F k K : Fld} [NumberField F] [NumberField k] [NumberField K]
theorem multiplicity_one_of_split_places (hg : GalOver k K) (A B : Isob K) (e : ∀ᶠ w in cofinite, SplitIn hg.1 (und hg.1 w) → satI A w = satI B w) : A = B :=
  Q.multiplicity_one_of_split_places₂ Q.strongMultiplicityOneCoprime_holds hg le_rfl A B (e.mono fun w x d =>
    x ((CMBaseChange.splitIn_iff_decomposition_inf_le hg hg.1 (ptV K w).P (ptV K w).max _ (AutomorphicTensorProduct.under_eq_placeUnder_of_under (ptV K w).ov)).2 d))
theorem frS (hg : GalOver k K) : ∃ᶠ w in cofinite, SplitIn hg.1 (und hg.1 w) := fun e =>
  Multiset.singleton_ne_zero _ (multiplicity_one_of_split_places hg (CMBaseChange.heckeCharIsobaric (Hecke.one K)) 0 (e.mono fun w n sp => absurd sp n))
theorem weak_automorphic_induction (a : k ≤ K) (t : Q.Tr k K) : Q.AIw a := fun B u =>
  let ⟨A, x⟩ := t.1 B u; ⟨A, x.1, (SolubleTowers.M.xw k K a A B).1 u x⟩
theorem unitary_base_change (a : k ≤ K) (t : Q.Tr k K) : Q.BCu a := fun A u =>
  let ⟨A', x⟩ := t.2 A u; ⟨A', x.1, fun w _ => Q.exact_base_change_spherical_holds k K a A A' u x w⟩
theorem step (hg : GalOver k K) (ai : Q.AIw hg.1) (bc : Q.BCu hg.1) (h : F ≤ k) (tp : HasTensorProducts h) (X Z : Isob K) (uX : AutomorphicTensorProduct.Unit X)
    (uZ : AutomorphicTensorProduct.Unit Z) : ∃ B, IsTensorAt (h.trans hg.1) (fun w => SplitIn hg.1 (und hg.1 w)) X Z B ∧
      ∀ w, Gd (h.trans hg.1) (X + Z) w → SphI B w := by
  have I := SolubleTowers.M.I
  have gl := I.glob
  have a := hg.1
  have hC := multiplicity_one_of_split_places hg
  obtain ⟨Γ, _, t, g₁, h1, h2', h3⟩ := exG hg
  have h2 : ∀ g v, und (h.trans a) (pl (t g) v) = und (h.trans a) v := fun g v => by
    rw [BaseChangeAndInduction.placeUnder_trans₂ h a, BaseChangeAndInduction.placeUnder_trans₂ h a]; exact congrArg _ (h2' g v)
  choose S hSS using exS I hg ai bc h tp h2 h3 X Z uX uZ
  let W := {w : AutomorphicTensorProduct.Pl K // SplitIn a (und a w) ∧ Gd (h.trans a) (X + Z) w}
  have dn : ∀ {q : AutomorphicTensorProduct.Pl K → Prop}, (∀ᶠ w in cofinite, q w) → ∀ᶠ w : W in cofinite, q w.1 := fun e =>
    Subtype.val_injective.tendsto_cofinite.eventually e
  obtain ⟨B, b1, b2⟩ := SolubleTowers.algebraicTwistSeparation_holds (UnitaryHeckeCharacters K) (UnitaryHeckeCharacters K × UnitaryHeckeCharacters K) (CF K) W (Γ × Γ) (lam t) (fun w => UnramifiedUnitaryHeckeCharacters w.1) (fun w => U (h.trans a) w.1)
    (fun w => lv w.1 (SymplecticTransfer.unif w.1)) (fun w ρ => (ρ.f.loc w.1).Sph) (fun w ρ => sat (ρ.f.loc w.1))
    (fun i w => tens (satI X (pl (t i.1) w.1)) (satI Z (pl (t i.2) w.1))) S
    (fun w p i u => (conjProd_unramified_and_value h2 u i).1) (fun p => dn (U_ae _ p)) (fun ρ => dn (BaseChangeAndInduction.UnitarityOfLifts.glob_sph gl ρ))
    (fun w ρ χ sp => ⟨⟨sph_unr gl ρ.f ρ.2 _ sp, fun u => sph_tw _ u sp⟩, fun u =>
      (BaseChangeAndInduction.SupportCharacterSeparation.sat_tw gl ρ.f ρ.2 _ sp (sph_tw _ u sp)).trans (Multiset.map_congr rfl fun _ _ => mul_comm _ _)⟩)
    (fun w ρ sp m => BaseChangeAndInduction.SupportCharacterSeparation.sat_ne gl ρ.f ρ.2 sp 0 m rfl)
    (fun i w m => by
      obtain ⟨a, ha, m⟩ := Multiset.mem_bind.1 m
      obtain ⟨b, hb, m⟩ := Multiset.mem_map.1 m
      exact mul_ne_zero (satake_ne_zero_of_spherical gl (fun π m => spherical_of_good_place w.2.2 (h2 i.1 w.1) π (Multiset.mem_add.2 (.inl m))) a ha)
        (satake_ne_zero_of_spherical gl (fun π m => spherical_of_good_place w.2.2 (h2 i.2 w.1) π (Multiset.mem_add.2 (.inr m))) b hb) m)
    (fun A B e => hC A B (by
      filter_upwards [((Filter.eventually_cofinite.1 e).image Subtype.val).compl_mem_cofinite,
        eventually_good_place₂ gl (h.trans a) (X + Z)] with w a g sp
      by_contra n
      exact a ⟨⟨w, sp, g⟩, n, rfl⟩))
    (fun p w u => ⟨(hSS p w.1 w.2.2 u).1, (hSS p w.1 w.2.2 u).2 w.2.1⟩)
    (fun i₀ T => by
      have fr : ∃ᶠ w in cofinite, SplitIn a (und a w) := fun e =>
        Multiset.singleton_ne_zero _ (hC (CMBaseChange.heckeCharIsobaric (Hecke.one K)) 0 (e.mono fun w n sp => absurd sp n))
      have ev := BaseChangeAndInduction.eventually_placeUnder (h := h.trans a)
        ((T.image fun x => und (h.trans a) x.1).finite_toSet.eventually_cofinite_notMem)
      obtain ⟨w, sp, g, n⟩ := (fr.and_eventually ((eventually_good_place₂ gl (h.trans a) (X + Z)).and ev)).exists
      obtain ⟨p, a, b⟩ := exists_heckePair_ratio_prod_ramified (SolubleTowers.ImaginaryQuadraticFields.mark SolubleTowers.xH) h2 (h3 w sp).1 (T.image Subtype.val) (fun x m e => by
        obtain ⟨y, m', rfl⟩ := Finset.mem_image.1 m
        exact n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, m', e.symm⟩))) i₀
      exact ⟨⟨w, sp, g⟩, fun m => n (Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, m, rfl⟩)), p,
        fun x m => a _ (Finset.mem_image_of_mem _ m), b⟩)
    (fun i₀ w w₀ N => exists_heckePair_ratio_orderOf_gt (SolubleTowers.ImaginaryQuadraticFields.mark SolubleTowers.xH) h2 (h3 w.1 w.2.1).1 w₀.1 i₀ N)
  refine ⟨B (g₁, g₁), fun w sp g => ?_, fun w g π m => (hSS 1 w g (one_mem _)).1 π ?_⟩
  · have := b2 (g₁, g₁) ⟨w, sp, g⟩
    simp only [h1] at this
    exact this
  · rw [b1]; exact Multiset.mem_sum.2 ⟨_, Finset.mem_univ _, m⟩
end
section
open SolubleTowers (fQ HasTensorProducts IsTensorAt PrimeCyclicTowerLe)
open SolubleTowers SolubleTowers.N SolubleTowers.DeepCharacterCliffordTheory SolubleTowers.TwoCharacterSums
variable {F k K M N N' : Fld} [NumberField F] [NumberField k] [NumberField K] [NumberField M] {P : Ideal Zb} {Θ Θ' V V' : PrimeIndexedFunctionSystem} {m m' : ℕ}
  {χ ψ : Gal K →* ℂˣ} {a b g u : G}
theorem multiplicity_one_of_split_weil (H : Hy) (gl : GalOver k M) {A B : Isob M} (e : ∀ᶠ x : AutomorphicTensorProduct.Pl M in cofinite, SplitIn gl.1 (und gl.1 x) →
    ∀ P hP, (PolarisedDeformation.pt M P hP).v = x → ∀ g ∈ WW M P, wS A P g = wS B P g) : A = B := multiplicity_one_of_split_places gl A B (by
  filter_upwards [BaseChangeAndInduction.UnitarityOfLifts.all_sph H.I.glob A, BaseChangeAndInduction.UnitarityOfLifts.all_sph H.I.glob B, e] with x a b c sp
  obtain ⟨P, hP, rfl⟩ := S1.ex_pt x
  refine InductionMatching.sat_eq (k := M) P hP fun g hg => ?_
  rw [← SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z A P hP a hg, ← SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z B P hP b hg, c sp P hP rfl g hg])
structure FieldTowerData (F k K M : Fld) [NumberField F] [NumberField k] [NumberField K] [NumberField M] : Prop where
  h : F ≤ k
  h' : k ≤ K
  hM : K ≤ M
  gl : GalOver k M
  levelParameter₂ : HasTensorProducts h
  t3k : ∀ X Z B : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → wS B = wS X * wS Z
  a : Q.Tr k K
  b : Q.Tr K M
  d : Q.Tr k M
namespace FieldTowerData
variable (H : Hy) (c : FieldTowerData F k K M)
include H c
theorem gK : GalOver K M := ⟨c.hM, fun g hg => c.gl.2 g (Gal_anti c.h' hg)⟩
theorem exY {X Z : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (ha : a ∈ Gal k) (hb : b ∈ Gal k) : ∃ Y : Isob M,
    ∀ᶠ x : AutomorphicTensorProduct.Pl M in cofinite, SplitIn c.gl.1 (und c.gl.1 x) → ∀ P hP, (PolarisedDeformation.pt M P hP).v = x →
      ∀ g ∈ WW M P, wS Y P g = tm (wS X) P g a * tm (wS Z) P g b := by
  have gl := c.gl
  have e : ∀ {X : Isob K} {a : G}, AutomorphicTensorProduct.Unit X → a ∈ Gal k → ∃ X' : Isob M, AutomorphicTensorProduct.Unit X' ∧
      ∀ P, P.IsMaximal → ∀ g ∈ WW M P, wS X' P g = tm (wS X) P g a := fun {X a} uX ha => by
    obtain ⟨X₁, u₁, e₁⟩ := c.b.2 X uX
    obtain ⟨σ, hσ⟩ := LocalLanglandsCorrespondence.fx.ex_sig (K := M) (gl.2 _ (inv_mem ha)) (gl.2 _ (inv_mem (inv_mem ha)) · · |> fun h => by simpa using h)
    refine ⟨cjI σ X₁, AutomorphicTensorProduct.unitary_galoisConj u₁ σ, fun P hP g hg => ?_⟩
    rw [(H.ws M X₁ X₁).2.2.2.2.2.2 _ σ hσ, e₁, inv_inv]
    exact res_of (inv_conj_mem_weilGroup₂ gl hP ha hg)
  obtain ⟨X', uX', eX⟩ := e uX ha
  obtain ⟨Z', uZ', eZ⟩ := e uZ hb
  obtain ⟨Y, t, -⟩ := step c.gl (weak_automorphic_induction c.gl.1 c.d) (unitary_base_change c.gl.1 c.d) c.h c.levelParameter₂ X' Z' uX' uZ'
  refine ⟨Y, ?_⟩
  filter_upwards [S1.eventually_good_place₂ H.I.glob (c.h.trans c.gl.1) (X' + Z')] with x gd sp P hP ex g hg
  subst ex
  have s := TwoCharacterSums.sph_add.1 (S1.spherical_of_good_place gd rfl)
  rw [SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z Y P hP (t _ sp gd).1 hg, (t _ sp gd).2, LocalLanglandsCorrespondence.t3s.sum_zpow_tensor, ← SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z X' P hP s.1 hg,
    ← SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z Z' P hP s.2 hg, eX P hP g hg, eZ P hP g hg]
theorem exA {X : Isob K} (uX : AutomorphicTensorProduct.Unit X) (f : HasFiniteLevel₅ ψ) : ∃ A : Isob k, AutomorphicTensorProduct.Unit A ∧ wS A = IndS k K (wS X * cS K ψ) ∧
    ∀ v, (∀ P hP, (PolarisedDeformation.pt k P hP).v = v → Ine P ⊓ Gal k ≤ Gal K ∧ SphI X (PolarisedDeformation.pt K P hP).v ∧
      ∀ g : Gal K, (g : G) ∈ Ine P → ψ g = 1) → SphI A v := by
  obtain ⟨η, ar, uh⟩ := SystemInvariantPart.exists_unitary_artin_heckeChar H.ar f
  have u := CuspFormLocalComponents₂.unitary_isobaricTwist uh uX
  obtain ⟨A, uA, e⟩ := c.a.1 _ u
  refine ⟨A, uA, by rw [e, w_tw H f ar], fun v hv => (H.wa k K c.h' _ A v u uA (SystemsOfFormsBasic.xa H.I H.Z c.h' A _ e) ?_ fun w hw => ?_).1⟩
  · exact TotallyRealFunctoriality.V4.unrIn_of c.h' v fun P hP o => (hv P hP (IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k P hP).ov.symm.trans o))).1
  · obtain ⟨P, hP, rfl⟩ := S1.ex_pt w
    obtain ⟨-, s, t⟩ := hv P hP ((S1.under_place_eq c.h' P hP).symm.trans hw)
    exact TwoCharacterSums.sph_tw H f ar hP t s
theorem exS {X Z : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (fχ : HasFiniteLevel₅ χ) (fψ : HasFiniteLevel₅ ψ) : ∃ S : Isob K, wS S = AuxiliaryFormSystem k (wS X) (wS Z) χ ψ ∧
    ∀ w, Gd (c.h.trans c.h') (X + Z) w → (∀ P hP, (PolarisedDeformation.pt F P hP).v = und (c.h.trans c.h') w →
      ∀ g : Gal K, (g : G) ∈ Ine P → χ g = 1 ∧ ψ g = 1) → SphI S w := by
  obtain ⟨A, uA, eA, sA⟩ := c.exA H uX (SystemInvariantPart.hasFiniteLevel_mul fχ fψ)
  obtain ⟨B, uB, eB, sB⟩ := c.exA H uZ (SystemInvariantPart.hasFiniteLevel_inv fψ)
  obtain ⟨T, t⟩ := c.levelParameter₂ A B uA uB
  have eT := c.t3k A B T uA uB (weakTensor_of_isTensorAt₂ H t)
  obtain ⟨T', e', -, s'⟩ := baseChange_of_isobaric_sums c.h' c.a.2 T
  obtain ⟨η, ar, -⟩ := SystemInvariantPart.exists_unitary_artin_heckeChar H.ar (SystemInvariantPart.hasFiniteLevel_inv fχ)
  refine ⟨twI η T', by rw [w_tw H (SystemInvariantPart.hasFiniteLevel_inv fχ) ar, e', eT, eA, eB]; rfl, fun w gd ur => ?_⟩
  obtain ⟨P, hP, rfl⟩ := S1.ex_pt w
  have e0 := S1.under_place_eq (c.h.trans c.h') P hP
  refine TwoCharacterSums.sph_tw H (SystemInvariantPart.hasFiniteLevel_inv fχ) ar hP (fun g hg => by simp [(ur P hP e0.symm g hg).1]) (s' _ (t _ trivial fun P₁ hP₁ e₁ => ?_).1).1
  rw [S1.under_place_eq c.h' P hP, S1.under_place_eq _ P hP, ← e0] at e₁
  have k2 : ∀ P₂ hP₂, (PolarisedDeformation.pt k P₂ hP₂).v = (PolarisedDeformation.pt k P₁ hP₁).v → (PolarisedDeformation.pt F P₂ hP₂).v = und (c.h.trans c.h') (PolarisedDeformation.pt K P hP).v :=
    fun P₂ hP₂ e₂ => by rw [← e₁, ← S1.under_place_eq c.h P₂ hP₂, e₂, S1.under_place_eq c.h P₁ hP₁]
  have k3 : ∀ P₂ hP₂, (PolarisedDeformation.pt k P₂ hP₂).v = (PolarisedDeformation.pt k P₁ hP₁).v → Ine P₂ ⊓ Gal k ≤ Gal K := fun P₂ hP₂ e₂ =>
    (inf_le_inf_left _ (Gal_anti c.h)).trans (gd P₂ hP₂ (k2 P₂ hP₂ e₂)).1
  refine ⟨(gd P₁ hP₁ e₁).1.trans (Gal_anti c.h'), TwoCharacterSums.sph_add.2 ⟨sA _ fun P₂ hP₂ e₂ => ⟨k3 P₂ hP₂ e₂,
    (TwoCharacterSums.sph_add.1 (gd P₂ hP₂ (k2 P₂ hP₂ e₂)).2).1, fun g hg => ?_⟩, sB _ fun P₂ hP₂ e₂ => ⟨k3 P₂ hP₂ e₂,
    (TwoCharacterSums.sph_add.1 (gd P₂ hP₂ (k2 P₂ hP₂ e₂)).2).2, fun g hg => ?_⟩⟩⟩
  · simp [ur P₂ hP₂ (k2 P₂ hP₂ e₂) g hg]
  · simp [ur P₂ hP₂ (k2 P₂ hP₂ e₂) g hg]
theorem cand {X Z : Isob K} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (Y : TwoCharacterSums.Q k K × TwoCharacterSums.Q k K → Isob M)
    (hY : ∀ i, ∀ᶠ x : AutomorphicTensorProduct.Pl M in cofinite, SplitIn c.gl.1 (und c.gl.1 x) → ∀ P hP, (PolarisedDeformation.pt M P hP).v = x →
      ∀ g ∈ WW M P, wS (Y i) P g = tm (wS X) P g i.1.out * tm (wS Z) P g i.2.out)
    (R : Finset (AutomorphicTensorProduct.Pl k)) (T : Finset (Ideal Zb)) (ne : T.Nonempty) (hT : ∀ P ∈ T, ∃ hP : P.IsMaximal, (PolarisedDeformation.pt k P hP).v ∉ R) :
    ∃ B : Isob K, (WBC c.hM B (Y (oo k K, oo k K)) ∧ SpR (c.h.trans c.h') k R (X + Z) B) ∧ ∀ P ∈ T, wS B P = (wS X * wS Z) P := by
  let _ := ft k K
  have gl := c.gl
  have sy : ∀ A : Isob K, IsCharacterSystem K (rank A) (wS A) := fun A => (H.ws K A A).1
  have syM : ∀ A : Isob M, IsCharacterSystem M (rank A) (wS A) := fun A => (H.ws M A A).1
  have mT : ∀ P ∈ T, P.IsMaximal := fun P h => (hT P h).1
  obtain ⟨N, fN, gN, lN, lv⟩ := SystemInvariantPart.exists_common_galois_level (F := k) (({wS X, wS Z, wS (Y (oo k K, oo k K))} ∪ (∑ i, Y i).toFinset.image fun y => wS {y}) ×ˢ T) (fun x hx => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hx
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at h1
    rcases h1 with (e | e | e) | ⟨y, -, e⟩
    · rw [e]; exact SystemInvariantPart.hasLevel_of_isCharacterSystem H.sy c.h' (sy X) (mT _ h2)
    · rw [e]; exact SystemInvariantPart.hasLevel_of_isCharacterSystem H.sy c.h' (sy Z) (mT _ h2)
    · rw [e]; exact SystemInvariantPart.hasLevel_of_isCharacterSystem H.sy gl.1 (syM _) (mT _ h2)
    · rw [← e]; exact SystemInvariantPart.hasLevel_of_isCharacterSystem H.sy gl.1 (syM _) (mT _ h2)) M inferInstance gl
  have lX : ∀ P ∈ T, LevAt k N (wS X) P := fun P h => lv (wS X, P) (Finset.mem_product.2 ⟨by simp, h⟩)
  have lZ : ∀ P ∈ T, LevAt k N (wS Z) P := fun P h => lv (wS Z, P) (Finset.mem_product.2 ⟨by simp, h⟩)
  have lO : ∀ P ∈ T, LevAt k N (wS (Y (oo k K, oo k K))) P := fun P h => lv (wS (Y (oo k K, oo k K)), P) (Finset.mem_product.2 ⟨by simp, h⟩)
  have lY : ∀ P ∈ T, ∀ i, ∀ y ∈ Y i, LevAt k N (wS {y}) P := fun P h i y m => lv (wS {y}, P) (Finset.mem_product.2
    ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨y, Multiset.mem_toFinset.2 (Multiset.mem_sum.2 ⟨i, Finset.mem_univ _, m⟩), rfl⟩), h⟩)
  have L : SolubleTowers.N.Lvl k K N := ⟨fN, gN, c.hM.trans lN⟩
  obtain ⟨χ, fχ, dχ, uχ⟩ := H.du k K c.h' N T R L hT
  obtain ⟨N₁, f₁, t₁⟩ := id fχ
  obtain ⟨N', fN', le', g'⟩ := clo (N ⊔ N₁) inferInstance
  have lN' : N ≤ N' := le_sup_left.trans le'
  have L' : SolubleTowers.N.Lvl k K N' := ⟨fN', g' k (gN.1.trans lN'), L.2.2.trans lN'⟩
  obtain ⟨ψ, fψ, dψ, uψ⟩ := H.du k K c.h' N' T R L' hT
  have dp : ∀ P ∈ T, TwoCharacterSums.DeepDataAt k N χ ψ P := fun P h =>
    ⟨L, dχ P h, N', L', lN', fun g hg => t₁ g (Gal_anti (le_sup_right.trans le') hg), dψ P h⟩
  obtain ⟨S, eS, sS⟩ := c.exS H uX uZ fχ fψ
  choose f ef wf _ using fun z : CF K => baseChange_of_isobaric_sums c.hM c.b.2 {z}
  choose ν fν eν using fun i : TwoCharacterSums.Q k K × TwoCharacterSums.Q k K => muM gl c.hM fχ fψ i.1.out.2 i.2.out.2
  choose η ar _ using fun i => SystemInvariantPart.exists_unitary_artin_heckeChar H.ar (fν i)
  have o := (out_iff (oo k K)).2 rfl
  have tw : ∀ i (A : Isob M) P, P.IsMaximal → ∀ g ∈ WW M P, wS (twI (η i) A) P g = wS A P g * mu χ ψ i.1.out i.2.out g :=
    fun i A P hP g hg => by rw [w_tw H (fν i) (ar i), Pi.mul_apply, Pi.mul_apply, cS_of hP hg, eν i g (w_le hP hg).2]
  have e : S.bind f = ∑ i, twI (η i) (Y i) := multiplicity_one_of_split_weil H gl (by
    filter_upwards [Filter.eventually_all.2 hY] with x hx sp P hP ex g hg
    rw [w_bind H f ef, w_sum H, CharacterSystemRestriction, res_of hg, eS, fM gl c.hM hP hg]
    exact Finset.sum_congr rfl fun i _ => by rw [tw i _ P hP g hg, hx i sp P hP ex g hg])
  have rk : (rank (Y (oo k K, oo k K)) : ℂ) = rank X * rank Z := by
    obtain ⟨x, sp, hx⟩ := ((frS gl).and_eventually (hY (oo k K, oo k K))).exists
    obtain ⟨P, hP, rfl⟩ := S1.ex_pt x
    have := hx sp P hP rfl 1 (one_mem _)
    rwa [tm_eq_of_mem_gal (sy X).2.2 o, tm_eq_of_mem_gal (sy Z).2.2 o, characterSystem_apply_one (syM _) hP, characterSystem_apply_one (sy X) hP, characterSystem_apply_one (sy Z) hP] at this
  have eo : twI (η (oo k K, oo k K)) (Y (oo k K, oo k K)) = Y (oo k K, oo k K) := strong_multiplicity_one_weilSystem H fun P hP g hg => by
    rw [tw _ _ P hP g hg, mu_o o o (Gal_anti c.hM (w_le hP hg).2), mul_one]
  obtain ⟨P₀, h₀⟩ := ne
  have m₀ := mT P₀ h₀
  obtain ⟨B, B', eB, bB⟩ := sel S f (TwoCharacterSums.InertiaLevelActsTrivially k N P₀) _ (oo k K, oo k K) e
    (fun y hy t ht u hu => by
      rw [eo] at hy
      simpa using lY P₀ h₀ _ y hy t ht u hu 1)
    (fun i hi y hy p => hi ((triv_o (dp P₀ h₀) i).1 fun u hu => by
      obtain ⟨y₀, m, rfl⟩ := Multiset.mem_map.1 hy
      have q := p 1 (one_mem _) u (by simpa using hu)
      have a := tw i {y₀} P₀ m₀ u (u_le m₀ lN hu)
      have b := tw i {y₀} P₀ m₀ 1 (one_mem _)
      rw [(mu_M gl c.hM i.1.out.2 i.2.out.2).1, mul_one] at b
      rw [apply_eq_apply_one_of_level (lY P₀ h₀ i y₀ m) hu] at a
      rw [one_smul] at q
      have z : wS {y₀} P₀ 1 ≠ 0 := by
        rw [characterSystem_apply_one (syM _) m₀]; simpa [rank] using y₀.2.ne'
      exact mul_left_cancel₀ z (a.symm.trans ((q.trans b).trans (mul_one _).symm))))
    (fun z y hy y' hy' p t ht u hu => by
      obtain ⟨s, σ, hs, hσ, e⟩ := (baseChange_conjugate_and_finite_descents c.hM (c.gK H) c.b).1 z _ (wf z) y' hy' y hy
      have sk := Gal_anti c.h' hs
      rw [e, (H.ws M {y} 0).2.2.2.2.2.2 s σ hσ, (H.ws M {y} 0).2.2.2.2.2.2 s σ hσ, smul_smul, mul_one, mul_inv_cancel]
      exact p _ (mul_mem sk ht) _ (by rw [← smul_smul]; exact (mem_inertiaOfLevel_iff_conj_mem gN sk u).1 hu))
  rw [eo] at bB
  have rB : wS (Y (oo k K, oo k K)) = CharacterSystemRestriction M (wS B) := by rw [← bB, w_bind H f ef]
  refine ⟨B, ⟨SystemsOfFormsBasic.xb H.I H.Z c.hM B _ rB, fun w gd r => (TwoCharacterSums.sph_add.1 (eB ▸ sS w gd fun P hP e g hg =>
    ⟨uχ P hP (r P hP e) g hg, uψ P hP (r P hP e) g hg⟩)).1⟩, fun P h => funext fun g => ?_⟩
  have hP := mT P h
  by_cases hg : g ∈ WW K P
  · refine loc (sy B) (sy B') hP fN L.2.2 (fun (i : TwoCharacterSums.Q k K × TwoCharacterSums.Q k K) g => dd (wS X) (wS Z) χ ψ P i.1.out i.2.out g)
      (fun i => mu χ ψ i.1.out i.2.out) (fun i => mu_U gN L.2.2 i.1.out.2 i.2.out.2) ((wS X * wS Z) P)
      (fun g hg => f3 (dp P h) hP (sy X).2.2 (sy Z).2.2 hg) (fun g hg u hu => ?_) (fun u hu => ?_) hg
    · rw [← f1 L hP (lX P h) (lZ P h) hg hu, ← eS, eB, (H.ws K B B').2.1]; rfl
    · have w := u_le hP lN hu
      have := apply_eq_apply_one_of_level (lO P h) hu
      rw [characterSystem_apply_one (syM _) hP, rk, rB, CharacterSystemRestriction, res_of w] at this
      rw [this, Pi.mul_apply, Pi.mul_apply, characterSystem_apply_one (sy X) hP, characterSystem_apply_one (sy Z) hP]
  · rw [characterSystem_eq_zero_of_notMem (sy B) hP hg, Pi.mul_apply, Pi.mul_apply, characterSystem_eq_zero_of_notMem (sy X) hP hg, zero_mul]
theorem tp : HasTensorProducts (c.h.trans c.h') := fun X Z uX uZ => by
  choose Y hY using fun i : TwoCharacterSums.Q k K × TwoCharacterSums.Q k K => c.exY H uX uZ i.1.out.2 i.2.out.2
  have ex : ∀ R : Finset (AutomorphicTensorProduct.Pl k), ∃ B : Isob K, SpR (c.h.trans c.h') k R (X + Z) B ∧
      ∀ P hP, (PolarisedDeformation.pt k P hP).v ∉ R → wS B P = (wS X * wS Z) P := fun R => by
    have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset R
    obtain ⟨P₀, m₀, rfl⟩ := S1.ex_pt v
    obtain ⟨B, hB, q⟩ := exists_forall_of_forall_finset {B | WBC c.hM B (Y (oo k K, oo k K)) ∧ SpR (c.h.trans c.h') k R (X + Z) B}
      (((baseChange_conjugate_and_finite_descents c.hM (c.gK H) c.b).2 _).subset fun B h => h.1)
      (fun P : Ideal Zb => ∃ hP : P.IsMaximal, (PolarisedDeformation.pt k P hP).v ∉ R) (fun B P => wS B P = (wS X * wS Z) P) P₀ ⟨m₀, hv⟩
      (c.cand H uX uZ Y hY R)
    exact ⟨B, hB.2, fun P hP h => q P ⟨hP, h⟩⟩
  obtain ⟨B, -, e⟩ := ex ∅
  refine ⟨B, fun w _ gd => ?_⟩
  obtain ⟨B', s', e'⟩ := ex (ov c.h (und (c.h.trans c.h') w))
  obtain rfl : B = B' := eq_of_eventually_system_eq H ((BaseChangeAndInduction.eventually_placeUnder (h := c.h') (Finset.eventually_cofinite_notMem _)).mono fun v hv P hP ev => by
    rw [e P hP (by simp), e' P hP (by rwa [← S1.under_place_eq c.h' P hP, ev])])
  have s := s' w gd fun P hP h => BaseChangeAndInduction.mem_placesOver₆.2 ((S1.under_place_eq c.h P hP).trans h)
  refine ⟨s, ?_⟩
  have sXZ := TwoCharacterSums.sph_add.1 (S1.spherical_of_good_place gd rfl)
  obtain ⟨P, hP, rfl⟩ := S1.ex_pt w
  refine InductionMatching.sat_eq (k := K) P hP fun g hg => ?_
  rw [← SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z B P hP s hg, LocalLanglandsCorrespondence.t3s.sum_zpow_tensor, e P hP (by simp), Pi.mul_apply, Pi.mul_apply,
    SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z X P hP sXZ.1 hg, SystemsOfFormsBasic.weilSystem_spherical_eq_satake_sum H.I H.Z Z P hP sXZ.2 hg]
end FieldTowerData
end
end FunctorialityAllFields.P
namespace FunctorialityAllFields
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SolubleTowers SolubleTowers.N AdmissibleClasses
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
def TrAll : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K], k ≤ K → Q.Tr k K
theorem tensor_product_trans (t : TrAll) {F k K : Fld} [NumberField F] [NumberField k] [NumberField K] (h : F ≤ k) (h' : k ≤ K) (tp : HasTensorProducts h)
    (t3 : ∀ X Z B : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsWeakTensorProduct₂ X Z B → wS B = wS X * wS Z) : HasTensorProducts (h.trans h') := by
  obtain ⟨M, fM, hM, g⟩ := SolubleTowers.TwoCharacterSums.clo K inferInstance
  have : NumberField M := { to_finiteDimensional := fM }
  exact P.FieldTowerData.tp T.hy (M := M) ⟨h, h', hM, g k (h'.trans hM), tp, t3, t k K h', t K M hM, t k M (h'.trans hM)⟩
theorem tpAll (t : TrAll) (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) (r : IsTotallyReal F) : HasTensorProducts h :=
  tensor_product_trans t le_rfl h (SolubleTowers.M.tpt 0 F F le_rfl r (.refl 0 F)) (Q.p2.2.2.1 F (Q.admissibleFieldsInClass_holds F ((SolubleTowers.twF.2.2.2.2.2.1 F).1 (.inl r))).1)
theorem f4 (t : TrAll) (K : Fld) [NumberField K] : ∃ (F : Fld) (_ : NumberField F) (h : F ≤ K), HasTensorProducts h :=
  ⟨Q0, inferInstance, rationals_le K, tpAll t Q0 K (rationals_le K) inferInstance⟩
theorem every_field_mem_Gq (t : TrAll) (k : Fld) : Q.IsIterationField k :=
  ⟨Q0, inferInstance, rationals_le k, fun X K _ h _ _ => tpAll t Q0 K h inferInstance⟩
end FunctorialityAllFields
