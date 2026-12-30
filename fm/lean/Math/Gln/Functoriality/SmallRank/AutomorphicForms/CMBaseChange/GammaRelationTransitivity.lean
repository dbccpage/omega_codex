import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsobaricSums
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.FrobeniusReciprocity
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.MackeyIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.SplitPlaceIdentity
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.UnramifiedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.EulerFactors
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k E E' : Fld} [NumberField k] [NumberField E] [NumberField E']
theorem gammaRelation_iff (h : k ≤ E) {A B : Isob k} {A' B' : Isob E} {w : AutomorphicTensorProduct.Pl E} {c : ℂ} {v : AutomorphicTensorProduct.Pl k} (e : und h w = v) :
    NRc h A B A' B' w c ↔ c ≠ 0 ∧ ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (isobaricTwistedLocalGamma A' B' w (cN h w χ))
      fun s => c * ∏ j ∈ Finset.range (fd h w), isobaricTwistedLocalGamma A B v χ (s + sh v (fd h w) j) := by
  subst e; rfl
theorem log_qv_pos₂ (v : AutomorphicTensorProduct.Pl k) : 0 < Real.log (SymplecticTransfer.qv v) := by
  have : (1 : ℝ) < SymplecticTransfer.qv v := by
    simp only [SymplecticTransfer.qv]; exact_mod_cast BaseChangeAndInduction.one_lt_absNorm v
  exact Real.log_pos this
theorem unramifiedShift_add (h : k ≤ E) (u : AutomorphicTensorProduct.Pl E) (f' i j : ℕ) (hf' : f' ≠ 0) :
    sh u f' j + sh (und h u) (fd h u) i = sh (und h u) (fd h u * f') (i * f' + j) := by
  have hf : (fd h u : ℂ) ≠ 0 := by exact_mod_cast (BaseChangeAndInduction.fd_pos h u).ne'
  have hf2 : (f' : ℂ) ≠ 0 := by exact_mod_cast hf'
  have hl : ((Real.log (SymplecticTransfer.qv (und h u : AutomorphicTensorProduct.Pl k)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (log_qv_pos₂ _).ne'
  have e : Real.log (SymplecticTransfer.qv u) = fd h u * Real.log (SymplecticTransfer.qv (und h u : AutomorphicTensorProduct.Pl k)) := by
    rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h u, Real.log_pow]
  simp only [sh, e]
  push_cast
  field_simp
  ring
theorem prod_range_prod_range_mul_add (F : ℕ → ℂ) (f f' : ℕ) :
    ∏ j ∈ Finset.range f', ∏ i ∈ Finset.range f, F (i * f' + j) = ∏ n ∈ Finset.range (f * f'), F n := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [Nat.succ_mul, Finset.prod_range_add, ← ih, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.prod_range_succ]
theorem gammaRelation_trans {E'' : Fld} [NumberField E''] (h : k ≤ E) (h' : E ≤ E'') {A B : Isob k} {A₁ B₁ : Isob E} {A₂ B₂ : Isob E''}
    {x : AutomorphicTensorProduct.Pl E''} {c₁ c₂ : ℂ} (H1 : NRc h' A₁ B₁ A₂ B₂ x c₁) (H2 : NRc h A B A₁ B₁ (und h' x) c₂) :
    NRc (h.trans h') A B A₂ B₂ x (c₁ * c₂ ^ fd h' x) := by
  rw [gammaRelation_iff (h.trans h') (BaseChangeAndInduction.placeUnder_trans₂ h h' x)]
  refine ⟨mul_ne_zero H1.1 (pow_ne_zero _ H2.1), fun χ c => ?_⟩
  rw [BaseChangeAndInduction.characterCompNorm_trans h h' x rfl]
  have c' : Continuous (cN h (und h' x) χ) := BaseChangeAndInduction.continuous_compNorm rfl c
  refine (H1.2 _ c').trans ?_
  have a := MeromorphicEq.prod (Finset.range (fd h' x)) (fun j _ => (H2.2 χ c).shift (sh (und h' x) (fd h' x) j))
  refine (MeromorphicEq.mul (f := fun _ => c₁) (g := fun _ => c₁) MeromorphicEq.rfl a).trans (MeromorphicEq.of_eq fun s => ?_)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, mul_assoc, BaseChangeAndInduction.fd_trans h h' x]
  congr 2
  rw [← prod_range_prod_range_mul_add]
  refine Finset.prod_congr rfl fun j hj => Finset.prod_congr rfl fun i _ => ?_
  rw [add_assoc, unramifiedShift_add h _ _ _ _ (BaseChangeAndInduction.fd_pos h' x).ne']
theorem gammaRelation_cancel {E'' : Fld} [NumberField E''] (h : k ≤ E) (h' : E ≤ E'') {A B : Isob k} {A₁ B₁ : Isob E} {A₂ B₂ : Isob E''}
    {x : AutomorphicTensorProduct.Pl E''} {c₁ c : ℂ} (H1 : NRc h' A₁ B₁ A₂ B₂ x c₁) (f1 : fd h' x = 1) (H3 : NRc (h.trans h') A B A₂ B₂ x c) :
    NRc h A B A₁ B₁ (und h' x) (c₁⁻¹ * c) := by
  rw [gammaRelation_iff (h.trans h') (BaseChangeAndInduction.placeUnder_trans₂ h h' x)] at H3
  refine ⟨mul_ne_zero (inv_ne_zero H1.1) H3.1, fun χ c' => ?_⟩
  have k1 := H1.2 _ (BaseChangeAndInduction.continuous_compNorm rfl c' : Continuous (cN h (und h' x) χ))
  have k3 := H3.2 χ c'
  rw [BaseChangeAndInduction.characterCompNorm_trans h h' x rfl] at k3
  have ef : fd (h.trans h') x = fd h (und h' x) := by rw [BaseChangeAndInduction.fd_trans h h' x, f1, mul_one]
  rw [ef] at k3
  have k1' : MeromorphicEq (isobaricTwistedLocalGamma A₂ B₂ x (cN h' x (cN h (und h' x) χ))) fun s => c₁ * isobaricTwistedLocalGamma A₁ B₁ (und h' x) (cN h (und h' x) χ) s :=
    k1.trans (MeromorphicEq.of_eq fun s => by rw [f1]; simp [sh])
  have t := MeromorphicEq.mul (f := fun _ => c₁⁻¹) (g := fun _ => c₁⁻¹) MeromorphicEq.rfl k1'
  have t2 := MeromorphicEq.mul (f := fun _ => c₁⁻¹) (g := fun _ => c₁⁻¹) MeromorphicEq.rfl k3
  have hc := H1.1
  refine (MeromorphicEq.of_eq fun s => ?_).trans (t.symm.trans (t2.trans (MeromorphicEq.of_eq fun s => by rw [mul_assoc])))
  field_simp
theorem gammaRelation_refl (A B : Isob k) (w : AutomorphicTensorProduct.Pl k) : NRc (le_refl k) A B A B w 1 := by
  rw [gammaRelation_iff (le_refl k) (BaseChangeAndInduction.LocalBaseChange₃.placeUnder_refl₅ w)]
  refine ⟨one_ne_zero, fun χ _ => ?_⟩
  rw [BaseChangeAndInduction.LocalBaseChange₃.characterCompNorm_refl, BaseChangeAndInduction.LocalBaseChange₃.fd_refl]
  exact MeromorphicEq.of_eq fun s => by simp [sh]
theorem localCharacter_mul_comm {x : Pt} (χ χ' : Chr x) : χ * χ' = χ' * χ := MonoidHom.ext fun a => mul_comm _ _
theorem mer_gamI (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (c : Continuous χ) : IsMeromorphicNowhereLocallyZero (isobaricTwistedLocalGamma A B v χ) :=
  meromorphic_gamM_of_cuspidal (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) ((BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport A v).tw c) (BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport B v)
theorem twistedLocalGamma_mul_nu_key (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (c : Continuous χ) (z : ℂ) :
    isobaricTwistedLocalGamma A B v (χ * nu _ z) = fun s => isobaricTwistedLocalGamma A B v χ (s + z) := by
  have := multisetGamma_twist_absValuePow (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v) z ((BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport A v).tw c) (BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport B v)
  simp only [isobaricTwistedLocalGamma]
  rw [← this, Multiset.map_map]
  refine congrArg (fun S => multisetGammaFactor S (isobaricSupport B v) (ψv v)) (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, tw_tw]
  exact congrArg (tw · a) (localCharacter_mul_comm _ _)
theorem gammaFactor_periodic (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (c : Continuous χ) (z z' : ℂ)
    (e : (SymplecticTransfer.qv v : ℂ) ^ (-z) = (SymplecticTransfer.qv v : ℂ) ^ (-z')) : MeromorphicEq (fun s => isobaricTwistedLocalGamma A B v χ (s + z)) fun s => isobaricTwistedLocalGamma A B v χ (s + z') := by
  have a := twistedLocalGamma_mul_nu_key A B v χ c z
  have b := twistedLocalGamma_mul_nu_key A B v χ c z'
  rw [BaseChangeAndInduction.SupportCharacterSeparation.nu_eq (x := ptV k v) e] at a
  exact MeromorphicEq.of_eq fun s => (congrFun a s).symm.trans (congrFun b s)
theorem gammaFactor_shift_and_periodic (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) (χ : Chr (ptV k v)) (c : Continuous χ) :
    MeromorphicOn (isobaricTwistedLocalGamma A B v χ) Set.univ ∧ (∀ s, meromorphicOrderAt (isobaricTwistedLocalGamma A B v χ) s ≠ ⊤) ∧
    (∀ z, MeromorphicEq (isobaricTwistedLocalGamma A B v (χ * nu _ z)) fun s => isobaricTwistedLocalGamma A B v χ (s + z)) ∧
    ∀ z z' : ℂ, (SymplecticTransfer.qv v : ℂ) ^ (-z) = (SymplecticTransfer.qv v : ℂ) ^ (-z') →
      MeromorphicEq (fun s => isobaricTwistedLocalGamma A B v χ (s + z)) fun s => isobaricTwistedLocalGamma A B v χ (s + z') :=
  ⟨(mer_gamI A B v χ c).1, (mer_gamI A B v χ c).2, fun z => MeromorphicEq.of_eq fun s => congrFun (twistedLocalGamma_mul_nu_key A B v χ c z) s, gammaFactor_periodic A B v χ c⟩
theorem nRt (I : In) : NRt := fun k E E' _ _ _ h h' A B A₁ B₁ A₂ B₂ x =>
  ⟨⟨1, gammaRelation_refl A B _⟩, gammaFactor_shift_and_periodic A B, fun ⟨c₁, H1⟩ => ⟨fun ⟨c₂, H2⟩ => ⟨_, gammaRelation_trans h h' H1 H2⟩,
    fun f1 ⟨c, H3⟩ => ⟨_, gammaRelation_cancel h h' H1 f1 H3⟩⟩⟩
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem neg_sh (v : AutomorphicTensorProduct.Pl k) (d j : ℕ) : -sh v d j = j * (-sh v d 1) := by
  simp only [sh]; push_cast; ring
theorem isPrimitiveRoot_unramifiedShift_of_ne_zero (v : AutomorphicTensorProduct.Pl k) {d : ℕ} (hd : d ≠ 0) : IsPrimitiveRoot ((SymplecticTransfer.qv v : ℂ) ^ (-sh v d 1)) d := by
  have hq : (0 : ℝ) < SymplecticTransfer.qv v := by
    simp only [SymplecticTransfer.qv]; exact_mod_cast (BaseChangeAndInduction.one_lt_absNorm v).trans' Nat.zero_lt_one
  have hq0 : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hl : ((Real.log (SymplecticTransfer.qv v) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (log_qv_pos₂ v).ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have e : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-sh v d 1) = (Complex.exp (2 * Real.pi * Complex.I / d))⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_log hq.le, ← Complex.exp_neg]
    congr 1
    simp only [sh]; push_cast; field_simp
  rw [e]
  exact (Complex.isPrimitiveRoot_exp d hd).inv
theorem prod_range_mul_eq_prod_unramifiedShift (v : AutomorphicTensorProduct.Pl k) {d : ℕ} (hd : d.Prime) {z : ℂ} (G : ℂ → ℂ → ℂ)
    (hG : ∀ a b : ℂ, (SymplecticTransfer.qv v : ℂ) ^ (-a) = (SymplecticTransfer.qv v : ℂ) ^ (-b) → MeromorphicEq (G a) (G b))
    (h1 : (SymplecticTransfer.qv v : ℂ) ^ (-z) ≠ 1) (hdz : ((SymplecticTransfer.qv v : ℂ) ^ (-z)) ^ d = 1) :
    MeromorphicEq (fun s => ∏ j ∈ Finset.range d, G (j * z) s) fun s => ∏ j ∈ Finset.range d, G (sh v d j) s := by
  have : Fact d.Prime := ⟨hd⟩
  have : NeZero d := ⟨hd.ne_zero⟩
  set ζ := (SymplecticTransfer.qv v : ℂ) ^ (-z) with hζ
  have pζ : IsPrimitiveRoot ζ d := by
    have := orderOf_eq_prime hdz h1
    rw [← this]; exact IsPrimitiveRoot.orderOf ζ
  have pξ := isPrimitiveRoot_unramifiedShift_of_ne_zero v hd.ne_zero
  set ξ := (SymplecticTransfer.qv v : ℂ) ^ (-sh v d 1) with hξ
  have ez : ∀ j : ℕ, (SymplecticTransfer.qv v : ℂ) ^ (-((j : ℂ) * z)) = ζ ^ j := fun j => by
    rw [hζ, ← Complex.cpow_nat_mul]; congr 1; ring
  have es : ∀ j : ℕ, (SymplecticTransfer.qv v : ℂ) ^ (-sh v d j) = ξ ^ j := fun j => by
    rw [hξ, ← Complex.cpow_nat_mul, neg_sh]
  have ex : ∀ j : ℕ, ∃ i, i < d ∧ ξ ^ i = ζ ^ j := fun j =>
    pξ.eq_pow_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, hdz, one_pow])
  choose g g1 g2 using ex
  have inj : Set.InjOn g (Finset.range d : Set ℕ) := fun a ha b hb e => by
    have := (g2 a).symm.trans ((congrArg (ξ ^ ·) e).trans (g2 b))
    exact pζ.pow_inj (by simpa using ha) (by simpa using hb) this
  have im : (Finset.range d).image g = Finset.range d := by
    refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi; exact Finset.mem_range.2 (g1 j)
    · rw [Finset.card_image_of_injOn inj]
  refine (MeromorphicEq.prod _ fun j _ => hG _ (sh v d (g j)) ?_).trans (MeromorphicEq.of_eq fun s => ?_)
  · rw [ez, es, g2]
  · conv_rhs => rw [← im]
    rw [Finset.prod_image inj]
theorem gammaRelation_of_split {h : k ≤ k'} {A B : Isob k} {A' B' : Isob k'} {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'}
    {e : (ptV k v).K ≃+* (ptV k' w).K} (he : IsSplitCompletionIso (incl h) v w e) (hf : fd h w = 1) (hv : und h w = v)
    (EA : IsExactAtSplitPlaces h A A') (EB : IsExactAtSplitPlaces h B B') : NRc h A B A' B' w 1 := by
  rw [gammaRelation_iff h hv]
  refine ⟨one_ne_zero, fun χ c => ?_⟩
  have tp : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e := splE_incl he hf
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v
  have cA : AllCuspidal ((isobaricSupport A v).map (tw χ)) := (BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport A v).tw c
  have cB := BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport B v
  have ep : AutomorphicRepresentationsGL.Ld.pψ e.symm (ψv v) = ψv w := by rw [← QuadraticBaseChangeDatum.psi_eq he, pψ_symm]
  have key : isobaricTwistedLocalGamma A' B' w (cN h w χ) = isobaricTwistedLocalGamma A B v χ := by
    simp only [isobaricTwistedLocalGamma]
    rw [EA v w e he, EB v w e he, CompositumBaseChange.cN_eq_cU_symm_of_split he, ← ep, ← multisetGammaFactor_pull tp.symm G (fun a m => ⟨(cA a m).pos, (cA a m).gp G⟩)
      (fun a m => ⟨(cB a m).pos, (cB a m).gp G⟩), Multiset.map_map, Multiset.map_map]
    congr 2
    funext a
    simp only [Function.comp, tw_pull]
  rw [hf, key]
  exact MeromorphicEq.of_eq fun s => by simp [sh]
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem gammaFactor_twistOrbit_eq_prod (η : Hecke k) (d : ℕ) (B : Isob k) (v : AutomorphicTensorProduct.Pl k) (gl : Glob) (T : Multiset (Cl (ptV k v))) (s : ℂ) :
    multisetGammaFactor (isobaricSupport (twistOrbitSum η d B) v) T (ψv v) s = ∏ j ∈ Finset.range d, multisetGammaFactor ((isobaricSupport B v).map (tw (lch η v ^ j))) T (ψv v) s := by
  rw [BaseChangeAndInduction.LocalBaseChange₃.isobaricSupport_twistOrbit_eq_sum gl]
  exact congrFun (multisetGamma_sum_left (Finset.range d).val (fun j => (isobaricSupport B v).map (tw (lch η v ^ j)))) s
theorem gammaFactor_twist_twist (A B : Isob k) (v : AutomorphicTensorProduct.Pl k) (χ θ : Chr (ptV k v)) (c : Continuous χ) (c' : Continuous θ) :
    multisetGammaFactor ((isobaricSupport B v).map (tw θ)) ((isobaricSupport A v).map (tw χ)) (ψv v) = isobaricTwistedLocalGamma A B v (χ * θ) := by
  have G := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v
  have cA : AllCuspidal ((isobaricSupport A v).map (tw χ)) := (BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport A v).tw c
  have cB := BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport B v
  rw [multisetGamma_map_twist_comm G c' cB cA, multisetGamma_comm G cB (cA.tw c'), isobaricTwistedLocalGamma, Multiset.map_map]
  refine congrArg (fun S => multisetGammaFactor S (isobaricSupport B v) (ψv v)) (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp, tw_tw]
  exact congrArg (tw · a) (localCharacter_mul_comm _ _)
theorem cpow_neg_pow_eq_one_of_nu_pow_eq_one (v : AutomorphicTensorProduct.Pl k) {z : ℂ} {d : ℕ} (h : nu (ptV k v) z ^ d = 1) : ((SymplecticTransfer.qv v : ℂ) ^ (-z)) ^ d = 1 := by
  have := congrArg (fun f : Chr (ptV k v) => ((f (SymplecticTransfer.unif (ptV k v).v) : ℂˣ) : ℂ)) h
  simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.one_apply, Units.val_one] at this
  rwa [BaseChangeAndInduction.SupportCharacterSeparation.nu_unif] at this
theorem exists_gammaRelation_of_inert (I : In) {d s σ η} (C : CycExt k k' d s σ η) (hd : d.Prime) {A B : Isob k} {A' B' : Isob k'}
    (uA : AutomorphicTensorProduct.Unit A) (uB : AutomorphicTensorProduct.Unit B) (uA' : AutomorphicTensorProduct.Unit A') (uB' : AutomorphicTensorProduct.Unit B') (hA : WBC C.le A A') (hB : WBC C.le B B')
    {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hv : und C.le w = v) (hw : ov C.le v = {w}) {z : ℂ} (hz : lch η v = nu _ z)
    (h1 : nu (ptV k v) z ≠ 1) (hz1 : nu (ptV k v) z ^ d = 1) (hf : fd C.le w = d) : ∃ c, NRc C.le A B A' B' w c := by
  have gl := I.glob
  have hI : IsWeakAutomorphicInduction C.le B' (twistOrbitSum η d B) := ((I.p1 k k' d s σ η C hd B B B' B' uB uB uB' uB').1 hB).2.2.2.2
  have hp := BaseChangeAndInduction.LocalBaseChange₃.pairs I.gammaComparisonOverExtensions₂ gl (h := C.le) (A' := B') (B' := dualI A') (X := twistOrbitSum η d B) (Y := dualI A) uB'
    (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual]; exact uA') (BaseChangeAndInduction.LocalBaseChange₃.unitary_twistOrbit₂ gl (BaseChangeAndInduction.LocalBaseChange₃.isUnitaryHeckeCharacter_of_cyclic C hd.ne_zero) d uB)
    (by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual]; exact uA) (by simpa only [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual] using BaseChangeAndInduction.LocalBaseChange₃.eu1 hI hA)
  simp only [BaseChangeAndInduction.CuspFormLocalComponents₂.isobaricDual_isobaricDual] at hp
  obtain ⟨c, c0, hc⟩ := hp
  refine ⟨c v, ?_⟩
  rw [gammaRelation_iff C.le hv]
  refine ⟨c0 v, fun χ cχ => ?_⟩
  have H := hc v χ cχ
  rw [hw] at H
  simp only [Finset.prod_singleton] at H
  have Gw := BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good w
  have cw : Continuous (cN C.le w χ) := BaseChangeAndInduction.continuous_compNorm hv cχ
  have e1 : isobaricTwistedLocalGamma A' B' w (cN C.le w χ) = fun s => multisetGammaFactor (isobaricSupport B' w) ((isobaricSupport A' w).map (tw (cN C.le w χ))) (ψv w) s :=
    multisetGamma_comm Gw ((BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport A' w).tw cw) (BaseChangeAndInduction.CuspFormLocalComponents₂.allCuspidal_isobaricSupport B' w)
  rw [e1, hf]
  refine H.trans ?_
  have pr : ∀ a b : ℂ, (SymplecticTransfer.qv v : ℂ) ^ (-a) = (SymplecticTransfer.qv v : ℂ) ^ (-b) → _ := gammaFactor_periodic A B v χ cχ
  have hne : (SymplecticTransfer.qv v : ℂ) ^ (-z) ≠ 1 := fun e => h1 (by
    have := BaseChangeAndInduction.SupportCharacterSeparation.nu_eq (x := ptV k v) (z := z) (z' := 0) (e.trans (by simp))
    rw [this, BaseChangeAndInduction.nu_zero])
  have pm := prod_range_mul_eq_prod_unramifiedShift v hd (fun a s => isobaricTwistedLocalGamma A B v χ (s + a)) pr hne (cpow_neg_pow_eq_one_of_nu_pow_eq_one v hz1)
  have st : MeromorphicEq (fun s => ∏ j ∈ Finset.range d, multisetGammaFactor ((isobaricSupport B v).map (tw (lch η v ^ j))) ((isobaricSupport A v).map (tw χ)) (ψv v) s)
      fun s => ∏ j ∈ Finset.range d, isobaricTwistedLocalGamma A B v χ (s + (j : ℂ) * z) := MeromorphicEq.prod _ fun j _ => by
    have cj : Continuous (lch η v ^ j : Chr (ptV k v)) := by
      rw [hz, BaseChangeAndInduction.Ai.nu_pow]; exact nu_cont _
    rw [gammaFactor_twist_twist A B v χ _ cχ cj, hz, BaseChangeAndInduction.Ai.nu_pow, twistedLocalGamma_mul_nu_key A B v χ cχ]
    exact MeromorphicEq.rfl
  exact (MeromorphicEq.of_eq fun s => by rw [gammaFactor_twistOrbit_eq_prod η d B v gl]).trans
    (MeromorphicEq.mul (f := fun _ => c v) (g := fun _ => c v) MeromorphicEq.rfl (st.trans pm))
theorem gammaRelation_cyclic_of_transitivity (I : In) (hT : NRt) : UnramifiedCyclicStep := by
  intro k k' _ _ d s σ η C hd _ _ uk uk' A B A' B' w uA uB uA' uB' hA hB hU
  obtain ⟨p1, p2, p3, p4, p5, p6, -⟩ := AutomorphicTensorProduct.places k k' d s σ η C hd (und C.le w)
  by_cases hs : SplitIn C.le (und C.le w)
  · obtain ⟨-, -, -, p7⟩ := p6 w rfl
    obtain ⟨hf, e, he⟩ := p7 hs
    have EA := ((I.locS k k' d s σ η C hd uk uk' A A' uA uA').2 hA).1
    have EB := ((I.locS k k' d s σ η C hd uk uk' B B' uB uB').2 hB).1
    exact ⟨1, gammaRelation_of_split he hf rfl EA EB⟩
  · obtain ⟨w', hw'⟩ := p3.1 hs
    have ww : w = w' := Finset.mem_singleton.1 (hw' ▸ (p1 w).2 rfl)
    subst ww
    have hn : η.loc (und C.le w) ≠ 1 := fun e => hs (p2.2 e)
    obtain ⟨z, hz⟩ := BaseChangeAndInduction.QuadraticBaseChangeDatum.unr_of (x := ptV k (und C.le w)) ((ClassFieldsTheory.D.cond_zero (BaseChangeAndInduction.CuspFormLocalComponents₂.continuous_localChar η _)).1 (p4.1 hU))
    have hf : fd C.le w = d := by
      have := hU
      rw [UnrIn, show {x | und C.le x = und C.le w} = ((ov C.le (und C.le w) : Finset _) : Set _) from
        Set.ext fun x => by simp [p1 x], hw', finsum_mem_coe_finset, Finset.sum_singleton, AutomorphicTensorProduct.relfinrank_cyc C hd] at this
      exact this
    exact exists_gammaRelation_of_inert I C hd uA uB uA' uB' hA hB rfl hw' hz (hz ▸ hn) (hz ▸ p5) hf
end CMBaseChange
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem le_of_chain₂ {E E' : Fld} (c : Chain E E') : E ≤ E' := by
  induction c with
  | refl => exact le_refl E
  | step E₁ E₂ d s σ η C c hd ih => exact ih.trans C.le
theorem weakBaseChange_intermediate {k E E' : Fld} [NumberField k] [NumberField E] [NumberField E'] (a : k ≤ E) (b : E ≤ E') {A : Isob k}
    {A₁ : Isob E} {A₂ : Isob E'} (h1 : WBC a A A₁) (h2 : WBC (a.trans b) A A₂) : WBC b A₁ A₂ := by
  filter_upwards [h2, BaseChangeAndInduction.eventually_placeUnder (h := b) h1] with w e2 e1
  rw [e2, e1, BaseChangeAndInduction.placeUnder_trans₂ a b w, BaseChangeAndInduction.fd_trans a b w, Multiset.map_map]
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp, pow_mul]
theorem unramifiedIn_intermediate (hF : F1) {k L E E' : Fld} [NumberField k] [NumberField L] [NumberField E] [NumberField E']
    (hU : Unr k L) (g : GalOver E E') (a : k ≤ E) (b : E' ≤ L) (u : AutomorphicTensorProduct.Pl E) : UnrIn g.1 u := by
  obtain ⟨-, un, -, -, -, su, -⟩ := hF E E' g
  obtain ⟨P, hP, rfl⟩ := su u
  exact (un P hP).2 fun x hx => AutomorphicRepresentationsGL.gal_anti b (hU P hP ⟨hx.1, AutomorphicRepresentationsGL.gal_anti a hx.2⟩)
theorem localBaseChangeRelation_of_chain (I : In) (hF0 : F0) (hF1 : F1) (hT : NRt) (hR : UnramifiedCyclicStep) {k L : Fld} [NumberField k] [IsCMField k]
    [NumberField L] [IsCMField L] (hk : Base k) (hU : Unr k L) {A B : Isob k} (sA : Sys L A) (sB : Sys L B)
    {E E' : Fld} (c : Chain E E') : ∀ [NumberField E] [NumberField E'] (h₀ : k ≤ E) (h : E ≤ E')
    (A₁ B₁ : Isob E) (A₂ B₂ : Isob E') (x : AutomorphicTensorProduct.Pl E'), E' ≤ L → AutomorphicTensorProduct.Unit A₁ → AutomorphicTensorProduct.Unit B₁ → AutomorphicTensorProduct.Unit A₂ → AutomorphicTensorProduct.Unit B₂ →
    WBC h₀ A A₁ → WBC h₀ B B₁ → WBC (h₀.trans h) A A₂ → WBC (h₀.trans h) B B₂ → LocalBaseChangeRelation h A₁ B₁ A₂ B₂ x := by
  induction c with
  | refl =>
    intro _ _ h₀ h A₁ B₁ A₂ B₂ x hL uA₁ uB₁ uA₂ uB₂ wA₁ wB₁ wA₂ wB₂
    have eA : A₂ = A₁ := I.smo E A₂ A₁ uA₂ uA₁ (by filter_upwards [wA₁, wA₂] with w e1 e2 using e2.trans e1.symm)
    have eB : B₂ = B₁ := I.smo E B₂ B₁ uB₂ uB₁ (by filter_upwards [wB₁, wB₂] with w e1 e2 using e2.trans e1.symm)
    subst eA eB
    exact ⟨1, gammaRelation_refl _ _ x⟩
  | @step E₁ E₂ _ _ d s σ η C c hd ih =>
    intro _ _ h₀ h A₁ B₁ A₂ B₂ x hL uA₁ uB₁ uA₂ uB₂ wA₁ wB₁ wA₂ wB₂
    have hEE : E ≤ E₁ := le_of_chain₂ c
    have h1 : k ≤ E₁ := h₀.trans hEE
    have hL' : E₁ ≤ L := C.le.trans hL
    obtain ⟨A₃, uA₃, wA₃⟩ := sA.2 E₁ h1 hL'
    obtain ⟨B₃, uB₃, wB₃⟩ := sB.2 E₁ h1 hL'
    obtain ⟨-, cm, -, -⟩ := hF0 k hk L (h1.trans hL')
    have : IsCMField E₁ := cm E₁ h1 hL'
    have : IsCMField E₂ := cm E₂ (h1.trans C.le) hL
    have b1 := (hF0 k hk E₁ h1).1
    have b2 := (hF0 k hk E₂ (h1.trans C.le)).1
    have ihr := ih h₀ hEE A₁ B₁ A₃ B₃ (und C.le x) hL' uA₁ uB₁ uA₃ uB₃ wA₁ wB₁ wA₃ wB₃
    have st := hR E₁ E₂ d s σ η C hd b1.1 b2.1 A₃ B₃ A₂ B₂ x uA₃ uB₃ uA₂ uB₂ (weakBaseChange_intermediate h1 C.le wA₃ wA₂)
      (weakBaseChange_intermediate h1 C.le wB₃ wB₂) (unramifiedIn_intermediate hF1 hU (AutomorphicTensorProduct.galOver_of_cyc C) h1 hL _)
    exact ((hT E E₁ E₂ hEE C.le A₁ B₁ A₃ B₃ A₂ B₂ x).2.2 st).1 ihr
theorem normRelationChains_of_transitivity (I : In) (hF0 : F0) (hF1 : F1) (hT : NRt) (hR : UnramifiedCyclicStep) : SubextensionChains := by
  intro k _ _ hk L _ _ g hU E E' _ _ h₀ h A B A₁ B₁ A₂ B₂ x hL c sA sB uA₁ uB₁ uA₂ uB₂ wA₁ wB₁ wA₂ wB₂
  exact localBaseChangeRelation_of_chain I hF0 hF1 hT hR hk hU sA sB c h₀ h A₁ B₁ A₂ B₂ x hL uA₁ uB₁ uA₂ uB₂ wA₁ wB₁ wA₂ wB₂
end CMBaseChange
end
end
