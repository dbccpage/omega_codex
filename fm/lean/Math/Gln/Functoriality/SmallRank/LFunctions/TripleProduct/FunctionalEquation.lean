import Gln.Functoriality.SmallRank.LFunctions.TripleProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.LFunctions.TripleProduct.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.TemperedSystemExistence
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.S.TripleLFunctionLocal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open CyclicBaseChange.L (dF pt2 IsEntirePartialLFunction₂ AdditiveCharacterUnramifiedOutside PartialFunctionalEquation)
open CyclicBaseChange.L.GlobalFunctionalEquation (isobaricSatake_singleton_eq_local isobaricSupport_singleton₂)
theorem functionalEquation_abstract {ι : Type} (S : Finset ι) {A Ad ε γ Γ : ι → ℂ → ℂ} {z₀ z₁ : ι → ℂ} {F G X Y : ℂ → ℂ}
    (hF : MeromorphicEq F fun s => X s * (∏ v ∈ S, Γ v s) * G (1 - s)) (hX : MeromorphicEq X Y)
    (hΓ : ∀ v, MeromorphicEq (Γ v) fun s => γ v (s + z₀ v) * γ v (s + z₁ v)) (hγ : ∀ v, MeromorphicEq (γ v) fun s => ε v s * A v s / Ad v (1 - s))
    (hA : ∀ v, IsMeromorphicNowhereLocallyZero (A v)) :
    MeromorphicEq (fun s => F s * (∏ v ∈ S, (A v (s + z₀ v))⁻¹) * ∏ v ∈ S, (A v (s + z₁ v))⁻¹) fun s =>
      Y s * ((∏ v ∈ S, ε v (s + z₀ v)) * ∏ v ∈ S, ε v (s + z₁ v)) *
        (G (1 - s) * (∏ v ∈ S, (Ad v (1 - s + -z₀ v))⁻¹) * ∏ v ∈ S, (Ad v (1 - s + -z₁ v))⁻¹) := by
  have h : MeromorphicEq (fun s => ∏ v ∈ S, Γ v s * ((A v (s + z₀ v))⁻¹ * (A v (s + z₁ v))⁻¹)) fun s =>
      ∏ v ∈ S, ε v (s + z₀ v) * ε v (s + z₁ v) * ((Ad v (1 - s + -z₀ v))⁻¹ * (Ad v (1 - s + -z₁ v))⁻¹) := MeromorphicEq.prod S fun v _ => by
    filter_upwards [hΓ v, (hγ v).shift (z₀ v), (hγ v).shift (z₁ v), ((hA v).shift (z₀ v)).ne, ((hA v).shift (z₁ v)).ne] with s a b c d e
    rw [a, b, c, show 1 - (s + z₀ v) = 1 - s + -z₀ v by ring, show 1 - (s + z₁ v) = 1 - s + -z₁ v by ring, div_eq_mul_inv, div_eq_mul_inv]
    generalize (Ad v (1 - s + -z₀ v))⁻¹ = p
    generalize (Ad v (1 - s + -z₁ v))⁻¹ = q
    field_simp
  filter_upwards [hF, hX, h] with s a b c
  simp only [Finset.prod_mul_distrib] at c
  rw [a, b]
  linear_combination Y s * G (1 - s) * c
variable {k : Fld} [NumberField k]
theorem far (I : AutomorphicTensorProduct.In) (S : Finset (AutomorphicTensorProduct.Pl k)) (a b : CF k) (ua : a.f.Unitary) (ub : b.f.Unitary)
    (hs : ∀ v ∉ S, (a.f.loc v).Sph ∧ (b.f.loc v).Sph) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors a.f b.f P Pd ε) {z₀ z₁ : AutomorphicTensorProduct.Pl k → ℂ} (h₀ : ∀ v, (z₀ v).re = 0)
    (h₁ : ∀ v, (z₁ v).re = 0) {F : ℂ → ℂ} (hF : ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} =>
      (dF (pt2 a b v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s + z₀ v.1))))⁻¹ * (dF (pt2 a b v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s + z₁ v.1))))⁻¹) (F s))
    {s : ℂ} (h3 : 3 < s.re) : ∃ a₁ a₂ b₁ b₂, HasShiftedEulerProduct P z₀ s a₁ ∧ HasShiftedEulerProduct P z₁ s a₂ ∧ HasShiftedEulerProduct Pd (-z₀) s b₁ ∧ HasShiftedEulerProduct Pd (-z₁) s b₂ ∧
      F s * (∏ v ∈ S, (evq v (P v) (s + z₀ v))⁻¹) * ∏ v ∈ S, (evq v (P v) (s + z₁ v))⁻¹ = a₁ * a₂ ∧
      conj (F (conj s)) * (∏ v ∈ S, (evq v (Pd v) (s + -z₀ v))⁻¹) * ∏ v ∈ S, (evq v (Pd v) (s + -z₁ v))⁻¹ = b₁ * b₂ := by
  have U := fun v m => unr I ua ub (hs v m).1 (hs v m).2 (J v)
  have h3' : 3 < (conj s).re := by simpa using h3
  obtain ⟨c₀, p₀⟩ := euler I S a b ua ub hs h₀ h3
  obtain ⟨c₁, p₁⟩ := euler I S a b ua ub hs h₁ h3
  obtain ⟨d₀, q₀⟩ := euler I S a b ua ub hs h₀ h3'
  obtain ⟨d₁, q₁⟩ := euler I S a b ua ub hs h₁ h3'
  have e1 := (hF s (by linarith)).unique (p₀.mul p₁)
  have e2 := (hF _ (by linarith)).unique (q₀.mul q₁)
  have l1 : ∀ {z : AutomorphicTensorProduct.Pl k → ℂ} {c}, HasProd (fun v : {v // v ∉ S} => (dF (pt2 a b v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s + z v.1))))⁻¹) c →
      HasShiftedEulerProduct P z s (c * ∏ v ∈ S, (evq v (P v) (s + z v))⁻¹) := fun {z c} p =>
    UnitaryConverseTheorem.N.B.hasProd_of_compl S (x := fun v => (evq v (P v) (s + z v))⁻¹)
      ((congrArg (HasProd · c) (funext fun v => by rw [(U v.1 v.2).1])).mp p)
  have l2 : ∀ {z : AutomorphicTensorProduct.Pl k → ℂ} {c}, (∀ v, (z v).re = 0) →
      HasProd (fun v : {v // v ∉ S} => (dF (pt2 a b v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(conj s + z v.1))))⁻¹) c →
      HasShiftedEulerProduct Pd (-z) s (conj c * ∏ v ∈ S, (evq v (Pd v) (s + -z v))⁻¹) := fun {z c} hz p =>
    UnitaryConverseTheorem.N.B.hasProd_of_compl S (x := fun v => (evq v (Pd v) (s + -z v))⁻¹)
      ((congrArg (HasProd · (conj c)) (funext fun v => by
        have : conj (s + -z v.1) = conj s + z v.1 := Complex.ext (by simp [hz]) (by simp)
        rw [(U v.1 v.2).2.1, this]
        simp only [Function.comp, map_inv₀])).mp (p.map (starRingEnd ℂ) Complex.continuous_conj))
  refine ⟨_, _, _, _, l1 p₀, l1 p₁, l2 h₀ q₀, l2 h₁ q₁, ?_, ?_⟩
  · rw [e1]; ring
  · rw [e2, map_mul]; ring
theorem FF_eq_zero_and_satI_eq_pair (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (t3 : TotallyRealFunctoriality.T3F) (tr : TotallyRealFunctoriality.IsTotallyRealOrCM₂ k) (D : Dat k) {z} (hz : HasCharacterExponents D z) {n : ℕ} (hn : 0 < n)
    {σ τ : Cusp k (Fin n)} (uσ : σ.Unitary) {B : Isob k} (W : IsWeakTensorProduct₂ {D.π} {cf σ hn} B) {u} (hu : u ∉ D.Sig) (ok : Ok D z u σ τ) :
    (∀ v, MeromorphicEq (multisetGammaFactor (isobaricSupport B v) (isobaricSupport {cf τ hn} v) (ψv v)) fun s => multisetGammaFactor (isobaricSupport {cf σ hn} v) (isobaricSupport {cf τ hn} v) (ψv v) (s + z 0 v) *
      multisetGammaFactor (isobaricSupport {cf σ hn} v) (isobaricSupport {cf τ hn} v) (ψv v) (s + z 1 v)) ∧ (∀ s, FF (isobaricSupport B u) (isobaricSupport {cf τ hn} u) s = 0) ∧
    ∀ v ∉ D.Sig, satI {D.π} v = {(SymplecticTransfer.qv v : ℂ) ^ (-z 0 v), (SymplecticTransfer.qv v : ℂ) ^ (-z 1 v)} := by
  have gl := I.glob
  have u1 : AutomorphicTensorProduct.Unit {D.π} := fun _ m => Multiset.mem_singleton.1 m ▸ D.uni
  have u2 : AutomorphicTensorProduct.Unit {cf σ hn} := fun _ m => Multiset.mem_singleton.1 m ▸ uσ
  have s3 : ∀ v ∉ D.Sig, satI {D.π} v = {(SymplecticTransfer.qv v : ℂ) ^ (-z 0 v), (SymplecticTransfer.qv v : ℂ) ^ (-z 1 v)} := fun v m => by
    rw [(D.sph v m).2, character_uniformizer_eq_cpow hz.1, character_uniformizer_eq_cpow hz.2]
  have s1 := fun v m => cuspidalSupport_tensor₂ Z gl t3 tr u1 u2 W v (sup_sph gl D.π ((D.sph v m).1 _ (Multiset.mem_singleton_self _)) (s3 v m))
  refine ⟨fun v => ?_, fun s => ?_, s3⟩
  · by_cases m : v ∈ D.Sig
    · obtain ⟨e0, w, -, e1, e2⟩ := D.st v m
      have G := (gl k n σ v hn).2.2.1
      have c := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl {cf σ hn} v
      have c' := BaseChangeAndInduction.LocalBaseChange₃.allCuspidal_isobaricSupport_of_global gl {cf τ hn} v
      have r : ∀ y : ℂ, (SymplecticTransfer.qv v : ℂ) ^ (-w) = (SymplecticTransfer.qv v : ℂ) ^ (-y) → ∀ s, multisetGammaFactor (isobaricSupport {cf σ hn} v) (isobaricSupport {cf τ hn} v) (ψv v) (s + w) =
          multisetGammaFactor (isobaricSupport {cf σ hn} v) (isobaricSupport {cf τ hn} v) (ψv v) (s + y) := fun y h s => by
        have := multisetGamma_twist_absValuePow G w c c'
        rw [BaseChangeAndInduction.SupportCharacterSeparation.nu_eq (x := ptV k v) h, multisetGamma_twist_absValuePow G y c c'] at this
        exact (congrFun this s).symm
      rw [gamM_eq_mul_shifts gl (cuspidalSupport_tensor₂ Z gl t3 tr u1 u2 W v e2)]
      refine (gamma_halfShift_monomialEquality G c c' (FF_eq_zero_of_MG gl hn (ok v (Finset.mem_insert_of_mem m))) w).trans (MeromorphicEq.of_eq fun s => ?_)
      exact congrArg₂ (· * ·) (r _ (e1.trans (character_uniformizer_eq_cpow hz.1 v)) s) (r _ ((e1.trans (congrArg _ e0)).trans (character_uniformizer_eq_cpow hz.2 v)) s)
    · rw [gamM_eq_mul_shifts gl (s1 v m)]
      exact MeromorphicEq.rfl
  · have f := FF_eq_zero_of_MG gl hn (ok u (Finset.mem_insert_self _ _))
    rw [s1 u hu, twistDualCount_add_left, twistDualCount_map_twist_nu, twistDualCount_map_twist_nu, f, f]
theorem tri (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (t3 : TotallyRealFunctoriality.T3F) (t1 : TotallyRealFunctoriality.SatakeTensorOverCMFields) (un : CMBaseChange.Uni) (M : TotallyRealFunctoriality.MbX) (ms : RankinSelbergTheory.ArchimedeanComponentProperty) (pq : CyclicBaseChange.C.SmallParametersDetermined) (tc : SolubleTowers.InfCharTensorTotallyComplex) : TripleProductLFunction₂ := by
  intro k _ _ bk D z u n hn σ τ P Pd ε e₁ u₁ l y e₂ u₂ l' y' hz hu Tσ Tτ ok J iσ iτ hy
  have gl := I.glob
  have u1 : AutomorphicTensorProduct.Unit {D.π} := fun _ m => Multiset.mem_singleton.1 m ▸ D.uni
  have u2 : AutomorphicTensorProduct.Unit {cf σ hn} := fun _ m => Multiset.mem_singleton.1 m ▸ Tσ.1
  have J' : RankinSelbergTheory.AreFiniteLocalFactors σ τ P Pd ε := RankinSelbergTheory.C4.areFiniteLocalFactors_iff_isLocalFactorData.2 J
  obtain ⟨B, -, sp, -⟩ := t1 k {D.π} {cf σ hn} u1 u2
  have W : IsWeakTensorProduct₂ {D.π} {cf σ hn} B := (((PolarisedDeformation.mm2.sph_ae' _).and (PolarisedDeformation.mm2.sph_ae' _)).and (CyclicBaseChange.TemperedTensorCases.eventually_cofinite_conjPlace₄ (PolarisedDeformation.mm2.sph_ae' _))).mono
    fun v e => (sp v e.2 e.1.1 e.1.2).2
  have ns : ∀ᶠ v in cofinite, v ∉ D.Sig := D.Sig.eventually_cofinite_notMem
  have uB := un k _ _ B u1 u2 (ns.mono fun v m => ⟨(D.sph v m).1, fun α h => by
    rw [(D.sph v m).2] at h
    rcases Multiset.mem_cons.1 h with h | h
    · rw [h]; exact D.C.u₁ _
    · rw [Multiset.mem_singleton.1 h]; exact D.C.u₂ _⟩) W
  obtain ⟨g1, g2, g3⟩ := FF_eq_zero_and_satI_eq_pair I Z t3 (.inr inferInstance) D hz hn Tσ.1 W hu ok
  have ae := ns.and (W.and ((PolarisedDeformation.mm2.sph_ae' B).and ((BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae σ).and ((BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae τ).and (psi'.ae k)))))
  obtain ⟨S, hS⟩ : ∃ S : Finset (AutomorphicTensorProduct.Pl k), ∀ v ∉ S, v ∉ D.Sig ∧ satI B v = tens (satI {D.π} v) (satI {cf σ hn} v) ∧
      SphI B v ∧ (σ.loc v).Sph ∧ (τ.loc v).Sph ∧ nPsi (ptV k v) (psi (ptV k v)) = 0 := ⟨(eventually_cofinite.1 ae).toFinset, fun v m =>
    not_not.1 fun c => m ((Set.Finite.mem_toFinset _).2 c)⟩
  obtain ⟨F, x, x', hG, F1, F2, F3, F4⟩ := glob I (CyclicBaseChange.L.GlobalFunctionalEquation.fe0 I) S B (cf τ hn) uB Tτ.1 (fun v m => (hS v m).2.2.2.2.2)
    (fun v m => ⟨(hS v m).2.2.1, (hS v m).2.2.2.2.1⟩) fun ρ m => not_dual_twist_of_local_vanishing gl m g2
  have d : ∀ v, BaseChangeAndInduction.G.IsClassRankinSelbergData (ψv v) (localComponentClass σ v) (localComponentClass τ v) (P v) (Pd v) (ε v) := fun v => (BaseChangeAndInduction.SupportCharacterSeparation.LE_loc_iff_GD_localComponent gl hn hn).1 (J' v)
  have gp : ∀ v, GoodPsi (ptV k v) (ψv v) := fun v => (gl k n σ v hn).2.2.1
  have nz : ∀ v (s : ℂ), 0 < s.re → evq v (P v) s ≠ 0 ∧ evq v (Pd v) s ≠ 0 := fun v s hs => by
    obtain ⟨M, a, b⟩ := Tσ.2.2.2 v
    obtain ⟨M', a', b'⟩ := Tτ.2.2.2 v
    exact evq_ne_zero_of_re_pos (gp v) (d v) a a' b b' hs
  have r0 : ∀ v, (z 0 v).re = 0 := fun v => (hz.1.2.2 v).1
  have r1 : ∀ v, (z 1 v).re = 0 := fun v => (hz.2.2.2 v).1
  have hp : ∀ w : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, (w v).re = 0) → Hol fun s => ∏ v ∈ S, (evq v (P v) (s + w v))⁻¹ := fun w h =>
    hol_prod S fun v _ => hol_inv (SymplecticTransfer.one_lt_residueCard₇ v) (d v).one.1 (fun s hs => (nz v s hs).1) (h v)
  have hd : ∀ w : AutomorphicTensorProduct.Pl k → ℂ, (∀ v, (w v).re = 0) → Hol fun s => ∏ v ∈ S, (evq v (Pd v) (s + -w v))⁻¹ := fun w h =>
    hol_prod S fun v _ => hol_inv (SymplecticTransfer.one_lt_residueCard₇ v) (d v).one.2 (fun s hs => (nz v s hs).2) (by simp [h v])
  have H1 := hol_mul (hol_mul F1 (hp _ r0)) (hp _ r1)
  have H2 := hol_mul (hol_mul F2 (hd _ r0)) (hd _ r1)
  refine ⟨_, _, 3, H1, H2, fun s hs => far I S (cf σ hn) (cf τ hn) Tσ.1 Tτ.1 (fun v m => ⟨(hS v m).2.2.2.1, (hS v m).2.2.2.2.1⟩) J' r0 r1
    (fun s hs => ?_) hs, fun s s0 s1 => ?_⟩
  · refine (congrArg (HasProd · (F s)) (funext fun v => ?_)).mp (F3 s hs)
    rw [(hS v.1 v.2).2.1, g3 v.1 (hS v.1 v.2).1, dF_tn_tens_eq_mul_shifts _ _ _ _ (BaseChangeAndInduction.SupportCharacterSeparation.qne _), mul_inv]
    rfl
  · have ar := arch M uB hn Tτ.1 iτ hG (l := l) (y := y) (l₀ := D.l 0) (l₁ := D.l 1) (t₀ := D.t 0) (t₁ := D.t 1) fun w =>
      archimedean_parameters_eq_add_shifts ms pq tc (σ := cf σ hn) D.uni Tσ.1 uB W iσ (fun w a => (hy w a).1) w (D.par w)
    have fe := functionalEquation_abstract S (G := fun s => conj (F (conj s))) (A := fun v => evq v (P v)) (Ad := fun v => evq v (Pd v)) (ε := ε) F4 ar g1
      (fun v => ?_) fun v => (BaseChangeAndInduction.SupportCharacterSeparation.ent_evq_of_eval_zero_eq_one (d v).one.1).mer
    · have fp : ∀ w : AutomorphicTensorProduct.Pl k → ℂ, ∏ᶠ v, ε v (s + w v) = ∏ v ∈ S, ε v (s + w v) := fun w =>
        finprod_eq_prod_of_mulSupport_subset _ fun v hv => by_contra fun m => hv (congrFun ((unr I (a := cf σ hn) (b := cf τ hn) Tσ.1 Tτ.1
          (hS v m).2.2.2.1 (hS v m).2.2.2.2.1 (J' v)).2.2 (hS v m).2.2.2.2.2) _)
      have ce : ∀ w : AutomorphicTensorProduct.Pl k → ℂ, Continuous fun s => ∏ v ∈ S, ε v (s + w v) := fun w => continuous_finsetProd _ fun v _ =>
        (BaseChangeAndInduction.G.mono_diff ((d v).mono (gp v))).continuous.comp (by fun_prop)
      have cg : ∀ l₀ t, ContinuousAt (gI l l' y y' l₀ t) s := fun l₀ t =>
        tendsto_finsetProd _ fun w _ => tendsto_finsetProd _ fun a _ => tendsto_finsetProd _ fun b _ =>
          continuousAt_complexGammaFactor₃ _ (by simp [(hy w a).1, (hy w b).2]) s1
      rw [fp, fp]
      exact eq_at fe (hol_at H1 s0) ((((cg _ _).mul (cg _ _)).mul ((ce _).mul (ce _)).continuousAt).mul
        ((hol_at H2 (s := 1 - s) (by simpa using s1)).comp (f := fun s => 1 - s) (by fun_prop)))
    · rw [isobaricSupport_singleton₂, isobaricSupport_singleton₂]
      exact ((gam_supp (gp v) (d v).pos.1.1 (d v).pos.2.1 (d v).pos.1.2 (d v).pos.2.2).symm).trans
        (MeromorphicEq.of_eq fun s => congrFun ((d v).gam (gp v)) s)
end CyclicBaseChange.E.S.TripleLFunctionLocal
