import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.SphericalVectors
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTrace.ParahoricCells
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.SphericalEmbedding
import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.GeneralLinearTransfer
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalOperators.PolynomialAction
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.JointEigenvaluesModuloPrimes
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.CuspFormsFromIsobaric
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.SemilocalStatements
section
open scoped Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv opR trR finiteRankTrace₃)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.LocalRepresentationTraces
section gen
variable {G : Type} [Group G] {ρ ρ' : Rp G}
theorem iso_of [TopologicalSpace G] (hg : ρ.Good) (hg' : ρ'.Good) (P : Module.End ℂ ρ.Y) (P' : Module.End ℂ ρ'.Y)
    {y : ρ.Y} {y' : ρ'.Y} (y0 : y ≠ 0) (y0' : y' ≠ 0) (hP : P y = y) (hP' : P' y' = y')
    (hc : ∀ g, ∃ c : ℂ, P (ρ.π g y) = c • y ∧ P' (ρ'.π g y') = c • y') : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  let W : Submodule ℂ (ρ.Y × ρ'.Y) := Submodule.span ℂ (Set.range fun g : G => (ρ.π g y, ρ'.π g y'))
  have m1 : (y, y') ∈ W := Submodule.subset_span ⟨1, by simp⟩
  have inv : ∀ g, ∀ u ∈ W, (ρ.π g u.1, ρ'.π g u.2) ∈ W := fun g u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * h, by simp [Module.End.mul_apply]⟩
    | zero =>
      have e0 : ((ρ.π g) (0 : ρ.Y × ρ'.Y).1, (ρ'.π g) (0 : ρ.Y × ρ'.Y).2) = 0 := Prod.ext (map_zero _) (map_zero _)
      rw [e0]; exact W.zero_mem
    | add a b _ _ ha hb => simpa using W.add_mem ha hb
    | smul c a _ ha => simpa using W.smul_mem c ha
  have hE : ∀ u ∈ W, ∃ c : ℂ, P u.1 = c • y ∧ P' u.2 = c • y' := fun u hu => by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact hc h
    | zero => exact ⟨0, by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨c, h1, h2⟩ := ha
      obtain ⟨d, h3, h4⟩ := hb
      exact ⟨c + d, by simp [h1, h3, add_smul], by simp [h2, h4, add_smul]⟩
    | smul e a _ ha =>
      obtain ⟨c, h1, h2⟩ := ha
      exact ⟨e * c, by simp [h1, mul_smul], by simp [h2, mul_smul]⟩
  have k1 : ∀ u, (u, (0 : ρ'.Y)) ∈ W → u = 0 := by
    have : W.comap (LinearMap.inl ℂ ρ.Y ρ'.Y) = ⊥ := by
      refine (hg.2.2 _ fun g u hu => ?_).resolve_right fun ht => ?_
      · have := inv g _ hu
        simpa using this
      · have hy : (y, (0 : ρ'.Y)) ∈ W := by
          have : y ∈ W.comap (LinearMap.inl ℂ ρ.Y ρ'.Y) := ht ▸ Submodule.mem_top
          simpa using this
        obtain ⟨c, h1, h2⟩ := hE _ hy
        simp only [map_zero] at h2
        have c0 : c = 0 := (smul_eq_zero.1 h2.symm).resolve_right y0'
        rw [hP, c0, zero_smul] at h1
        exact y0 h1
    intro u hu
    have : u ∈ W.comap (LinearMap.inl ℂ ρ.Y ρ'.Y) := by simpa using hu
    rwa [‹W.comap _ = ⊥›, Submodule.mem_bot] at this
  have k2 : ∀ u, ((0 : ρ.Y), u) ∈ W → u = 0 := by
    have : W.comap (LinearMap.inr ℂ ρ.Y ρ'.Y) = ⊥ := by
      refine (hg'.2.2 _ fun g u hu => ?_).resolve_right fun ht => ?_
      · have := inv g _ hu
        simpa using this
      · have hy : ((0 : ρ.Y), y') ∈ W := by
          have : y' ∈ W.comap (LinearMap.inr ℂ ρ.Y ρ'.Y) := ht ▸ Submodule.mem_top
          simpa using this
        obtain ⟨c, h1, h2⟩ := hE _ hy
        simp only [map_zero] at h1
        have c0 : c = 0 := (smul_eq_zero.1 h1.symm).resolve_right y0
        rw [hP', c0, zero_smul] at h2
        exact y0' h2
    intro u hu
    have : u ∈ W.comap (LinearMap.inr ℂ ρ.Y ρ'.Y) := by simpa using hu
    rwa [‹W.comap _ = ⊥›, Submodule.mem_bot] at this
  have s1 : W.map (LinearMap.fst ℂ ρ.Y ρ'.Y) = ⊤ := by
    refine (hg.2.2 _ fun g u hu => ?_).resolve_left fun hb => ?_
    · obtain ⟨x, hx, rfl⟩ := hu
      exact ⟨_, inv g x hx, rfl⟩
    · have : y ∈ W.map (LinearMap.fst ℂ ρ.Y ρ'.Y) := ⟨_, m1, rfl⟩
      rw [hb, Submodule.mem_bot] at this
      exact y0 this
  have s2 : W.map (LinearMap.snd ℂ ρ.Y ρ'.Y) = ⊤ := by
    refine (hg'.2.2 _ fun g u hu => ?_).resolve_left fun hb => ?_
    · obtain ⟨x, hx, rfl⟩ := hu
      exact ⟨_, inv g x hx, rfl⟩
    · have : y' ∈ W.map (LinearMap.snd ℂ ρ.Y ρ'.Y) := ⟨_, m1, rfl⟩
      rw [hb, Submodule.mem_bot] at this
      exact y0' this
  let p : W →ₗ[ℂ] ρ.Y := (LinearMap.fst ℂ ρ.Y ρ'.Y).domRestrict W
  let p' : W →ₗ[ℂ] ρ'.Y := (LinearMap.snd ℂ ρ.Y ρ'.Y).domRestrict W
  have bp : Function.Bijective p := by
    constructor
    · refine (injective_iff_map_eq_zero p).2 fun u hu => Subtype.ext ?_
      have e : u.1 = ((0 : ρ.Y), u.1.2) := Prod.ext hu rfl
      have := k2 u.1.2 (e ▸ u.2)
      exact Prod.ext hu this
    · intro x
      have : x ∈ W.map (LinearMap.fst ℂ ρ.Y ρ'.Y) := s1 ▸ Submodule.mem_top
      obtain ⟨u, hu, rfl⟩ := this
      exact ⟨⟨u, hu⟩, rfl⟩
  have bp' : Function.Bijective p' := by
    constructor
    · refine (injective_iff_map_eq_zero p').2 fun u hu => Subtype.ext ?_
      have e : u.1 = (u.1.1, (0 : ρ'.Y)) := Prod.ext rfl hu
      have := k1 u.1.1 (e ▸ u.2)
      exact Prod.ext this hu
    · intro x
      have : x ∈ W.map (LinearMap.snd ℂ ρ.Y ρ'.Y) := s2 ▸ Submodule.mem_top
      obtain ⟨u, hu, rfl⟩ := this
      exact ⟨⟨u, hu⟩, rfl⟩
  let e1 := LinearEquiv.ofBijective p bp
  let e2 := LinearEquiv.ofBijective p' bp'
  refine ⟨e1.symm.trans e2, fun g x => ?_⟩
  obtain ⟨u, rfl⟩ := e1.surjective x
  have q : e1.symm (ρ.π g (e1 u)) = ⟨_, inv g u.1 u.2⟩ := by
    apply e1.injective
    rw [LinearEquiv.apply_symm_apply]
    rfl
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, q]
  rfl
end gen
section sph
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} [NeZero N] {w : Pl E} {ρ : Rp (GLv (Fin N) w)}
theorem emb (hg : ρ.Good) (hs : ρ.Sph) : ∃ z, AutomorphicRepresentationsGL.HeckeM ρ (SimpleTraceFormula.Iw.al w z) ∧
    ∃ T : ρ.Y →ₗ[ℂ] (SimpleTraceFormula.Iw.RP w z).Y, Function.Injective T ∧ ∀ g y, T (ρ.π g y) = (SimpleTraceFormula.Iw.RP w z).π g (T y) := by
  obtain ⟨z, h, S, si, mem, se⟩ := RankinSelbergTheory.GammaVerticalStrips.hecke_emb hg hs
  exact ⟨z, h, S.codRestrict _ mem, fun a b e => si (congrArg Subtype.val e), fun g y => Subtype.ext (se g y)⟩
theorem line {z} {T : ρ.Y →ₗ[ℂ] (SimpleTraceFormula.Iw.RP w z).Y} (hi : Function.Injective T)
    (he : ∀ g y, T (ρ.π g y) = (SimpleTraceFormula.Iw.RP w z).π g (T y)) {y y0 : ρ.Y} (hy : ∀ u ∈ Kw w N, ρ.π u y = y)
    (hy0 : ∀ u ∈ Kw w N, ρ.π u y0 = y0) (n0 : y0 ≠ 0) : ∃ c : ℂ, c • y0 = y := by
  have f1 := UnitarySimilitudeShimura.HeckeOperatorPowers.rig (v := w) (z := z) (f := T y) fun k hk => by rw [← he, hy k hk]
  have f2 := UnitarySimilitudeShimura.HeckeOperatorPowers.rig (v := w) (z := z) (f := T y0) fun k hk => by rw [← he, hy0 k hk]
  set c := SimpleTraceFormula.Iw.ε ((T y).1 1)
  set c0 := SimpleTraceFormula.Iw.ε ((T y0).1 1)
  have c00 : c0 ≠ 0 := fun e => n0 (hi (by rw [f2, e, zero_smul, map_zero]))
  refine ⟨c / c0, hi ?_⟩
  rw [map_smul, f1, f2, smul_smul, div_mul_cancel₀ _ c00]
theorem eig {z} {T : ρ.Y →ₗ[ℂ] (SimpleTraceFormula.Iw.RP w z).Y} (hi : Function.Injective T)
    (he : ∀ g y, T (ρ.π g y) = (SimpleTraceFormula.Iw.RP w z).π g (T y)) {y : ρ.Y} (hy : ∀ u ∈ Kw w N, ρ.π u y = y)
    {φ : GLv (Fin N) w → ℤ} (hφ : UnitarySimilitudeShimura.HFn (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) φ) :
    UnitarySimilitudeShimura.hk (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) ρ.π φ y = UnitarySimilitudeShimura.HeckeOperatorPowers.Sat φ (UnitarySimilitudeShimura.Hk.sup hφ) (SimpleTraceFormula.Iw.al w z) • y := by
  have f1 := UnitarySimilitudeShimura.HeckeOperatorPowers.rig (v := w) (z := z) (f := T y) fun k hk => by rw [← he, hy k hk]
  apply hi
  rw [UnitarySimilitudeShimura.HeckeOperatorPowers.hecke_map_of_linear_intertwiner T he hφ y, map_smul, f1, map_smul, UnitarySimilitudeShimura.HeckeOperatorPowers.hecke_sphericalVector_eq_satake_smul hφ, smul_comm]
def pj (ρ : Rp (GLv (Fin N) w)) : Module.End ℂ ρ.Y := opR (mu w N) ρ fun g => if g ∈ Kw w N then 1 else 0
theorem locConstCompact_indicator : IsLocallyConstantCompactSupport₂ (fun g : GLv (Fin N) w => if g ∈ Kw w N then (1 : ℂ) else 0) :=
  locallyConstantCompactSupport_indicator_subgroup _ SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact
theorem sphericalProj_eq_self_of_fixed (hS : SymplecticTransfer.Smooth ρ.π) {y : ρ.Y} (hy : ∀ u ∈ Kw w N, ρ.π u y = y) : pj ρ y = y := by
  have h := op_is hS (locConstCompact_indicator (w := w) (N := N))
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun l => ?_)
  rw [map_sub, sub_eq_zero]
  refine (h l y).trans ?_
  have e : (fun g : GLv (Fin N) w => (if g ∈ Kw w N then (1 : ℂ) else 0) * l (ρ.π g y)) =
      (Kw w N : Set (GLv (Fin N) w)).indicator fun _ => l y := by
    funext g
    by_cases hg : g ∈ Kw w N
    · rw [if_pos hg, Set.indicator_of_mem (show g ∈ (Kw w N : Set _) from hg), hy g hg, one_mul]
    · rw [if_neg hg, Set.indicator_of_notMem (show g ∉ (Kw w N : Set _) from hg), zero_mul]
  rw [e, integral_indicator_const _ SymplecticTransfer.integralGLSubgroup_open.measurableSet]
  simp [Measure.real, mu_spec.2]
theorem pj_action_of_mem_Kw (hS : SymplecticTransfer.Smooth ρ.π) {k} (hk : k ∈ Kw w N) (x : ρ.Y) : pj ρ (ρ.π k x) = pj ρ x := by
  have h := (op_tr hS k (locConstCompact_indicator (w := w) (N := N))).2
  have e : (fun x : GLv (Fin N) w => if x * k⁻¹ ∈ Kw w N then (1 : ℂ) else 0) = fun g => if g ∈ Kw w N then 1 else 0 := by
    funext g
    simp only [Subgroup.mul_mem_cancel_right _ (inv_mem hk)]
  rw [e] at h
  exact (LinearMap.congr_fun h x).symm
theorem card_smul_sphericalProj_eq_satake_smul (hg : ρ.Good) {z} {T : ρ.Y →ₗ[ℂ] (SimpleTraceFormula.Iw.RP w z).Y} (hi : Function.Injective T)
    (he : ∀ g y, T (ρ.π g y) = (SimpleTraceFormula.Iw.RP w z).π g (T y)) {y : ρ.Y} (hy : ∀ u ∈ Kw w N, ρ.π u y = y) (g : GLv (Fin N) w) :
    ((finite_doubleCoset_maximalCompact g).toFinset.card : ℂ) • pj ρ (ρ.π g y) =
      UnitarySimilitudeShimura.HeckeOperatorPowers.Sat (TwistedTraceFormula.HeckeCommutation.ind (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) g) (UnitarySimilitudeShimura.Hk.sup (TwistedTraceFormula.HeckeCommutation.isHeckeFunction_indicator (finite_doubleCoset_maximalCompact g))) (SimpleTraceFormula.Iw.al w z) • y := by
  have h1 := eig hi he hy (TwistedTraceFormula.HeckeCommutation.isHeckeFunction_indicator (finite_doubleCoset_maximalCompact g))
  rw [TwistedTraceFormula.HeckeCommutation.hecke_indicator_apply_eq_sum ρ.π (finite_doubleCoset_maximalCompact g) y] at h1
  have h2 := congrArg (pj ρ) h1
  rw [map_sum, map_smul, sphericalProj_eq_self_of_fixed hg.1 hy] at h2
  have key : ∀ c ∈ (finite_doubleCoset_maximalCompact g).toFinset, pj ρ (ρ.π (Quotient.out c) y) = pj ρ (ρ.π g y) := fun c hc => by
    obtain ⟨u, hu, rfl⟩ := (finite_doubleCoset_maximalCompact g).mem_toFinset.1 hc
    obtain ⟨k, e⟩ := QuotientGroup.mk_out_eq_mul (Kw w N) (u * g)
    have e' : Quotient.out ((u * g : GLv (Fin N) w) : GLv (Fin N) w ⧸ Kw w N) = u * g * k := e
    rw [e', map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hy k k.2, pj_action_of_mem_Kw hg.1 hu]
  rw [Finset.sum_congr rfl key, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ] at h2
  exact h2
theorem sat_of (hg : ρ.Good) (hs : ρ.Sph) {α : Fin N → ℂ} (hα : AutomorphicRepresentationsGL.HeckeM ρ α) : AutomorphicTensorProduct.sat ρ = AutomorphicRepresentationsGL.ms α := by
  obtain ⟨β, hβ, e⟩ := TameTaylorWilesSystems.sat_spec hg hs
  rw [e]
  obtain ⟨y, y0, hy⟩ := hs
  have hI : y ∈ TameTaylorWilesSystems.Iso ρ.π (TameTaylorWilesSystems.Kx w N) 1 := by
    simp only [TameTaylorWilesSystems.Iso, Submodule.mem_iInf, LinearMap.mem_ker]
    intro u hu
    rw [TameTaylorWilesSystems.UnitaryFormTowers.maximalCompact_eq_integralGL₃] at hu
    simp [hy u hu]
  refine TameTaylorWilesSystems.ParahoricHeckeTheory.multiset_eq_of_esymm_eq _ _ (by simp [AutomorphicRepresentationsGL.ms]) fun j => ?_
  by_cases hj : j ≤ N
  · have a1 := TameTaylorWilesSystems.ParahoricBlocks.sph_j TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx hα unif_isUniformiser hj hI
    have a2 := TameTaylorWilesSystems.ParahoricBlocks.sph_j TameTaylorWilesSystems.ParahoricHeckeTheory.finIdx hβ unif_isUniformiser hj hI
    rw [a1] at a2
    have a3 := smul_left_injective ℂ y0 a2
    have d0 : ((SymplecticTransfer.δnh w (LocalHarmonicAnalysis.Sph.ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj N j)) : ℝ) : ℂ) ≠ 0 := by
      rw [delta hj, Ne, Complex.cpow_eq_zero_iff]
      exact fun h => SimpleTraceFormula.Iw.q0 (v := w) h.1
    rw [AutomorphicRepresentationsGL.ms, AutomorphicRepresentationsGL.ms, Finset.esymm_map_val, Finset.esymm_map_val]
    exact (mul_left_cancel₀ d0 a3).symm
  · rw [TameTaylorWilesSystems.ParahoricHeckeTheory.esymm_big _ (by simpa [AutomorphicRepresentationsGL.ms] using hj), TameTaylorWilesSystems.ParahoricHeckeTheory.esymm_big _ (by simpa [AutomorphicRepresentationsGL.ms] using hj)]
theorem uniq {ρ' : Rp (GLv (Fin N) w)} (hg : ρ.Good) (hs : ρ.Sph) (hg' : ρ'.Good) (hs' : ρ'.Sph)
    (e : AutomorphicTensorProduct.sat ρ' = AutomorphicTensorProduct.sat ρ) : AutomorphicRepresentationsGL.IsIsomorphicRep ρ ρ' := by
  obtain ⟨z, hz, T, hi, he⟩ := emb hg hs
  obtain ⟨z', hz', T', hi', he'⟩ := emb hg' hs'
  have hms : AutomorphicRepresentationsGL.ms (SimpleTraceFormula.Iw.al w z') = AutomorphicRepresentationsGL.ms (SimpleTraceFormula.Iw.al w z) := by
    rw [← sat_of hg' hs' hz', ← sat_of hg hs hz, e]
  obtain ⟨s, hsz⟩ := UnitaryBaseChange.SphericalGeneralLinearTransfer.exists_perm_of_multiset_eq₂ hms
  obtain ⟨y, y0, hy⟩ := hs
  obtain ⟨y', y0', hy'⟩ := hs'
  refine iso_of hg hg' (pj ρ) (pj ρ') y0 y0' (sphericalProj_eq_self_of_fixed hg.1 hy) (sphericalProj_eq_self_of_fixed hg'.1 hy') fun g => ?_
  have a := card_smul_sphericalProj_eq_satake_smul hg hi he hy g
  have b := card_smul_sphericalProj_eq_satake_smul hg' hi' he' hy' g
  rw [← hsz, UnitarySimilitudeShimura.HeckeOperatorPowers.Sat_perm (SimpleTraceFormula.iwahoriDoubleCosetTrace_of_smoothOperatorCalculus SimpleTraceFormula.operatorDatum) _ s (fun i => SimpleTraceFormula.Iw.al0 i)] at b
  have d0 : ((finite_doubleCoset_maximalCompact (w := w) g).toFinset.card : ℂ) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨(g : GLv (Fin N) w ⧸ Kw w N), (finite_doubleCoset_maximalCompact g).mem_toFinset.2 ?_⟩)
    exact ⟨1, one_mem _, by simp⟩
  refine ⟨((finite_doubleCoset_maximalCompact (w := w) g).toFinset.card : ℂ)⁻¹ *
    UnitarySimilitudeShimura.HeckeOperatorPowers.Sat (TwistedTraceFormula.HeckeCommutation.ind (SymplecticTransfer.IntegralGLSubgroup w (Fin N)) g) (UnitarySimilitudeShimura.Hk.sup (TwistedTraceFormula.HeckeCommutation.isHeckeFunction_indicator (finite_doubleCoset_maximalCompact g))) (SimpleTraceFormula.Iw.al w z), ?_, ?_⟩
  · rw [mul_smul, ← a, smul_smul, inv_mul_cancel₀ d0, one_smul]
  · rw [mul_smul, ← b, smul_smul, inv_mul_cancel₀ d0, one_smul]
theorem fin_one (hg : ρ.Good) (hs : ρ.Sph) :
    Module.finrank ℂ (Representation.invariants (ρ.π.comp (Kw w N).subtype)) = 1 := by
  obtain ⟨z, hz, T, hi, he⟩ := emb hg hs
  obtain ⟨y0, n0, hy0⟩ := hs
  refine finrank_eq_one (⟨y0, fun j => hy0 j.1 j.2⟩ : Representation.invariants (ρ.π.comp (Kw w N).subtype))
    (fun e => n0 (congrArg Subtype.val e)) fun v => ?_
  obtain ⟨c, hc⟩ := line hi he (y := v.1) (fun u hu => v.2 ⟨u, hu⟩) hy0 n0
  exact ⟨c, Subtype.ext hc⟩
theorem tr_one (hg : ρ.Good) (ha : SymplecticTransfer.Admis ρ.π) (hs : ρ.Sph) : trK ρ (one w N) = 1 := by
  show trR (mu w N) ρ (fun g => if g ∈ Kw w N then 1 else 0) = 1
  rw [trace_indicator_eq_measure_mul_finrank_invariants ha (Kw w N) SymplecticTransfer.integralGLSubgroup_open SymplecticTransfer.integralGLSubgroup_compact, fin_one hg hs]
  simp [Measure.real, mu_spec.2]
theorem trace_heckeTranslate_eq_mul_of_biInvariant (h0 : LocalOrbitalIntegralBasics) (hl : HeckePreservesSpherical) (ha : SymplecticTransfer.Admis ρ.π) {t : GLv (Fin N) w} {c : ℂ}
    (hk : ∀ y : ρ.Y, (∀ u ∈ Kw w N, ρ.π u y = y) → UnitaryBaseChange.hk ρ (Kw w N) t y = c • y) {f : GLv (Fin N) w → ℂ}
    (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv (Kw w N) f) : trK ρ (hL t f) = c * trK ρ f := by
  obtain ⟨hfin, hall⟩ := hl h0 E w N t
  obtain ⟨-, -, -, he⟩ := hall f hf hb
  have e : hL t f = fun x => ∑ d ∈ hfin.toFinset, (fun x => f ((Quotient.out d)⁻¹ * x)) x := funext fun x => by
    rw [he, finsum_mem_eq_finite_toFinset_sum _ hfin]
  have op : opR (mu w N) ρ (hL t f) = opR (mu w N) ρ (c • f + 0) := by
    rw [op_lin ha.1 c hf locallyConstantCompactSupport_zero, op_zero ha.1, add_zero, e, op_sum ha.1 _ fun d _ => locallyConstantCompact_mul_left _ hf]
    ext y
    have fixA : ∀ u ∈ Kw w N, ρ.π u (opR (mu w N) ρ f y) = opR (mu w N) ρ f y := fun u hu => by
      have h1 := (op_tr ha.1 u hf).1
      have e1 : (fun x => f (u⁻¹ * x)) = f := funext fun x => (hb _ (inv_mem hu) x).1
      rw [e1] at h1
      exact (LinearMap.congr_fun h1 y).symm
    have h2 := hk _ fixA
    rw [UnitaryBaseChange.hk, finsum_mem_eq_finite_toFinset_sum _ hfin] at h2
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    rw [← h2]
    refine Finset.sum_congr rfl fun d _ => ?_
    have h3 := (op_tr ha.1 (Quotient.out d) hf).1
    rw [h3]
    rfl
  show trR (mu w N) ρ (hL t f) = c * trR (mu w N) ρ f
  rw [trR, op, ← trR, tr_lin ha c hf locallyConstantCompactSupport_zero, tr_zero ha.1, add_zero]
end sph
end UnitaryTraceFormula.LocalRepresentationTraces
end
end
section
open scoped Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv opR trR finiteRankTrace₃)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
theorem localTraceProperties_holds : LocalTraceProperties := fun h0 hl E _ N w hN ρ hg => by
  have nz : NeZero N := ⟨hN.ne'⟩
  have ha : SymplecticTransfer.Admis ρ.π := SimpleTraceFormula.adm_gl hg
  refine ⟨ha, fun f f' c hf hf' => LocalRepresentationTraces.tr_lin ha c hf hf', fun ρ' e => ⟨fun f hf => (LocalRepresentationTraces.tr_iso ha.1 e hf).symm, ?_,
    fun _ => (SimpleTraceFormula.LocalDegreesAndTwists.sat_iso e).symm⟩, fun m f hf hb h => LocalRepresentationTraces.fixes_of ha.1 _ hf hb h,
    LocalRepresentationTraces.vol_clause h0 ha, LocalRepresentationTraces.fixes_ex h0 hg, fun f hf => LocalRepresentationTraces.average h0 hf, fun hs => ?_⟩
  · obtain ⟨e, he⟩ := e
    constructor
    · rintro ⟨y, y0, hy⟩
      refine ⟨e.symm y, by simpa using y0, fun k hk => e.injective ?_⟩
      rw [he, LinearEquiv.apply_symm_apply, hy k hk]
    · rintro ⟨y, y0, hy⟩
      exact ⟨e y, by simpa using y0, fun k hk => by rw [← he, hy k hk]⟩
  · obtain ⟨α, hα, es⟩ := TameTaylorWilesSystems.sat_spec hg hs
    refine ⟨by simp [es, AutomorphicRepresentationsGL.ms], fun h => ?_, LocalRepresentationTraces.tr_one hg ha hs, fun f hf hb k hk => ⟨?_, ?_⟩,
      fun y hy k hk => LocalRepresentationTraces.hk_tk_eq_ev_sat_smul hg hs hk fun u hu => hy ⟨u, hu⟩, fun ρ' hg' hs' e => LocalRepresentationTraces.uniq hg hs hg' hs' e⟩
    · rw [es] at h
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
      exact LocalRepresentationTraces.hecke_nz hα i hi
    · exact LocalRepresentationTraces.trace_heckeTranslate_eq_mul_of_biInvariant h0 hl ha (fun y hy => LocalRepresentationTraces.hk_tk_eq_ev_sat_smul hg hs hk hy) hf hb
    · exact LocalRepresentationTraces.trace_heckeTranslate_eq_mul_of_biInvariant h0 hl ha (fun y hy => LocalRepresentationTraces.heckeOperator_inv_eq_smul_of_spherical hg hs hk hy) hf hb
end UnitaryTraceFormula
end
end
section
open NumberField Matrix Filter Topology
open scoped TensorProduct Classical
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep)
open SymplecticTransfer (IntegralGLSubgroup rt qv Blocks)
open WeilDeligneTheory (ptV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.InducedLocalComponent
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ} {v : Pl K}
theorem reidx_tw' {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (ρ : Rp (GLv ι v)) (c : ℂ) : AutomorphicRepresentationsGL.reidx e (ρ.tw c) = (AutomorphicRepresentationsGL.reidx e ρ).tw c := by
  unfold AutomorphicRepresentationsGL.reidx AutomorphicComparison.Rp.tw
  congr 1
  ext g y
  simp
theorem ex_us' (β : Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (z : Fin β.r → ℂ) {f0} (h0 : f0 ∈ ParabolicInducedSpace β π z) (n0 : f0 ≠ 0)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k f0 = f0) :
    ∃ τ : Rp (GLv (Fin n) v), τ.Good ∧ IsSubquotientRep (ParabolicInducedSpace β π z) τ ∧ ∃ y : τ.Y, y ≠ 0 ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), τ.π k y = y) ∧
      ∀ (t : GLv (Fin n) v) (c : ℂ), ∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact t).toFinset, rt d.out f0 = c • f0 →
        UnitaryBaseChange.hk τ (IntegralGLSubgroup v (Fin n)) t y = c • y := by
  have hP := AutomorphicComparison.rightInvariant_parabolicInducedSpace (v := v) β π z
  let A : Submodule ℂ (GLv (Fin n) v → ⨂[ℂ] i, (π i).Y) := Submodule.span ℂ (Set.range fun g => rt g f0)
  have hAP : A ≤ ParabolicInducedSpace β π z := Submodule.span_le.2 (by rintro _ ⟨g, rfl⟩; exact hP g f0 h0)
  have hA : SymplecticTransfer.IsRightInvariantSpace A := fun g y hy => by
    have : A ≤ A.comap (AutomorphicComparison.rtR _ _ g) := Submodule.span_le.2 (by
      rintro _ ⟨g', rfl⟩
      show rt g (rt g' f0) ∈ A
      rw [AutomorphicComparison.rightTranslate_rightTranslate₂]; exact Submodule.subset_span ⟨_, rfl⟩)
    exact this hy
  have hsm : ∀ f ∈ A, SymplecticTransfer.FSmooth f := fun f hf => (AutomorphicRepresentationsGL.Lc.mem_I.1 (hAP hf)).1
  let x : (AutomorphicComparison.invariantSubrepresentation A hA).Y := (⟨f0, Submodule.subset_span ⟨1, AutomorphicComparison.rt_one f0⟩⟩ : A)
  have x0 : x ≠ 0 := fun e => n0 (congrArg Subtype.val e)
  obtain ⟨ρ, p, g, ps, pe⟩ := AutomorphicComparison.irr_quot (AutomorphicComparison.invariantSubrepresentation A hA) (AutomorphicComparison.smooth_sub hA hsm) x x0 fun W hW hx => by
    refine eq_top_iff.2 fun a _ => ?_
    have : A ≤ W.map A.subtype := Submodule.span_le.2 (by
      rintro _ ⟨g, rfl⟩
      exact ⟨(AutomorphicComparison.invariantSubrepresentation A hA).π g x, hW g x hx, rfl⟩)
    obtain ⟨b, hb, e⟩ := this a.2
    rwa [show b = a from Subtype.ext e] at hb
  have px : p x ≠ 0 := fun e => by
    have : ∀ a : A, p a = 0 := by
      have hk : A ≤ (LinearMap.ker p).map A.subtype := Submodule.span_le.2 (by
        rintro _ ⟨g, rfl⟩
        refine ⟨(AutomorphicComparison.invariantSubrepresentation A hA).π g x, ?_, rfl⟩
        show p ((AutomorphicComparison.invariantSubrepresentation A hA).π g x) = 0
        rw [pe, e, map_zero])
      intro a
      obtain ⟨b, hb, e'⟩ := hk a.2
      rwa [show b = a from Subtype.ext e'] at hb
    obtain ⟨y, hy⟩ := @exists_ne _ g.2.1 0
    obtain ⟨a, rfl⟩ := ps y
    exact hy (this a)
  refine ⟨ρ, g, ⟨A, hAP, hA, AutomorphicComparison.quo_of hA p ps pe⟩, p x, px, fun k hk => ?_, fun t c hc => ?_⟩
  · rw [← pe]; congr 1; exact Subtype.ext (hK k hk)
  · have e : ∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact t).toFinset, (AutomorphicComparison.invariantSubrepresentation A hA).π d.out x = c • x := Subtype.ext (by
      refine (Submodule.coe_sum _ _ _).trans ?_
      exact hc)
    rw [UnitaryBaseChange.hk, finsum_mem_eq_finite_toFinset_sum _ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact t)]
    simp only [← pe]
    rw [← map_sum, e, map_smul]
theorem loc_sat {β : Blocks n} {m : Fin β.r → ℕ} (e : ∀ i, β.B i ≃o Fin (m i))
    (ρ : ∀ i, Rp (GLv (Fin (m i)) v)) (hg : ∀ i, (ρ i).Good) (z : Fin β.r → ℂ)
    {f0} (hf : f0 ∈ ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (e i).toEquiv (ρ i)) z) (n0 : f0 ≠ 0)
    (hK : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k f0 = f0) (c : ℕ → ℂ)
    (hc : ∀ k ∈ Finset.Icc 1 n, ∑ d ∈ (UnitaryTraceFormula.LocalRepresentationTraces.finite_doubleCoset_maximalCompact (UnitaryTraceFormula.tk v n k)).toFinset, rt d.out f0 = c k • f0) :
    ∀ k ∈ Finset.Icc 1 n, c k = UnitaryTraceFormula.ev v n k (Finset.univ.val.bind fun i =>
      (AutomorphicTensorProduct.sat (ρ i)).map (· * (qv v : ℂ) ^ (-z i))) := by
  intro k hk
  have hk' := Finset.mem_Icc.1 hk
  have hn : NeZero n := ⟨by omega⟩
  have hm : ∀ i, NeZero (m i) := fun i => ⟨fun h => by
    have := Fintype.card_congr (e i).toEquiv
    rw [Fintype.card_fin, h] at this
    exact (Fintype.card_pos_iff.2 (AutomorphicRepresentationsGL.Lc.ne_B β i)).ne' this⟩
  have hs : ∀ i, (ρ i).Sph := fun i => by
    obtain ⟨y, y0, hy⟩ := UnitaryConverseTheorem.ind_unr hf n0 hK i
    exact (AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV K v) _).1 ⟨y, y0, hy⟩
  have g' := fun i => AutomorphicRepresentationsGL.Lc.good_tw (x := ptV K v) (hg i) (z i)
  have s' : ∀ i, ((ρ i).tw (z i)).Sph := fun i => by
    obtain ⟨y, y0, hy⟩ := hs i
    refine ⟨y, y0, fun κ hκ => ?_⟩
    show ((‖κ.val.det‖ : ℂ) ^ (z i) • (ρ i).π κ) y = y
    rw [SymplecticTransfer.norm_det_integralGLSubgroup hκ]; simpa using hy κ hκ
  choose zz hz he using fun i => RankinSelbergTheory.GammaVerticalStrips.hecke_emb (g' i) (s' i)
  obtain ⟨τ, gτ, qτ, y, y0, yK, yH⟩ := ex_us' β _ z hf n0 hK
  have sτ : τ.Sph := ⟨y, y0, yK⟩
  have e2 : (fun i => AutomorphicRepresentationsGL.reidx ((e i).symm.symm.toEquiv) ((ρ i).tw (z i))) =
      fun i => (AutomorphicRepresentationsGL.reidx (e i).toEquiv (ρ i)).tw (z i) := funext fun i => reidx_tw' _ _ _
  have hq : IsSubquotientRep (ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx ((e i).symm.symm.toEquiv) ((ρ i).tw (z i))) 0) τ := by
    have tr : ∀ π₁ π₂ : ∀ i, Rp (GLv (β.B i) v), π₁ = π₂ → IsSubquotientRep (ParabolicInducedSpace β π₁ 0) τ → IsSubquotientRep (ParabolicInducedSpace β π₂ 0) τ := by
      rintro _ _ rfl h; exact h
    refine tr _ _ e2.symm ?_
    have e0 : ParabolicInducedSpace β (fun i => (AutomorphicRepresentationsGL.reidx (e i).toEquiv (ρ i)).tw (z i)) 0 = ParabolicInducedSpace β (fun i => AutomorphicRepresentationsGL.reidx (e i).toEquiv (ρ i)) z :=
      AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq (x := ptV K v) (fun i => AutomorphicRepresentationsGL.reidx (e i).toEquiv (ρ i)) z
    rw [e0]; exact qτ
  obtain ⟨Z, h1, h2⟩ := RankinSelbergTheory.GammaVerticalStrips.satake_of_spherical_subquotient_induced (fun i => (e i).symm) (fun i => (ρ i).tw (z i)) g' zz he sτ hq
  have h3 := (UnitaryTraceFormula.LocalRepresentationTraces.hk_tk_eq_ev_sat_smul gτ sτ hk'.2 yK).symm.trans (yH _ _ (hc k hk))
  have h4 : UnitaryTraceFormula.ev v n k (AutomorphicTensorProduct.sat τ) = c k := smul_left_injective ℂ y0 h3
  have h5 : ∀ i, AutomorphicRepresentationsGL.ms (fun j => (qv v : ℂ) ^ (-zz i j)) = (AutomorphicTensorProduct.sat (ρ i)).map (· * (qv v : ℂ) ^ (-z i)) := fun i => by
    obtain ⟨t, ht, et⟩ := TameTaylorWilesSystems.sat_spec (hg i) (hs i)
    rw [et]
    refine (RankinSelbergTheory.GammaVerticalStrips.satakeMultiset_twist_absDet (hz i) (g' i).1 ht (hg i).1 (LinearEquiv.refl ℂ _) (z i) (fun g y => rfl)).trans ?_
    rw [AutomorphicRepresentationsGL.ms, AutomorphicRepresentationsGL.ms, Multiset.map_map]
    rfl
  rw [← h4, UnitaryTraceFormula.LocalRepresentationTraces.sat_of gτ sτ h1, h2]
  congr 1
  simp only [h5]
  rfl
end UnitaryTraceFormula.InducedLocalComponent
end
end
