import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Basic
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.GammaQuotient
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.Ar
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n m : ℕ} {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)}
theorem exists_jpss_factors (I : In) (π : Cusp k (Fin n)) (π' : Cusp k (Fin m)) (hn : 0 < n) (hm : 0 < m) :
    ∃ P Pd ε, RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε := by
  have h : ∀ v : Pl k, ∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) P Pd ε := fun v => by
    obtain ⟨g, -, G, d, p, -⟩ := I.glob k n π v hn
    obtain ⟨g', -, -, d', p', -⟩ := I.glob k m π' v hm
    obtain ⟨P, Pd, ε, D⟩ := BaseChangeAndInduction.G.exists_classRankinSelbergData G (by rw [d]; exact hn) (by rw [d']; exact hm) p p'
    exact ⟨P, Pd, ε, BaseChangeAndInduction.G.IsClassRankinSelbergData.any g g' D⟩
  choose P Pd ε h using h
  exact ⟨P, Pd, ε, h⟩
theorem ex_sat (I : In) (π : Cusp k (Fin n)) (hn : 0 < n) : ∃ (S : Finset (Pl k)) (α : Pl k → Fin n → ℂ), RankinSelbergTheory.Sat π S α := by
  have h : ∀ᶠ u in cofinite, (π.loc u).Sph := (LocalHarmonicAnalysis.flathAll k n π).unr.mono fun u h => h _ (LocalCoefficients.locF_holds k n π u).1
  have e : ∀ v, ∃ α : Fin n → ℂ, (π.loc v).Sph → HeckeM (π.loc v) α := fun v => by
    by_cases s : (π.loc v).Sph
    · obtain ⟨_, _, _, _, _, _, _, _, _, sp, _⟩ := I.glob k n π v hn
      obtain ⟨⟨α, a, -⟩, -⟩ := sp s
      exact ⟨α, fun _ => a⟩
    · exact ⟨0, fun h => absurd h s⟩
  choose α hα using e
  have fin : {x | ¬ (π.loc x).Sph}.Finite := h
  exact ⟨fin.toFinset, α, fun v hv => hα v (by_contra fun c => hv (by simpa using c))⟩
theorem exists_eulerProduct_of_jpss_factors (I : In) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) :
    ∃ E, RankinSelbergTheory.C4.IsInverseEulerProduct P E := by
  obtain ⟨S1, α, a⟩ := ex_sat I π hn
  obtain ⟨S2, β, b⟩ := ex_sat I π' hm
  have a' : RankinSelbergTheory.Sat π (S1 ∪ S2) α := fun v hv => a v fun h => hv (Finset.mem_union_left _ h)
  have b' : RankinSelbergTheory.Sat π' (S1 ∪ S2) β := fun v hv => b v fun h => hv (Finset.mem_union_right _ h)
  have ja := (I.js k n π _ α hn u a').1
  have jb := (I.js k m π' _ β hm u' b').1
  refine RankinSelbergTheory.C4.euler (C := 1) (S := S1 ∪ S2) (α := α) (β := β) (fun v => (LocalHarmonicAnalysis.WhittakerTypeLFactors.LE.one (J v)).1) fun v hv => ⟨?_, fun i j => ?_⟩
  · obtain ⟨g, gn, G, -⟩ := I.glob k n π v hn
    obtain ⟨g', gn', -⟩ := I.glob k m π' v hm
    exact (RankinSelbergTheory.le_unr hn hm g g' (a' v hv) (b' v hv) G.1 G.2 gn gn' (J v)).1
  · have h1 := ja v hv i
    have h2 := jb v hv j
    rw [norm_mul, Real.rpow_one]
    have q0 : 0 < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
    refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 q0.le ?_)
    rw [mul_pow, pow_two (SymplecticTransfer.qv v)]
    exact mul_lt_mul'' h1 h2 (by positivity) (by positivity)
theorem completedLFunction_ne_zero (I : In) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε)
    {Q f : ℂ → ℂ} (hQ : Differentiable ℂ Q) (Q0 : Q ≠ 0) (h : RankinSelbergTheory.HasEulerProductFarRight P Q f) : f ≠ 0 := by
  rintro rfl
  obtain ⟨E, x, -, hE⟩ := exists_eulerProduct_of_jpss_factors I hn hm u u' J
  obtain ⟨x₀, hf⟩ := h
  refine Q0 (RankinSelbergTheory.C4.ext_lR hQ (differentiable_const 0) (ev_lR.2 ⟨max x x₀, fun s hs => ?_⟩))
  obtain ⟨a, ha, e⟩ := hf s ((le_max_right _ _).trans_lt hs)
  obtain ⟨e0, -, h2⟩ := hE s ((le_max_left _ _).trans_lt hs)
  obtain rfl : a = (E s)⁻¹ := ha.unique h2
  exact (mul_eq_zero.1 e.symm).resolve_right (inv_ne_zero e0)
theorem completedLFunction_cross_mul_eq {P : Pl k → ℂ[X]} {Q Q' f f' : ℂ → ℂ} (hQ : Differentiable ℂ Q) (hQ' : Differentiable ℂ Q')
    (hf : Differentiable ℂ f) (hf' : Differentiable ℂ f') (h : RankinSelbergTheory.HasEulerProductFarRight P Q f) (h' : RankinSelbergTheory.HasEulerProductFarRight P Q' f') (s : ℂ) :
    f s * Q' s = f' s * Q s := by
  obtain ⟨x, h⟩ := h
  obtain ⟨x', h'⟩ := h'
  refine congrFun (RankinSelbergTheory.C4.ext_lR (hf.mul hQ') (hf'.mul hQ) (ev_lR.2 ⟨max x x', fun s hs => ?_⟩)) s
  obtain ⟨a, ha, e⟩ := h s ((le_max_left _ _).trans_lt hs)
  obtain ⟨a', ha', e'⟩ := h' s ((le_max_right _ _).trans_lt hs)
  obtain rfl := ha.unique ha'
  simp only [Pi.mul_apply, e, e']; ring
theorem gam_uniq (I : In) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {a b a' b' : ℂ → ℂ}
    (h : RankinSelbergTheory.Gam π π' a b) (h' : RankinSelbergTheory.Gam π π' a' b') (s : ℂ) : a s * b' s = a' s * b s := by
  obtain ⟨P, Pd, ε, J⟩ := exists_jpss_factors I π π' hn hm
  obtain ⟨da, db, -, b0, H⟩ := h
  obtain ⟨da', db', -, b0', H'⟩ := h'
  obtain ⟨f, g, Q, df, dg, dQ, Q0, lf, lg, E1⟩ := H P Pd ε J
  obtain ⟨f', g', Q', df', dg', dQ', Q0', lf', lg', E2⟩ := H' P Pd ε J
  have C1 := completedLFunction_cross_mul_eq dQ dQ' df df' lf lf'
  have C2 := completedLFunction_cross_mul_eq (RankinSelbergTheory.C4.refl_d dQ) (RankinSelbergTheory.C4.refl_d dQ') dg dg' lg lg'
  have f0 := completedLFunction_ne_zero I hn hm u u' J dQ Q0 lf
  have f0' := completedLFunction_ne_zero I hn hm u u' J dQ' Q0' lf'
  have G0 : (fun s => g' (1 - s)) ≠ 0 := fun e => by
    refine RankinSelbergTheory.C4.mul_ne df' db' f0' b0' (funext fun s => ?_)
    have := congrFun e s
    simp only [Pi.zero_apply] at this ⊢
    rw [E2, this, mul_zero]
  have key : ∀ s, (f s * g' (1 - s) * Q s) * (b s * a' s - a s * b' s) = 0 := fun s => by
    have e1 := E1 s
    have e2 := E2 s
    have c1 := C1 s
    have c2 := C2 (1 - s)
    simp only [sub_sub_cancel] at c2
    linear_combination (g' (1 - s) * Q s * a' s) * e1 - (a s * g (1 - s) * Q s) * e2 -
      (a s * b' s * g (1 - s)) * c1 + (a s * b' s * f s) * c2
  have dG : Differentiable ℂ fun s => g' (1 - s) := RankinSelbergTheory.C4.refl_d dg'
  have dfg : Differentiable ℂ fun s => f s * g' (1 - s) := df.mul dG
  have ne := RankinSelbergTheory.C4.mul_ne dfg dQ (RankinSelbergTheory.C4.mul_ne df dG f0 G0) Q0
  have c : Continuous fun s => b s * a' s - a s * b' s :=
    ((db.mul da').sub (da.mul db')).continuous
  have := RankinSelbergTheory.C4.cancel (dfg.mul dQ) ne (x := s.re - 1) c.continuousOn (fun s _ => key s) s (by simp)
  linear_combination -this
theorem meromorphic_div_of_differentiable {a b : ℂ → ℂ} (da : Differentiable ℂ a) (db : Differentiable ℂ b) (a0 : a ≠ 0) (b0 : b ≠ 0) :
    IsMeromorphicNowhereLocallyZero fun s => a s / b s := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 a0
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 b0
  exact (isMeromorphicNowhereLocallyZero_of_entire da hz).div (isMeromorphicNowhereLocallyZero_of_entire db hz')
theorem meromorphic_gammaFactor_ratio {a b : ℂ → ℂ} (h : RankinSelbergTheory.Gam π π' a b) : IsMeromorphicNowhereLocallyZero fun s => a s / b s :=
  meromorphic_div_of_differentiable h.1 h.2.1 h.2.2.1 h.2.2.2.1
theorem gam_ne {a b : ℂ → ℂ} (h : RankinSelbergTheory.Gam π π' a b) : ∀ᶠ s in codiscrete ℂ, b s ≠ 0 := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h.2.2.2.1
  exact (isMeromorphicNowhereLocallyZero_of_entire h.2.1 hz).ne
theorem gammaFactor_ratio_unique (I : In) (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {a b a' b' : ℂ → ℂ}
    (h : RankinSelbergTheory.Gam π π' a b) (h' : RankinSelbergTheory.Gam π π' a' b') : MeromorphicEq (fun s => a s / b s) fun s => a' s / b' s := by
  filter_upwards [gam_ne h, gam_ne h'] with s e e'
  rw [div_eq_div_iff e e']; exact gam_uniq I hn hm u u' h h' s
end AutomorphicTensorProduct.Ar
end
end
section
open NumberField Filter Polynomial Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.Ar
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] {n m r : ℕ} {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)}
theorem le_symm (I : In) (hn : 0 < n) (hm : 0 < m) (v : Pl k) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (π'.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) P Pd ε) : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π'.loc v) (π.loc v) (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) P Pd ε := by
  obtain ⟨g, gn, G, -⟩ := I.glob k n π v hn
  obtain ⟨g', gn', -⟩ := I.glob k m π' v hm
  have D : BaseChangeAndInduction.G.IsClassRankinSelbergData (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) (localComponentClass π v) (localComponentClass π' v) P Pd ε := ⟨n, m, _, _, ⟨hn, g, gn⟩, ⟨hm, g', gn'⟩, rfl, rfl, L⟩
  exact BaseChangeAndInduction.G.IsClassRankinSelbergData.any g' g (BaseChangeAndInduction.G.IsClassRankinSelbergData.symm G D)
theorem gam_symm (I : In) (hn : 0 < n) (hm : 0 < m) {a b : ℂ → ℂ} (h : RankinSelbergTheory.Gam π π' a b) : RankinSelbergTheory.Gam π' π a b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun P Pd ε J => h.2.2.2.2 P Pd ε fun v => le_symm I hm hn v (J v)⟩
theorem jpss_factors_twist_swap (I : In) (hn : 0 < n) (hm : 0 < m) (μ : Hecke k) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors (π.tw μ) π' P Pd ε) :
    RankinSelbergTheory.AreFiniteLocalFactors π (π'.tw μ) P Pd ε := fun v => by
  obtain ⟨g, -, G, -⟩ := I.glob k n π v hn
  obtain ⟨g', gn', -⟩ := I.glob k m π' v hm
  obtain ⟨tg, tgn, -⟩ := I.glob k n (π.tw μ) v hn
  obtain ⟨ug, -⟩ := I.glob k m (π'.tw μ) v hm
  have e : localComponentClass (π.tw μ) v = tw (lch μ v) (localComponentClass π v) := BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist π v μ
  have e' : localComponentClass (π'.tw μ) v = tw (lch μ v) (localComponentClass π' v) := BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist π' v μ
  have D : BaseChangeAndInduction.G.IsClassRankinSelbergData (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) (localComponentClass (π.tw μ) v) (localComponentClass π' v) (P v) (Pd v) (ε v) := ⟨n, m, _, _, ⟨hn, tg, tgn⟩, ⟨hm, g', gn'⟩, rfl, rfl, J v⟩
  have c : Continuous (lch μ v) := Hecke.loc_cont μ v
  have H : (lch μ v)⁻¹ * lch μ v = nu (ptV k v) 0 := by rw [nu_zero]; ext u; simp
  have D2 := BaseChangeAndInduction.G.IsClassRankinSelbergData.tw H (show Continuous fun u => (lch μ v u)⁻¹ from c.inv) c D
  rw [e, tw_inv, ← e'] at D2
  simp only [neg_zero, add_zero] at D2
  have s0 : ∀ Q : ℂ[X], Ld.sh (ptV k v).v 0 Q = Q := fun Q => by simp [Ld.sh]
  rw [s0, s0] at D2
  exact BaseChangeAndInduction.G.IsClassRankinSelbergData.any g ug D2
theorem gam_tw (I : In) (hn : 0 < n) (hm : 0 < m) (μ : Hecke k) {a b : ℂ → ℂ} (h : RankinSelbergTheory.Gam π (π'.tw μ) a b) :
    RankinSelbergTheory.Gam (π.tw μ) π' a b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun P Pd ε J => h.2.2.2.2 P Pd ε (jpss_factors_twist_swap I hn hm μ J)⟩
theorem unitary_hecke_of_finite_order {μ : Hecke k} (h : Fin0 μ) : UH μ := fun a => by
  obtain ⟨N, hN, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h.1
  have := congrArg (fun f : IdeleGroup₃ k →* ℂˣ => ((f a : ℂˣ) : ℂ)) e
  simp only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.one_apply, Units.val_one] at this
  exact Complex.norm_eq_one_of_pow_eq_one this hN.ne'
theorem maps_tw {𝕜 : Type} [RCLike 𝕜] {μ : Hecke k} (hμ : Fin0 μ) {j : GL (Fin n) 𝕜 →* GA k (Fin n)}
    (hj : ∀ g, (adelicDet (j g)).2 = 1) {P} (h : Maps j P π.1) : Maps j P (π.tw μ).1 := by
  obtain ⟨T, t, f, hf, nz⟩ := h
  have inv : ∀ g c, (μ.χ (adelicDet (g * j c)) : ℂ) = μ.χ (adelicDet g) := fun g c => by
    have e : μ.χ (adelicDet (j c)) = 1 := by
      have : adelicDet (j c) = ((adelicDet (j c)).1, 1) := Prod.ext rfl (hj c)
      rw [this]; exact hμ.2 _
    rw [adelicDet_mul, map_mul, e, mul_one]
  refine ⟨mulFn (fun g => (μ.χ (adelicDet g) : ℂ)) ∘ₗ T, fun f hf => ⟨?_, fun c hc => ?_, fun X g => ?_⟩, f, hf, ?_⟩
  · rw [π.tw_val μ]; exact ⟨T f, (t f hf).1, rfl⟩
  · funext g
    simp only [LinearMap.comp_apply, (t f hf).2.1 c hc]
    show _ * T f (g * j c) = (μ.χ (adelicDet (g * j c)) : ℂ) * _
    rw [inv]
  · have := ((t f hf).2.2 X g).const_mul (μ.χ (adelicDet g) : ℂ)
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    show (μ.χ (adelicDet (g * j _)) : ℂ) * _ = _
    rw [inv]
  · intro e
    refine nz (funext fun x => ?_)
    have := congrFun e x
    simpa [mulFn] using this
theorem finitePart_det_realPlace_eq_one (w : RP k) (g) : (adelicDet (jR w g : GA k (Fin n))).2 = 1 := by simp [adelicDet, jR]
theorem finitePart_det_complexPlace_eq_one (w : CP k) (g) : (adelicDet (jC w g : GA k (Fin n))).2 = 1 := by simp [adelicDet, jC]
theorem same_tw {μ : Hecke k} (hμ : Fin0 μ) (π : Cusp k (Fin n)) : RankinSelbergTheory.SameInf (π.tw μ) π :=
  ⟨fun w => let ⟨M, _, i, m⟩ := (RankinSelbergTheory.WhittakerModels.same_self π).1 w; ⟨M, ⟨i, maps_tw hμ (finitePart_det_realPlace_eq_one w) m⟩, i, m⟩,
    fun w => let ⟨M, _, i, m⟩ := (RankinSelbergTheory.WhittakerModels.same_self π).2 w; ⟨M, ⟨i, maps_tw hμ (finitePart_det_complexPlace_eq_one w) m⟩, i, m⟩⟩
theorem maass_tw {μ : Hecke k} (hμ : Fin0 μ) {π : Cusp k (Fin 2)} {e u₁ u₂} (h : RankinSelbergTheory.MaassInf π e u₁ u₂) :
    RankinSelbergTheory.MaassInf (π.tw μ) e u₁ u₂ :=
  ⟨fun w => let ⟨P, l, g, m⟩ := h.1 w; ⟨P, l, g, maps_tw hμ (finitePart_det_realPlace_eq_one w) m⟩,
    fun w => let ⟨P, l, g, m⟩ := h.2 w; ⟨P, l, g, maps_tw hμ (finitePart_det_complexPlace_eq_one w) m⟩⟩
theorem cl_triv1 {x : Pt} : cl (x := x) (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (Fin 1) x.v)) = ch 1 := by
  rw [← tw_one (cl (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (Fin 1) x.v))), tw_cl]; rfl
theorem unitary_cusp_hecke_one : (Hecke.one k).cusp.Unitary := Hecke.unitary_of _ (by simp [Hecke.one])
theorem sgn_one [IsTotallyComplex k] : RankinSelbergTheory.SgnInf (Hecke.one k).cusp fun _ => 0 := by
  refine ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1)), fun w => ?_⟩
  have I := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨A, -, hA, hM⟩ := (((I k 1 (Hecke.one k).cusp).2 w).1 _).2 rfl
  have e1 : (Hecke.one k).cusp.parC w = {(0, 0)} := Hecke.complexParam_cusp_eq I _ w 0 0 fun z => by simp [Hecke.co, Hecke.one, chC]
  have e2 : A 0 = (0, 0) := by
    have : (Finset.univ.val.map A : Multiset (ℤ × ℂ)) = {A 0} := by simp [Finset.univ_unique]
    rw [e1, this] at hA
    exact (Multiset.singleton_inj.1 hA).symm
  have eA : (fun i => chC (A i).1 (A i).2) = fun _ : Fin 1 => chC 0 0 := funext fun i => by
    rw [Subsingleton.elim i 0, e2]
  exact ⟨_, le_rfl, Loc.isGK_span_prin, eA ▸ hM⟩
theorem sat_one (I : In) (v : Pl k) : sat ((Hecke.one k).cusp.loc v) = {1} := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, cl2, -⟩ := I.glob k 1 (Hecke.one k).cusp v one_pos
  have l1 : lch (Hecke.one k) v = 1 := MonoidHom.ext fun x => (Hecke.loc_apply (Hecke.one k) v x).trans rfl
  have e : localComponentClass (Hecke.one k).cusp v = ch 1 := by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.loc_uniq _ v (Hecke.isLoc (Hecke.one k) v)]
    have := tw_cl (x := ptV k v) (lch (Hecke.one k) v) (AutomorphicRepresentationsGL.triv (AutomorphicComparison.GLv (Fin 1) v))
    refine this.symm.trans ?_
    rw [l1, tw_one]; exact cl_triv1
  have := cl2 {0} (by rw [e, Multiset.map_singleton, nu_zero]; exact (cuspidal_charClass continuous_const).supp) (by simp)
  simpa using this.2
theorem tens_one (s : Multiset ℂ) : tens s {1} = s := by
  simp only [tens, Multiset.map_singleton, mul_one]; rw [Multiset.bind_singleton, Multiset.map_id']
variable [Fact CharCusp]
theorem isobaricSatake_one (I : In) (v : Pl k) : satI (oneI k) v = {1} := by
  simp only [satI, oneI, Multiset.singleton_bind]; exact sat_one I v
theorem unit_one : Unit (oneI k) := fun π h => by
  obtain rfl := Multiset.mem_singleton.1 h; exact unitary_cusp_hecke_one
theorem unit_one' {x : CF k} (h : x.f.Unitary) : Unit {x} := fun π e => by
  obtain rfl := Multiset.mem_singleton.1 e; exact h
theorem unit_tw {μ : Hecke k} (hμ : UH μ) {A : Isob k} (h : Unit A) : Unit (twI μ A) := fun π e => by
  obtain ⟨ρ, m, rfl⟩ := Multiset.mem_map.1 e
  exact BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ μ hμ (h ρ m)
theorem exists_isobaricGammaFactor (I : In) (A B : Isob k) (uA : Unit A) (uB : Unit B) : ∃ g, IsIsobaricArchimedeanGamma A B g := by
  have : ∀ π π' : CF k, ∃ a b : ℂ → ℂ, π ∈ A → π' ∈ B → RankinSelbergTheory.Gam π.f π'.f a b := fun π π' => by
    by_cases h : π ∈ A ∧ π' ∈ B
    · obtain ⟨a, b, hab⟩ := I.fe k _ _ π.f π'.f π.2 π'.2 (uA π h.1) (uB π' h.2)
      exact ⟨a, b, fun _ _ => hab _ _ (uA π h.1) (uB π' h.2) (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
    · exact ⟨0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose a b hab using this
  exact ⟨_, a, b, fun π h π' h' => hab π π' h h', rfl⟩
theorem isobaricGammaFactor_singleton {x y : CF k} {a b : ℂ → ℂ} (h : RankinSelbergTheory.Gam x.f y.f a b) : IsIsobaricArchimedeanGamma {x} {y} fun s => a s / b s :=
  ⟨fun _ _ => a, fun _ _ => b, fun π e π' e' => by
    obtain rfl := Multiset.mem_singleton.1 e
    obtain rfl := Multiset.mem_singleton.1 e'
    exact h, by funext s; simp⟩
theorem mer_of_gamI {A B : Isob k} {g} (h : IsIsobaricArchimedeanGamma A B g) : IsMeromorphicNowhereLocallyZero g := by
  obtain ⟨a, b, H, rfl⟩ := h
  exact IsMeromorphicNowhereLocallyZero.mprod A fun π hπ => IsMeromorphicNowhereLocallyZero.mprod B fun π' hπ' => meromorphic_gammaFactor_ratio (H π hπ π' hπ')
theorem isobaricGammaFactor_right_eq_of_sameInf (I : In) {A : Isob k} (uA : Unit A) (hr : 0 < r) {τ τ' : Cusp k (Fin r)} (u : τ.Unitary) (u' : τ'.Unitary)
    (S : RankinSelbergTheory.SameInf τ τ') {g g'} (h : IsIsobaricArchimedeanGamma A {cf τ hr} g) (h' : IsIsobaricArchimedeanGamma A {cf τ' hr} g') : MeromorphicEq g g' := by
  obtain ⟨a, b, H, rfl⟩ := h
  obtain ⟨a', b', H', rfl⟩ := h'
  simp only [Multiset.map_singleton, Multiset.prod_singleton]
  refine MeromorphicEq.mprod A fun π hπ => ?_
  obtain ⟨a₀, b₀, F⟩ := I.fe k _ _ π.f τ π.2 hr (uA π hπ) u
  have e1 := F π.f τ (uA _ hπ) u (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have e2 := F π.f τ' (uA _ hπ) u' (RankinSelbergTheory.WhittakerModels.same_self _) S
  exact (gammaFactor_ratio_unique I π.2 hr (uA _ hπ) u (H π hπ _ (Multiset.mem_singleton_self _)) e1).trans
    (gammaFactor_ratio_unique I π.2 hr (uA _ hπ) u' e2 (H' π hπ _ (Multiset.mem_singleton_self _)))
theorem isobaricGammaFactor_left_eq_of_sameInf (I : In) (hr : 0 < r) {τ τ' : Cusp k (Fin r)} (u : τ.Unitary) (u' : τ'.Unitary)
    (S : RankinSelbergTheory.SameInf τ τ') {y : CF k} (uy : y.f.Unitary) {g g'} (h : IsIsobaricArchimedeanGamma {cf τ hr} {y} g) (h' : IsIsobaricArchimedeanGamma {cf τ' hr} {y} g') :
    MeromorphicEq g g' := by
  obtain ⟨a, b, H, rfl⟩ := h
  obtain ⟨a', b', H', rfl⟩ := h'
  simp only [Multiset.map_singleton, Multiset.prod_singleton]
  obtain ⟨a₀, b₀, F⟩ := I.fe k _ _ τ y.f hr y.2 u uy
  have e1 := F τ y.f u uy (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have e2 := F τ' y.f u' uy S (RankinSelbergTheory.WhittakerModels.same_self _)
  exact (gammaFactor_ratio_unique I hr y.2 u uy (H _ (Multiset.mem_singleton_self _) _ (Multiset.mem_singleton_self _)) e1).trans
    (gammaFactor_ratio_unique I hr y.2 u' uy e2 (H' _ (Multiset.mem_singleton_self _) _ (Multiset.mem_singleton_self _)))
theorem const_of {f : ℂ → ℂ} {c c' : ℂ} (m : IsMeromorphicNowhereLocallyZero f) (e : MeromorphicEq (fun s => c * f s) fun s => c' * f s) : c = c' := by
  obtain ⟨s, h1, h2⟩ := (ev_cod.1 (m.ne.and e) 0).exists
  exact mul_right_cancel₀ h1 h2
end AutomorphicTensorProduct.Ar
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction Ar
theorem archimedean_jpss_data_exists_arch_factor_unique (I : In) : ArchimedeanCuspidalFamily := by
  intro _ k _ _ n r hr T l X Z σ uX uZ H μ hμ
  by_cases ne : ∃ τ gA gZ gX c, Tw T l τ ∧ IsIsobaricArchimedeanGamma {cf (σ τ) hr} (oneI k) gA ∧ IsIsobaricArchimedeanGamma Z {cfT τ} gZ ∧
      IsIsobaricArchimedeanGamma (twI μ X) {cf (σ τ) hr} gX ∧ MeromorphicEq gA fun s => c * gZ s
  · obtain ⟨τ₀, gA₀, gZ₀, gX₀, c₀, t₀, a₀, z₀, x₀, e₀⟩ := ne
    refine ⟨fun s => gX₀ s / c₀ ^ rank X, fun τ t gA gZ gX c a z x e => ?_⟩
    obtain ⟨w, tw⟩ := id t
    obtain ⟨w₀, tw₀⟩ := id t₀
    have sτ : RankinSelbergTheory.SameInf τ τ₀ := (I.twC k n T l τ w τ₀ w₀ tw tw₀).1
    have sσ := (H τ t).2 τ₀ t₀
    have uσ := (H τ t).1
    have uσ₀ := (H τ₀ t₀).1
    have eA : MeromorphicEq gA gA₀ := isobaricGammaFactor_left_eq_of_sameInf I hr uσ uσ₀ sσ unitary_cusp_hecke_one a a₀
    have eZ : MeromorphicEq gZ gZ₀ := isobaricGammaFactor_right_eq_of_sameInf I uZ (Nat.succ_pos _) tw.1 tw₀.1 sτ z z₀
    have eX : MeromorphicEq gX gX₀ := isobaricGammaFactor_right_eq_of_sameInf I (unit_tw (unitary_hecke_of_finite_order hμ) uX) hr uσ uσ₀ sσ x x₀
    have hc : c = c₀ := const_of (mer_of_gamI z) (e.symm.trans (eA.trans (e₀.trans
      ((MeromorphicEq.rfl (f := fun _ => c₀)).mul eZ.symm))))
    subst hc
    have c0 : c ≠ 0 := by
      rintro rfl
      obtain ⟨s, h1, h2⟩ := (ev_cod.1 ((mer_of_gamI a₀).ne.and e₀) 0).exists
      exact h1 (by simpa using h2)
    filter_upwards [eX] with s hs
    rw [hs]; field_simp
  · exact ⟨0, fun τ t gA gZ gX c a z x e => absurd ⟨τ, gA, gZ, gX, c, t, a, z, x, e⟩ ne⟩
theorem gammaFactor_twist_rank_two_eq_mul [Fact CharCusp] (I : In) {k : Fld} [NumberField k] [IsCMField k] {π : Cusp k (Fin 2)} {u₁ u₂ : ℂ} (uπ : π.Unitary)
    (mπ : RankinSelbergTheory.MaassInf π 0 u₁ u₂) (hu : |(u₁ - u₂).re| < 1) {μ : Hecke k} (hμ : Fin0 μ) {A : Isob k} (uA : Unit A)
    (rA : ∀ ρ ∈ A, 3 ≤ ρ.rk) {gA gX} (a : IsIsobaricArchimedeanGamma A (oneI k) gA) (x : IsIsobaricArchimedeanGamma (twI μ {cf π two_pos}) A gX) :
    MeromorphicEq gX fun s => gA (s + u₁) * gA (s + u₂) := by
  obtain ⟨a₁, b₁, H₁, rfl⟩ := a
  obtain ⟨a₂, b₂, H₂, rfl⟩ := x
  have e : twI μ {cf π two_pos} = {cf (π.tw μ) two_pos} := Multiset.map_singleton _ _
  rw [e] at H₂ ⊢
  simp only [oneI, Multiset.map_singleton, Multiset.prod_singleton]
  refine (MeromorphicEq.mprod A fun ρ hρ => ?_).trans (MeromorphicEq.of_eq fun s => Multiset.prod_map_mul)
  have G1 : RankinSelbergTheory.Gam ρ.f (π.tw μ) _ _ := gam_symm I two_pos ρ.2 (H₂ _ (Multiset.mem_singleton_self _) ρ hρ)
  have G2 : RankinSelbergTheory.Gam ρ.f (Hecke.one k).cusp _ _ := H₁ ρ hρ _ (Multiset.mem_singleton_self _)
  have M := I.mul2 k ρ.rk ρ.f (π.tw μ) (Hecke.one k).cusp 0 u₁ u₂ _ _ _ _ (rA ρ hρ) (uA ρ hρ)
    (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ μ (unitary_hecke_of_finite_order hμ) uπ) unitary_cusp_hecke_one (maass_tw hμ mπ) hu sgn_one G1 G2
  have n1 : ∀ᶠ s in codiscrete ℂ, b₁ ρ _ (s + u₁) ≠ 0 := cod_homeo (.addRight u₁) (gam_ne G2)
  have n2 : ∀ᶠ s in codiscrete ℂ, b₁ ρ _ (s + u₂) ≠ 0 := cod_homeo (.addRight u₂) (gam_ne G2)
  filter_upwards [gam_ne G1, n1, n2] with s h h1 h2
  rw [div_mul_div_comm, div_eq_div_iff h (mul_ne_zero h1 h2)]
  exact (M s).trans (mul_comm _ _)
theorem archb (I : In) : ArchimedeanMaassTypeFamily := by
  intro _ k _ _ n T l π u₁ u₂ Z A uπ mπ hu uZ H μ hμ
  by_cases ne : ∃ τ, Tw T l τ
  · obtain ⟨τ₀, t₀⟩ := ne
    obtain ⟨w₀, tw₀⟩ := id t₀
    obtain ⟨gZ₀, z₀⟩ := exists_isobaricGammaFactor I Z {cfT τ₀} uZ (unit_one' tw₀.1)
    refine ⟨fun s => gZ₀ (s + u₁) * gZ₀ (s + u₂), fun τ t gA gZ gX c a z x e => ?_⟩
    obtain ⟨w, tw⟩ := id t
    have eZ : MeromorphicEq gZ gZ₀ := isobaricGammaFactor_right_eq_of_sameInf I uZ (Nat.succ_pos _) tw.1 tw₀.1 (I.twC k n T l τ w τ₀ w₀ tw tw₀).1 z z₀
    have key := gammaFactor_twist_rank_two_eq_mul I uπ mπ hu hμ (H τ t).1 (H τ t).2 a x
    have f : MeromorphicEq gA fun s => c * gZ₀ s := e.trans ((MeromorphicEq.rfl (f := fun _ => c)).mul eZ)
    have r : rank {cf π two_pos} = 2 := by simp [rank]
    rw [r]
    exact key.trans (((f.shift u₁).mul (f.shift u₂)).trans (MeromorphicEq.of_eq fun s => by ring))
  · exact ⟨0, fun τ t => absurd ⟨τ, t⟩ ne⟩
theorem sameType_of (I : In) : TensorSameArchimedeanComponents := by
  intro k _ _ n r hn hr Z τ τ' σ σ' uZ uτ uτ' uσ uσ' S w w'
  have side : ∀ {τ : Cusp k (Fin n)} {σ : Cusp k (Fin r)}, τ.Unitary → σ.Unitary → IsWeakTensorProduct₂ Z {cf τ hn} {cf σ hr} →
      ∃ c : ℂ, c ≠ 0 ∧ ∀ (μ : Hecke k) g g', UH μ → IsIsobaricArchimedeanGamma (twI μ {cf σ hr}) (oneI k) g → IsIsobaricArchimedeanGamma (twI μ Z) {cf τ hn} g' →
        MeromorphicEq (fun s => c * g s) g' := fun {τ σ} u v e => by
    obtain ⟨c, F, c0, -, -, C⟩ := I.lemG k {cf σ hr} (oneI k) Z {cf τ hn} (unit_one' v) unit_one uZ (unit_one' u)
      (e.mono fun x h => by rw [isobaricSatake_one I, tens_one]; exact h)
    exact ⟨∏ v ∈ F, c v, Finset.prod_ne_zero_iff.2 fun v _ => c0 v, fun μ g g' hμ => C μ g g' hμ⟩
  obtain ⟨c, c0, C⟩ := side uτ uσ w
  obtain ⟨c', c0', C'⟩ := side uτ' uσ' w'
  refine I.h3 k r σ σ' hr uσ uσ' fun χ a b a' b' uχ G G' => ?_
  obtain ⟨μ, rfl⟩ := exists_hecke χ
  have uμ : UH μ := (Hecke.unitary_iff μ).1 uχ
  rw [← Hecke.one_cusp_twist] at G G'
  have H := gam_tw I hr one_pos μ G
  have H' := gam_tw I hr one_pos μ G'
  have tσ : ∀ x : Cusp k (Fin r), twI μ {cf x hr} = {cf (x.tw μ) hr} := fun x => Multiset.map_singleton _ _
  have g1 : IsIsobaricArchimedeanGamma (twI μ {cf σ hr}) (oneI k) fun s => a s / b s := by rw [tσ]; exact isobaricGammaFactor_singleton H
  have g2 : IsIsobaricArchimedeanGamma (twI μ {cf σ' hr}) (oneI k) fun s => a' s / b' s := by rw [tσ]; exact isobaricGammaFactor_singleton H'
  have uZ' := unit_tw uμ uZ
  obtain ⟨h, gh⟩ := exists_isobaricGammaFactor I (twI μ Z) {cf τ hn} uZ' (unit_one' uτ)
  obtain ⟨h', gh'⟩ := exists_isobaricGammaFactor I (twI μ Z) {cf τ' hn} uZ' (unit_one' uτ')
  have E := (C μ _ h uμ g1 gh).trans ((isobaricGammaFactor_right_eq_of_sameInf I uZ' hn uτ uτ' S gh gh').trans (C' μ _ h' uμ g2 gh').symm)
  refine ⟨c' / c, div_ne_zero c0' c0, fun s => ?_⟩
  have F : MeromorphicEq (fun s => a s * b' s) fun s => c' / c * a' s * b s := by
    filter_upwards [E, gam_ne H, gam_ne H'] with s h1 h2 h3
    field_simp at h1 ⊢
    linear_combination h1
  exact congrFun (F.eq_of_cont (H.1.mul H'.2.1).continuous
    (((differentiable_const _).mul H'.1).mul H.2.1).continuous) s
end AutomorphicTensorProduct
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]
theorem sph_ev' (I : In) (A : Isob k) : ∀ᶠ v in cofinite, SphI A v := by
  induction A using Multiset.induction_on with
  | empty => exact .of_forall fun v π m => by simp at m
  | cons π A ih =>
    rcases isEmpty_or_nonempty (Pl k) with e | ⟨⟨v⟩⟩
    · exact .of_forall fun v => e.elim v
    filter_upwards [ih, (I.glob k _ π.f v π.2).2.2.2.2.2.2.2.2.2.2.2.2] with v a b ρ m
    rcases Multiset.mem_cons.1 m with rfl | m
    exacts [b, a ρ m]
theorem dim_localComponentClass_pos (I : In) (π : CF k) (v : Pl k) : 0 < dm (localComponentClass π.f v) := by
  obtain ⟨-, -, -, d, -⟩ := I.glob k π.rk π.f v π.2; rw [d]; exact π.2
theorem generic_localClass' (I : In) (π : CF k) (v : Pl k) : IsGenericClass (ψv v) (localComponentClass π.f v) := (I.glob k π.rk π.f v π.2).2.2.2.2.1
theorem continuous_localHeckeChar (μ : Hecke k) (v : Pl k) : Continuous (lch μ v) := μ.loc_cont v
theorem isobaricSupport_twist (I : In) (μ : Hecke k) (A : Isob k) (v : Pl k) :
    isobaricSupport (twI μ A) v = (isobaricSupport A v).map (tw (lch μ v)) := by
  rw [isobaricSupport, isobaricSupport, twI, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun π _ => ?_
  obtain ⟨-, -, -, -, -, -, -, ht, -⟩ := I.glob k π.rk π.f v π.2
  show supp (localComponentClass (π.f.tw μ) v) = (supp (localComponentClass π.f v)).map (tw (lch μ v))
  rw [(ht μ).1, supp_tw (continuous_localHeckeChar μ v) (dim_localComponentClass_pos I π v)]
theorem sph_exp (I : In) (π : CF k) (v : Pl k) (hs : (π.f.loc v).Sph) (u : π.f.Unitary) :
    ∀ e ∈ supp (localComponentClass π.f v), ∃ z : ℂ, e = ch (nu _ z) ∧ |z.re| < 1 / 2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, sph, -⟩ := I.glob k π.rk π.f v π.2
  obtain ⟨-, Zs, hsat, hsupp⟩ := sph hs
  have hb := ((I.exp k π.rk π.f v π.2 u).1 hs).1
  intro e he
  rw [hsupp] at he; obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 he
  refine ⟨z, rfl, ?_⟩
  have h := hb _ (hsat ▸ Multiset.mem_map_of_mem _ hz)
  have q1 : 1 < SymplecticTransfer.qv v := LocalCoefficients.Loc.q1 (ptV k v)
  have q0 : 0 < SymplecticTransfer.qv v := SymplecticTransfer.residueCard_pos₃ v
  have h1 : ‖(SymplecticTransfer.qv v : ℂ) ^ (-z)‖ = SymplecticTransfer.qv v ^ (-z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
  have h2 : ‖((SymplecticTransfer.qv v : ℂ) ^ (-z))⁻¹‖ = SymplecticTransfer.qv v ^ (z.re) := by
    rw [norm_inv, h1, Real.rpow_neg q0.le, inv_inv]
  rw [h1, h2, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul q0.le, ← Real.rpow_mul q0.le] at h
  have a1 := (Real.rpow_lt_rpow_left_iff q1).1 (h.1.trans_eq (Real.rpow_one _).symm)
  have a2 := (Real.rpow_lt_rpow_left_iff q1).1 (h.2.trans_eq (Real.rpow_one _).symm)
  rw [abs_lt]; push_cast at a1 a2; constructor <;> linarith
theorem unit_tw (I : In) {μ : Hecke k} (hμ : Fin0 μ) {A : Isob k} (u : Unit A) : Unit (twI μ A) := by
  intro π m; obtain ⟨π', hπ', rfl⟩ := Multiset.mem_map.1 m
  exact ((I.glob k π'.rk π'.f (Classical.arbitrary _) π'.2).2.2.2.2.2.2.2.1 μ).2 (Ar.unitary_hecke_of_finite_order hμ) (u π' hπ')
theorem isobaricSupport_exponent_lt_half_of_spherical (I : In) {A : Isob k} {v : Pl k} (hs : SphI A v) (u : Unit A) :
    ∀ c ∈ isobaricSupport A v, ∃ z : ℂ, c = ch (nu _ z) ∧ |z.re| < 1 / 2 := by
  intro c m; obtain ⟨π, hπ, m⟩ := Multiset.mem_bind.1 m; exact sph_exp I π v (hs π hπ) (u π hπ) c m
theorem dm_eq_one_of_mem_supI_of_sphI (I : In) {A : Isob k} {v : Pl k} (hs : SphI A v) : ∀ c ∈ isobaricSupport A v, dm c = 1 := by
  intro c m; obtain ⟨z, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hs c m; exact dim_charClass (nu_cont z)
theorem card_eq_rk {x : Pt} {S : Multiset (Cl x)} (h : ∀ c ∈ S, dm c = 1) : Multiset.card S = rk S := by
  rw [rk, Multiset.map_congr rfl h]; simp
theorem rk_isobaricSupport_eq_rank (I : In) (A : Isob k) (v : Pl k) : rk (isobaricSupport A v) = rank A := by
  rw [isobaricSupport, rk, Multiset.map_bind, Multiset.sum_bind, rank]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => by rw [← rk, rk_supp (dim_localComponentClass_pos I π v)]; exact
    (I.glob k π.rk π.f v π.2).2.2.2.1)
theorem card_isobaricSupport_of_spherical (I : In) {A : Isob k} {v : Pl k} (hs : SphI A v) : Multiset.card (isobaricSupport A v) = rank A := by
  rw [card_eq_rk (dm_eq_one_of_mem_supI_of_sphI I hs), rk_isobaricSupport_eq_rank I]
theorem rk_tenL_eq_card_mul_rank (I : In) {X' Z : Isob k} {v : Pl k} (h : ∀ c ∈ isobaricSupport X' v, dm c = 1) :
    rk (localTensorMultiset X' Z v) = Multiset.card (isobaricSupport X' v) * rank Z := by
  rw [localTensorMultiset, rk, Multiset.map_bind, Multiset.sum_bind, ← smul_eq_mul, ← Multiset.sum_replicate,
    ← Multiset.map_const']
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun c m => ?_)
  have kc := cc_cont (x := ptV k v) (by rw [h c m]; exact one_pos : 0 < dm c)
  rw [← rk, rk_tw kc, isobaricLocalClasses, rk, Multiset.map_map]
  rw [rank]; exact congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => (I.glob k π.rk π.f v π.2).2.2.2.1)
theorem rk_bind_supp {x : Pt} {D : Multiset (Cl x)} (h : ∀ a ∈ D, 0 < dm a) : rk (D.bind supp) = rk D := by
  rw [rk, Multiset.map_bind, Multiset.sum_bind, rk]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun a m => by rw [← rk, rk_supp (h a m)])
def TwistedTensorDatum (X Z : Isob k) (μ : Hecke k) (v : Pl k) : Multiset (Cl (ptV k v)) :=
  if SphI Z v ∧ UnrS (isobaricSupport (twI μ X) v) then (localTensorMultiset (twI μ X) Z v).bind supp else localTensorMultiset (twI μ X) Z v
theorem dat_ex (I : In) {S : Finset (Pl k)} {X Z : Isob k} {μ : Hecke k} (hμ : Fin0 μ) (hX : Unit X) (hZ : Unit Z)
    (hsX : ∀ v ∉ S, SphI X v) : ∃ φ : CD S (rank X * rank Z), φ.D = TwistedTensorDatum X Z μ := by
  refine ⟨⟨TwistedTensorDatum X Z μ, fun v hv => ?_, ⟨1, ?_⟩⟩, rfl⟩
  · have hd : ∀ c ∈ isobaricSupport (twI μ X) v, dm c = 1 := by
      rw [isobaricSupport_twist I]; intro c m; obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 m
      rw [rank_class_twist (continuous_localHeckeChar μ v)]; exact dm_eq_one_of_mem_supI_of_sphI I (hsX v hv) c' hc'
    have rkT : rk (localTensorMultiset (twI μ X) Z v) = rank X * rank Z := by
      rw [rk_tenL_eq_card_mul_rank I hd, isobaricSupport_twist I, Multiset.card_map, card_isobaricSupport_of_spherical I (hsX v hv)]
    have gT := gn_tenL_isobaric I (twI μ X) Z v
    unfold TwistedTensorDatum; split_ifs
    · refine ⟨fun a m => ?_, by rw [rk_bind_supp fun a m => (gT a m).1, rkT]⟩
      have c := cuspidal_bind_support (fun a m => (gT a m).1) a m
      exact ⟨c.pos, c.gp (standardAddChar_good v)⟩
    · exact ⟨gT, rkT⟩
  · filter_upwards [sph_ev' I Z, sph_ev' I (twI μ X)] with v hZv hXv
    have hU : UnrS (isobaricSupport (twI μ X) v) := fun a m => exists_eq_ch_nu_of_mem_supI I hXv a m
    simp only [TwistedTensorDatum, if_pos (And.intro hZv hU)]
    intro a ha
    obtain ⟨d, hd, ha⟩ := Multiset.mem_bind.1 ha
    obtain ⟨c, hc, ζ, hζ, rfl⟩ := exists_eq_tw_of_mem_tenL hd
    obtain ⟨x, rfl, hx⟩ := isobaricSupport_exponent_lt_half_of_spherical I hXv (unit_tw I hμ hX) c hc
    rw [supp_tw (cc_cont (by rw [dim_charClass (nu_cont x)]; exact one_pos)) (dim_localComponentClass_pos I ζ v)] at ha
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨z, rfl, hz⟩ := sph_exp I ζ v (hZv ζ hζ) (hZ ζ hζ) e he
    refine ⟨x + z, ?_, tw_cc_ch_nu_eq_ch_nu_add x z⟩
    rw [Complex.add_re, abs_le]; rw [abs_lt] at hx hz; constructor <;> linarith
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section loc
variable {x : Pt}
theorem norm_unit_pos (u : x.Kˣ) : 0 < ‖(u : x.K)‖ := norm_pos_iff.2 u.ne_zero
theorem norm_nu (z : ℂ) (u : x.Kˣ) : ‖(nu x z u : ℂ)‖ = ‖(u : x.K)‖ ^ z.re := by
  rw [E.coe_normQuasicharacter, LocalCoefficients.Loc.norm_eq_qv_zpow_neg_od, qq, Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ _)]
  rw [← Real.rpow_intCast, ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ _).le]
  congr 1; simp [Complex.mul_re]; exact Or.inl rfl
theorem ex_tw {a : Cl x} {t r : ℝ} {χ : Chr x} (k : Continuous χ) (h0 : 0 < dm a) (e : Ex a t)
    (hχ : ∀ u, ‖(χ u : ℂ)‖ = ‖(u : x.K)‖ ^ r) : Ex (tw χ a) (t + r) := fun u => by
  rw [cc_tw k h0, rank_class_twist k, MonoidHom.mul_apply, Units.val_mul, norm_mul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
    norm_pow, hχ, e u, ← Real.rpow_natCast, ← Real.rpow_mul (norm_unit_pos u).le,
    ← Real.rpow_add (norm_unit_pos u)]
  congr 1; ring
end loc
variable {k : Fld} [NumberField k]
theorem norm_localHeckeChar_eq_one {μ : Hecke k} (hμ : Fin0 μ) (v : Pl k) (u : (ptV k v).Kˣ) : ‖(lch μ v u : ℂ)‖ = 1 := by
  exact (congrArg (fun w : ℂˣ => ‖(w : ℂ)‖) (AutomorphicRepresentationsGL.Hecke.loc_apply μ v u)).trans (Ar.unitary_hecke_of_finite_order hμ _)
theorem bd_supp (I : In) (hA : GenericClassSegments) (hG : UnitaryCuspSmallCentres) (ζ : CF k) (hζ : ζ.f.Unitary) (v : Pl k) {χ : Chr (ptV k v)}
    (kχ : Continuous χ) {r : ℝ} (hχ : ∀ u, ‖(χ u : ℂ)‖ = ‖(u : (ptV k v).K)‖ ^ r) :
    ∀ c ∈ (supp (localComponentClass ζ.f v)).map (tw χ), ∃ t : ℝ, |t| ≤ 1 / 2 + (ζ.rk : ℝ) / 2 + |r| ∧ Ex c t := by
  intro c hc
  obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.1 hc
  obtain ⟨M, hM, hSm⟩ := hG k ζ v hζ
  have G := standardAddChar_good v
  have hp := dim_localComponentClass_pos I ζ v
  have hs := ((hA _ _ _ G hp (generic_localClass' I ζ v)).2.1 M hM).1
  rw [hs] at hc'
  obtain ⟨p, hpM, hc'⟩ := Multiset.mem_bind.1 hc'
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hc'
  obtain ⟨cu, t0, ht0, ht0'⟩ := hSm p hpM
  have hi' : i ≤ p.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hj : (p.2 : ℝ) + 1 ≤ ζ.rk := by
    have e1 : rk (supp (localComponentClass ζ.f v)) = ζ.rk := by rw [rk_supp hp]; exact (I.glob k ζ.rk ζ.f v ζ.2).2.2.2.1
    rw [hs, rk, Multiset.map_bind, Multiset.sum_bind] at e1
    have e2 : (str p).map dm = Multiset.replicate (p.2 + 1) (dm p.1) := by
      rw [str, Multiset.map_map, Multiset.eq_replicate]
      refine ⟨by simp, fun b hb => ?_⟩
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hb
      exact rank_class_twist (nu_cont _) _
    have le1 : ((str p).map dm).sum ≤ ζ.rk := by
      rw [← e1]; exact Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun p => ((str p).map dm).sum) hpM)
    rw [e2, Multiset.sum_replicate, smul_eq_mul] at le1
    have := cu.pos
    exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ this) le1
  have e1 := ex_tw (nu_cont (((i : ℂ) - (p.2 : ℂ) / 2))) cu.pos ht0 (r := (i : ℝ) - p.2 / 2) fun u => by
    rw [norm_nu]; congr 1; simp
  have e2 := ex_tw kχ (by rw [rank_class_twist (nu_cont _)]; exact cu.pos) e1 hχ
  refine ⟨_, ?_, e2⟩
  have hi'' : (i : ℝ) ≤ p.2 := by exact_mod_cast hi'
  have hr := abs_nonneg r
  rw [abs_lt] at ht0'; rw [abs_le]
  constructor <;> [linarith [neg_abs_le r]; linarith [le_abs_self r]]
theorem rk_le_rank {Z : Isob k} {ζ : CF k} (h : ζ ∈ Z) : ζ.rk ≤ rank Z :=
  Multiset.le_sum_of_mem (Multiset.mem_map_of_mem CF.rk h)
theorem rank_ge_one {X : Isob k} (h : X ≠ 0) : 1 ≤ rank X := by
  obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero h
  exact le_trans π.2 (rk_le_rank hπ)
theorem exists_abs_le_ex_of_mem_tenL_twI (I : In) (hA : GenericClassSegments) (hG : UnitaryCuspSmallCentres) {X Z : Isob k} {μ : Hecke k} (hμ : Fin0 μ) (hX : Unit X)
    (hZ : Unit Z) {v : Pl k} (hsX : SphI X v) :
    ∀ d ∈ localTensorMultiset (twI μ X) Z v, ∀ c ∈ supp d, ∃ t : ℝ, |t| ≤ 1 + (rank Z : ℝ) / 2 ∧ Ex c t := by
  intro d hd c hc
  obtain ⟨c0, hc0, ζ, hζ, rfl⟩ := exists_eq_tw_of_mem_tenL hd
  rw [isobaricSupport_twist I] at hc0
  obtain ⟨c1, hc1, rfl⟩ := Multiset.mem_map.1 hc0
  obtain ⟨x, rfl, hx⟩ := isobaricSupport_exponent_lt_half_of_spherical I hsX hX c1 hc1
  have kμ := continuous_localHeckeChar μ v
  have kα : Continuous (lch μ v * nu (ptV k v) x : Chr (ptV k v)) := cont_mul kμ (nu_cont x)
  rw [twist_charClass, centralChar_charClass kα, supp_tw kα (dim_localComponentClass_pos I ζ v)] at hc
  obtain ⟨t, ht, e⟩ := bd_supp I hA hG ζ (hZ ζ hζ) v kα (r := x.re) (fun u => by
    rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, norm_localHeckeChar_eq_one hμ, norm_nu, one_mul]) c hc
  refine ⟨t, ht.trans ?_, e⟩
  have h1 : (ζ.rk : ℝ) ≤ rank Z := by exact_mod_cast rk_le_rank hζ
  rw [abs_lt] at hx; have := abs_le.2 ⟨hx.1.le, hx.2.le⟩; linarith
theorem dat_bd (I : In) (hA : GenericClassSegments) (hG : UnitaryCuspSmallCentres) {S : Finset (Pl k)} {X Z : Isob k} {μ : Hecke k} (hμ : Fin0 μ)
    (hX : Unit X) (hZ : Unit Z) (hX0 : X ≠ 0) (hsX : ∀ v ∉ S, SphI X v) {n : ℕ} (hr : rank X * rank Z ≤ n)
    (φ : CD S (rank X * rank Z)) (hφ : φ.D = TwistedTensorDatum X Z μ) : φ.Bd (n + 1) := by
  intro v hv a ha c hc
  have hZn : (rank Z : ℝ) ≤ n := by
    have := Nat.mul_le_mul_right (rank Z) (rank_ge_one hX0); rw [one_mul] at this; exact_mod_cast this.trans hr
  have key := exists_abs_le_ex_of_mem_tenL_twI I hA hG hμ hX hZ (hsX v hv)
  rw [hφ, TwistedTensorDatum] at ha
  split_ifs at ha
  · obtain ⟨d, hd, ha⟩ := Multiset.mem_bind.1 ha
    have cu := allCuspidal_support (gn_tenL_isobaric I _ Z v d hd).1 a ha
    rw [cu.supp, Multiset.mem_singleton] at hc; subst hc
    obtain ⟨t, ht, e⟩ := key d hd c ha
    exact ⟨t, by linarith, e⟩
  · obtain ⟨t, ht, e⟩ := key a ha c hc
    exact ⟨t, by linarith, e⟩
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]
def xc (μ : Hecke k) (v : Pl k) (c : Cl (ptV k v)) : Chr (ptV k v) := lch μ v * cc c
theorem continuous_support_character (I : In) {X : Isob k} {μ : Hecke k} {v : Pl k} {c} (h : c ∈ isobaricSupport X v) : Continuous (xc μ v c) :=
  cont_mul (continuous_localHeckeChar μ v) (cc_cont (cuspidal_of_mem_isobaric_support I h).pos)
theorem cc_tw_sph (I : In) {X : Isob k} {μ : Hecke k} {v : Pl k} (hs : SphI X v) {c} (h : c ∈ isobaricSupport X v) :
    tw (lch μ v) c = ch (xc μ v c) ∧ cc (tw (lch μ v) c) = xc μ v c := by
  obtain ⟨z, rfl⟩ := exists_eq_ch_nu_of_mem_supI I hs c h
  have e : xc μ v (ch (nu _ z)) = lch μ v * nu _ z := by rw [xc, centralChar_charClass (nu_cont z)]
  rw [e, twist_charClass]
  exact ⟨rfl, centralChar_charClass (cont_mul (continuous_localHeckeChar μ v) (nu_cont z))⟩
theorem tenL_twI_eq_bind_supI (I : In) {X Z : Isob k} {μ : Hecke k} {v : Pl k} (hs : SphI X v) :
    localTensorMultiset (twI μ X) Z v = (isobaricSupport X v).bind fun c => (isobaricLocalClasses Z v).map (tw (xc μ v c)) := by
  rw [localTensorMultiset, isobaricSupport_twist I, Multiset.bind_map]
  exact Multiset.bind_congr fun c m => by rw [(cc_tw_sph I hs m).2]
theorem lp_supp (I : In) (hC : IrreducibleProductProperties) (ζ : CF k) (v : Pl k) (hs : (ζ.f.loc v).Sph) {χ : Chr (ptV k v)}
    (kχ : Continuous χ) {b : Cl (ptV k v)} (hb : 0 < dm b) (gb : IsGenericClass (ψv v) b) :
    InverseLocalLPolynomial (ψv v) (tw χ (localComponentClass ζ.f v)) b = ((supp (tw χ (localComponentClass ζ.f v))).map fun e => InverseLocalLPolynomial (ψv v) e b).prod := by
  obtain ⟨gd, ge, G, dπ, gπ, -⟩ := I.glob k ζ.rk ζ.f v ζ.2
  have hp : 0 < dm (localComponentClass ζ.f v) := dπ.symm ▸ ζ.2
  have cu : AllCuspidal (supp (localComponentClass ζ.f v)) := allCuspidal_support hp
  have gs : AllClassesGenericPosDim (ψv v) (supp (localComponentClass ζ.f v)) := fun c m => ⟨(cu c m).pos, (cu c m).gp G⟩
  have irr : BaseChangeAndInduction.IrrM (ψv v) (supp (localComponentClass ζ.f v)) :=
    (hC _ _ 0 G (by simp [AllClassesGenericPosDim])).2.2.2.2 ζ.rk (ζ.f.loc v) ζ.2 gd ge hs
  have irr3 := (hC _ _ _ G gs).2.2.1 irr χ kχ
  have e3 : ((supp (localComponentClass ζ.f v)).map (tw χ)).bind supp = supp (tw χ (localComponentClass ζ.f v)) := by
    rw [supp_tw kχ hp]; exact bind_support_of_cuspidal (cu.tw kχ)
  rw [(hC _ _ _ G (gn_map_tw kχ gs)).1 irr3 _ _ ((rank_class_twist kχ _).symm ▸ hp) (gπ.tw kχ) e3.symm hb gb, lPolynomialMultiset_singleton_right, supp_tw kχ hp]
theorem dim_trivialChar_pos (v : Pl k) : 0 < dm (ch (1 : Chr (ptV k v))) := by
  rw [dim_charClass (by exact continuous_const)]; exact one_pos
theorem trivial_character_generic (v : Pl k) : IsGenericClass (ψv v) (ch (1 : Chr (ptV k v))) := (cuspidal_charClass (by exact continuous_const)).gp (standardAddChar_good v)
theorem prod_Lp_eq_prod_supI_prod_locI (I : In) (hC : IrreducibleProductProperties) {X Z A : Isob k} {τ : CF k} {μ : Hecke k} {v : Pl k}
    (hsX : SphI X v) (hE : Exact1 A Z τ v) :
    ((twI μ X).map fun π => (A.map fun ρ => InverseLocalLPolynomial (ψv v) (localComponentClass π.f v) (localComponentClass ρ.f v)).prod).prod =
      ((isobaricSupport X v).map fun c => ((isobaricLocalClasses Z v).map fun a => InverseLocalLPolynomial (ψv v) (tw (xc μ v c) a) (localComponentClass τ.f v)).prod).prod := by
  have step : ∀ c ∈ isobaricSupport X v, (A.map fun ρ => InverseLocalLPolynomial (ψv v) (tw (xc μ v c) (localComponentClass ρ.f v)) (ch 1)).prod =
      ((isobaricLocalClasses Z v).map fun a => InverseLocalLPolynomial (ψv v) (tw (xc μ v c) a) (localComponentClass τ.f v)).prod := fun c m => by
    have := hE (xc μ v c) (continuous_support_character I m)
    rw [lPolynomialMultiset_singleton_right, lPolynomialMultiset_singleton_right, Multiset.map_map, Multiset.map_map] at this
    simpa [isobaricLocalClasses, Multiset.map_map] using this
  rw [Multiset.map_congr rfl fun c m => (step c m).symm, isobaricSupport, Multiset.map_bind, Multiset.prod_bind, twI, Multiset.map_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun π m => ?_)
  simp only [Function.comp_apply]
  obtain ⟨-, -, -, -, -, -, -, ht, -⟩ := I.glob k π.rk π.f v π.2
  show (A.map fun ρ => InverseLocalLPolynomial (ψv v) (localComponentClass (π.f.tw μ) v) (localComponentClass ρ.f v)).prod = _
  rw [(ht μ).1, Multiset.map_congr rfl fun ρ _ => lp_sph I hC π ρ v (hsX π m) (continuous_localHeckeChar μ v),
    Multiset.prod_map_prod_map]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun c mc => ?_)
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun ρ _ => ?_)
  rw [tw_tw, xc]
theorem loc_lp' (I : In) (hC : IrreducibleProductProperties) {X Z A : Isob k} {τ : CF k} {μ : Hecke k} {v : Pl k} (hX : Unit X)
    (hsX : SphI X v) (hE : Exact1 A Z τ v) :
    ((TwistedTensorDatum X Z μ v).map fun a => InverseLocalLPolynomial (ψv v) (localComponentClass τ.f v) a).prod =
      ((twI μ X).map fun π => (A.map fun ρ => InverseLocalLPolynomial (ψv v) (localComponentClass π.f v) (localComponentClass ρ.f v)).prod).prod := by
  have G := standardAddChar_good v
  obtain ⟨-, -, -, dτ, gτ, -⟩ := I.glob k τ.rk τ.f v τ.2
  have hτ : 0 < dm (localComponentClass τ.f v) := dτ.symm ▸ τ.2
  rw [prod_Lp_eq_prod_supI_prod_locI I hC hsX hE]
  have gZ := gn_locI_isobaric I Z v
  have sw : ∀ c ∈ isobaricSupport X v, ∀ a ∈ isobaricLocalClasses Z v, InverseLocalLPolynomial (ψv v) (localComponentClass τ.f v) (tw (xc μ v c) a) = InverseLocalLPolynomial (ψv v) (tw (xc μ v c) a) (localComponentClass τ.f v) :=
    fun c m a ma => lp_symm G hτ ((rank_class_twist (continuous_support_character I m) a).symm ▸ (gZ a ma).1) gτ ((gZ a ma).2.tw (continuous_support_character I m))
  unfold TwistedTensorDatum; split_ifs with h
  · rw [tenL_twI_eq_bind_supI I hsX, Multiset.bind_assoc, Multiset.map_bind, Multiset.prod_bind]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun c m => ?_)
    rw [Multiset.bind_map, Multiset.map_bind, Multiset.prod_bind]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun a ma => ?_)
    obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.1 ma
    have kχ := continuous_support_character (μ := μ) I m
    rw [lp_supp I hC ζ v (h.1 ζ hζ) kχ hτ gτ]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun e me => ?_)
    have ce : Cu e := by
      rw [supp_tw kχ (gZ _ ma).1] at me
      exact (allCuspidal_support (gZ _ ma).1).tw kχ e me
    exact lp_symm G hτ ce.pos gτ (ce.gp G)
  · rw [tenL_twI_eq_bind_supI I hsX, Multiset.map_bind, Multiset.prod_bind]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun c m => ?_)
    rw [Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun a ma => sw c m a ma)
end AutomorphicTensorProduct.TensorLocalData
end
end
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.Sl
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction Ar DirichletSeriesPositivity AutomorphicRepresentationsGL.Loc
variable {k : Fld} [NumberField k] {n : ℕ}
theorem isGK_map_mulFn₂ {χ' : Fin n → ℂ → ℂ} {P : Submodule ℂ (GL (Fin n) ℂ → ℂ)} (c : GL (Fin n) ℂ →* ℂ) (sc : SmoothG c)
    (g : IsGK P) (le : P.map (mulFn c) ≤ Submodule.span ℂ (principalSeriesKFinite χ')) : IsGK (P.map (mulFn c)) := by
  rintro _ ⟨y, hy, rfl⟩
  have m := isGK_span_prin _ (le ⟨y, hy, rfl⟩)
  refine ⟨m.1, m.2.1, fun κ hκ => ⟨c κ • SymplecticTransfer.rt κ y, P.smul_mem _ ((g y hy).2.2.1 κ hκ), ?_⟩, fun X =>
    ⟨lD X c 1 • y + lD X y, P.add_mem (P.smul_mem _ hy) ((g y hy).2.2.2 X), ?_⟩⟩
  · funext x; simp [mulFn, SymplecticTransfer.rt]; ring
  · have d := hasDerivAt_lD_of_smoothG sc X 1
    simp only [one_mul] at d
    refine funext fun x => (lD_eq_of_hasDerivAt ?_).symm
    show HasDerivAt (fun t => c (x * matrixExpGL X t) * y (x * matrixExpGL X t)) _ 0
    simp only [map_mul]
    refine ((d.const_mul (c x)).mul (hasDerivAt_lD_of_smoothG (g y hy).1 X x)).congr_deriv ?_
    simp [expG_zero, mulFn]; ring
theorem abs_det_complexPlace_cpow (w : CP k) (z : ℂ) (g : GL (Fin n) ℂ) : (abI (adelicDet (jC w g)) : ℂ) ^ z = chC 0 z g.val.det := by
  rw [adelicDet_complexEmbedding, show abI (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) (GeneralLinearGroup.det g)))) = ‖g.val.det‖ ^ 2 by
    simp [ideleNorm_eq_prod, adelicDet, jC, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite]]
  rw [chC, zpow_zero, one_mul, Complex.ofReal_pow, ← Complex.cpow_natCast,
    ← Complex.cpow_mul _ (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos])
      (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos.le])]
  rfl
theorem empty_case [IsTotallyComplex k] : IsEmpty (RP k) :=
  ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))⟩
theorem maass_abs [IsTotallyComplex k] {π : Cusp k (Fin 2)} {u₁ u₂ : ℂ} (z : ℂ) (h : RankinSelbergTheory.MaassInf π 0 u₁ u₂) :
    RankinSelbergTheory.MaassInf (π.twAbs z) 0 (u₁ + z) (u₂ + z) := by
  refine ⟨fun w => empty_case.elim w, fun w => ?_⟩
  obtain ⟨P, l, g, m⟩ := h.2 w
  have le : P.map (mulFn (charCompDet (complexCharHom 0 z))) ≤ Submodule.span ℂ (principalSeriesKFinite fun i => chC 0 (![u₁ + z, u₂ + z] i)) := by
    rintro _ ⟨y, hy, rfl⟩
    refine span_map (mulFn _) (fun f hf => mem_prin_congr (fun i x hx => ?_) (cdet_mul_mem_prin (contDiffOn_complexCharHom 0 z) hf)) y (l hy)
    refine (chC_mul _ _ _ _ hx).trans ?_
    fin_cases i <;> simp [add_comm]
  have hc : ∀ g : GL (Fin 2) ℂ, charCompDet (complexCharHom 0 z) g * charCompDet (complexCharHom (-0) (-z)) g = 1 := fun g =>
    (chC_mul _ _ _ _ g.det_ne_zero).trans (by simp [chC])
  have G := isGK_map_mulFn₂ _ (smoothG_cdet (contDiffOn_complexCharHom 0 z)) g le
  refine ⟨_, le, G, maps_mul (charCompDet (complexCharHom 0 z)) (charCompDet (complexCharHom (-0) (-z))) hc (smoothG_cdet (contDiffOn_complexCharHom _ _)) (smoothG_cdet (contDiffOn_complexCharHom _ _))
    ((Units.coeHom ℂ).comp ((Hecke.abs k z).χ.comp Loc.adelicDetHom₂)) (fun g => abs_det_complexPlace_cpow w z g) (fun φ h => ?_) (fun f hf => (G f hf).1) ?_
    (fun f hf => ⟨f, hf, rfl⟩) m⟩
  · rw [Cusp.twAbs_eq, Cusp.tw_val]; exact ⟨φ, h, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    refine (congrArg (· ∈ P) (funext fun x => ?_)).mpr hy
    show charCompDet _ x * (charCompDet _ x * y x) = y x
    rw [← mul_assoc, mul_comm (charCompDet _ x), hc, one_mul]
theorem sph_abs {π : Cusp k (Fin n)} (z : ℂ) {v} (h : (π.loc v).Sph) : ((π.twAbs z).loc v).Sph := by
  obtain ⟨e, he⟩ := (LocalCoefficients.locF_holds k n (π.twAbs z) v).2.2.1 _ ((LocalCoefficients.locF_holds k n π v).2.2.2.2.1 z)
  obtain ⟨y, a, b⟩ := h
  refine ⟨e y, fun z => a (e.injective (z.trans e.map_zero.symm)), fun κ hκ => (he κ y).symm.trans (congrArg e ?_)⟩
  show ((‖κ.val.det‖ : ℂ) ^ z • (π.loc v).π κ) y = y
  rw [SymplecticTransfer.norm_det_integralGLSubgroup hκ]; simpa using b κ hκ
theorem pole_int (m : ℤ) : pole m = if m ≤ 0 then 1 else 0 := by
  refine if_congr ⟨?_, fun h => ⟨(-m).toNat, ?_⟩⟩ rfl rfl
  · rintro ⟨j, e⟩
    have : m = -j := by exact_mod_cast e
    omega
  · have : ((-m).toNat : ℤ) = -m := by omega
    rw [← Int.cast_natCast, this]; simp
theorem pole_non {t : ℂ} (h : ∀ m : ℤ, t ≠ m) (m : ℤ) : pole (t + m) = 0 ∧ pole (m - t) = 0 :=
  ⟨if_neg fun ⟨j, e⟩ => h (-j - m) (by push_cast; linear_combination e),
    if_neg fun ⟨j, e⟩ => h (j + m) (by push_cast; linear_combination -e)⟩
def complexGammaRatioOrder (t : ℂ) (x : ℤ × ℂ) : ℤ := pole (t + BaseChangeAndInduction.Ar.yv x) - pole (1 - t - x.2 + (x.1.natAbs : ℂ) / 2)
theorem complexGammaRatioOrder_of_int {x : ℤ × ℂ} {p q : ℤ} (hp : x.2 + (x.1 : ℂ) / 2 = p) (hq : x.2 - (x.1 : ℂ) / 2 = q) :
    complexGammaRatioOrder 0 x = pole p + pole q - 1 ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) → complexGammaRatioOrder t x = 0 := by
  have e : x.1 = p - q := by
    have : (x.1 : ℂ) = p - q := by linear_combination hp - hq
    exact_mod_cast this
  have key : ∃ a b : ℤ, BaseChangeAndInduction.Ar.yv x = a ∧ x.2 - (x.1.natAbs : ℂ) / 2 = b ∧ b ≤ a ∧ (a = p ∧ b = q ∨ a = q ∧ b = p) := by
    rcases le_total 0 x.1 with h | h
    · have : (x.1.natAbs : ℂ) = x.1 := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
      exact ⟨p, q, by rw [BaseChangeAndInduction.Ar.yv, this, hp], by rw [this, hq], by omega, .inl ⟨rfl, rfl⟩⟩
    · have : (x.1.natAbs : ℂ) = -x.1 := by rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h]; simp
      exact ⟨q, p, by rw [BaseChangeAndInduction.Ar.yv, this, ← hq]; ring, by rw [this, ← hp]; ring, by omega, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨a, b, ha, hb, le, o⟩ := key
  have f : ∀ t, complexGammaRatioOrder t x = pole (t + a) - pole (((1 - b : ℤ) : ℂ) - t) := fun t => by
    rw [complexGammaRatioOrder, ha]; congr 2; push_cast; linear_combination -hb
  refine ⟨?_, fun t h => by rw [f, (pole_non h _).1, (pole_non h _).2]; rfl⟩
  rw [f, zero_add, sub_zero]
  simp only [pole_int]
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega
theorem sum_pole (n s s' : ℕ) : 2 * (n : ℤ) + 1 < ∑ i : Fin (2 * n + 1), pole ((-(s * ((n : ℤ) - i)) : ℤ) : ℂ) +
    ∑ i : Fin (2 * n + 1), pole ((-(s' * ((n : ℤ) - i)) : ℤ) : ℂ) := by
  rw [← Equiv.sum_comp Fin.revPerm fun i : Fin (2 * n + 1) => pole ((-(s' * ((n : ℤ) - i)) : ℤ) : ℂ), ← Finset.sum_add_distrib]
  have : 2 * (n : ℤ) + 1 = ∑ _i : Fin (2 * n + 1), (1 : ℤ) := by simp
  rw [this]
  have r : ∀ i : Fin (2 * n + 1), (n : ℤ) - (Fin.revPerm i : Fin _) = -((n : ℤ) - i) := fun i => by
    have := i.2
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨n, by omega⟩, Finset.mem_univ _, ?_⟩
  · rw [r, pole_int, pole_int]
    rcases le_total 0 ((n : ℤ) - i) with h | h
    · rw [if_pos (by nlinarith [Nat.cast_nonneg (α := ℤ) s])]; split_ifs <;> omega
    · rw [if_pos (t := (1 : ℤ)) (c := -((s' : ℤ) * -((n : ℤ) - i)) ≤ 0) (by nlinarith [Nat.cast_nonneg (α := ℤ) s'])]
      split_ifs <;> omega
  · rw [r, pole_int, pole_int]; simp
variable [IsCMField k]
theorem sum_oc_parC_pos_and_eq_zero {τ : Cusp k (Fin (2 * n + 1))} {l : ArithProgressionWeights k} (hw : τ.Wt (l.a n)) (hc : ∀ φ, l.c φ = 0) (w : CP k) :
    0 < ((τ.parC w).map (complexGammaRatioOrder 0)).sum ∧ ∀ t : ℂ, (∀ m : ℤ, t ≠ m) → ((τ.parC w).map (complexGammaRatioOrder t)).sum = 0 := by
  have val : ∀ φ, τ.inf φ = Finset.univ.val.map fun i : Fin (2 * n + 1) => ((-(l.st φ * ((n : ℤ) - i)) : ℤ) : ℂ) := fun φ => by
    rw [(hw φ).2]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [ArithProgressionWeights.a, hc, rhoB]; push_cast; ring
  have nr : ¬ w.1.IsReal := InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have e1 : τ.inf w.1.embedding = pz (τ.parC w) := by
    simp only [Cusp.inf, InfinitePlace.mk_embedding, nr, dif_neg, not_false_iff, if_true]
  have e2 : τ.inf (ComplexEmbedding.conjugate w.1.embedding) = antiholomorphicExponents (τ.parC w) := by
    have ne : ComplexEmbedding.conjugate w.1.embedding ≠ w.1.embedding := fun e =>
      nr (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e))
    simp only [Cusp.inf, InfinitePlace.mk_conjugate_eq, InfinitePlace.mk_embedding, nr, dif_neg, not_false_iff, ne, if_false]
  rw [val] at e1 e2
  have H : ∀ x ∈ τ.parC w, complexGammaRatioOrder 0 x = pole (x.2 + (x.1 : ℂ) / 2) + pole (x.2 - (x.1 : ℂ) / 2) - 1 ∧
      ∀ t : ℂ, (∀ m : ℤ, t ≠ m) → complexGammaRatioOrder t x = 0 := fun x m => by
    have m1 : x.2 + (x.1 : ℂ) / 2 ∈ pz (τ.parC w) := Multiset.mem_map_of_mem _ m
    have m2 : x.2 - (x.1 : ℂ) / 2 ∈ antiholomorphicExponents (τ.parC w) := Multiset.mem_map_of_mem _ m
    rw [← e1] at m1
    rw [← e2] at m2
    obtain ⟨i, -, a⟩ := Multiset.mem_map.1 m1
    obtain ⟨j, -, b⟩ := Multiset.mem_map.1 m2
    have := complexGammaRatioOrder_of_int a.symm b.symm
    rwa [a, b] at this
  refine ⟨?_, fun t h => Multiset.sum_eq_zero (Multiset.forall_mem_map_iff.2 fun x m => (H x m).2 t h)⟩
  have s1 := congrArg (fun M : Multiset ℂ => (M.map pole).sum) e1
  have s2 := congrArg (fun M : Multiset ℂ => (M.map pole).sum) e2
  have cd := congrArg Multiset.card e1
  simp only [pz, antiholomorphicExponents, Multiset.map_map, Function.comp_def, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin] at s1 s2 cd
  have := sum_pole n (l.st w.1.embedding) (l.st (ComplexEmbedding.conjugate w.1.embedding))
  rw [Multiset.map_congr rfl fun x m => (H x m).1, Multiset.sum_map_sub, Multiset.sum_map_add, ← s1, ← s2]
  simp only [Finset.sum] at this
  simp only [Multiset.map_const', Multiset.sum_replicate, ← cd, nsmul_eq_mul, mul_one]
  push_cast at this ⊢
  omega
theorem hasOrd_of {f : ℂ → ℂ} (h : IsMeromorphicNowhereLocallyZero f) (t : ℂ) : ∃ m, HasOrd f t m :=
  let ⟨m, e⟩ := WithTop.ne_top_iff_exists.1 (h.2 t); ⟨m, h.at t, e.symm⟩
theorem ord_tau [Fact CharCusp] (I : In) {τ : Cusp k (Fin n)} (hn : 0 < n) (u : τ.Unitary) {χ : Hecke k} (hχ : Fin0 χ)
    {a b} (G : RankinSelbergTheory.Gam (τ.tw χ) (Hecke.one k).cusp a b) (t : ℂ) :
    HasOrd (fun s => a s / b s) t (∑ w, ((τ.parC w).map (complexGammaRatioOrder t)).sum) := by
  choose A _ hA hM using fun w => (((LocalHarmonicAnalysis.locAll.2.1 k n τ).2 w).1 _).2 rfl
  have := empty_case (k := k)
  obtain ⟨c, c0, E⟩ := I.gj0 k n (τ.tw χ) _ 0 0 (fun w i => (A w i).1) (fun w i => (A w i).2) _ _ _ _ a b hn
    (BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ (unitary_hecke_of_finite_order hχ) u) unitary_cusp_hecke_one ⟨fun w => isEmptyElim w, fun w =>
      ⟨_, le_rfl, isGK_span_prin, maps_tw hχ (finitePart_det_complexPlace_eq_one w) (hM w)⟩⟩ sgn_one G
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Pi.zero_apply, add_zero] at E
  obtain ⟨z, hz⟩ := Function.ne_iff.1 G.2.2.1
  obtain ⟨z', hz'⟩ := Function.ne_iff.1 G.2.2.2.1
  obtain ⟨ma, oa⟩ := hasOrd_of (isMeromorphicNowhereLocallyZero_of_entire G.1 hz) t
  obtain ⟨mb, ob⟩ := hasOrd_of (isMeromorphicNowhereLocallyZero_of_entire G.2.1 hz') t
  have o1 := oa.mul (HasOrd.prod Finset.univ.val _ _ t fun w : CP k => HasOrd.prod Finset.univ.val _ _ t fun i =>
    BaseChangeAndInduction.Ar.hasOrd_invGammaComplex_one_sub (A w i).1 (A w i).2 t)
  have o2 := ((hasOrd_zero (f := fun _ => c) analyticAt_const c0).mul ob).mul (HasOrd.prod Finset.univ.val _ _ t
    fun w : CP k => HasOrd.prod Finset.univ.val _ _ t fun i => BaseChangeAndInduction.Ar.hasOrd_invGammaComplex_add (A w i).1 (A w i).2 t)
  have e := WithTop.coe_injective (o1.2.symm.trans ((congrArg (meromorphicOrderAt · t) (funext E)).trans o2.2))
  convert oa.div ob using 1
  simp only [hA, Multiset.map_map, Function.comp_def, complexGammaRatioOrder, Multiset.sum_map_sub, Finset.sum_sub_distrib]
  simp only [Finset.sum, Prod.mk.eta] at e ⊢
  omega
end AutomorphicTensorProduct.Sl
end
end
