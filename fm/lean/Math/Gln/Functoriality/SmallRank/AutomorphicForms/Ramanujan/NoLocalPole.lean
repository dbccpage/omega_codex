import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.FactorsAtCentre
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.EulerProduct
import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.ReferenceTwist
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.SeparationOfVariables
import Gln.Functoriality.SmallRank.LFunctions.Asai.IdeleInclusion
import Gln.Functoriality.SmallRank.LFunctions.Asai.FiniteAdeles
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.HeckeCharacterRestriction
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.GammaFactorProducts
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.EnlargingTypes
import Gln.Functoriality.SmallRank.LFunctions.Asai.ClosedSubgroupCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CentralCharacter
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AsaiFactors
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.TemperedSphericalNoPole
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.G BaseChangeAndInduction.CuspFormLocalComponents₂ AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k] {n m : ℕ} {v : AutomorphicTensorProduct.Pl k}
theorem ex_nu {x : Pt} {a : Cl x} {t : ℝ} (h : 0 < dm a) (e : Ex a t) (z : ℂ) : Ex (tw (nu x z) a) (t + z.re) := fun u => by
  have hu : 0 < ‖(u : x.K)‖ := norm_pos_iff.2 u.ne_zero
  rw [cc_tw (nu_cont _) h, rank_class_twist (nu_cont _)]
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow]
  rw [e u, norm_nu, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, ← Real.rpow_add hu]
  congr 1; ring
theorem exponent_zero_theta_class {x : Pt} {a : Cl x} (h : 0 < dm a) (e : Ex a 0) : Ex (mirrorClass a) 0 := fun u => by
  rw [centralCharacter_classDual h, rank_classDual]
  simp only [mul_zero, Real.rpow_zero, MonoidHom.inv_apply, Units.val_inv_eq_inv_val, norm_inv]
  rw [e u]; simp
theorem supp_sph (I : In) {π : Cusp k (Fin n)} (hn : 0 < n) (u : π.Unitary) {χ : Hecke k} (hχ : UH χ) (sp : (π.loc v).Sph) :
    ∀ c ∈ supp (localComponentClass (π.tw χ) v), Cu c ∧ dm c = 1 ∧ ∃ t : ℝ, Ex c t ∧ |t| < 1 / 2 := fun c hc => by
  obtain ⟨-, -, -, d0, -, -, -, -, -, hs, -⟩ := I.glob k n π v hn
  obtain ⟨-, Z, hZ, hp⟩ := hs sp
  have cχ : Continuous (lch χ v) := χ.loc_cont v
  rw [BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist, supp_tw cχ (by rw [d0]; exact hn), hp] at hc
  obtain ⟨_, hb, rfl⟩ := Multiset.mem_map.1 hc
  obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hb
  have m : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z) ∈ sat (π.loc v) := by
    rw [hZ]; exact Multiset.mem_map_of_mem (fun z => ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z)) hz
  obtain ⟨h1, h2⟩ := (I.exp k n π v hn u).1 sp |>.1 _ m
  have q1 := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 : 0 < SymplecticTransfer.qv v := by linarith
  have nq : ‖((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-z)‖ = SymplecticTransfer.qv v ^ (-z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos q0]; simp
  have b1 : (SymplecticTransfer.qv v ^ (-z.re)) ^ 2 < SymplecticTransfer.qv v := nq ▸ h1
  have b2 : (SymplecticTransfer.qv v ^ z.re) ^ 2 < SymplecticTransfer.qv v := by
    rw [norm_inv, nq, ← Real.rpow_neg q0.le, neg_neg] at h2; exact h2
  have r : ∀ y : ℝ, (SymplecticTransfer.qv v ^ y) ^ 2 < SymplecticTransfer.qv v → y < 1 / 2 := fun y h => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul q0.le] at h
    have := (Real.rpow_lt_rpow_left_iff q1).1 (h.trans_eq (Real.rpow_one _).symm)
    push_cast at this; linarith
  have tc : Continuous (nu (ptV k v) z) := nu_cont z
  have e : tw (lch χ v) (ch (nu _ z)) = ch (lch χ v * nu _ z) := twist_charClass ..
  rw [e]
  have c' : Continuous (lch χ v * nu (ptV k v) z) := cχ.mul tc
  refine ⟨cuspidal_charClass c', dim_charClass c', z.re, fun w => ?_, abs_lt.2 ⟨by linarith [r _ b1], r _ b2⟩⟩
  rw [centralChar_charClass c', dim_charClass c']
  have : ‖(lch χ v w : ℂ)‖ = 1 := (congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) (Hecke.loc_apply χ v w)).trans (hχ _)
  simp only [MonoidHom.mul_apply, Units.val_mul, norm_mul, this, one_mul, norm_nu]
  simp
theorem evq_ne_zero_of_half_le_re (I : In) {π : Cusp k (Fin n)} {τ : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) {χ : Hecke k}
    (hχ : UH χ) (sp : (π.loc v).Sph) (T : TensorProductLocalParameters.TpF (AutomorphicTensorProduct.cf τ hm) v) {P Pd ε}
    (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (τ.loc v) ((π.tw χ).loc v) (ψv v) P Pd ε) {s : ℂ} (hs : 1 / 2 ≤ s.re) : evq v P s ≠ 0 := by
  obtain ⟨g', gn', G, d', p', -⟩ := I.glob k m τ v hm
  obtain ⟨g, gn, -, d, p, -⟩ := I.glob k n (π.tw χ) v hn
  obtain ⟨M', sM', tM'⟩ := T
  have pos : 0 < dm (localComponentClass (π.tw χ) v) := by rw [d]; exact hn
  have pos' : 0 < dm (localComponentClass τ v) := by rw [d']; exact hm
  have A := supp_sph I hn u hχ sp
  set M : Multiset (Cl (ptV k v) × ℕ) := (supp (localComponentClass (π.tw χ) v)).map fun c => (c, 0) with hM
  have sM : IsUnlinkedSegmentProduct (localComponentClass (π.tw χ) v) M := (AutomorphicTensorProduct.segment_first_statement_holds _ _ _ G pos p).2.2.1 M (fun q hq => by
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨c1, -, t, e, ht⟩ := A c hc
    exact ⟨c1, t, e, ht⟩) (by
    have e : ∀ c : Cl (ptV k v), str (c, 0) = {c} := fun c => by
      simp [str, Finset.range_one, BaseChangeAndInduction.nu_zero, tw_one]
    rw [hM, Multiset.bind_map]
    simp only [e]
    rw [show (fun a => ({a} : Multiset (Cl (ptV k v)))) = fun a => {id a} from rfl, Multiset.bind_singleton, Multiset.map_id])
  have rm := AutomorphicTensorProduct.segment_pole_count_holds _ _ _ _ M M' G pos pos' p p' sM sM' s
  have z0 : (InverseLocalLPolynomial (ψv v) (localComponentClass (π.tw χ) v) (localComponentClass τ v)).rootMultiplicity ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = 0 := by
    refine rm.trans ?_
    refine Multiset.sum_eq_zero fun a ha => ?_
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 ha
    refine Multiset.sum_eq_zero fun b hb => ?_
    obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨-, d1, t, e, ht⟩ := A c hc
    refine Finset.sum_eq_zero fun i hi => ?_
    have i0 : i = 0 := by simpa using hi
    subst i0
    simp only [FF, Multiset.map_singleton]
    refine scalarProduct_eq_zero_iff_disjoint.2 fun a ha hb' => ?_
    rw [Multiset.mem_singleton] at ha hb'
    subst ha
    have e1 := ex_nu (by omega) e (s + ((((0 : ℕ) : ℂ) + (q'.2 : ℂ)) / 2 - ((0 : ℕ) : ℂ)))
    have cq := ((AutomorphicTensorProduct.segment_first_statement_holds _ _ _ G pos' p').2.1 M' sM').2.1 q' hq'
    have e2 : Ex (mirrorClass q'.1) 0 := exponent_zero_theta_class cq.pos (tM' q' hq')
    rw [hb'] at e1
    have := ex_uniq (by rw [rank_classDual]; exact cq.pos) e1 e2
    have hr : (s + ((((0 : ℕ) : ℂ) + (q'.2 : ℂ)) / 2 - ((0 : ℕ) : ℂ))).re = s.re + (q'.2 : ℝ) / 2 := by simp
    rw [hr] at this
    have := (abs_lt.1 ht).1
    have q0 : (0 : ℝ) ≤ q'.2 := Nat.cast_nonneg _
    linarith [(abs_lt.1 ht).1, (abs_lt.1 ht).2]
  have hP := (AutomorphicTensorProduct.lp_le (x := ptV k v) G hm hn g' g gn' gn L).1
  rw [AutomorphicTensorProduct.lp_comm G pos' pos p' p] at hP
  rw [hP] at z0
  have P1 : P ≠ 0 := by
    intro c
    have := AutomorphicTensorProduct.lp_one G pos pos' p p'
    rw [hP, c] at this
    simp at this
  intro c
  exact P1 ((Polynomial.rootMultiplicity_eq_zero_iff.1 z0) c)
end CyclicBaseChange.TemperedSphericalNoPole
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.TemperedSphericalNoPole
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
variable {k : Fld} [NumberField k] {n m : ℕ} {v : AutomorphicTensorProduct.Pl k}
theorem conj_q (v : AutomorphicTensorProduct.Pl k) (s : ℂ) : conj ((SymplecticTransfer.qv v : ℂ) ^ (-(conj s))) = (SymplecticTransfer.qv v : ℂ) ^ (-s) := by
  have q0 : 0 ≤ SymplecticTransfer.qv v := (SymplecticTransfer.residueCard_pos₃ v).le
  have a : ((SymplecticTransfer.qv v : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg q0]; exact Real.pi_pos.ne
  have := Complex.cpow_conj ((SymplecticTransfer.qv v : ℝ) : ℂ) (-(conj s)) a
  rw [Complex.conj_ofReal] at this
  simp only [map_neg, Complex.conj_conj] at this
  exact this.symm
theorem ev_dual (I : In) {π : Cusp k (Fin n)} {ρ : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (uπ : π.Unitary) (uρ : ρ.Unitary)
    {P Pd : ℂ[X]} {ε : ℂ → ℂ} (L : AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors (π.loc v) (ρ.loc v) (ψv v) P Pd ε) {α : Fin n → ℂ} {β : Fin m → ℂ}
    (a : HeckeM (π.loc v) α) (b : HeckeM (ρ.loc v) β) (s : ℂ) : evq v Pd s = conj (evq v P (conj s)) := by
  obtain ⟨g, gn, G, -⟩ := I.glob k n π v hn
  obtain ⟨g', gn', -⟩ := I.glob k m ρ v hm
  obtain ⟨e1, e2, -⟩ := RankinSelbergTheory.le_unr hn hm g g' a b G.1 G.2 gn gn' L
  have c1 := ((I.exp k n π v hn uπ).1 a.1).2
  have c2 := ((I.exp k m ρ v hm uρ).1 b.1).2
  rw [sat_of_hecke a] at c1
  rw [sat_of_hecke b] at c2
  have r : ∀ x, conj (RankinSelbergTheory.eul α β x) = RankinSelbergTheory.eul (fun i => conj (α i)) (fun j => conj (β j)) (conj x) := fun x => by
    simp [RankinSelbergTheory.eul, map_prod]
  rw [e1, e2, TensorLocalData.evq_eulP_eq_eul, TensorLocalData.evq_eulP_eq_eul, r, conj_q, Sl.eul_ev, Sl.eul_ev]
  have m1 : ms (fun i => conj (α i)) = ms α⁻¹ := by
    have : ms (fun i => conj (α i)) = (ms α).map (starRingEnd ℂ) := by simp [ms, Multiset.map_map, Function.comp_def]
    rw [this, c1]; simp [ms, Multiset.map_map, Function.comp_def]
  have m2 : ms (fun i => conj (β i)) = ms β⁻¹ := by
    have : ms (fun i => conj (β i)) = (ms β).map (starRingEnd ℂ) := by simp [ms, Multiset.map_map, Function.comp_def]
    rw [this, c2]; simp [ms, Multiset.map_map, Function.comp_def]
  rw [m1, m2]
theorem glob [IsCMField k] (I : In) {π : Cusp k (Fin n)} {ρ : Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) (uπ : π.Unitary) (uρ : ρ.Unitary)
    (ne : n ≠ m) {P Pd : AutomorphicTensorProduct.Pl k → ℂ[X]} {ε : AutomorphicTensorProduct.Pl k → ℂ → ℂ} (J : RankinSelbergTheory.AreFiniteLocalFactors π ρ P Pd ε) {f : ℂ → ℂ} (df : Differentiable ℂ f)
    (lf : RankinSelbergTheory.HasEulerProductFarRight P 1 f) {a b : ℂ → ℂ} (G : RankinSelbergTheory.Gam π ρ a b) (x : ℝ) (fx : f x = 0) (ho : DirichletSeriesPositivity.HasOrd (fun s => a s / b s) x 0)
    (nz : ∀ v, evq v (P v) (1 - x) ≠ 0) : f (1 - x) = 0 := by
  have nd : ∀ t, ¬ RankinSelbergTheory.Du π ρ t := fun t ⟨h, _⟩ => ne h
  have nd' : ∀ t, ¬ RankinSelbergTheory.Du π.dual ρ.dual t := fun t ⟨h, _⟩ => ne h
  obtain ⟨f1, df1, -, lf1, hf1⟩ := TensorLocalData.pair_euler_product_hasProd I hn hm uπ uρ nd J
  have ff : f = f1 := funext fun s => by
    have := Ar.completedLFunction_cross_mul_eq (differentiable_const 1) (differentiable_const 1) df df1 lf lf1 s
    simpa using this
  subst ff
  obtain ⟨Pd', ε', J'⟩ := TensorLocalData.exists_local_data_dual_pair I π ρ hn hm J
  obtain ⟨D, dD, -, lD, hD⟩ := TensorLocalData.pair_euler_product_hasProd I hn hm uπ.dual uρ.dual nd' J'
  obtain ⟨F, e1, e2⟩ := UnitaryConverseTheorem.N.B.eps_fin I hn hm J
  have eE : (fun s => ∏ᶠ v, ε v s) = fun s => ∏ v ∈ F, ε v s := funext fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      by_contra c
      exact hv (show ε v s = 1 by rw [e1 v c]; rfl)
  have hc : Continuous fun s => ∏ᶠ v, ε v s := by
    rw [eE]; exact continuous_finsetProd _ fun v _ => (UnitaryConverseTheorem.N.B.continuous_and_ne_zero_of_monomial (e2 v)).1
  have En : ∀ s, ∏ᶠ v, ε v s ≠ 0 := fun s => by
    rw [congrFun eE s]; exact Finset.prod_ne_zero_iff.2 fun v _ => (UnitaryConverseTheorem.N.B.continuous_and_ne_zero_of_monomial (e2 v)).2 s
  have FE := UnitaryConverseTheorem.N.B.pair_finitePart_functional_equation G J df dD lf lD hc
  have D0 : D (1 - x) = 0 := by
    obtain ⟨c, c0, tc⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero ho.1 (by exact_mod_cast ho.2)
    obtain ⟨z, hz⟩ := Function.ne_iff.1 G.2.2.2.1
    have bn : ∀ᶠ s in 𝓝[≠] (x : ℂ), b s ≠ 0 := ((BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_iff.1 (BaseChangeAndInduction.isMeromorphicNowhereLocallyZero_of_entire G.2.1 hz)) x).2
    have t1 : Tendsto f (𝓝[≠] (x : ℂ)) (𝓝 (f x)) := (df.continuous.tendsto _).mono_left nhdsWithin_le_nhds
    have t2 : Tendsto (fun s => a s / b s * (∏ᶠ v, ε v s) * D (1 - s)) (𝓝[≠] (x : ℂ))
        (𝓝 (c * (∏ᶠ v, ε v (x : ℂ)) * D (1 - x))) := by
      refine (tc.mul ((hc.tendsto _).mono_left nhdsWithin_le_nhds)).mul ?_
      exact ((dD.continuous.comp (by fun_prop : Continuous fun s : ℂ => 1 - s)).tendsto _).mono_left nhdsWithin_le_nhds
    have e3 := tendsto_nhds_unique (t1.congr' (bn.mono fun s hs => by
      have := FE s
      field_simp
      linear_combination this)) t2
    rw [fx] at e3
    exact ((mul_eq_zero.1 e3.symm).resolve_left (mul_ne_zero c0 (En _)))
  obtain ⟨S1, α, ha⟩ := Ar.ex_sat I π hn
  obtain ⟨S2, β, hb⟩ := Ar.ex_sat I ρ hm
  set S := S1 ∪ S2 with hS
  let Fc : ℂ → ℂ := fun s => conj (f (conj s))
  have dFc : Differentiable ℂ Fc := fun s => by
    have := (df (conj s)).conj_conj
    rwa [Complex.conj_conj] at this
  let A : ℂ → ℂ := fun s => ∏ v ∈ S, evq v (Pd v) s
  let B : ℂ → ℂ := fun s => ∏ v ∈ S, conj (evq v (P v) (conj s))
  have dA : Differentiable ℂ A := Differentiable.fun_finsetProd fun v _ => BaseChangeAndInduction.SupportCharacterSeparation.differentiable_eval_qpow₂ (v := v) (Pd v)
  have dB : Differentiable ℂ B := Differentiable.fun_finsetProd fun v _ s => by
    have := (BaseChangeAndInduction.SupportCharacterSeparation.differentiable_eval_qpow₂ (v := v) (P v) (conj s)).conj_conj
    rwa [Complex.conj_conj] at this
  have key : (fun s => D s * A s) = fun s => Fc s * B s := by
    refine RankinSelbergTheory.C4.ext_lR (dD.mul dA) (dFc.mul dB) (LocalHarmonicAnalysis.MirabolicRankinSelberg.ev_lR.2 ⟨1, fun s hs => ?_⟩)
    have hs' : 1 < (conj s).re := by simpa using hs
    have p1 := (hD s hs).2
    have p2 := ((hf1 (conj s) hs').2.map (starRingEnd ℂ) Complex.continuous_conj)
    have ne := TensorLocalData.evq_ne_zero_of_one_le_re I hm hn uπ uρ J
    have h1 := BaseChangeAndInduction.Ai.hasProd_compl S (fun v _ => inv_ne_zero (ne v s hs.le).2) p1
    have h2 := BaseChangeAndInduction.Ai.hasProd_compl S (x := (starRingEnd ℂ) ∘ fun v => (evq v (P v) (conj s))⁻¹)
      (fun v _ => by
        simp only [Function.comp]
        exact (_root_.map_ne_zero _).2 (inv_ne_zero (ne v _ hs'.le).1)) p2
    have e0 : (fun v : {v // v ∉ S} => (evq v.1 (Pd v.1) s)⁻¹) =
        fun v : {v // v ∉ S} => ((starRingEnd ℂ) ∘ fun v => (evq v (P v) (conj s))⁻¹) v.1 := by
      funext v
      have m1 : v.1 ∉ S1 := fun h => v.2 (Finset.mem_union_left _ h)
      have m2 : v.1 ∉ S2 := fun h => v.2 (Finset.mem_union_right _ h)
      simp only [Function.comp, map_inv₀]
      rw [ev_dual I hn hm uπ uρ (J v.1) (ha v.1 m1) (hb v.1 m2) s]
    rw [e0] at h1
    have := h1.unique h2
    simp only [Function.comp, inv_inv, map_inv₀] at this
    exact this
  have e4 := congrFun key (1 - x)
  simp only [D0, zero_mul] at e4
  have Bn : B (1 - x) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => by
    have : conj ((1 : ℂ) - x) = 1 - x := by simp
    rw [this]
    exact (_root_.map_ne_zero _).2 (nz v)
  have e5 : Fc (1 - x) = 0 := (mul_eq_zero.1 e4.symm).resolve_right Bn
  have : conj ((1 : ℂ) - x) = 1 - x := by simp
  simp only [Fc, this, map_eq_zero] at e5
  exact e5
end CyclicBaseChange.TemperedSphericalNoPole
end
end
section
open NumberField Filter Topology Set
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.TemperedSphericalNoPole
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange
open CyclicBaseChange.A.HeckeCharacterExtension (isClosed_range_principalIdele)
open AdelicSymplecticBasics (Fv Pl)
structure J (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] where
  j : IdeleGroup₃ K →* IdeleGroup₃ L
  cont : Continuous j
  rat : ∀ a : Kˣ, j (principalIdele₂ K a) = principalIdele₂ L (Units.map (algebraMap K L).toMonoidHom a)
  a : ∀ t : ℝ, j (aI t) = aI t
  ab : ∀ x, abI x = 1 → abI (j x) = 1
  pr : ∀ {x : IdeleGroup₃ K} {y : Lˣ}, j x = principalIdele₂ L y → ∃ a : Kˣ, x = principalIdele₂ K a
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (E : J K L)

def M : Lˣ × IdeleGroup₃ K →* IdeleGroup₃ L := ((principalIdele₂ L).comp (MonoidHom.fst _ _)) * ((E.j).comp (MonoidHom.snd _ _))
theorem M_ap (p : Lˣ × IdeleGroup₃ K) : M E p = principalIdele₂ L p.1 * E.j p.2 := rfl
def mu (χ : Hecke K) : (M E).range →* ℂˣ :=
  (M E).rangeRestrict.liftOfSurjective (M E).rangeRestrict_surjective ⟨χ.χ.comp (MonoidHom.snd _ _), fun p hp => by
    have e : M E p = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 hp)
    rw [M_ap] at e
    obtain ⟨a, ha⟩ := E.pr (x := p.2) (y := p.1⁻¹) (by
      rw [map_inv]; exact eq_inv_of_mul_eq_one_right e)
    simp [MonoidHom.mem_ker, ha, χ.triv]⟩
theorem mu_ap (χ : Hecke K) (p : Lˣ × IdeleGroup₃ K) (h) : mu E χ ⟨M E p, h⟩ = χ.χ p.2 :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ p
theorem mu_ap' (χ : Hecke K) {p : Lˣ × IdeleGroup₃ K} {x : IdeleGroup₃ L} (e : M E p = x) (h) : mu E χ ⟨x, h⟩ = χ.χ p.2 := by
  subst e; exact mu_ap E χ p h
def sL (h : IdeleGroup₃ L) : ℝ := Real.log (abI h) / dK L
theorem sL_cont : Continuous (sL (L := L)) := (continuous_ideleNorm₃.log fun _ => (ideleNorm_pos₂ _).ne').div_const _
def rho (h : IdeleGroup₃ L) : IdeleGroup₃ L := aI (-sL h) * h
theorem rho_cont : Continuous (rho (L := L)) := (continuous_archimedeanScalarIdele.comp sL_cont.neg).mul continuous_id
theorem sL_a (t : ℝ) {h : IdeleGroup₃ L} (e : abI h = 1) : sL (h * aI t) = t := by
  have d : (dK L : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := L)).ne'
  rw [sL, ideleNorm_mul₃, e, one_mul, ideleNorm_archimedeanScalar, Real.log_exp, mul_div_cancel_left₀ _ d]
theorem rho_a (t : ℝ) {h : IdeleGroup₃ L} (e : abI h = 1) : rho (h * aI t) = h := by
  rw [rho, sL_a t e, aI_neg_eq_inv, mul_comm h, inv_mul_cancel_left]
theorem rho_mul (h : IdeleGroup₃ L) : h = rho h * aI (sL h) := by
  rw [rho, aI_neg_eq_inv, mul_comm _ h, mul_assoc, inv_mul_cancel, mul_one]
def RationalSaturationOfPreimage (χ : Hecke K) (C : Set (IdeleGroup₃ K)) (Z : Set ℂˣ) : Set (IdeleGroup₃ L) :=
  ((principalIdele₂ L).range : Set (IdeleGroup₃ L)) * (E.j '' (C ∩ χ.χ ⁻¹' Z))
theorem rationalSaturationOfPreimage_mono (χ : Hecke K) {C : Set (IdeleGroup₃ K)} {Z Z' : Set ℂˣ} (s : Z ⊆ Z') : RationalSaturationOfPreimage (L := L) E χ C Z ⊆ RationalSaturationOfPreimage E χ C Z' :=
  Set.mul_subset_mul_left (image_mono (inter_subset_inter_right _ (preimage_mono s)))
theorem isClosed_rationalSaturationOfPreimage (χ : Hecke K) {C : Set (IdeleGroup₃ K)} (hC : IsCompact C) {Z : Set ℂˣ} (hZ : IsClosed Z) :
    IsClosed (RationalSaturationOfPreimage E χ C Z) := by
  have c : IsCompact (E.j '' (C ∩ χ.χ ⁻¹' Z)) := (hC.inter_right (hZ.preimage χ.cont)).image (E.cont)
  rw [RationalSaturationOfPreimage, mul_comm]
  exact (isClosed_range_principalIdele (L := L)).mul_left_of_isCompact c
theorem dec (χ : Hecke K) {C : Set (IdeleGroup₃ K)} (h1 : ∀ x ∈ C, abI x = 1) (h2 : ∀ x, abI x = 1 → ∃ q : Kˣ, principalIdele₂ K q * x ∈ C)
    (p : Lˣ × IdeleGroup₃ K) : ∃ (y : Lˣ) (c : IdeleGroup₃ K) (t : ℝ), c ∈ C ∧ χ.χ p.2 = χ.χ c * χ.χ (aI t) ∧ M E p = principalIdele₂ L y * E.j c * aI t := by
  obtain ⟨y, x⟩ := p
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  set t := Real.log (abI x) / dK K with ht
  have n : abI (x * aI (-t)) = 1 := by
    rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, ht, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ _),
      mul_inv_cancel₀ (ideleNorm_pos₂ _).ne']
  obtain ⟨q, hq⟩ := h2 _ n
  have ex : x = (principalIdele₂ K q)⁻¹ * (principalIdele₂ K q * (x * aI (-t))) * aI t := by
    rw [aI_neg_eq_inv]; simp [mul_assoc]
  refine ⟨y * (Units.map (algebraMap K L).toMonoidHom q)⁻¹, _, t, hq, ?_, ?_⟩
  · conv_lhs => rw [ex]
    simp only [map_mul, map_inv, χ.triv, inv_one, one_mul]
  · conv_lhs => rw [M_ap]; simp only []; rw [ex]
    simp only [map_mul, map_inv, E.a, E.rat]
    simp only [map_mul, map_inv, E.a, E.rat, mul_assoc]
theorem mem_of (χ : Hecke K) {C : Set (IdeleGroup₃ K)} {Z : Set ℂˣ} {h : IdeleGroup₃ L} (e : rho h ∈ RationalSaturationOfPreimage E χ C Z) :
    ∃ (p : Lˣ × IdeleGroup₃ K) (c : IdeleGroup₃ K), M E p = h ∧ c ∈ C ∧ χ.χ c ∈ Z ∧ p.2 = c * aI (sL h) := by
  obtain ⟨_, ⟨y, rfl⟩, _, ⟨c, ⟨hc, hz⟩, rfl⟩, e⟩ := e
  refine ⟨(y, c * aI (sL h)), c, ?_, hc, hz, rfl⟩
  rw [M_ap, map_mul, E.a]
  simp only []
  rw [← mul_assoc]
  have e' : principalIdele₂ L y * E.j c = rho h := e
  rw [e']; exact (rho_mul h).symm
theorem main (χ : Hecke K) (hU : ∀ x, ‖(χ.χ x : ℂ)‖ = 1)
    (hX : ∀ (H : Subgroup (IdeleGroup₃ L)) (μ : H →* ℂˣ), IsClosed (H : Set (IdeleGroup₃ L)) → Continuous μ →
      (∀ h, ‖(μ h : ℂ)‖ = 1) → (∀ a, ∃ h : principalIdele₂ L a ∈ H, μ ⟨_, h⟩ = 1) → ∃ χ' : Hecke L, (∀ a, ‖(χ'.χ a : ℂ)‖ = 1) ∧ ∀ h : H, χ'.χ h = μ h) :
    ∃ χ' : Hecke L, (∀ a, ‖(χ'.χ a : ℂ)‖ = 1) ∧ ∀ x, χ'.χ (E.j x) = χ.χ x := by
  obtain ⟨C, hC, h1, h2⟩ := idele1_cpt (K := K)
  have n1 : ∀ (y : Lˣ) c, c ∈ C → abI (principalIdele₂ L y * E.j c) = 1 := fun y c hc => by
    rw [ideleNorm_mul₃, ideleNorm_principal_eq_one, E.ab _ (h1 c hc)]; norm_num
  have fw : ∀ h : (M E).range, ∃ c ∈ C, rho h.1 ∈ RationalSaturationOfPreimage E χ C {χ.χ c} ∧ mu E χ h = χ.χ c * χ.χ (aI (sL h.1)) := by
    rintro ⟨h, hh⟩
    obtain ⟨p, e0⟩ := id hh
    obtain ⟨y, c, t, hc, e1, e2⟩ := dec E χ h1 h2 p
    rw [e0] at e2
    have e3 : sL h = t := by rw [e2]; exact sL_a t (n1 y c hc)
    refine ⟨c, hc, ?_, ?_⟩
    · show rho h ∈ _
      rw [e2, rho_a t (n1 y c hc)]
      exact ⟨_, ⟨y, rfl⟩, _, ⟨c, ⟨hc, rfl⟩, rfl⟩, rfl⟩
    · rw [mu_ap' E χ e0, e1]
      show _ = _ * χ.χ (aI (sL h))
      rw [e3]
  have bw : ∀ {Z : Set ℂˣ} (h : (M E).range), rho h.1 ∈ RationalSaturationOfPreimage E χ C Z → mu E χ h * (χ.χ (aI (sL h.1)))⁻¹ ∈ Z := by
    rintro Z ⟨h, hh⟩ e
    obtain ⟨p, c, e0, hc, hz, e2⟩ := mem_of E χ e
    rw [mu_ap' E χ e0, e2, map_mul, mul_inv_cancel_right]
    exact hz
  have cl : IsClosed ((M E).range : Set (IdeleGroup₃ L)) := by
    have : ((M E).range : Set (IdeleGroup₃ L)) = rho ⁻¹' RationalSaturationOfPreimage E χ C univ := by
      ext h
      constructor
      · intro hh
        obtain ⟨c, hc, m, -⟩ := fw ⟨h, hh⟩
        exact rationalSaturationOfPreimage_mono E χ (subset_univ _) m
      · intro e
        obtain ⟨p, c, r, -⟩ := mem_of E χ e
        exact ⟨p, r⟩
    rw [this]
    exact (isClosed_rationalSaturationOfPreimage E χ hC isClosed_univ).preimage rho_cont
  have ct : Continuous (mu E χ) := by
    have c1 : Continuous fun h : (M E).range => mu E χ h * (χ.χ (aI (sL h.1)))⁻¹ := by
      refine continuous_iff_isClosed.2 fun Z hZ => ?_
      have : (fun h : (M E).range => mu E χ h * (χ.χ (aI (sL h.1)))⁻¹) ⁻¹' Z = (fun h : (M E).range => rho h.1) ⁻¹' RationalSaturationOfPreimage E χ C Z := by
        ext h
        constructor
        · intro e
          obtain ⟨c, hc, m, f⟩ := fw h
          have : χ.χ c ∈ Z := by
            have e' : mu E χ h * (χ.χ (aI (sL h.1)))⁻¹ ∈ Z := e
            rwa [f, mul_inv_cancel_right] at e'
          exact rationalSaturationOfPreimage_mono E χ (singleton_subset_iff.2 this) m
        · exact bw h
      rw [this]
      exact (isClosed_rationalSaturationOfPreimage E χ hC hZ).preimage (rho_cont.comp continuous_subtype_val)
    have c2 : Continuous fun h : (M E).range => χ.χ (aI (sL h.1)) :=
      χ.cont.comp (continuous_archimedeanScalarIdele.comp (sL_cont.comp continuous_subtype_val))
    exact (c1.mul c2).congr fun h => inv_mul_cancel_right _ _
  obtain ⟨χ', u, e⟩ := hX (M E).range (mu E χ) cl ct (by
    rintro ⟨_, p, rfl⟩
    exact (congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) (mu_ap E χ p _)).trans (hU _)) (fun a => ⟨⟨(a, 1), by simp [M_ap]⟩, by
      have e1 : M E (a, 1) = principalIdele₂ L a := by simp [M_ap]
      exact (mu_ap' E χ e1 _).trans (map_one _)⟩)
  refine ⟨χ', u, fun x => ?_⟩
  have m : E.j x = M E ((1 : Lˣ), x) := by simp [M_ap]
  exact (e ⟨E.j x, ⟨_, m.symm⟩⟩).trans (mu_ap' E χ m.symm _)
end CyclicBaseChange.TemperedSphericalNoPole
end
end
section
open NumberField Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.TemperedSphericalNoPole
open AutomorphicRepresentationsGL RankinSelbergTheory CMBaseChange BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Fv Pl)
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
theorem ecp_aI_eq_exp (t : ℝ) (τ : K →+* ℂ) : embeddingComponent (aI t : IdeleGroup₃ K) τ = Units.mk0 (Complex.exp t) (Complex.exp_ne_zero t) := by
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [embeddingComponent_real]; exact Units.ext (by simp [aI, coe_uR])
  · rw [embeddingComponent_complex]; rfl
  · rw [embeddingComponent_complex_conj]; refine Units.ext ?_
    show (starRingEnd ℂ) (Complex.exp t) = Complex.exp t
    rw [← Complex.exp_conj, Complex.conj_ofReal]
theorem iI_aI_eq (t : ℝ) : iI K L (aI t) = aI t := idele_ext_embeddingComponent (fun τ => by rw [ecp_iI_eq_ecp_comp, ecp_aI_eq_exp, ecp_aI_eq_exp]) (by
  rw [iI_snd_eq_map_incF]; show Units.map (finiteAdeleInclusion K L) 1 = 1; exact map_one _)
theorem exists_embedding_comp_algebraMap (τ : K →+* ℂ) : ∃ σ : L →+* ℂ, σ.comp (algebraMap K L) = τ := by
  let _ := τ.toAlgebra
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let f : L →ₐ[K] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom, RingHom.ext fun a => f.commutes a⟩
theorem iI_injective : Function.Injective (iI K L) := fun x y e => by
  refine idele_ext_embeddingComponent (fun τ => ?_) ?_
  · obtain ⟨σ, rfl⟩ := exists_embedding_comp_algebraMap (L := L) τ
    rw [← ecp_iI_eq_ecp_comp, ← ecp_iI_eq_ecp_comp, e]
  · have e2 : Units.map (finiteAdeleInclusion K L) x.2 = Units.map (finiteAdeleInclusion K L) y.2 := by rw [← iI_snd_eq_map_incF, ← iI_snd_eq_map_incF, e]
    refine Units.ext (ext_ev fun v => ?_)
    obtain ⟨w, hw⟩ := RankinSelbergTheory.AsC.exists_mem_plOv (K := K) (L := L) v
    have u : w.under (𝓞 K) = v := IsDedekindDomain.HeightOneSpectrum.ext (mem_placesOver_iff₃.1 hw)
    subst u
    have := congrArg (fun z => ev w (z : (FiniteAdeles₄ L)ˣ).val) e2
    simp only [Units.coe_map, eval_finiteAdeleInclusion] at this
    exact (iL w).injective this
theorem rng_of (h2 : Module.finrank K L = 2) (y : L) (h : ∀ σ σ' : L →+* ℂ, σ.comp (algebraMap K L) = σ'.comp (algebraMap K L) → σ y = σ' y) :
    y ∈ range (algebraMap K L) := by
  have := IntermediateField.isSimpleOrder_of_finrank_prime K L (by rw [h2]; exact Nat.prime_two)
  rcases eq_bot_or_eq_top (IntermediateField.adjoin K {y}) with e | e
  · have : y ∈ (⊥ : IntermediateField K L) := e ▸ IntermediateField.mem_adjoin_simple_self K y
    exact IntermediateField.mem_bot.1 this
  · exfalso
    obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have c := card_embeddingsAbove (L := L) h2 τ
    obtain ⟨σ, m, σ', m', ne⟩ := Finset.one_lt_card.1 (by rw [c]; norm_num : 1 < (ovE L τ).card)
    rw [mem_embeddingsAbove] at m m'
    let _ := τ.toAlgebra
    let f : L →ₐ[K] ℂ := { σ with commutes' := fun a => RingHom.congr_fun m a }
    let g : L →ₐ[K] ℂ := { σ' with commutes' := fun a => RingHom.congr_fun m' a }
    have : f = g := by
      have top : (⊤ : IntermediateField K L) = IntermediateField.adjoin K {y} := e.symm
      have q := IntermediateField.algHom_ext_of_eq_adjoin (K := ℂ) K top
        (φ₁ := f.comp (IntermediateField.topEquiv (F := K) (E := L)).toAlgHom)
        (φ₂ := g.comp (IntermediateField.topEquiv (F := K) (E := L)).toAlgHom) (fun x hx => by
          obtain rfl : x = y := hx
          exact h σ σ' (m.trans m'.symm))
      ext z
      exact DFunLike.congr_fun q ⟨z, trivial⟩
    exact ne (RingHom.ext fun z => DFunLike.congr_fun this z)
theorem exists_eq_ratI_of_iI_eq_ratI (h2 : Module.finrank K L = 2) {x : IdeleGroup₃ K} {y : Lˣ} (e : iI K L x = principalIdele₂ L y) : ∃ a : Kˣ, x = principalIdele₂ K a := by
  obtain ⟨a, ha⟩ := rng_of (K := K) (L := L) h2 (y : L) fun σ σ' c => by
    have e1 := embeddingComponent_ratI y σ
    have e2 := embeddingComponent_ratI y σ'
    rw [← e, ecp_iI_eq_ecp_comp] at e1 e2
    rw [← e1, ← e2, c]
  have a0 : a ≠ 0 := fun h => y.ne_zero (by rw [← ha, h, map_zero])
  refine ⟨Units.mk0 a a0, iI_injective (L := L) ?_⟩
  rw [e, iI_ratI_eq_ratI_map]
  congr 1
  exact Units.ext ha.symm
def qi (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (x : IdeleGroup₃ K) : ℝ := abI (iI K L x) / abI x ^ 2
theorem zero_lt_qi (x : IdeleGroup₃ K) : 0 < qi K L x := div_pos (ideleNorm_pos₂ _) (pow_pos (ideleNorm_pos₂ _) 2)
theorem qi_map_mul (x y : IdeleGroup₃ K) : qi K L (x * y) = qi K L x * qi K L y := by
  simp only [qi, map_mul, ideleNorm_mul₃]; rw [mul_pow, mul_div_mul_comm]
theorem qi_map_one : qi K L (1 : IdeleGroup₃ K) = 1 := by simp [qi, ideleNorm_one₂]
theorem ideleBaseChange_pow (x : IdeleGroup₃ K) (k : ℕ) : qi K L (x ^ k) = qi K L x ^ k := by
  induction k with
  | zero => simp [qi_map_one]
  | succ k ih => rw [pow_succ, qi_map_mul, ih, pow_succ]
theorem qi_map_inv (x : IdeleGroup₃ K) : qi K L x⁻¹ = (qi K L x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← qi_map_mul, inv_mul_cancel, qi_map_one])
theorem continuous_qi : Continuous (qi K L) := by
  unfold qi
  exact (continuous_ideleNorm₃.comp continuous_iI).div (continuous_ideleNorm₃.pow 2) fun x => (pow_pos (ideleNorm_pos₂ _) 2).ne'
theorem qi_ratI_eq_one (a : Kˣ) : qi K L (principalIdele₂ K a) = 1 := by simp [qi, iI_ratI_eq_ratI_map, ideleNorm_principal_eq_one]
theorem qi_aI_eq_one (h2 : Module.finrank K L = 2) (t : ℝ) : qi K L (aI t) = 1 := by
  rw [qi, iI_aI_eq, ideleNorm_archimedeanScalar, ideleNorm_archimedeanScalar, absDegree_eq_two_mul_of_finrank_eq_two h2, ← Real.exp_nat_mul, div_eq_one_iff_eq (Real.exp_pos _).ne']
  congr 1; push_cast; ring
theorem exists_qi_le_of_finrank_two (h2 : Module.finrank K L = 2) : ∃ B, ∀ x : IdeleGroup₃ K, qi K L x ≤ B := by
  obtain ⟨C, hC, hC1, h⟩ := idele1_cpt (K := K)
  obtain ⟨B, hB⟩ := hC.bddAbove_image (continuous_qi (K := K) (L := L)).continuousOn
  refine ⟨B, fun x => ?_⟩
  have d : (dK K : ℝ) ≠ 0 := by exact_mod_cast (dK_pos (K := K)).ne'
  set t := Real.log (abI x) / dK K with ht
  have e : abI (aI (-t) * x : IdeleGroup₃ K) = 1 := by
    rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, ht, mul_div_cancel₀ _ d, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ _),
      inv_mul_cancel₀ (ideleNorm_pos₂ _).ne']
  obtain ⟨q, hq⟩ := h _ e
  have := hB ⟨_, hq, rfl⟩
  rwa [qi_map_mul, qi_map_mul, qi_ratI_eq_one, qi_aI_eq_one h2, one_mul, one_mul] at this
theorem qi_eq_one_of_finrank_two (h2 : Module.finrank K L = 2) (x : IdeleGroup₃ K) : qi K L x = 1 := by
  obtain ⟨B, hB⟩ := exists_qi_le_of_finrank_two (L := L) h2
  have key : ∀ y : IdeleGroup₃ K, qi K L y ≤ 1 := fun y => by
    by_contra c
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B (not_le.1 c)
    exact absurd (hB (y ^ k)) (by rw [ideleBaseChange_pow]; exact not_le.2 hk)
  refine le_antisymm (key x) ?_
  have := key x⁻¹
  rw [qi_map_inv] at this
  exact (inv_le_one₀ (zero_lt_qi x)).1 this
def iJ (h2 : Module.finrank K L = 2) : J K L where
  j := iI K L
  cont := continuous_iI
  rat := iI_ratI_eq_ratI_map
  a := iI_aI_eq
  ab x h := by
    have := qi_eq_one_of_finrank_two (L := L) h2 x
    rw [qi, h, one_pow, div_one] at this
    exact this
  pr := exists_eq_ratI_of_iI_eq_ratI h2
end CyclicBaseChange.TemperedSphericalNoPole
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.TemperedSphericalNoPole
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct DirichletSeriesPositivity
variable {k : Fld} [NumberField k] {n : ℕ}
theorem small_par {m : ℕ} {π : Cusp k (Fin m)} (hm : 0 < m) (u : π.Unitary) (w : CP k) {a} (h : a ∈ π.parC w) : |a.2.re| < 1 / 2 :=
  (RankinSelbergTheory.H.MS_holds k m π hm u).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl) a h
theorem pole_order_sub_eq_zero {x : ℝ} (hx : x < 1 / 2) (hx1 : -1 < x) {a b : ℤ × ℂ} {B : ℕ} (ha : a.2 = 0) (hb : |b.2.re| < 1 / 2)
    (h : (a.1 = 0 ∧ (b.2.im ≠ 0 ∨ 0 < x + b.2.re)) ∨ (2 * ((B : ℤ) + 2) ≤ |a.1| ∧ |b.1| ≤ B)) :
    pole ((x : ℂ) + BaseChangeAndInduction.Ar.yv (a.1 + b.1, a.2 + b.2)) - pole (1 - (x : ℂ) - (a.2 + b.2) + (((a.1 + b.1).natAbs : ℕ) : ℂ) / 2) = 0 := by
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  have hN : (0 : ℝ) ≤ ((a.1 + b.1).natAbs : ℝ) := Nat.cast_nonneg _
  have r2 : (1 - (x : ℂ) - (a.2 + b.2) + (((a.1 + b.1).natAbs : ℕ) : ℂ) / 2).re = 1 - x - b.2.re + ((a.1 + b.1).natAbs : ℝ) / 2 := by
    simp [ha]
  have p2 := pole_of_pos (y := 1 - (x : ℂ) - (a.2 + b.2) + (((a.1 + b.1).natAbs : ℕ) : ℂ) / 2) (by rw [r2]; linarith)
  have r1 : ((x : ℂ) + BaseChangeAndInduction.Ar.yv (a.1 + b.1, a.2 + b.2)).re = x + b.2.re + ((a.1 + b.1).natAbs : ℝ) / 2 := by
    simp [BaseChangeAndInduction.Ar.yv, ha]; ring
  have i1 : ((x : ℂ) + BaseChangeAndInduction.Ar.yv (a.1 + b.1, a.2 + b.2)).im = b.2.im := by
    simp [BaseChangeAndInduction.Ar.yv, ha]
  have p1 : pole ((x : ℂ) + BaseChangeAndInduction.Ar.yv (a.1 + b.1, a.2 + b.2)) = 0 := by
    rcases h with ⟨-, h | h⟩ | ⟨h, h'⟩
    · refine if_neg fun ⟨j, e⟩ => h ?_
      rw [← i1, e]; simp
    · exact pole_of_pos (by rw [r1]; linarith)
    · refine pole_of_pos ?_
      rw [r1]
      have t : |a.1| ≤ |a.1 + b.1| + |b.1| := by
        have := abs_add_le (a.1 + b.1) (-b.1)
        simpa using this
      have e : ((a.1 + b.1).natAbs : ℤ) = |a.1 + b.1| := Int.natCast_natAbs _
      have t2 : 2 * ((B : ℤ) + 2) - B ≤ ((a.1 + b.1).natAbs : ℤ) := by rw [e]; linarith
      have t4 : B + 4 ≤ (a.1 + b.1).natAbs := by omega
      have t3 : (B : ℝ) + 4 ≤ ((a.1 + b.1).natAbs : ℝ) := by exact_mod_cast t4
      have : (0 : ℝ) ≤ B := Nat.cast_nonneg _
      linarith
  rw [p1, p2]; rfl
variable [IsCMField k]
theorem tau_par {τ : Cusp k (Fin (2 * n + 1))} {l : ArithProgressionWeights k} (u : τ.Unitary) (hw : τ.Wt (l.a n)) (hc : ∀ φ, l.c φ = 0) (w : CP k)
    {κ : ℕ} (hκ : ∀ φ, κ ≤ l.st φ) (h1 : 1 ≤ κ) {x} (m : x ∈ τ.parC w) : x.2 = 0 ∧ (x.1 = 0 ∨ 2 * (κ : ℤ) ≤ |x.1|) := by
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
  have m1 : x.2 + (x.1 : ℂ) / 2 ∈ pz (τ.parC w) := Multiset.mem_map_of_mem _ m
  have m2 : x.2 - (x.1 : ℂ) / 2 ∈ antiholomorphicExponents (τ.parC w) := Multiset.mem_map_of_mem _ m
  rw [← e1] at m1
  rw [← e2] at m2
  obtain ⟨i, -, a⟩ := Multiset.mem_map.1 m1
  obtain ⟨j, -, b⟩ := Multiset.mem_map.1 m2
  rw [l.st_conj] at b
  set S := l.st w.1.embedding with hS
  set p : ℤ := -(S * ((n : ℤ) - i)) with hp
  set q : ℤ := -(S * ((n : ℤ) - j)) with hq
  have s2 : x.2 = ((p + q : ℤ) : ℂ) / 2 := by push_cast; rw [a, b]; ring
  have sm := small_par (Nat.succ_pos _) u w m
  have pq : p + q = 0 := by
    rw [s2] at sm
    have e : ((((p + q : ℤ) : ℂ) / 2).re) = ((p + q : ℤ) : ℝ) / 2 := by simp
    rw [e, abs_lt] at sm
    have c1 : (-1 : ℝ) < ((p + q : ℤ) : ℝ) := by linarith [sm.1]
    have c2 : ((p + q : ℤ) : ℝ) < 1 := by linarith [sm.2]
    have c1' : -1 < p + q := by exact_mod_cast c1
    have c2' : p + q < 1 := by exact_mod_cast c2
    omega
  have x2 : x.2 = 0 := by rw [s2, pq]; simp
  have x1 : x.1 = 2 * p := by
    have : (x.1 : ℂ) = ((2 * p : ℤ) : ℂ) := by
      push_cast
      rw [x2] at a
      linear_combination (-2 : ℂ) * a
    exact_mod_cast this
  refine ⟨x2, ?_⟩
  by_cases z : (n : ℤ) - i = 0
  · left; rw [x1, hp, z]; simp
  · right
    have s1 : (κ : ℤ) ≤ S := by exact_mod_cast hκ _
    have : (S : ℤ) ≤ |p| := by
      rw [hp, abs_neg, abs_mul]
      have a1 : (1 : ℤ) ≤ |(n : ℤ) - i| := Int.one_le_abs z
      have a2 : |(S : ℤ)| = S := abs_of_nonneg (Int.natCast_nonneg _)
      rw [a2]; nlinarith [Int.natCast_nonneg S]
    rw [x1, abs_mul]
    simp only [abs_two]
    linarith
end CyclicBaseChange.TemperedSphericalNoPole
end
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.TemperedSphericalNoPole
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange
open BaseChangeAndInduction.QuadraticCharacterInduction
open AdelicSymplecticBasics (Fv)
section
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
theorem placesAbove_eq_placesOver (v : AdelicSymplecticBasics.Pl K) : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v = placesOver₃ L v := by
  ext w
  rw [WeilDeligneTheory.F.mem_placesOverHom, ← under_iff, mem_placesOver_iff₃]
  exact ⟨fun h => h ▸ rfl, fun h => HeightOneSpectrum.ext h⟩
theorem prod_loc {χ : Hecke K} {χ' : Hecke L} (e : ∀ x, χ'.χ (iI K L x) = χ.χ x) (v : AdelicSymplecticBasics.Pl K) (x : (Fv K v)ˣ) :
    χ.loc v x = ∏ w : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v, χ'.loc w.1 (Units.map (WeilDeligneTheory.F.exT w).toMonoidHom x) := by
  rw [Hecke.loc_apply, ← e, iI_jI_eq_prod_jI, map_prod]
  exact Finset.prod_congr rfl fun w _ => (Hecke.loc_apply _ _ _).symm
theorem norm_completionMap_le_one {v : AdelicSymplecticBasics.Pl K} (w : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v) {b : Fv K v} (hb : ‖b‖ ≤ 1) : ‖WeilDeligneTheory.F.exT w b‖ ≤ 1 := by
  obtain ⟨e, -, he⟩ := (WeilDeligneTheory.F.isContinuousExtension_placesOverHom w).val (WeilDeligneTheory.F.mem_placesOverHom.1 w.2)
  rw [WeilDeligneTheory.F.nle, he]; exact pow_le_one₀ (by simp) (WeilDeligneTheory.F.nle.1 hb)
theorem norm_completionMap_unit {v : AdelicSymplecticBasics.Pl K} (w : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v) (u : (Fv K v)ˣ) (h : ‖u.val‖ = 1) :
    ‖(Units.map (WeilDeligneTheory.F.exT w).toMonoidHom u).val‖ = 1 := by
  have a : ‖WeilDeligneTheory.F.exT w u.val‖ ≤ 1 := norm_completionMap_le_one w h.le
  have b : ‖WeilDeligneTheory.F.exT w (u⁻¹).val‖ ≤ 1 := norm_completionMap_le_one w (by rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one])
  have c : ‖WeilDeligneTheory.F.exT w u.val‖ * ‖WeilDeligneTheory.F.exT w (u⁻¹).val‖ = 1 := by
    rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  show ‖WeilDeligneTheory.F.exT w u.val‖ = 1
  nlinarith [norm_nonneg (WeilDeligneTheory.F.exT w u.val), norm_nonneg (WeilDeligneTheory.F.exT w (u⁻¹).val)]
theorem completionMap_eq_localCompletionMap {v : AdelicSymplecticBasics.Pl K} (w : WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v) (m : w.1 ∈ placesOver₃ L v) : WeilDeligneTheory.F.exT w = CMBaseChange.lcm (⟨w.1, m⟩ : placesOver₃ L v) :=
  (WeilDeligneTheory.F.isContinuousExtension_placesOverHom w).uniq (exists_completion_hom_of_mem_plOv m).choose_spec
theorem ram_ne (v : AdelicSymplecticBasics.Pl K) {w : AdelicSymplecticBasics.Pl L} (hw : w ∈ placesOver₃ L v) : 1 ≤ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨(mem_placesOver_iff₃.1 hw).symm⟩
  exact Nat.one_le_iff_ne_zero.2 (Ideal.IsDedekindDomain.ramificationIdx_ne_zero_of_liesOver _ v.ne_bot)
theorem restriction_uniformizer_eq_prod {χ : Hecke K} {χ' : Hecke L} (e : ∀ x, χ'.χ (iI K L x) = χ.χ x) (v : AdelicSymplecticBasics.Pl K)
    (he : ∀ w ∈ placesOver₃ L v, v.asIdeal.ramificationIdx' w.asIdeal = 1) (hu : ∀ w ∈ placesOver₃ L v, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (χ'.loc w)) :
    ((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) = ∏ w ∈ placesOver₃ L v, ((χ'.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) := by
  rw [prod_loc e v, Units.coe_prod, ← placesAbove_eq_placesOver (L := L) v, ← Finset.prod_coe_sort (WeilDeligneTheory.F.PlacesOverHom (algebraMap K L) v) (fun w => ((χ'.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  have m : w.1 ∈ placesOver₃ L v := placesAbove_eq_placesOver (L := L) v ▸ w.2
  have n : ‖(Units.map (WeilDeligneTheory.F.exT w).toMonoidHom (SymplecticTransfer.unif v)).val‖ = (SymplecticTransfer.qv w.1)⁻¹ := by
    show ‖WeilDeligneTheory.F.exT w (SymplecticTransfer.unif v).val‖ = _
    rw [completionMap_eq_localCompletionMap w m, nrm_f (⟨w.1, m⟩ : placesOver₃ L v) (he _ m), SymplecticTransfer.norm_unif, qv_eq_pow_inertiaDeg (⟨w.1, m⟩ : placesOver₃ L v), inv_pow]
  exact congrArg Units.val (CyclicBaseChange.A.HeckeCharacterExtension.loc_unif χ' w.1 (hu _ m) _ n)
end
theorem ext_i {K : Type} {L : Fld} [Field K] [NumberField K] [NumberField L] [Algebra K L] (h2 : Module.finrank K L = 2)
    (e : SolubleTowers.IdeleClassUnitaryCharacterExtension) (χ : Hecke K) (hU : ∀ x, ‖(χ.χ x : ℂ)‖ = 1) : ∃ χ' : Hecke L, (∀ x, ‖(χ'.χ x : ℂ)‖ = 1) ∧ ∀ x, χ'.χ (iI K L x) = χ.χ x :=
  main (iJ h2) χ hU fun H μ a b c d => e L H μ a b c d
end CyclicBaseChange.TemperedSphericalNoPole
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct CMBaseChange TemperedSphericalNoPole
open BaseChangeAndInduction.QuadraticCharacterInduction
theorem chiT (e : SolubleTowers.IdeleClassUnitaryCharacterExtension) : QuadraticRestrictionCharacterExists := by
  intro k _ _ hU
  obtain ⟨s, σ, η, C⟩ := AutomorphicRepresentationsGL.CM.cyc_two (AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity) (GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ k) (GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two k)
  have hs : s ∉ Gal k := fun c => by
    obtain ⟨ξ, h1, h2⟩ := C.hom
    have := (h1 ⟨s, C.mem⟩).2 c
    rw [h2] at this
    exact absurd this (by decide)
  obtain rfl : σ = (IsCMField.complexConj k).toRingEquiv :=
    RingEquiv.ext fun a => Subtype.ext ((C.res a).trans (GrunwaldSplitAuxiliaryPlaces.conj_eq k C.mem hs a))
  letI := (incl C.le).toAlgebra
  have h2 : Module.finrank (GrunwaldSplitAuxiliaryPlaces.kp k) k = 2 := AutomorphicTensorProduct.finrank_cyc C Nat.prime_two
  obtain ⟨ξ, u, ex⟩ := ext_i h2 e η (TotallyRealFunctoriality.InductionCentralCharacter.quadraticChar_unitary C)
  refine ⟨ξ, u, fun w hw hcw => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v = und C.le w := ⟨_, rfl⟩
  have mw : w ∈ ov C.le v := BaseChangeAndInduction.mem_placesOver₆.2 hv.symm
  have P := AutomorphicTensorProduct.places _ _ 2 s _ η C Nat.prime_two v
  have sub : ∀ w' ∈ ov C.le v, w' = w ∨ w' = cv w := fun w' hw' => by
    by_cases sp : SplitIn C.le v
    · obtain ⟨e1, -⟩ := BaseChangeAndInduction.UnitarityOfLifts.orbit_split C Nat.prime_two v sp w mw
      rw [← e1] at hw'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hw'
      have : j = 0 ∨ j = 1 := by have := Finset.mem_range.1 hj; omega
      rcases this with rfl | rfl
      · exact .inl (AutomorphicTensorProduct.below_id w)
      · right; rw [pow_one]; rfl
    · obtain ⟨w0, h0⟩ := P.2.2.1.1 sp
      rw [h0, Finset.mem_singleton] at hw' mw
      exact .inl (hw'.trans mw.symm)
  have ur : ∀ w' ∈ ov C.le v, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (ξ.loc w') := fun w' hw' => by
    rcases sub w' hw' with rfl | rfl
    · exact hw
    · exact hcw
  have etaU : η.Unr v := fun b hb => by
    rw [prod_loc ex v]
    refine Finset.prod_eq_one fun w' _ => ur _ ?_ _ (norm_completionMap_unit w' b hb)
    have m : w'.1 ∈ placesOver₃ k v := by rw [← placesAbove_eq_placesOver]; exact w'.2
    exact m
  rcases TotallyRealFunctoriality.sgn C etaU hv.symm with ⟨f1, sp, e1⟩ | ⟨f2, o1, e1⟩
  · have ne : cv w ≠ w := tau_ne C v sp w mw
    have mc : cv w ∈ ov C.le v := by
      obtain ⟨e2, -⟩ := BaseChangeAndInduction.UnitarityOfLifts.orbit_split C Nat.prime_two v sp w mw
      rw [← e2]
      exact Finset.mem_image.2 ⟨1, by simp, by rw [pow_one]; rfl⟩
    have oe : ov C.le v = {w, cv w} := Finset.Subset.antisymm (fun w' h => by
      rcases sub w' h with rfl | rfl <;> simp) (by
      intro w' h
      rcases Finset.mem_insert.1 h with rfl | h
      · exact mw
      · rw [Finset.mem_singleton.1 h]; exact mc)
    have he : ∀ w' ∈ placesOver₃ k v, v.asIdeal.ramificationIdx' w'.asIdeal = 1 := fun w' h => by
      have s2 := sum_ramificationIdx_mul_inertiaDeg_placesOver (L := k) v
      rw [h2] at s2
      have cd : (placesOver₃ k v).card = 2 := by
        have : placesOver₃ k v = ov C.le v := rfl
        rw [this, oe, Finset.card_pair ne.symm]
      rcases cnt (placesOver₃ k v) _ (fun w' h => Nat.mul_pos (ram_ne v h) (f_pos ⟨w', h⟩)) s2 with ⟨-, q⟩ | ⟨c, -⟩
      · exact Nat.dvd_one.1 ⟨_, (q w' h).symm⟩
      · omega
    have := restriction_uniformizer_eq_prod ex v he ur
    refine ⟨fun c => absurd c ne, fun _ => ?_⟩
    have e3 : placesOver₃ k v = {w, cv w} := oe
    rw [e3, Finset.prod_pair ne.symm] at this
    exact this.symm.trans e1
  · have ce : cv w = w := by
      have := BaseChangeAndInduction.UnitarityOfLifts.below_inert C v w o1 1
      rwa [pow_one] at this
    have he : ∀ w' ∈ placesOver₃ k v, v.asIdeal.ramificationIdx' w'.asIdeal = 1 := fun w' h => by
      have s2 := sum_ramificationIdx_mul_inertiaDeg_placesOver (L := k) v
      rw [h2] at s2
      have e3 : placesOver₃ k v = {w} := o1
      rw [e3] at h s2
      obtain rfl := Finset.mem_singleton.1 h
      rw [Finset.sum_singleton] at s2
      have q1 := qv_eq_pow_inertiaDeg (⟨w', by rw [e3]; simp⟩ : placesOver₃ k v)
      have q2 := BaseChangeAndInduction.UnitarityOfLifts.residueCard_eq_pow_inertiaDeg₂ C.le w'
      rw [← hv, f2] at q2
      simp only at q1
      rw [q1] at q2
      have f : v.asIdeal.inertiaDeg' w'.asIdeal = 2 := pow_right_injective₀ (by linarith [SymplecticTransfer.one_lt_residueCard₇ v]) (by linarith [SymplecticTransfer.one_lt_residueCard₇ v] : SymplecticTransfer.qv v ≠ 1) q2
      rw [f] at s2
      omega
    have := restriction_uniformizer_eq_prod ex v he ur
    have e3 : placesOver₃ k v = {w} := o1
    rw [e3, Finset.prod_singleton] at this
    refine ⟨fun _ => this.symm.trans e1, fun c => absurd ce c⟩
end CyclicBaseChange
end
end
section
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct DirichletSeriesPositivity
open BaseChangeAndInduction.UnitarityOfLifts (uu yy U)
open TemperedSphericalNoPole
theorem zeroMirrorImage_of_inputs (I : AutomorphicTensorProduct.In) (M : TensorProductLocalParameters.StrongMultiplicityOnePair) (tt : TwistsTempered) (hs : TotallyRealFunctoriality.SmallExponentRigidity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : ZeroMirrorImage := by
  intro k _ _ hB n T σ x hp uσ hr hsp hx hx1 hpar
  obtain ⟨B, hBd⟩ : ∃ B : ℕ, ∀ w, ∀ a ∈ σ.f.parC w, |a.1| ≤ B := by
    refine ⟨∑ w, ((σ.f.parC w).map fun a => a.1.natAbs).sum, fun w a m => ?_⟩
    have h1 : a.1.natAbs ≤ ((σ.f.parC w).map fun a => a.1.natAbs).sum :=
      Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ m)
    have h2 := Finset.single_le_sum (f := fun w => ((σ.f.parC w).map fun a => a.1.natAbs).sum)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    have h3 : (a.1.natAbs : ℤ) = |a.1| := Int.natCast_natAbs _
    rw [← h3]; exact_mod_cast h1.trans h2
  refine ⟨B + 2, fun l χ τ f hl hχ ⟨z, tz⟩ ⟨P, Pd, ε, J, df, lf⟩ fx => ?_⟩
  have pos : 0 < 2 * n + 1 := Nat.succ_pos _
  have uτ := tz.1
  have hU := Ar.unitary_hecke_of_finite_order hχ
  have uσ' : (σ.f.tw χ).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ χ hU uσ
  have lt : σ.rk < 2 * n + 1 := by omega
  obtain ⟨a, b, h⟩ := I.fe k _ _ τ (σ.f.tw χ) pos σ.2 uτ uσ'
  have G := h _ _ uτ uσ' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have parχ : ∀ w, (σ.f.tw χ).parC w = σ.f.parC w := fun w => by
    have := BaseChangeAndInduction.Ar.complexParam_twist₂ LocalHarmonicAnalysis.locAll.2.1 σ.f χ 0 (fun w y => by
      have e : χ.co w y = 1 := hχ.2 _
      simp [e, chC]) w
    simpa using this
  obtain ⟨C, hC, e⟩ := ArchimedeanWhittakerTheory.InfinityTypeSeparation.gamma_eq_gammaRatio_tensorCharacterMultiset LocalHarmonicAnalysis.locAll.2.1 M τ (σ.f.tw χ) pos σ.2 uτ uσ' G
  have o := BaseChangeAndInduction.Ar.hasOrd_gammaQuotient (ArchimedeanWhittakerTheory.InfinityTypeSeparation.TensorCharacterMultiset τ (σ.f.tw χ)) (x : ℂ)
  have s0 : ((ArchimedeanWhittakerTheory.InfinityTypeSeparation.TensorCharacterMultiset τ (σ.f.tw χ)).map fun p => pole ((x : ℂ) + BaseChangeAndInduction.Ar.yv p) -
      pole (1 - (x : ℂ) - p.2 + (p.1.natAbs : ℂ) / 2)).sum = 0 := by
    refine Multiset.sum_eq_zero fun t ht => ?_
    obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.1 ht
    obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hp'
    obtain ⟨a', ma, hb⟩ := Multiset.mem_bind.1 hw
    obtain ⟨b', mb, rfl⟩ := Multiset.mem_map.1 hb
    obtain ⟨a2, a1⟩ := tau_par uτ tz.2.2.1 (fun φ => (hl φ).1) w (κ := B + 2) (fun φ => (hl φ).2) (by omega) ma
    have mb' : b' ∈ σ.f.parC w := parχ w ▸ mb
    refine pole_order_sub_eq_zero hx hx1 (B := B) a2 (small_par σ.2 uσ w mb') ?_
    rcases a1 with a1 | a1
    · exact .inl ⟨a1, hpar w _ mb'⟩
    · refine .inr ⟨?_, hBd w _ mb'⟩
      push_cast at a1
      exact a1
  rw [s0] at o
  have o2 : HasOrd (fun s => C * BaseChangeAndInduction.Ar.gR (ArchimedeanWhittakerTheory.InfinityTypeSeparation.TensorCharacterMultiset τ (σ.f.tw χ)) s) (x : ℂ) 0 := by
    simpa using (hasOrd_zero (f := fun _ => C) analyticAt_const hC).mul o
  have ho : HasOrd (fun s => a s / b s) (x : ℂ) 0 :=
    ⟨(G.1.analyticAt _).meromorphicAt.div (G.2.1.analyticAt _).meromorphicAt,
      (meromorphicOrderAt_congr (BaseChangeAndInduction.meromorphicEq_iff.1 e _)).trans o2.2⟩
  refine glob I pos σ.2 uτ uσ' lt.ne' J df lf G x fx ho fun v => ?_
  have re1 : (1 / 2 : ℝ) ≤ ((1 : ℂ) - x).re := by simp; linarith
  by_cases hv : v ∈ T.S
  · refine AutomorphicTensorProduct.Sl.evq_ne_zero_of_cuspidal_of_rank_lt I σ.2 lt ?_ (Ar.le_symm I pos σ.2 v (J v)) _
    rcases Types.mem_S.1 hv with b1 | b1
    · exact tz.2.2.2 v b1 ▸ (T.cu v b1).1.tw (nu_cont _)
    · have := ((I.twC k n T l τ z τ z tz tz).2 _ b1).2.1
      rwa [conjPlace_conjPlace₂] at this
  · have tp := tt k n T l τ uτ (fun φ => by have := (hl φ).2; omega) ⟨z, tz⟩
    have tf : TensorProductLocalParameters.TpF (AutomorphicTensorProduct.cf τ pos) v := (((hs S).2 k (AutomorphicTensorProduct.cf τ pos) v uτ).2.1).2 (tp.1 v)
    exact evq_ne_zero_of_half_le_re I σ.2 pos uσ hU (hsp v hv) tf (J v) re1
end CyclicBaseChange
end
end
