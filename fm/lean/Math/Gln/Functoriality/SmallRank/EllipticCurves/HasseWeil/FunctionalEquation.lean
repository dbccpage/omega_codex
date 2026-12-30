import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
import Gln.Functoriality.SmallRank.LFunctions.ArtinConjecture.GodementJacquet
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ArchimedeanFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.EulerProductComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.SphericalConverse
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.MixedSignaturePlaces
section
open NumberField Matrix
open scoped Classical
noncomputable section
namespace TotallyRealModularity.ArchimedeanFactorCancellation
open AutomorphicRepresentationsGL
def jJ (A : Type) [CommRing A] : GL (Fin 2) A :=
  ⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩
theorem generalLinearGroup_map_jJ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    GeneralLinearGroup.map f (jJ A) = jJ B :=
  Units.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [jJ])
theorem starGL_rank_two_eq {A : Type} [CommRing A] (a : GL (Fin 2) A) : SymplecticTransfer.starGL a =
    GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det a)⁻¹ * (jJ A * a * jJ A) := by
  have h : (a⁻¹ : GL (Fin 2) A).val = (a.val)⁻¹ := Matrix.coe_units_inv a
  have d : IsUnit a.val.det := (Matrix.isUnit_iff_isUnit_det _).1 a.isUnit
  have e := Ring.inverse_mul_cancel _ d
  refine Units.ext ?_
  rw [Matrix.det_fin_two] at e
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SymplecticTransfer.starGL, h, Matrix.inv_def, Matrix.adjugate_fin_two, jJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct,
      GeneralLinearGroup.det, Matrix.det_fin_two] <;>
    first
    | linear_combination (-(Ring.inverse (a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0)) * a.val 0 0) * e
    | linear_combination ((Ring.inverse (a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0)) * a.val 0 0) * e
    | linear_combination (-(Ring.inverse (a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0)) * a.val 0 1) * e
    | linear_combination ((Ring.inverse (a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0)) * a.val 0 1) * e
    | linear_combination (-(Ring.inverse (a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0)) * a.val 1 0) * e
    | linear_combination ((Ring.inverse (a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0)) * a.val 1 0) * e
    | linear_combination (-(Ring.inverse (a.val 0 0 * a.val 1 1 - a.val 0 1 * a.val 1 0)) * a.val 1 1) * e
variable {K : Type} [Field K] [NumberField K]
theorem starA_eq_scalar_mul_conj (g : GA K (Fin 2)) :
    adelicOuterInvolution g = scA (adelicDet g)⁻¹ * (rationalToAdelicGL₄ K (Fin 2) (jJ K) * g * rationalToAdelicGL₄ K (Fin 2) (jJ K)) := by
  obtain ⟨⟨g1, g2⟩, g3⟩ := g
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) ?_ <;>
    simp [adelicOuterInvolution, scA, adelicDet, rationalToAdelicGL₄, generalLinearGroup_map_jJ, starGL_rank_two_eq]
theorem dual_self (π : Cusp K (Fin 2)) (h : π.IsCC (Hecke.one K)) : π.dual = π := by
  have key : ∀ φ ∈ π.1, LinearMap.funLeft ℂ ℂ adelicOuterInvolution φ ∈ π.1 := fun φ hφ => by
    have e : LinearMap.funLeft ℂ ℂ adelicOuterInvolution φ = SymplecticTransfer.rt (rationalToAdelicGL₄ K (Fin 2) (jJ K)) φ := funext fun g => by
      show φ (adelicOuterInvolution g) = φ (g * _)
      rw [starA_eq_scalar_mul_conj, h φ hφ, mul_assoc, π.rat hφ]
      simp [Hecke.one]
    rw [e]; exact π.rinv _ φ hφ
  have le : π.dual.1 ≤ π.1 := by
    rw [Cusp.dual_val]; exact Submodule.map_le_iff_le_comap.2 key
  have e : π.1 = π.dual.1.map (LinearMap.funLeft ℂ ℂ adelicOuterInvolution) := by
    conv_lhs => rw [← π.dual_dual]
    exact Cusp.dual_val _
  refine Subtype.ext (le_antisymm le ?_)
  rw [e]; conv_rhs => rw [Cusp.dual_val]
  exact Submodule.map_mono le
variable {k : Type} [Field k] [NumberField k]
omit [NumberField k] in
theorem isEmpty_complexPlaces [IsTotallyReal k] : IsEmpty (CP k) :=
  ⟨fun w => (InfinitePlace.not_isComplex_iff_isReal.2 (IsTotallyReal.isReal w.1)) w.2⟩
theorem card_realPlaces_eq_finrank₃ [IsTotallyReal k] : Fintype.card (RP k) = Module.finrank ℚ k := by
  have := InfinitePlace.card_add_two_mul_card_eq_rank k
  rw [nrComplexPlaces_eq_zero_iff.2 inferInstance] at this
  simp only [mul_zero, add_zero] at this
  rw [← this, InfinitePlace.nrRealPlaces]
  convert rfl
theorem ind_w (π : Cusp k (Fin 2)) (h : QuaternionJacquetLanglands.IsWeightTwo π) (w : RP k) : ∃ n : ℕ, ∃ P ≤ Submodule.span ℂ
    (principalSeriesKFinite fun i => chR (![n + 2, n] i) (![1 / 2, -1 / 2] i)), IsGK P ∧ Maps (jR w) P π.1 := by
  have hp := (((LocalCoefficients.locInf k 2 π).1 w).1 _).2 rfl
  rw [h.2 w] at hp
  obtain ⟨β, a, ε, -, -, he, hM⟩ := hp
  have ha : ∀ i, a i = (.inr (1, 0), 0) := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [← he] at this
    exact Multiset.mem_singleton.1 this
  have hr : β.r = 1 := by
    have := congrArg Multiset.card he
    simpa using this.symm
  have hb : β.blk 1 = β.blk 0 := by
    have : Subsingleton (Fin β.r) := by rw [hr]; infer_instance
    exact Subsingleton.elim _ _
  refine ⟨ε (β.blk 0), _, ?_, CM.isLieKModule_realStandardModule β a ε, hM⟩
  have hs : realInducingCharacter β a ε = fun i => chR (![ε (β.blk 0) + 2, ε (β.blk 0)] i) (![1 / 2, -1 / 2] i) := by
    funext i
    fin_cases i
    · have : ∃ b, (0 : Fin 2) < b ∧ β.blk b = β.blk 0 := ⟨1, by decide, hb⟩
      simp [realInducingCharacter, ha, this]
      rw [Nat.add_comm]
    · have : ¬ ∃ b, (1 : Fin 2) < b ∧ β.blk b = β.blk 1 := fun ⟨b, hb1, _⟩ => by
        fin_cases b <;> simp at hb1
      simp [realInducingCharacter, ha, hb]
      norm_num
  rw [← hs]
  exact Submodule.span_mono fun f hf => hf.1
theorem ind_pi [IsTotallyReal k] (π : Cusp k (Fin 2)) (h : QuaternionJacquetLanglands.IsWeightTwo π) : ∃ n : RP k → ℕ,
    RankinSelbergTheory.Ind π (fun w => ![n w + 2, n w]) (fun _ => ![1 / 2, -1 / 2]) (fun _ _ => 0) (fun _ _ => 0) := by
  choose n hn using ind_w π h
  exact ⟨n, hn, fun w => (isEmpty_complexPlaces.false w).elim⟩
theorem exists_multiset_prod_eq_mul_cpow {α : Type} (M : Multiset α) (f : α → ℂ → ℂ)
    (h : ∀ a ∈ M, ∃ (c : ℂ) (A : ℝ), 0 < A ∧ ∀ s, f a s = c * (A : ℂ) ^ s) :
    ∃ (c : ℂ) (A : ℝ), 0 < A ∧ ∀ s, (M.map fun a => f a s).prod = c * (A : ℂ) ^ s := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨1, 1, one_pos, fun s => by simp⟩
  | cons a M ih =>
    obtain ⟨c, A, hA, e⟩ := h a (Multiset.mem_cons_self a M)
    obtain ⟨c', A', hA', e'⟩ := ih fun b hb => h b (Multiset.mem_cons_of_mem hb)
    refine ⟨c * c', A * A', mul_pos hA hA', fun s => ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, e, e', Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg hA.le hA'.le]
    ring
theorem flip_pow {A : ℝ} (hA : 0 < A) (s : ℂ) : (A : ℂ) ^ s = ((A⁻¹ : ℝ) : ℂ) ^ (-s) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hA.le]; exact Real.pi_ne_zero.symm),
    Complex.cpow_neg, inv_inv]
theorem eps_shape (x : WeilDeligneTheory.Pt) (φ : WeilDeligneTheory.Par x) :
    ∃ (c : ℂ) (A : ℝ), 0 < A ∧ ∀ s, WeilDeligneTheory.epsPsi x (WeilDeligneTheory.psi x) φ s = c * (A : ℂ) ^ s := by
  have E := (WeilDeligneTheory.mainEps ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.deligne41 ClassFieldsTheory.deligne511).2.1
  refine exists_multiset_prod_eq_mul_cpow φ (fun a s => WeilDeligneTheory.indecomposableEpsilon x (WeilDeligneTheory.psi x) a.1 (s + a.2)) fun a _ => ?_
  obtain ⟨c, A, -, hA, e⟩ := E.shape x a.1
  refine ⟨c * (A : ℂ) ^ (a.2 : ℂ), A, hA, fun s => ?_⟩
  rw [show WeilDeligneTheory.indecomposableEpsilon x (WeilDeligneTheory.psi x) a.1 (s + a.2) = (WeilDeligneTheory.locOf x).eps a.1 (s + a.2) from rfl, e,
    Complex.cpow_add _ _ (by exact_mod_cast hA.ne')]
  ring
theorem q0 (x : WeilDeligneTheory.Pt) : (x.q : ℂ) ≠ 0 := by
  have := (LocalCoefficients.wlf.weil.phi x).2.2.1
  exact_mod_cast (by omega : x.q ≠ 0)
theorem parameterLFactorInv_eq_prod_sat_of_unr {x : WeilDeligneTheory.Pt} (φ : WeilDeligneTheory.Par x) (h : SymmetricPowerDeduction.Loc.Unr φ) (s : ℂ) :
    SymmetricPowerDeduction.Loc.ParameterLFactorInv φ s = ((SymmetricPowerDeduction.Loc.sat φ).map fun b => 1 - b * (x.q : ℂ) ^ (-s)).prod := by
  unfold SymmetricPowerDeduction.Loc.ParameterLFactorInv SymmetricPowerDeduction.Loc.sat
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  obtain ⟨h1, h2⟩ := h a ha
  show (if WeilDeligneTheory.IsUnramifiedIrreducible a.1.1 then _ else _) = _
  rw [if_pos h2]
  simp only [Function.comp, h1]
  rw [mul_assoc, show ((WeilDeligneTheory.locOf x).q : ℂ) = (x.q : ℂ) from rfl, ← Complex.cpow_add _ _ (q0 x)]
  change _ = 1 - a.1.1.1 (WeilDeligneTheory.Phi x.k x.P) * _
  congr 3
  push_cast
  ring
end TotallyRealModularity.ArchimedeanFactorCancellation
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology
open scoped Classical
noncomputable section
namespace TotallyRealModularity.ArchimedeanFactorCancellation
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
open AutomorphicComparison (Rp GLv)
variable {k : Fld} [NumberField k]
theorem exists_localFactors_eq_parameter [Fact CharCusp] (π : Cusp k (Fin 2)) : ∃ (P Pd : Pl k → Polynomial ℂ) (ε : Pl k → ℂ → ℂ),
    RankinSelbergTheory.AreFiniteLocalFactors π (Hecke.one k).cusp P Pd ε ∧
    (∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) π) s) ∧
    (∀ v s, (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (Cusp.par (ptV k v) π)) s) ∧
    ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s := by
  let c' : Cusp k (Fin 1) := (Hecke.one k).cusp
  have gp : ∀ v, GoodPsi (ptV k v) (psi (ptV k v)) := fun v => (WeilDeligneTheory.psi'.std _).2
  have sh := fun v => RankinSelbergTheory.Main.sha k 2 π v (psi (ptV k v)) two_pos (gp v).1 (gp v).2
  have sh' := fun v => RankinSelbergTheory.Main.sha k 1 c' v (psi (ptV k v)) one_pos (gp v).1 (gp v).2
  choose P Pd ε h using fun v => LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) 2 1 (π.loc v) (c'.loc v) (psi (ptV k v)) two_pos one_pos
    (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2
  have o : ∀ v, rec' (ptV k v) (Fin 1) (c'.loc v) = {((locOf (ptV k v)).one, 0)} := fun v => ArtinSatoTate.GodementJacquetFromRankinSelberg.one_par (ptV k v)
  have R := fun v s => ((LocalCoefficients.recs LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).1 (ptV k v)).pair 2 1 (π.loc v) (c'.loc v) (psi (ptV k v)) (P v)
    (Pd v) (ε v) two_pos one_pos (sh v).1 (sh' v).1 (gp v) (sh v).2 (sh' v).2 (h v) s
  refine ⟨P, Pd, ε, h, fun v s => ?_, fun v s => ?_, fun v s => ?_⟩
  · refine (R v s).1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.1.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
  · refine (R v s).2.2.trans ?_
    rw [o, (LocalCoefficients.wlf.laws (ptV k v)).tensorParameter_one]; rfl
theorem sph_ev (π : Cusp k (Fin 2)) : {v : Pl k | ¬ (nPsi (ptV k v) (psi (ptV k v)) = 0 ∧ (π.loc v).Sph)}.Finite := by
  have := Filter.eventually_cofinite.1 ((LocalCoefficients.wlf.psi.ae k).and (LocalHarmonicAnalysis.NumberFieldFlath.flath π).unr)
  refine this.subset fun v hv h' => hv ⟨h'.1, h'.2 _ (LocalCoefficients.locF_holds _ 2 π v).1⟩
theorem unr_of (π : Cusp k (Fin 2)) {v : Pl k} (h : (π.loc v).Sph) : Unr (Cusp.par (ptV k v) π) :=
  ((LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 2 (ptV k v) π).2.2.2.2.2.1).1 h
theorem eps_prod (π : Cusp k (Fin 2)) (ε : Pl k → ℂ → ℂ)
    (hε : ∀ v s, ε v s = epsPsi (ptV k v) (psi (ptV k v)) (Cusp.par (ptV k v) π) s) :
    ∃ (C : ℂ) (A : ℝ), 0 < A ∧ ∀ s, ∏ᶠ v, ε v s = C * (A : ℂ) ^ (-s) := by
  set T := (sph_ev π).toFinset
  have e1 : ∀ s, ∏ᶠ v, ε v s = ∏ v ∈ T, ε v s := fun s =>
    finprod_eq_prod_of_mulSupport_subset _ fun v hv => by
      rw [Set.Finite.coe_toFinset]
      intro hc
      exact hv ((hε v s).trans (LocalCoefficients.wlf.eps.unr _ _ _ s (WeilDeligneTheory.psi'.std _).2 hc.1 (unr_of π hc.2)))
  obtain ⟨C, A, hA, e⟩ := exists_multiset_prod_eq_mul_cpow T.val (fun v s => ε v s) fun v _ => by
    obtain ⟨c, A, hA, e⟩ := eps_shape (ptV k v) (Cusp.par (ptV k v) π)
    exact ⟨c, A, hA, fun s => (hε v s).trans (e s)⟩
  exact ⟨C, A⁻¹, inv_pos.2 hA, fun s => by rw [e1, ← flip_pow hA]; exact e s⟩
theorem eq_far {u v : ℂ → ℂ} (du : Differentiable ℂ u) (dv : Differentiable ℂ v) (x : ℝ)
    (h : ∀ s : ℂ, x < s.re → u s = v s) : u = v := by
  have hD : Differentiable ℂ (u - v) := du.sub dv
  have ev : (u - v) =ᶠ[𝓝 ((x + 1 : ℝ) : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show x < (((x + 1 : ℝ)) : ℂ).re by simp)] with s hs
    simp [h s hs]
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => hD.analyticAt z)
    isPreconnected_univ (Set.mem_univ _) ev
  funext s
  simpa [sub_eq_zero] using this (Set.mem_univ s)
theorem residueCard_cast_eq₄ (v : Pl k) : ((ptV k v).q : ℂ) = (SymplecticTransfer.qv v : ℂ) := by
  rw [show ((ptV k v).q : ℂ) = (Ideal.absNorm v.asIdeal : ℂ) from
    congrArg Nat.cast (LocalCoefficients.wlf.weil.phi (ptV k v)).2.2.2]
  simp [SymplecticTransfer.qv]
theorem conv [Fact CharCusp] (π : Cusp k (Fin 2)) (hu : π.Unitary) (P : Pl k → Polynomial ℂ)
    (hP : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (Cusp.par (ptV k v) π) s)
    (hN : ∀ v (s : ℂ), 1 ≤ s.re → (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0)
    {f : ℂ → ℂ} (df : Differentiable ℂ f) (hf : RankinSelbergTheory.HasEulerProductFarRight P 1 f) (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => (ParameterLFactorInv (Cusp.par (ptV k v) π) s)⁻¹) (f s) := by
  set S := (Filter.eventually_cofinite.1 (LocalHarmonicAnalysis.NumberFieldFlath.flath π).unr).toFinset
  have sph : ∀ v ∉ S, (π.loc v).Sph := fun v hv => by
    rw [Set.Finite.mem_toFinset] at hv
    exact (not_not.1 hv) _ (LocalCoefficients.locF_holds _ 2 π v).1
  have ex : ∀ v ∉ S, ∃ α : Fin 2 → ℂ, HeckeM (π.loc v) α ∧ sat (Cusp.par (ptV k v) π) = ms α := fun v hv => by
    obtain ⟨z, h1, -, h3⟩ := Lt.hecke_ex LocalCoefficients.wlf (LocalCoefficients.Det.locP LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal) (x := ptV k v)
      (LocalCoefficients.locF_holds _ 2 π v).1.1 (sph v hv)
    exact ⟨_, h1, h3⟩
  choose! α hα using ex
  obtain ⟨L, dL, -, hL, -⟩ := (RankinSelbergTheory.Main.part k 2 1 π (Hecke.one k).cusp S α (fun _ _ => 1) two_pos one_pos hu
    BaseChangeAndInduction.Ar.one_unitary (fun v hv => (hα v hv).1) (fun v _ => AutomorphicTensorProduct.one_hecke (BaseChangeAndInduction.CuspFormLocalComponents₂.glob' RankinSelbergTheory.Main.sha) v)).1
    (fun t ⟨h, _⟩ => by omega)
  have fac : ∀ v ∉ S, ∀ t, RankinSelbergTheory.eul (α v) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v : ℂ) ^ (-t)) = ParameterLFactorInv (Cusp.par (ptV k v) π) t :=
    fun v hv t => by
      rw [parameterLFactorInv_eq_prod_sat_of_unr _ (unr_of π (sph v hv)), (hα v hv).2, residueCard_cast_eq₄ v]
      simp only [RankinSelbergTheory.eul, ms, mul_one, Multiset.map_map, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        pow_one, Function.comp_def]
      rfl
  obtain ⟨M, hMdef⟩ : ∃ M : ℂ → ℂ, M = fun t => L t * ∏ v ∈ S, ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-t)))⁻¹ :=
    ⟨_, rfl⟩
  have hM : ∀ t : ℂ, 1 < t.re → HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-t)))⁻¹) (M t) := fun t ht => by
    have e : (fun v : {v // v ∉ S} => ((P v.1).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-t)))⁻¹) =
        fun v => (RankinSelbergTheory.eul (α v.1) (fun _ : Fin 1 => (1 : ℂ)) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-t)))⁻¹ :=
      funext fun v => by rw [fac v.1 v.2 t, hP]
    have h2 : HasProd (fun v : {v // v ∉ S} => ((P v.1).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-t)))⁻¹) (L t) := by
      rw [e]; exact hL t ht
    rw [hMdef]
    show HasProd _ (L t * _)
    rw [mul_comm]
    exact (Finset.hasProd S (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-t)))⁻¹)).mul_compl h2
  have q0' : ∀ v : Pl k, (SymplecticTransfer.qv v : ℂ) ≠ 0 := fun v => by rw [← residueCard_cast_eq₄]; exact q0 _
  have dM : DifferentiableOn ℂ M {t | 1 < t.re} := by
    rw [hMdef]
    exact fun t ht => (dL t).mul (DifferentiableAt.fun_finsetProd fun v _ => ((P v).differentiable.differentiableAt.comp t
      ((differentiableAt_id.neg).const_cpow (Or.inl (q0' v)))).inv (hN v t (le_of_lt ht))) |>.differentiableWithinAt
  obtain ⟨x₀, hx⟩ := hf
  have U : IsOpen {t : ℂ | 1 < t.re} := isOpen_lt continuous_const Complex.continuous_re
  have ev : (f - M) =ᶠ[𝓝 (((max x₀ 1 + 1 : ℝ)) : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show max x₀ 1 < (((max x₀ 1 + 1 : ℝ)) : ℂ).re by simp)] with t ht
    obtain ⟨a, ha, e⟩ := hx t (lt_of_le_of_lt (le_max_left _ _) ht)
    have := ha.unique (hM t (lt_of_le_of_lt (le_max_right _ _) ht))
    simp [e, this]
  have eq := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((df.differentiableOn.sub dM).analyticOnNhd U) (convex_halfSpace_re_gt 1).isPreconnected
    (show (((max x₀ 1 + 1 : ℝ)) : ℂ) ∈ {t : ℂ | 1 < t.re} by simp) ev
  have e1 : f s = M s := sub_eq_zero.1 (eq hs)
  rw [e1]
  convert hM s hs using 2 with v
  rw [hP]
theorem functional_equation_identity [Fact CharCusp] {π : Cusp k (Fin 2)} {P Pd : Pl k → Polynomial ℂ} {ε : Pl k → ℂ → ℂ} {a b : ℂ → ℂ}
    (G : RankinSelbergTheory.Gam π (Hecke.one k).cusp a b) (J : RankinSelbergTheory.AreFiniteLocalFactors π (Hecke.one k).cusp P Pd ε)
    (hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))
    {F : ℂ → ℂ} (dF : Differentiable ℂ F) (hF : RankinSelbergTheory.HasEulerProductFarRight P 1 F) (cE : Continuous fun s => ∏ᶠ v, ε v s) :
    ∀ s, F s * b s = a s * (∏ᶠ v, ε v s) * F (1 - s) := by
  obtain ⟨da, db, -, -, h⟩ := G
  obtain ⟨f, g, Q, df, dg, dQ, Q0, lf, lg, e⟩ := h P Pd ε J
  obtain ⟨x0, h0⟩ := hF
  obtain ⟨x1, h1⟩ := lf
  obtain ⟨x2, h2⟩ := lg
  have ef : f = fun s => Q s * F s := eq_far df (dQ.mul dF) (max x0 x1) fun s hs => by
    obtain ⟨a0, p0, e0⟩ := h0 s (lt_of_le_of_lt (le_max_left _ _) hs)
    obtain ⟨a1, p1, e1⟩ := h1 s (lt_of_le_of_lt (le_max_right _ _) hs)
    rw [e1, e0, p1.unique p0]; simp
  have eg : g = fun s => Q (1 - s) * F s :=
    eq_far dg ((dQ.comp ((differentiable_const 1).sub differentiable_id)).mul dF) (max x0 x2) fun s hs => by
      obtain ⟨a0, p0, e0⟩ := h0 s (lt_of_le_of_lt (le_max_left _ _) hs)
      obtain ⟨a2, p2, e2⟩ := h2 s (lt_of_le_of_lt (le_max_right _ _) hs)
      have p2' : HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a2 := by
        simpa only [hd] using p2
      rw [e2, e0, p2'.unique p0]; simp
  have key : ∀ s, Q s * (F s * b s - a s * (∏ᶠ v, ε v s) * F (1 - s)) = 0 := fun s => by
    have := e s
    simp only [ef, eg, sub_sub_cancel] at this
    linear_combination this
  intro z
  have := eq_of_ev (Φ := fun s => F s * b s - a s * (∏ᶠ v, ε v s) * F (1 - s))
    ((dF.continuous.mul db.continuous).sub ((da.continuous.mul cE).mul
      (dF.continuous.comp (continuous_const.sub continuous_id)))).continuousAt
    (by filter_upwards [ev_ne dQ Q0 z] with s hs; exact (mul_eq_zero.1 (key s)).resolve_left hs)
  exact sub_eq_zero.1 this
end TotallyRealModularity.ArchimedeanFactorCancellation
end
end
section
set_option backward.isDefEq.respectTransparency false
open NumberField Filter Topology Complex
open scoped Classical
noncomputable section
namespace TotallyRealModularity
open CharactersWithLocalConditions WeilDeligneTheory AutomorphicRepresentationsGL SymmetricPowerDeduction.Loc
theorem weightTwoFunctionalEquation_holds : WeightTwoFunctionalEquation := by
  intro k _ _ π hW hcc
  have : Fact CharCusp := ⟨LocalCoefficients.gl1.1⟩
  have hu : π.Unitary := hW.1
  have u' : (Hecke.one k).cusp.Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨P, Pd, ε, J, hP, hPd, hε⟩ := ArchimedeanFactorCancellation.exists_localFactors_eq_parameter π
  have sd : ∀ v : Pl k, dualP (Cusp.par (ptV k v) π) = Cusp.par (ptV k v) π := fun v =>
    ((congrArg (fun c => Cusp.par (ptV k v) c) (ArchimedeanFactorCancellation.dual_self π hcc)).symm.trans
      (LocalCoefficients.Det.parOps LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal 2 (ptV k v) π).1).symm
  have hd : ∀ v (s : ℂ), (Pd v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) := fun v s => by
    rw [hPd, hP, sd]
  obtain ⟨F, dF, -, lF⟩ := (RankinSelbergTheory.Main.ent k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J).1
    (fun t ⟨h, _⟩ => by omega)
  obtain ⟨a, b, hab⟩ := RankinSelbergTheory.Main.fe k 2 1 π (Hecke.one k).cusp two_pos one_pos hu u'
  have G := hab π (Hecke.one k).cusp hu u' (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  obtain ⟨C, A, hA, hE⟩ := ArchimedeanFactorCancellation.eps_prod π ε hε
  have cE : Continuous fun s => ∏ᶠ v, ε v s := by
    have : (fun s => ∏ᶠ v, ε v s) = fun s => C * (A : ℂ) ^ (-s) := funext hE
    rw [this]
    exact continuous_const.mul (continuous_neg.const_cpow (Or.inl (by exact_mod_cast hA.ne')))
  have hFE := ArchimedeanFactorCancellation.functional_equation_identity G J hd dF lF cE
  obtain ⟨n, hI⟩ := ArchimedeanFactorCancellation.ind_pi π hW
  obtain ⟨c, c0, hg⟩ := RankinSelbergTheory.Main.gj0 k 2 π (Hecke.one k).cusp _ _ _ _ _ _ _ _ a b two_pos hu u' hI
    UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one G
  have := ArchimedeanFactorCancellation.isEmpty_complexPlaces (k := k)
  simp only [Fin.prod_univ_two, RankinSelbergTheory.iR, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, add_zero,
    Bool.toNat_false, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.add_mod_right] at hg
  choose h σ hσ hh hY using fun w : RP k => ArchimedeanFactorCancellation.gammaReal_inv_mul_eq_gammaComplex_inv (n w % 2) (Nat.mod_lt _ two_pos)
  have eY : ∀ t : ℂ, t ≠ 1 / 2 → (∏ x, (t + 1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹ * (t + -1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹) =
      (∏ w, h w t) * (Gammaℂ (t + 1 / 2))⁻¹ ^ Fintype.card (RP k) := fun t ht => by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← (hY w t ht).2]; ring_nf
  have eY' : ∀ t : ℂ, 1 - t ≠ 1 / 2 →
      (∏ x, (1 - t - 1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹ * (1 - t - -1 / 2 + ↑(n x % 2)).Gammaℝ⁻¹) =
      (∏ w, h w (1 - t)) * (Gammaℂ (1 - t + 1 / 2))⁻¹ ^ Fintype.card (RP k) := fun t ht => by
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← (hY w (1 - t) ht).2]; ring_nf
  obtain ⟨Λ, w, dΛ, hw, hpos, hfe⟩ := ArchimedeanFactorCancellation.core (F := F) (a := a) (b := b) (E := fun s => ∏ᶠ v, ε v s)
    (H := fun t => ∏ w, h w t) (c := c) (σ := ∏ w, σ w) (C := C) (d := Fintype.card (RP k)) hA dF G.2.1 G.2.2.2.1
    hE (by rw [← Finset.prod_pow]; simp [hσ]) (fun s => by simp [hh, Finset.prod_mul_distrib])
    (fun s hs => Finset.prod_ne_zero_iff.2 fun w _ => (hY w s hs).1) hFE (fun s hs => by
      have h1 : 1 - s ≠ 1 / 2 := fun e => hs (by linear_combination -e)
      have := hg s
      rw [eY s hs, eY' s h1] at this
      exact this)
  refine ⟨F, Λ, A, w, dF, dΛ, hA, hw, fun s hs => ArchimedeanFactorCancellation.conv π hu P hP (fun v s hs =>
    RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k 2 1 π (Hecke.one k).cusp P Pd ε two_pos one_pos hu u' J v s hs) dF lF s hs,
    fun s hs => by rw [hpos s hs, ArchimedeanFactorCancellation.card_realPlaces_eq_finrank₃], hfe⟩
end TotallyRealModularity
end
end
