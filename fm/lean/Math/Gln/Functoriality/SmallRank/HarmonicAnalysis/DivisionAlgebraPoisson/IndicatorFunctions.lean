import Gln.Functoriality.SmallRank.HarmonicAnalysis.DivisionAlgebraPoisson.LatticeSums
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraUnits.Norm
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP GA FiniteAdeles₄)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct ideleToAdele)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl Fv)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Ew)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum.EquidistributionTestFunctions
theorem lc_ind {X : Type} [TopologicalSpace X] {T : Set X} (h : IsClopen T) :
    IsLocallyConstant (T.indicator (1 : X → ℂ)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases hx : x ∈ T
  · filter_upwards [h.2.mem_nhds hx] with y hy
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]; rfl
  · filter_upwards [h.1.isOpen_compl.mem_nhds hx] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
def zF (S : Finset (Pl E)) (y : ι → FiniteAdeles₄ E) : ι → FiniteAdeles₄ E := fun j => y j - ∑ w ∈ S, DefiniteUnitaryGroup.singleTerm₂ w (DefiniteUnitaryGroup.ev w (y j))
theorem ev_c (w : Pl E) : Continuous fun x : Ad E => DefiniteUnitaryGroup.ev w x := DefiniteUnitaryGroup.cont_eval w
theorem continuous_zF (S : Finset (Pl E)) : Continuous (zF S : (ι → FiniteAdeles₄ E) → ι → FiniteAdeles₄ E) :=
  continuous_pi fun j => (continuous_apply j).sub (continuous_finsetSum _ fun w _ =>
    (DefiniteUnitaryGroup.continuous_singleAdele w).comp ((ev_c w).comp (continuous_apply j)))
theorem eval_singleAdele_of_ne₂ {u w : Pl E} (h : u ≠ w) (a : Ew E w) : DefiniteUnitaryGroup.ev u (DefiniteUnitaryGroup.singleTerm₂ w a) = 0 := DefiniteUnitaryGroup.singleAdele_apply_of_ne h a
theorem eval_singleAdele_self (w : Pl E) (a : Ew E w) : DefiniteUnitaryGroup.ev w (DefiniteUnitaryGroup.singleTerm₂ w a) = a := DefiniteUnitaryGroup.singleAdele_apply_self w a
theorem sum_ev (S : Finset (Pl E)) (a : Ad E) (h : ∀ v ∉ S, DefiniteUnitaryGroup.ev v a = 0) :
    a = ∑ w ∈ S, DefiniteUnitaryGroup.singleTerm₂ w (DefiniteUnitaryGroup.ev w a) := by
  refine AutomorphicRepresentationsGL.ext_ev fun v => ?_
  change DefiniteUnitaryGroup.ev v a = DefiniteUnitaryGroup.ev v (∑ w ∈ S, DefiniteUnitaryGroup.singleTerm₂ w (DefiniteUnitaryGroup.ev w a))
  rw [map_sum]
  by_cases hv : v ∈ S
  · rw [Finset.sum_eq_single v (fun w _ hw => eval_singleAdele_of_ne₂ hw.symm _) (fun h' => absurd hv h'), eval_singleAdele_self]
  · rw [h v hv, Finset.sum_eq_zero fun w hw => eval_singleAdele_of_ne₂ (fun e => hv (by rw [e]; exact hw)) _]
theorem zF_add_of_ev_eq_zero (S : Finset (Pl E)) (y t : ι → FiniteAdeles₄ E) (h : ∀ j, ∀ v ∉ S, DefiniteUnitaryGroup.ev v (t j) = 0) :
    zF S (y + t) = zF S y := by
  funext j
  have h1 := sum_ev S (t j) (h j)
  simp only [zF, Pi.add_apply, map_add, Finset.sum_add_distrib]
  rw [← h1]; abel
theorem inf_zS (S : Finset (Pl E)) (y : RankinSelbergTheory.AdelicRowVector E ι) : RankinSelbergTheory.inf (zeroAtPlaces₂ S y) = RankinSelbergTheory.inf y := rfl
theorem fin_zS_eq_zF (S : Finset (Pl E)) (y : RankinSelbergTheory.AdelicRowVector E ι) : RankinSelbergTheory.fin (zeroAtPlaces₂ S y) = zF S (RankinSelbergTheory.fin y) := rfl
theorem sub_zeroAtS_congr (S : Finset (Pl E)) {y y' : RankinSelbergTheory.AdelicRowVector E ι} (h : ∀ j, ∀ w ∈ S, DefiniteUnitaryGroup.ev w (y j).2 = DefiniteUnitaryGroup.ev w (y' j).2) :
    y - zeroAtPlaces₂ S y = y' - zeroAtPlaces₂ S y' := by
  funext j
  refine Prod.ext ?_ ?_
  · simp [zeroAtPlaces₂]
  · simp only [zeroAtPlaces₂, Pi.sub_apply, Prod.snd_sub, sub_sub_cancel]
    exact Finset.sum_congr rfl fun w hw => by rw [h j w hw]
theorem continuous_zS (S : Finset (Pl E)) : Continuous (zeroAtPlaces₂ S : RankinSelbergTheory.AdelicRowVector E ι → RankinSelbergTheory.AdelicRowVector E ι) :=
  continuous_pi fun j => Continuous.prodMk (continuous_fst.comp (continuous_apply j))
    ((continuous_apply j).comp ((continuous_zF S).comp (continuous_pi fun j => continuous_snd.comp (continuous_apply j))))
section alg
variable {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
def kp (e : Module.Basis ι E B) (w : Pl E) (t : ι → Ew E w) : LocalAlgebraAt B w := ∑ j, t j ⊗ₜ[E] e j
theorem continuous_localOfCoords (e : Module.Basis ι E B) (w : Pl E) : Continuous (kp e w) :=
  continuous_finsetSum _ fun j _ => (DivisionAlgebraAdeles.cont_tmul (e j)).comp (continuous_apply j)
theorem repr_localOfCoords (e : Module.Basis ι E B) (w : Pl E) (t : ι → Ew E w) (k : ι) :
    (e.baseChange (Ew E w)).repr (kp e w t) k = t k := by
  simp [kp, map_sum, Finsupp.single_apply]
def bW (S : Finset (Pl E)) (W : Set (ι → FiniteAdeles₄ E)) : (ι → FiniteAdeles₄ E) → ℂ := (zF S ⁻¹' W).indicator 1
theorem sb_PhV_ten (e : Module.Basis ι E B) (S : Finset (Pl E))
    (hU : ∀ (w : S) (m : ℕ), IsCompact (BoundedConductorFiniteness.PrincipalUnitSet w.1 m : Set (LocalAlgebraAt B w.1)) ∧ IsClopen (BoundedConductorFiniteness.PrincipalUnitSet w.1 m : Set (LocalAlgebraAt B w.1)))
    (a : SchwartzMap (RankinSelbergTheory.ArchimedeanRowVector E ι) ℂ) {W : Set (ι → FiniteAdeles₄ E)} (hWc : IsCompact W) (hWo : IsClopen W) (m : S → ℕ) :
    RankinSelbergTheory.RapidDecayWithFourier (PhV e S (RankinSelbergTheory.pureTensor₃ a (bW S W)) m) := by
  set T : Set (ι → FiniteAdeles₄ E) := {y | zF S y ∈ W ∧ ∀ w : S, kp e w.1 (fun j => DefiniteUnitaryGroup.ev w.1 (y j)) ∈ BoundedConductorFiniteness.PrincipalUnitSet w.1 (m w)} with hT
  have e1 : PhV e S (RankinSelbergTheory.pureTensor₃ a (bW S W)) m = RankinSelbergTheory.pureTensor₃ a (T.indicator 1) := funext fun y => by
    simp only [PhV, RankinSelbergTheory.pureTensor₃, mul_assoc]
    congr 1
    by_cases h : RankinSelbergTheory.fin y ∈ T
    · rw [Set.indicator_of_mem h, bW, Set.indicator_of_mem (show RankinSelbergTheory.fin y ∈ zF S ⁻¹' W from h.1),
        Finset.prod_eq_one fun w _ => Set.indicator_of_mem (h.2 w) _]
      simp
    · rw [Set.indicator_of_notMem h]
      by_cases h1 : RankinSelbergTheory.fin y ∈ zF S ⁻¹' W
      · obtain ⟨w, hw⟩ : ∃ w : S, kp e w.1 (fun j => DefiniteUnitaryGroup.ev w.1 (RankinSelbergTheory.fin y j)) ∉ BoundedConductorFiniteness.PrincipalUnitSet w.1 (m w) := by
          by_contra c
          push Not at c
          exact h ⟨h1, c⟩
        rw [Finset.prod_eq_zero (Finset.mem_univ w) (Set.indicator_of_notMem hw _), mul_zero]
      · rw [bW, Set.indicator_of_notMem h1, zero_mul]
  have hcl : IsClopen T := by
    have h1 : IsClopen (zF S ⁻¹' W : Set (ι → FiniteAdeles₄ E)) := hWo.preimage (continuous_zF S)
    have h2 : IsClopen (⋂ w : S, (fun y : ι → FiniteAdeles₄ E => kp e w.1 (fun j => DefiniteUnitaryGroup.ev w.1 (y j))) ⁻¹' BoundedConductorFiniteness.PrincipalUnitSet w.1 (m w)) :=
      isClopen_iInter_of_finite fun w => (hU w (m w)).2.preimage
        ((continuous_localOfCoords e w.1).comp (continuous_pi fun j => (ev_c w.1).comp (continuous_apply j)))
    convert h1.inter h2 using 1
    ext y; simp [hT, Set.mem_iInter]
  set G : (ι → FiniteAdeles₄ E) × (∀ w : S, ι → Ew E w.1) → ι → FiniteAdeles₄ E := fun p j => p.1 j + ∑ w : S, DefiniteUnitaryGroup.singleTerm₂ w.1 (p.2 w j) with hG
  have Gc : Continuous G := continuous_pi fun j => ((continuous_apply j).comp continuous_fst).add
    (continuous_finsetSum _ fun w _ => (DefiniteUnitaryGroup.continuous_singleAdele w.1).comp
      ((continuous_apply j).comp ((continuous_apply w).comp continuous_snd)))
  have hCw : ∀ w : S, IsCompact ((fun x : LocalAlgebraAt B w.1 => fun k => (e.baseChange (Ew E w.1)).repr x k) '' BoundedConductorFiniteness.PrincipalUnitSet w.1 (m w)) :=
    fun w => (hU w (m w)).1.image (continuous_pi fun k => DivisionAlgebraAdeles.cont_repr e k)
  have hTc : IsCompact T := by
    refine IsCompact.of_isClosed_subset ((hWc.prod (isCompact_univ_pi hCw)).image Gc) hcl.1 fun y hy => ?_
    refine ⟨(zF S y, fun w j => DefiniteUnitaryGroup.ev w.1 (y j)), ⟨hy.1, fun w _ => ⟨_, hy.2 w, funext fun k => repr_localOfCoords e w.1 _ k⟩⟩, ?_⟩
    funext j
    have := Finset.sum_coe_sort S (fun w => DefiniteUnitaryGroup.singleTerm₂ w (DefiniteUnitaryGroup.ev w (y j)))
    simp only [hG, zF]
    rw [this]
    simp
  rw [e1]
  exact RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor a ⟨lc_ind hcl, HasCompactSupport.intro hTc fun y hy => Set.indicator_of_notMem hy _⟩
end alg
end SimpleTraceFormula.DivisionAlgebraPoissonSum.EquidistributionTestFunctions
end
end
section
open scoped NumberField TensorProduct Topology Classical ContDiff
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP GA FiniteAdeles₄)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct ideleToAdele)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl Fv)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Ew)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum.EquidistributionTestFunctions
variable {n : ℕ} {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem small_pi {U : Set (ι → FiniteAdeles₄ E)} (hU : U ∈ 𝓝 0) :
    ∃ M : ℕ, 0 < M ∧ ∀ u : ι → FiniteAdeles₄ E, (∀ j, u j ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) → (fun j => (M : FiniteAdeles₄ E) * u j) ∈ U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨I, t, ht, hs⟩ := hU
  have h : (⋂ i, t i) ∈ 𝓝 (0 : FiniteAdeles₄ E) := Filter.iInter_mem.2 ht
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.D.small h
  exact ⟨M, M0, fun u hu => hs fun i _ => Set.mem_iInter.1 (hM _ (hu i)) i⟩
theorem bump [IsTotallyComplex E] (c : RankinSelbergTheory.ArchimedeanRowVector E ι) {r : ℝ} (hr : 0 < r) : ∃ a : SchwartzMap (RankinSelbergTheory.ArchimedeanRowVector E ι) ℂ,
    (∀ y, 0 ≤ (a y).re ∧ (a y).im = 0) ∧ a c ≠ 0 ∧ (∀ y, a y ≠ 0 → ‖y - c‖ < r) ∧
    ∀ k : ℝ, ∃ C : ℝ, ∀ y, ‖a y‖ ≤ C * (1 + ‖y‖) ^ (-k) := by
  let b : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  have hs : ContDiff ℝ ∞ fun y => ((b y : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport fun y => ((b y : ℝ) : ℂ) :=
    b.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) Complex.ofReal_zero
  have ha : ∀ y, hc.toSchwartzMap hs y = ((b y : ℝ) : ℂ) := fun _ => rfl
  have hsupp : ∀ y, ((b y : ℝ) : ℂ) ≠ 0 → ‖y - c‖ < r := fun y h => by
    have h1 : y ∈ Function.support b := fun h0 => h (by simp [h0])
    rw [b.support_eq, Metric.mem_ball, dist_eq_norm] at h1
    exact h1
  refine ⟨hc.toSchwartzMap hs, fun y => ?_, ?_, fun y h => ?_, fun k => ?_⟩
  · rw [ha]; simpa using b.nonneg
  · rw [ha, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))]; simp
  · rw [ha] at h; exact hsupp y h
  · refine ⟨(1 + (‖c‖ + r)) ^ |k|, fun y => ?_⟩
    rw [ha]
    by_cases h : ((b y : ℝ) : ℂ) = 0
    · rw [h, norm_zero]; positivity
    · have h1 := hsupp y h
      have h2 : ‖y‖ ≤ ‖c‖ + r := by
        have := norm_sub_norm_le y c
        linarith
      have s1 : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      have T0 : 0 < 1 + (‖c‖ + r) := by positivity
      have e1 : (1 + ‖y‖) ^ (-|k|) ≤ (1 + ‖y‖) ^ (-k) :=
        Real.rpow_le_rpow_of_exponent_le s1 (neg_le_neg (le_abs_self k))
      have e2 : (1 + (‖c‖ + r)) ^ (-|k|) ≤ (1 + ‖y‖) ^ (-|k|) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (neg_nonpos.2 (abs_nonneg k))
      have e3 : (1 + (‖c‖ + r)) ^ |k| * (1 + (‖c‖ + r)) ^ (-|k|) = 1 := by
        rw [← Real.rpow_add T0]; simp
      have e4 : ‖((b y : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg b.nonneg]; exact b.le_one
      calc ‖((b y : ℝ) : ℂ)‖ ≤ 1 := e4
        _ = (1 + (‖c‖ + r)) ^ |k| * (1 + (‖c‖ + r)) ^ (-|k|) := e3.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (e2.trans e1) (by positivity)
variable {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
theorem isCompact_and_isClopen_Um (w : Pl E) (hn : 0 < n) (hdiv : ∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x)
    (hc : Algebra.IsCentral (Fv E w) (LocalAlgebraAt B w)) (hd : Module.finrank (Fv E w) (LocalAlgebraAt B w) = n ^ 2) (m : ℕ) :
    IsCompact (BoundedConductorFiniteness.PrincipalUnitSet w m : Set (LocalAlgebraAt B w)) ∧ IsClopen (BoundedConductorFiniteness.PrincipalUnitSet w m : Set (LocalAlgebraAt B w)) := by
  obtain ⟨um, cont, cpt, -⟩ := DivisionAlgebraNormShell.facts w hn hdiv hc hd
  have : Nontrivial (LocalAlgebraAt B w) := Module.nontrivial_of_finrank_pos (R := Fv E w) (by rw [hd]; positivity)
  have hq : 0 < (SymplecticTransfer.qv w ^ m)⁻¹ := inv_pos.2 (pow_pos (SymplecticTransfer.residueCard_pos₃ w) m)
  have hcont : Continuous fun y : LocalAlgebraAt B w => BoundedConductorFiniteness.nm w (y - 1) := cont.comp (continuous_id.sub continuous_const)
  refine ⟨?_, isClosed_le hcont continuous_const, isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  · have h : (BoundedConductorFiniteness.PrincipalUnitSet w m : Set (LocalAlgebraAt B w)) = (fun x => x + 1) '' {x : LocalAlgebraAt B w | BoundedConductorFiniteness.nm w x ≤ (SymplecticTransfer.qv w ^ m)⁻¹} := by
      ext x
      constructor
      · intro h; exact ⟨x - 1, h, by simp⟩
      · rintro ⟨y, hy, rfl⟩
        change BoundedConductorFiniteness.nm w (y + 1 - 1) ≤ _
        simpa using hy
    rw [h]
    exact (cpt _).image (continuous_id.add continuous_const)
  · have hr : {y : LocalAlgebraAt B w | BoundedConductorFiniteness.nm w (y - x) < (SymplecticTransfer.qv w ^ m)⁻¹} ∈ 𝓝 x :=
      (isOpen_lt (cont.comp (continuous_id.sub continuous_const)) continuous_const).mem_nhds (by
        simpa [BoundedConductorFiniteness.nm, Algebra.norm_zero] using hq)
    refine Filter.mem_of_superset hr fun y hy => ?_
    have := (DivisionAlgebraNormShell.add_mem_principalUnits_iff um (x := x) (a := y - x) (m := m) (le_of_lt hy)).2 hx
    simpa using this
variable [IsTotallyComplex E] [Algebra.IsCentral E B] {A : Arch n (E := E) B} {S : Finset (Pl E)}
  (e : Module.Basis ι E B) (hn : 0 < n) (hd : Module.finrank E B = n ^ 2)
theorem u_cont : Continuous (u A) :=
  Continuous.prodMk (continuous_pi fun i => Units.continuous_val.comp ((continuous_apply i).comp continuous_fst))
    (Units.continuous_val.comp continuous_snd)
theorem j_cont (f : Fr A S) : Continuous f.j :=
  f.e.symm.continuous.comp (Continuous.prodMk continuous_id continuous_const)
theorem j_emb (f : Fr A S) : Topology.IsClosedEmbedding f.j :=
  Function.LeftInverse.isClosedEmbedding (f := fun x => (f.e x).1)
    (fun g => by
      have : f.e (f.j g) = (g, 1) := f.e.apply_symm_apply _
      simp [this]) (continuous_fst.comp f.e.continuous) (j_cont f)
theorem continuous_frameCoords_decomposition (f : Fr A S) : Continuous (ka e hn hd f) :=
  (continuous_adelicCoordinates₂ A e hn hd).comp ((u_cont).comp (j_cont f))
theorem localUnitsProj_frameInclusion (f : Fr A S) (g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) {w : Pl E} (hw : w ∈ S) : prB w (f.j g).2 = 1 := by
  have h := f.ram (f.j g) ⟨w, hw⟩
  rw [show f.e (f.j g) = (g, 1) from f.e.apply_symm_apply _] at h
  exact h.symm
theorem eval_frameCoords_eq_of_mem (f : Fr A S) (g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S) (j : ι) {w : Pl E} (hw : w ∈ S) :
    DefiniteUnitaryGroup.ev w (ka e hn hd f g j).2 = DefiniteUnitaryGroup.ev w (ka e hn hd f 1 j).2 := by
  have key : ∀ g, DefiniteUnitaryGroup.ev w (ka e hn hd f g j).2 = (e.baseChange (Ew E w)).repr 1 j := fun g => by
    have h1 : DefiniteUnitaryGroup.pr B w ((f.j g).2 : Ad E ⊗[E] B) = 1 := congrArg Units.val (localUnitsProj_frameInclusion f g hw)
    rw [← h1, DivisionAlgebraAdeles.repr_localProj]; rfl
  rw [key, key]
theorem u_inj : Function.Injective (u A) := fun x y h =>
  Prod.ext (funext fun i => Units.ext (congrFun (congrArg Prod.fst h) i)) (Units.ext (congrArg Prod.snd h))
theorem eq_one_of_zeroAtS_frameCoords_eq (f : Fr A S) {g : ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S} (h : zeroAtPlaces₂ S (ka e hn hd f g) = zeroAtPlaces₂ S (ka e hn hd f 1)) : g = 1 := by
  have h1 := sub_zeroAtS_congr S (y := ka e hn hd f g) (y' := ka e hn hd f 1) fun j w hw => eval_frameCoords_eq_of_mem e hn hd f g j hw
  rw [h, sub_left_inj] at h1
  have h2 : u A (f.j g) = u A (f.j 1) := by
    rw [← dc_cf_eq_self A e hn hd (u A (f.j g)), ← dc_cf_eq_self A e hn hd (u A (f.j 1))]
    exact congrArg (dc A e) h1
  exact (j_emb f).injective (u_inj h2)
end SimpleTraceFormula.DivisionAlgebraPoissonSum.EquidistributionTestFunctions
end
end
section
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField MeasureTheory
open AutomorphicRepresentationsGL (RP CP GA FiniteAdeles₄)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl Fv)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Ew)
open SimpleTraceFormula.DivisionAlgebraPoissonSum.EquidistributionTestFunctions (kp repr_localOfCoords eval_singleAdele_of_ne₂ eval_singleAdele_self)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum.FourierProductFactorisation
section one
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem singleAdele_mul_eq (w : Pl E) (a : Ew E w) (b : Ad E) : DefiniteUnitaryGroup.singleTerm₂ w a * b = DefiniteUnitaryGroup.singleTerm₂ w (a * DefiniteUnitaryGroup.ev w b) := by
  refine AutomorphicRepresentationsGL.ext_ev fun u => ?_
  change DefiniteUnitaryGroup.ev u (DefiniteUnitaryGroup.singleTerm₂ w a) * DefiniteUnitaryGroup.ev u b = DefiniteUnitaryGroup.ev u (DefiniteUnitaryGroup.singleTerm₂ w (a * DefiniteUnitaryGroup.ev w b))
  by_cases h : u = w
  · subst h; simp only [eval_singleAdele_self]
  · simp only [eval_singleAdele_of_ne₂ h, zero_mul]
theorem mul_singleAdele_eval_comm (w : Pl E) (a b : Ad E) :
    a * DefiniteUnitaryGroup.singleTerm₂ w (DefiniteUnitaryGroup.ev w b) = DefiniteUnitaryGroup.singleTerm₂ w (DefiniteUnitaryGroup.ev w a) * b := by
  rw [mul_comm, singleAdele_mul_eq, singleAdele_mul_eq, mul_comm]
theorem eval_sum_singleAdele {S : Finset (Pl E)} (a : ∀ w : S, Ew E w.1) (w : S) :
    DefiniteUnitaryGroup.ev w.1 (∑ u : S, DefiniteUnitaryGroup.singleTerm₂ u.1 (a u)) = a w := by
  rw [map_sum, Finset.sum_eq_single w (fun u _ hu => eval_singleAdele_of_ne₂ (fun e => hu (Subtype.ext e.symm)) _) (by simp),
    eval_singleAdele_self]
theorem eval_sum_singleAdele_of_notMem {S : Finset (Pl E)} (a : ∀ w : S, Ew E w.1) {v : Pl E} (hv : v ∉ S) :
    DefiniteUnitaryGroup.ev v (∑ u : S, DefiniteUnitaryGroup.singleTerm₂ u.1 (a u)) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun u _ => eval_singleAdele_of_ne₂ (fun e => hv (by rw [e]; exact u.2)) _
theorem eval_zeroAtS_of_mem {S : Finset (Pl E)} (y : RankinSelbergTheory.AdelicRowVector E ι) (j : ι) {w : Pl E} (hw : w ∈ S) :
    DefiniteUnitaryGroup.ev w (zeroAtPlaces₂ S y j).2 = 0 := by
  simp only [zeroAtPlaces₂, map_sub, map_sum]
  rw [Finset.sum_eq_single w (fun u _ hu => eval_singleAdele_of_ne₂ hu.symm _) (fun h => absurd hw h), eval_singleAdele_self, sub_self]
theorem eval_zeroAtS_of_notMem {S : Finset (Pl E)} (y : RankinSelbergTheory.AdelicRowVector E ι) (j : ι) {v : Pl E} (hv : v ∉ S) :
    DefiniteUnitaryGroup.ev v (zeroAtPlaces₂ S y j).2 = DefiniteUnitaryGroup.ev v (y j).2 := by
  simp only [zeroAtPlaces₂, map_sub, map_sum]
  rw [Finset.sum_eq_zero fun u hu => eval_singleAdele_of_ne₂ (fun e => hv (by rw [e]; exact hu)) _, sub_zero]
def AgreeOutsidePlaces (S : Finset (Pl E)) (y y' : RankinSelbergTheory.AdelicRowVector E ι) : Prop :=
  ∀ j, (y j).1 = (y' j).1 ∧ ∀ v ∉ S, DefiniteUnitaryGroup.ev v (y j).2 = DefiniteUnitaryGroup.ev v (y' j).2
theorem AgreeOutsidePlaces.zeroAtPlaces_eq {S : Finset (Pl E)} {y y' : RankinSelbergTheory.AdelicRowVector E ι} (h : AgreeOutsidePlaces S y y') : zeroAtPlaces₂ S y = zeroAtPlaces₂ S y' := by
  funext j
  refine Prod.ext (h j).1 (AutomorphicRepresentationsGL.ext_ev fun v => ?_)
  change DefiniteUnitaryGroup.ev v (SimpleTraceFormula.DivisionAlgebraPoissonSum.zeroAtPlaces₂ S y j).2 = DefiniteUnitaryGroup.ev v (SimpleTraceFormula.DivisionAlgebraPoissonSum.zeroAtPlaces₂ S y' j).2
  by_cases hv : v ∈ S
  · rw [eval_zeroAtS_of_mem _ _ hv, eval_zeroAtS_of_mem _ _ hv]
  · rw [eval_zeroAtS_of_notMem _ _ hv, eval_zeroAtS_of_notMem _ _ hv]; exact (h j).2 v hv
theorem AgreeOutsidePlaces.vecMul {S : Finset (Pl E)} {y y' : RankinSelbergTheory.AdelicRowVector E ι} (h : AgreeOutsidePlaces S y y') (M : Matrix ι ι (AdeleRingProduct E)) :
    AgreeOutsidePlaces S (y ᵥ* M) (y' ᵥ* M) := fun k => by
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [Matrix.vecMul, dotProduct, Prod.fst_sum, Prod.fst_mul, (h _).1]
  · simp only [Matrix.vecMul, dotProduct, Prod.snd_sum, Prod.snd_mul, map_sum, map_mul, (h _).2 v hv]
def dt (z : RankinSelbergTheory.AdelicRowVector E ι) : RankinSelbergTheory.AdelicRowVector E ι →+ AdeleRingProduct E where
  toFun x := x ⬝ᵥ z
  map_zero' := by simp
  map_add' x y := by simp [add_dotProduct]
def th (z : RankinSelbergTheory.AdelicRowVector E ι) : AddChar (RankinSelbergTheory.AdelicRowVector E ι) ℂ := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK E).compAddMonoidHom (dt z)
theorem th_ap (z x : RankinSelbergTheory.AdelicRowVector E ι) : th z x = LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK E (x ⬝ᵥ z) := rfl
theorem chi_sum {κ : Type} (s : Finset κ) (g : κ → AdeleRingProduct E) :
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK E (∑ k ∈ s, g k) = ∏ k ∈ s, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK E (g k) :=
  Finset.induction_on s (by simp) fun a s ha ih => by
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
theorem th_cont (z : RankinSelbergTheory.AdelicRowVector E ι) : Continuous (th z) :=
  LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont.comp (continuous_id.dotProduct continuous_const)
theorem th_nrm (z x : RankinSelbergTheory.AdelicRowVector E ι) : ‖th z x‖ = 1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm _
end one
section two
variable {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι] [DecidableEq ι]
  {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B]
  (e : Module.Basis ι E B) (S : Finset (Pl E))
def cS : RankinSelbergTheory.AdelicRowVector E ι →+ ∀ w : S, LocalAlgebraAt B w.1 where
  toFun x w := ∑ j, DefiniteUnitaryGroup.ev w.1 (x j).2 ⊗ₜ[E] e j
  map_zero' := by funext w; simp
  map_add' x y := by funext w; simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
def sS : (∀ w : S, LocalAlgebraAt B w.1) →+ RankinSelbergTheory.AdelicRowVector E ι where
  toFun d j := (0, ∑ w : S, DefiniteUnitaryGroup.singleTerm₂ w.1 ((e.baseChange (Ew E w.1)).repr (d w) j))
  map_zero' := by funext j; simp
  map_add' x y := by
    funext j
    refine Prod.ext (by simp) ?_
    simp [Finset.sum_add_distrib]
theorem kp_baseChange_repr (w : Pl E) (d : LocalAlgebraAt B w) : kp e w (fun j => (e.baseChange (Ew E w)).repr d j) = d := by
  refine (e.baseChange (Ew E w)).ext_elem fun k => ?_
  rw [repr_localOfCoords]
theorem componentsAtS_extendFromS (d : ∀ w : S, LocalAlgebraAt B w.1) : cS e S (sS e S d) = d := by
  funext w
  change ∑ j, DefiniteUnitaryGroup.ev w.1 (∑ u : S, DefiniteUnitaryGroup.singleTerm₂ u.1 ((e.baseChange (Ew E u.1)).repr (d u) j)) ⊗ₜ[E] e j = d w
  simp only [eval_sum_singleAdele]
  exact kp_baseChange_repr e w.1 (d w)
theorem sS_cS_apply (x : RankinSelbergTheory.AdelicRowVector E ι) (j : ι) : sS e S (cS e S x) j = (0, ∑ w : S, DefiniteUnitaryGroup.singleTerm₂ w.1 (DefiniteUnitaryGroup.ev w.1 (x j).2)) := by
  refine Prod.ext rfl ?_
  change ∑ w : S, DefiniteUnitaryGroup.singleTerm₂ w.1 ((e.baseChange (Ew E w.1)).repr (kp e w.1 fun j => DefiniteUnitaryGroup.ev w.1 (x j).2) j) = _
  simp only [repr_localOfCoords]
theorem th_split (x z : RankinSelbergTheory.AdelicRowVector E ι) : th z x = th (zeroAtPlaces₂ S z) x * th z (sS e S (cS e S x)) := by
  simp only [th_ap]
  rw [← AddChar.map_add_eq_mul]
  congr 1
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sS_cS_apply]
  refine Prod.ext (by simp [zeroAtPlaces₂]) ?_
  simp only [Prod.snd_add, Prod.snd_mul, zeroAtPlaces₂, mul_sub]
  rw [Finset.sum_mul, ← Finset.sum_coe_sort S, Finset.mul_sum]
  simp only [mul_singleAdele_eval_comm]
  abel
theorem adelicChar_zeroAtS_extendFromS (z : RankinSelbergTheory.AdelicRowVector E ι) (d : ∀ w : S, LocalAlgebraAt B w.1) : th (zeroAtPlaces₂ S z) (sS e S d) = 1 := by
  rw [th_ap]
  have : sS e S d ⬝ᵥ zeroAtPlaces₂ S z = 0 := by
    refine Finset.sum_eq_zero fun j _ => Prod.ext (by simp [sS]) ?_
    change (∑ w : S, DefiniteUnitaryGroup.singleTerm₂ w.1 _) * (zeroAtPlaces₂ S z j).2 = 0
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun w _ => ?_
    rw [singleAdele_mul_eq, eval_zeroAtS_of_mem _ _ w.2, mul_zero, map_zero]
  rw [this, AddChar.map_zero_eq_one]
end two
section crd
variable {R M ι : Type} [CommRing R] [Ring M] [Fintype ι] [DecidableEq ι] (K : RingCoordinates₂ R M ι)
  (T : M →+ R) (hT : ∀ a x, T (K.sc a * x) = a * T x)
include hT in
theorem dot_Gm (x y : M) : K.c x ⬝ᵥ (K.c y ᵥ* K.BasisGramMatrix T) = T (y * x) := by
  have h1 : ∀ j, T (K.β j * x) = ∑ k, K.c x k * T (K.β j * K.β k) := fun j => by
    conv_lhs => rw [K.dec x]
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, ← K.comm, mul_assoc]
    exact K.T_exp T hT _ _
  have h2 : T (y * x) = ∑ j, K.c y j * T (K.β j * x) := by
    conv_lhs => rw [K.dec y]
    rw [Finset.sum_mul]
    simp_rw [mul_assoc]
    exact K.T_exp T hT _ _
  rw [h2]
  simp only [h1, dotProduct, vecMul, RingCoordinates₂.BasisGramMatrix, Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
end crd
section three
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {B : Type} [DivisionRing B] [Algebra E B]
  (A : Arch n (E := E) B) {ι : Type} [Fintype ι] [DecidableEq ι] (e : Module.Basis ι E B)
  [FiniteDimensional E B] [Algebra.IsCentral E B] (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) (S : Finset (Pl E))
theorem repr_singleAdelicAlgebra (w : Pl E) (a : LocalAlgebraAt B w) (j : ι) :
    (e.baseChange (Ad E)).repr (DivisionAlgebraAdeles.singleAdelicAlgebra w a) j = DefiniteUnitaryGroup.singleTerm₂ w ((e.baseChange (Ew E w)).repr a j) := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul c b =>
    have : DivisionAlgebraAdeles.singleAdelicAlgebra w (c ⊗ₜ[E] b) = DefiniteUnitaryGroup.singleTerm₂ w c ⊗ₜ[E] b := rfl
    rw [this, Module.Basis.baseChange_repr_tmul, Module.Basis.baseChange_repr_tmul, map_smul]
theorem mul_singleAdelicAlgebra (w : Pl E) (X : Ad E ⊗[E] B) (a : LocalAlgebraAt B w) :
    X * DivisionAlgebraAdeles.singleAdelicAlgebra w a = DivisionAlgebraAdeles.singleAdelicAlgebra w (DefiniteUnitaryGroup.pr B w X * a) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul x b =>
    induction a using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | tmul c b' =>
      have h1 : DivisionAlgebraAdeles.singleAdelicAlgebra w (c ⊗ₜ[E] b') = DefiniteUnitaryGroup.singleTerm₂ w c ⊗ₜ[E] b' := rfl
      have h2 : DefiniteUnitaryGroup.pr B w (x ⊗ₜ[E] b) = DefiniteUnitaryGroup.ev w x ⊗ₜ[E] b := rfl
      rw [h1, h2, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
      have h3 : DivisionAlgebraAdeles.singleAdelicAlgebra w ((DefiniteUnitaryGroup.ev w x * c) ⊗ₜ[E] (b * b')) = DefiniteUnitaryGroup.singleTerm₂ w (DefiniteUnitaryGroup.ev w x * c) ⊗ₜ[E] (b * b') := rfl
      rw [h3, mul_comm x, singleAdele_mul_eq, mul_comm c]
theorem sS_eq_cf (d : ∀ w : S, LocalAlgebraAt B w.1) :
    sS e S d = cf A e hn hd ((0, ∑ w : S, DivisionAlgebraAdeles.singleAdelicAlgebra w.1 (d w)) : AdelicDivisionAlgebra A) := by
  funext j
  rw [AdelicModulusComputation.cf0]
  refine Prod.ext rfl ?_
  change ∑ w : S, DefiniteUnitaryGroup.singleTerm₂ w.1 _ = (e.baseChange (Ad E)).repr (∑ w : S, DivisionAlgebraAdeles.singleAdelicAlgebra w.1 (d w)) j
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [repr_singleAdelicAlgebra]
theorem adelicChar_extendFromS_eq_prod (y : DivisionAlgebraAdelicUnits A) (d : ∀ w : S, LocalAlgebraAt B w.1) :
    th (cf A e hn hd (u A y) ᵥ* AdelicTraceGramMatrix A e hn hd) (sS e S d) =
      ∏ w : S, localTraceAddChar A e hn hd w.1 (DefiniteUnitaryGroup.pr B w.1 (y.2 : Ad E ⊗[E] B) * d w) := by
  rw [th_ap, sS_eq_cf A e hn hd]
  have h1 := dot_Gm (adelicDivisionAlgebraCoordinates A e hn hd) (Tr A e hn hd) (Tr_sc A e hn hd)
    ((0, ∑ w : S, DivisionAlgebraAdeles.singleAdelicAlgebra w.1 (d w)) : AdelicDivisionAlgebra A) (u A y)
  have h2 : cf A e hn hd ((0, ∑ w : S, DivisionAlgebraAdeles.singleAdelicAlgebra w.1 (d w)) : AdelicDivisionAlgebra A) ⬝ᵥ (cf A e hn hd (u A y) ᵥ* AdelicTraceGramMatrix A e hn hd) =
      Tr A e hn hd (u A y * ((0, ∑ w : S, DivisionAlgebraAdeles.singleAdelicAlgebra w.1 (d w)) : AdelicDivisionAlgebra A)) := h1
  have h3 : u A y * ((0, ∑ w : S, DivisionAlgebraAdeles.singleAdelicAlgebra w.1 (d w)) : AdelicDivisionAlgebra A) =
      AddMonoidHom.inr _ _ (∑ w : S, DivisionAlgebraAdeles.singleAdelicAlgebra w.1 (DefiniteUnitaryGroup.pr B w.1 (y.2 : Ad E ⊗[E] B) * d w)) := by
    refine Prod.ext (mul_zero _) ?_
    change (y.2 : Ad E ⊗[E] B) * _ = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => mul_singleAdelicAlgebra _ _ _
  rw [h2, h3, map_sum, map_sum, chi_sum]
  rfl
variable {A S}
theorem Ag_cf_ka (f : Fr A S) (y : DivisionAlgebraAdelicUnits A) :
    AgreeOutsidePlaces S (cf A e hn hd (u A y)) (ka e hn hd f (f.e y).1) := by
  have he : f.e (f.j (f.e y).1) = ((f.e y).1, 1) := f.e.apply_symm_apply _
  have h1 : y.1 = (f.j (f.e y).1).1 := (DivisionAlgebraAdeles.archimedeanGLEquiv A).injective (by
    have a := f.inf y
    have b := f.inf (f.j (f.e y).1)
    rw [he] at b
    exact a.symm.trans b)
  have h2 : ∀ v (hv : v ∉ S), prB v y.2 = prB v (f.j (f.e y).1).2 := fun v hv => by
    have a := f.fin y v hv
    have b := f.fin (f.j (f.e y).1) v hv
    rw [he] at b
    have c : spl (f.ψ v hv) (prB v y.2) = spl (f.ψ v hv) (prB v (f.j (f.e y).1).2) := a.symm.trans b
    exact Units.ext ((f.ψ v hv).injective (congrArg Units.val c))
  intro j
  refine ⟨?_, fun v hv => ?_⟩
  · have h3 : (u A y).1 = (u A (f.j (f.e y).1)).1 := funext fun i => by
      change ((y.1 i : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (((f.j (f.e y).1).1 i : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      rw [← h1]
    change ((fun _ => 0), fun w => cw A (A.ix w) ((bI A e hn hd (A.ix w)).repr ((u A y).1 (A.ix w)) j)) =
      ((fun _ => 0), fun w => cw A (A.ix w) ((bI A e hn hd (A.ix w)).repr ((u A (f.j (f.e y).1)).1 (A.ix w)) j))
    rw [h3]
  · have a := AdelicModulusComputation.ev_repr e v (y.2 : Ad E ⊗[E] B) j
    have b := AdelicModulusComputation.ev_repr e v ((f.j (f.e y).1).2 : Ad E ⊗[E] B) j
    have c : DefiniteUnitaryGroup.pr B v (y.2 : Ad E ⊗[E] B) = DefiniteUnitaryGroup.pr B v ((f.j (f.e y).1).2 : Ad E ⊗[E] B) := congrArg Units.val (h2 v hv)
    rw [c] at a
    exact a.trans b.symm
end three
end SimpleTraceFormula.DivisionAlgebraPoissonSum.FourierProductFactorisation
end
end
