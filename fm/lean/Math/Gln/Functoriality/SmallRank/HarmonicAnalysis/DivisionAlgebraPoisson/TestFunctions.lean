import Gln.Functoriality.SmallRank.HarmonicAnalysis.DivisionAlgebraPoisson.IndicatorFunctions
import Gln.Functoriality.SmallRank.HarmonicAnalysis.DivisionAlgebraPoisson.LatticeSums
import Gln.Functoriality.SmallRank.Adeles.DivisionAlgebra.LocalAlgebras
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
open scoped NumberField TensorProduct Topology Classical
open Matrix NumberField
open AutomorphicRepresentationsGL (RP CP GA FiniteAdeles₄)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct ideleToAdele)
open AutomorphyLiftingStatement (Ad)
open AdelicSymplecticBasics (Pl Fv)
open scoped DefiniteUnitaryGroup
open DefiniteUnitaryGroup (LocalAlgebraAt Ew Spl)
set_option linter.unusedSectionVars false
noncomputable section
namespace SimpleTraceFormula.DivisionAlgebraPoissonSum
namespace EquidistributionTestFunctions
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {ι : Type} [Fintype ι] [DecidableEq ι]
def IntegralAdelicCoset (c : ι → FiniteAdeles₄ E) (m : FiniteAdeles₄ E) : Set (ι → FiniteAdeles₄ E) := {z | ∀ j, m * (z j - c j) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E}
theorem isClopen_Ohat : IsClopen (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (FiniteAdeles₄ E)) := ⟨AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.isClosed, AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄⟩
theorem isClopen_Wc (c : ι → FiniteAdeles₄ E) (m : FiniteAdeles₄ E) : IsClopen (IntegralAdelicCoset c m) := by
  have h : IntegralAdelicCoset c m = ⋂ j, (fun z : ι → FiniteAdeles₄ E => m * (z j - c j)) ⁻¹' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (FiniteAdeles₄ E)) := by
    ext z; simp [IntegralAdelicCoset, Set.mem_iInter]
  rw [h]
  exact isClopen_iInter_of_finite fun j => isClopen_Ohat.preimage
    (continuous_const.mul ((continuous_apply j).sub continuous_const))
theorem isCompact_Wc₂ (c : ι → FiniteAdeles₄ E) {M : ℕ} {m : FiniteAdeles₄ E} (hm : (M : FiniteAdeles₄ E) * m = 1) : IsCompact (IntegralAdelicCoset c m) := by
  have h1 : IsCompact ((fun u : ι → FiniteAdeles₄ E => fun j => c j + (M : FiniteAdeles₄ E) * u j) ''
      Set.pi Set.univ fun _ => (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (FiniteAdeles₄ E))) :=
    (isCompact_univ_pi fun _ => AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄).image
      (continuous_pi fun j => continuous_const.add (continuous_const.mul (continuous_apply j)))
  refine h1.of_isClosed_subset (isClopen_Wc c m).1 fun z hz => ⟨fun j => m * (z j - c j), fun j _ => hz j, funext fun j => ?_⟩
  change c j + (M : FiniteAdeles₄ E) * (m * (z j - c j)) = z j
  rw [← mul_assoc, hm]; simp
variable {B : Type} [DivisionRing B] [Algebra E B] [FiniteDimensional E B] [Algebra.IsCentral E B]
  {A : Arch n (E := E) B} {S : Finset (Pl E)} (e : Module.Basis ι E B) (hn : 0 < n)
  (hd : Module.finrank E B = n ^ 2)
theorem box (f : Fr A S) {U : Set (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} (hU : U ∈ 𝓝 1) : ∃ (r : ℝ) (M : ℕ), 0 < r ∧ r ≤ 1 ∧ 0 < M ∧
    ∀ g, ‖RankinSelbergTheory.inf (ka e hn hd f g) - RankinSelbergTheory.inf (ka e hn hd f 1)‖ < r →
      (∀ j, ∃ t ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E, (zeroAtPlaces₂ S (ka e hn hd f g) j).2 - (zeroAtPlaces₂ S (ka e hn hd f 1) j).2 = (M : FiniteAdeles₄ E) * t) →
      Real.exp (-1) ≤ ab A e hn hd (f.j g) → g ∈ U := by
  set c := zeroAtPlaces₂ S (ka e hn hd f 1) with hcdef
  set s0 := ka e hn hd f 1 - c with hs0
  set Q0 : Set (RankinSelbergTheory.AdelicRowVector E ι) := Set.pi Set.univ fun j =>
    Metric.closedBall (c j).1 1 ×ˢ ((fun t => (c j).2 + t) '' (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E : Set (FiniteAdeles₄ E)))
  have hQ0 : IsCompact Q0 := isCompact_univ_pi fun j => (isCompact_closedBall _ _).prod
    (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.image (continuous_const.add continuous_id))
  have hQ : IsCompact ((fun y => y + s0) '' Q0) := hQ0.image (continuous_id.add continuous_const)
  obtain ⟨C, hC, hCm⟩ := cpt A e hn hd hQ (Real.exp_pos (-1))
  have hK1 : IsCompact (f.j ⁻¹' C \ interior U) := ((j_emb f).isCompact_preimage hC).diff isOpen_interior
  have hzk : Continuous fun g => zeroAtPlaces₂ S (ka e hn hd f g) := (continuous_zS S).comp (continuous_frameCoords_decomposition e hn hd f)
  set Im := (fun g => zeroAtPlaces₂ S (ka e hn hd f g)) '' (f.j ⁻¹' C \ interior U) with hIm
  have hImc : IsClosed Im := (hK1.image hzk).isClosed
  have hcI : c ∉ Im := by
    rintro ⟨g, hg, e1⟩
    obtain rfl := eq_one_of_zeroAtS_frameCoords_eq e hn hd f e1
    exact hg.2 (mem_interior_iff_mem_nhds.2 hU)
  have hΘ : Continuous fun p : RankinSelbergTheory.ArchimedeanRowVector E ι × (ι → FiniteAdeles₄ E) => (fun j => c j + (p.1 j, p.2 j) : RankinSelbergTheory.AdelicRowVector E ι) :=
    continuous_pi fun j => continuous_const.add (((continuous_apply j).comp continuous_fst).prodMk
      ((continuous_apply j).comp continuous_snd))
  have h0 : (fun p : RankinSelbergTheory.ArchimedeanRowVector E ι × (ι → FiniteAdeles₄ E) => (fun j => c j + (p.1 j, p.2 j) : RankinSelbergTheory.AdelicRowVector E ι)) ⁻¹' Imᶜ ∈ 𝓝 (0, 0) := by
    refine (hImc.isOpen_compl.preimage hΘ).mem_nhds ?_
    change (fun j => c j + ((0 : RankinSelbergTheory.ArchimedeanRowVector E ι) j, (0 : ι → FiniteAdeles₄ E) j) : RankinSelbergTheory.AdelicRowVector E ι) ∉ Im
    convert hcI using 2
    funext j
    exact add_zero _
  obtain ⟨V1, hV1, V2, hV2, hV⟩ := mem_nhds_prod_iff.1 h0
  obtain ⟨r, r0, hr⟩ := Metric.mem_nhds_iff.1 hV1
  obtain ⟨M, M0, hM⟩ := small_pi hV2
  refine ⟨min r 1, M, lt_min r0 one_pos, min_le_right _ _, M0, fun g h1 h2 h3 => ?_⟩
  choose t ht ht' using h2
  by_contra hg
  have hy : zeroAtPlaces₂ S (ka e hn hd f g) ∈ Q0 := fun j _ => by
    refine ⟨?_, (M : FiniteAdeles₄ E) * t j, mul_mem (nat_mem M) (ht j), ?_⟩
    · have h4 := norm_le_pi_norm (RankinSelbergTheory.inf (ka e hn hd f g) - RankinSelbergTheory.inf (ka e hn hd f 1)) j
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (h4.trans h1.le).trans (min_le_right _ _)
    · change (c j).2 + (M : FiniteAdeles₄ E) * t j = _
      rw [← ht' j]; abel
  have hz := sub_zeroAtS_congr S (y := ka e hn hd f g) (y' := ka e hn hd f 1) fun j w hw => eval_frameCoords_eq_of_mem e hn hd f g j hw
  have hk : cf A e hn hd (u A (f.j g)) ∈ (fun y => y + s0) '' Q0 := ⟨_, hy, by
    change zeroAtPlaces₂ S (ka e hn hd f g) + s0 = ka e hn hd f g
    rw [hs0, ← hz]; abel⟩
  have hgK : g ∈ f.j ⁻¹' C \ interior U := ⟨hCm _ hk h3, fun h => hg (interior_subset h)⟩
  have hmem := hV (Set.mk_mem_prod (a := RankinSelbergTheory.inf (ka e hn hd f g) - RankinSelbergTheory.inf (ka e hn hd f 1))
    (b := fun j => (M : FiniteAdeles₄ E) * t j)
    (hr (mem_ball_zero_iff.2 (h1.trans_le (min_le_left _ _)))) (hM t ht))
  refine hmem ?_
  have e2 : (fun j => c j + ((RankinSelbergTheory.inf (ka e hn hd f g) - RankinSelbergTheory.inf (ka e hn hd f 1)) j, (M : FiniteAdeles₄ E) * t j) : RankinSelbergTheory.AdelicRowVector E ι) =
      zeroAtPlaces₂ S (ka e hn hd f g) := by
    funext j
    refine Prod.ext ?_ ?_
    · change (ka e hn hd f 1 j).1 + ((ka e hn hd f g j).1 - (ka e hn hd f 1 j).1) = (ka e hn hd f g j).1
      abel
    · change (c j).2 + (M : FiniteAdeles₄ E) * t j = _
      rw [← ht' j]; abel
  change (fun j => c j + ((RankinSelbergTheory.inf (ka e hn hd f g) - RankinSelbergTheory.inf (ka e hn hd f 1)) j, (M : FiniteAdeles₄ E) * t j) : RankinSelbergTheory.AdelicRowVector E ι) ∈ Im
  rw [e2]
  exact ⟨g, hgK, rfl⟩
theorem b01 (W : Set (ι → FiniteAdeles₄ E)) (y : ι → FiniteAdeles₄ E) :
    (bW S W y = 1 ∧ zF S y ∈ W) ∨ (bW S W y = 0 ∧ zF S y ∉ W) := by
  by_cases h : zF S y ∈ W
  · exact Or.inl ⟨Set.indicator_of_mem (show y ∈ zF S ⁻¹' W from h) _, h⟩
  · exact Or.inr ⟨Set.indicator_of_notMem (show y ∉ zF S ⁻¹' W from h) _, h⟩
theorem fin_cont : Continuous (RankinSelbergTheory.fin : RankinSelbergTheory.AdelicRowVector E ι → ι → FiniteAdeles₄ E) :=
  continuous_pi fun j => continuous_snd.comp (continuous_apply j)
theorem inf_cont : Continuous (RankinSelbergTheory.inf : RankinSelbergTheory.AdelicRowVector E ι → RankinSelbergTheory.ArchimedeanRowVector E ι) :=
  continuous_pi fun j => continuous_fst.comp (continuous_apply j)
theorem exists_decaying_testFunction (f : Fr A S)
    (hU' : ∀ (w : S) (m : ℕ), IsCompact (BoundedConductorFiniteness.PrincipalUnitSet w.1 m : Set (LocalAlgebraAt B w.1)) ∧ IsClopen (BoundedConductorFiniteness.PrincipalUnitSet w.1 m : Set (LocalAlgebraAt B w.1)))
    {U : Set (ArchimedeanGL₄ E n × FiniteAdelicGLAwayFrom₂ n S)} (hU : U ∈ 𝓝 1) : ∃ (Φ0 : RankinSelbergTheory.AdelicRowVector E ι → ℂ) (ε : ℝ), 0 < ε ∧
    (∀ y t : RankinSelbergTheory.AdelicRowVector E ι, (∀ j, (t j).1 = 0 ∧ ∀ v ∉ S, DefiniteUnitaryGroup.ev v (t j).2 = 0) → Φ0 (y + t) = Φ0 y) ∧
    (∀ m : S → ℕ, (∀ w, 1 ≤ m w) → RankinSelbergTheory.RapidDecayWithFourier (PhV e S Φ0 m)) ∧
    Continuous (fun g => Φ0 (ka e hn hd f g)) ∧
    (∀ g, 0 ≤ (Φ0 (ka e hn hd f g)).re ∧ (Φ0 (ka e hn hd f g)).im = 0) ∧ Φ0 (ka e hn hd f 1) ≠ 0 ∧
    (∀ g, Φ0 (ka e hn hd f g) ≠ 0 →
      |Real.log (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n)| < ε → g ∈ U) ∧
    ∃ N : ℕ, 0 < N ∧ ∀ k : ℝ, ∃ C, ∀ y, ‖Φ0 y‖ ≤ C * (1 + ‖RankinSelbergTheory.inf y‖) ^ (-k) ∧ (Φ0 y ≠ 0 → RankinSelbergTheory.Lev N (zeroAtPlaces₂ S y)) := by
  obtain ⟨r, M, r0, -, M0, hb⟩ := box e hn hd f hU
  obtain ⟨a, apos, a1, asup, adec⟩ := bump (RankinSelbergTheory.inf (ka e hn hd f 1)) r0
  set c := zeroAtPlaces₂ S (ka e hn hd f 1) with hc
  set m : FiniteAdeles₄ E := algebraMap E (FiniteAdeles₄ E) ((M : E)⁻¹) with hmdef
  have hm : (M : FiniteAdeles₄ E) * m = 1 := by
    have h : (M : FiniteAdeles₄ E) = algebraMap E (FiniteAdeles₄ E) (M : E) := (map_natCast _ _).symm
    rw [h, hmdef, ← map_mul, mul_inv_cancel₀ (by exact_mod_cast M0.ne'), map_one]
  set W := IntegralAdelicCoset (RankinSelbergTheory.fin c) m with hW
  have hWo : IsClopen W := isClopen_Wc _ _
  have hWc : IsCompact W := isCompact_Wc₂ _ hm
  obtain ⟨N, β, N0, -, hN⟩ := RankinSelbergTheory.D.FiniteSchwartzBruhat.lev (b := W.indicator 1)
    ⟨lc_ind hWo, HasCompactSupport.intro hWc fun y hy => Set.indicator_of_notMem hy _⟩
  have hlc : IsLocallyConstant (bW S W) := lc_ind (hWo.preimage (continuous_zF S))
  have hk := continuous_frameCoords_decomposition e hn hd f
  refine ⟨RankinSelbergTheory.pureTensor₃ a (bW S W), 1, one_pos, fun y t ht => ?_, fun m' _ => sb_PhV_ten e S hU' a hWc hWo m', ?_,
    fun g => ?_, ?_, fun g hne hlog => ?_, N, N0, fun k => ?_⟩
  · have i1 : RankinSelbergTheory.inf (y + t) = RankinSelbergTheory.inf y := funext fun j => by
      change (y j).1 + (t j).1 = (y j).1
      rw [(ht j).1, add_zero]
    have i2 : zF S (RankinSelbergTheory.fin (y + t)) = zF S (RankinSelbergTheory.fin y) :=
      zF_add_of_ev_eq_zero S (RankinSelbergTheory.fin y) (RankinSelbergTheory.fin t) fun j v hv => (ht j).2 v hv
    have i3 : bW S W (RankinSelbergTheory.fin (y + t)) = bW S W (RankinSelbergTheory.fin y) := by
      simp only [bW, Set.indicator, Set.mem_preimage, i2, Pi.one_apply]
    simp only [RankinSelbergTheory.pureTensor₃, i1, i3]
  · exact (a.continuous.comp (inf_cont.comp hk)).mul (hlc.continuous.comp (fin_cont.comp hk))
  · simp only [RankinSelbergTheory.pureTensor₃]
    rcases b01 (S := S) W (RankinSelbergTheory.fin (ka e hn hd f g)) with h | h
    · rw [h.1, mul_one]; exact apos _
    · rw [h.1, mul_zero]; simp
  · refine mul_ne_zero a1 ?_
    rcases b01 (S := S) W (RankinSelbergTheory.fin (ka e hn hd f 1)) with h | h
    · rw [h.1]; exact one_ne_zero
    · exact absurd (show zF S (RankinSelbergTheory.fin (ka e hn hd f 1)) ∈ W from fun j => by
        change m * (RankinSelbergTheory.fin c j - RankinSelbergTheory.fin c j) ∈ _
        rw [sub_self, mul_zero]; exact zero_mem _) h.2
  · have hne1 := left_ne_zero_of_mul hne
    have hne2 := right_ne_zero_of_mul hne
    have hz : zF S (RankinSelbergTheory.fin (ka e hn hd f g)) ∈ W := by
      rcases b01 (S := S) W (RankinSelbergTheory.fin (ka e hn hd f g)) with h | h
      · exact h.2
      · exact absurd h.1 hne2
    refine hb g (asup _ hne1) (fun j => ⟨m * ((zeroAtPlaces₂ S (ka e hn hd f g) j).2 - (c j).2), hz j, ?_⟩) ?_
    · rw [← mul_assoc, hm, one_mul]
    · rw [AdelicModulusComputation.modulus_eq_abs_det_pow e hn hd f g]
      have hp : 0 < AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((g.1, g.2.1) : GA E (Fin n))) ^ n := pow_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ _) n
      exact (Real.le_log_iff_exp_le hp).1 (abs_lt.1 hlog).1.le
  · obtain ⟨C, hC⟩ := adec k
    refine ⟨C, fun y => ⟨?_, fun h => ?_⟩⟩
    · simp only [RankinSelbergTheory.pureTensor₃, norm_mul]
      have h1 : ‖bW S W (RankinSelbergTheory.fin y)‖ ≤ 1 := by
        rcases b01 (S := S) W (RankinSelbergTheory.fin y) with h | h <;> rw [h.1] <;> simp
      exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hC _)
    · have hz : zF S (RankinSelbergTheory.fin y) ∈ W := by
        rcases b01 (S := S) W (RankinSelbergTheory.fin y) with h' | h'
        · exact h'.2
        · exact absurd h'.1 (right_ne_zero_of_mul h)
      exact (hN (zF S (RankinSelbergTheory.fin y))).2 (by rw [Set.indicator_of_mem hz]; exact one_ne_zero)
end EquidistributionTestFunctions
theorem testElement : PoissonTestFunctions := by
  intro n E _ _ _ B _ _ _ _ A S ι _ _ e hn hd h1 hdiv hspl f U hU
  obtain ⟨-, -, -, -, hcf, -⟩ := SimpleTraceFormula.sfb SimpleTraceFormula.soft n E B A S h1 inferInstance hd hdiv hspl
  exact EquidistributionTestFunctions.exists_decaying_testFunction e hn hd f (fun w m => EquidistributionTestFunctions.isCompact_and_isClopen_Um w.1 hn (hdiv w.1 w.2) (hcf w.1).1 (hcf w.1).2 m) hU
end SimpleTraceFormula.DivisionAlgebraPoissonSum
