import Gln.Functoriality.SmallRank.ClassFieldTheory.HasseNorm.FieldWithInvolution
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.SiegelSets
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Existence
import Gln.Functoriality.SmallRank.AutomorphicForms.CohomologyGL2.ThreeTermRecurrence
import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.InvolutionAction
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.LocalOperators
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.RelativeLieCohomology.GelfandInvariants
import Gln.Functoriality.SmallRank.LieTheory.CommutingSL2.CochainAlgebra
import Gln.Functoriality.SmallRank.RealGroups.UnitaryCohomology.CompactInvariance
section
open scoped NumberField Topology Classical
open NumberField Filter
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (CP coE ev)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.AdeleStrongApproximation
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
theorem small_int (T : Finset (Pl K)) {ε : ℝ} (hε : 0 < ε) : ∃ m : 𝓞 K, m ≠ 0 ∧ ∀ v ∈ T, ‖toV v (m : K)‖ ≤ ε := by
  choose d d0 hd using fun v : Pl K => SymplecticTransfer.exists_small v (1 / ε)
  refine ⟨∏ v ∈ T, d v, Finset.prod_ne_zero_iff.2 fun v _ => d0 v, fun v hv => ?_⟩
  rw [← Finset.prod_erase_mul T d hv]
  push_cast
  rw [map_mul, norm_mul]
  have h1 : ‖toV v (d v : K)‖ ≤ ε := by
    have := hd v
    rwa [mul_one_div, div_le_one hε] at this
  have h2 : ‖toV v (((∏ x ∈ T.erase v, d x : 𝓞 K)) : K)‖ ≤ 1 := SymplecticTransfer.norm_toCompletion_integer_le_one _
  push_cast at h2
  calc _ ≤ 1 * ε := mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
    _ = ε := one_mul _
theorem near (w : CP K) (r : CP K → ℂ) (T : Finset (Pl K)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : 𝓞 K, (∀ v ∈ T, ‖toV v (b : K)‖ ≤ ε) ∧ ∀ w' : CP K, w' ≠ w → ‖coE w' (b : K) - r w'‖ ≤ ε := by
  obtain ⟨m, m0, hm⟩ := small_int T hε
  obtain ⟨u, hu⟩ := Units.dirichletUnitTheorem.exists_unit (K := K) w.1
  obtain ⟨R, hR⟩ := UnitaryBaseChange.Sf.cov_emb (E := K) (I := CP K) coE (fun a b h => Subtype.ext (by simpa [coE] using h))
  have u0 : ((u : 𝓞 K) : K) ≠ 0 := by simp
  have ev : ∀ w' : CP K, ∀ᶠ k : ℕ in atTop, w' ≠ w → ‖coE w' (((u : 𝓞 K) : K) ^ k * m)‖ * R ≤ ε := fun w' => by
    by_cases e : w' = w
    · exact .of_forall fun _ c => (c e).elim
    have h1 : w'.1 ((u : 𝓞 K) : K) < 1 := by
      have := hu w'.1 (fun c => e (Subtype.ext c))
      exact (Real.log_neg_iff (InfinitePlace.pos_iff.2 u0)).1 this
    have h0 : 0 ≤ w'.1 ((u : 𝓞 K) : K) := by positivity
    have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).mul_const (‖coE w' (m : K)‖ * R))
    rw [zero_mul] at t
    filter_upwards [t.eventually (ge_mem_nhds hε)] with k hk _
    rw [map_mul, map_pow, norm_mul, norm_pow]
    have e2 : ‖coE w' ((u : 𝓞 K) : K)‖ = w'.1 ((u : 𝓞 K) : K) := InfinitePlace.norm_embedding_eq _ _
    rw [e2, mul_assoc]
    exact hk
  obtain ⟨k, hk⟩ := (eventually_all.2 ev).exists
  set c : K := ((u : 𝓞 K) : K) ^ k * m with hc
  have c0 : c ≠ 0 := mul_ne_zero (pow_ne_zero _ u0) (by simpa using m0)
  obtain ⟨β, hβ⟩ := hR fun w' => r w' / coE w' c
  refine ⟨(u : 𝓞 K) ^ k * m * β, fun v hv => ?_, fun w' e => ?_⟩
  · push_cast
    rw [map_mul, map_mul, map_pow, norm_mul, norm_mul, norm_pow]
    have a1 : ‖toV v ((u : 𝓞 K) : K)‖ ≤ 1 := SymplecticTransfer.norm_toCompletion_integer_le_one _
    have a2 : ‖toV v (β : K)‖ ≤ 1 := SymplecticTransfer.norm_toCompletion_integer_le_one _
    calc _ ≤ (1 * ε) * 1 := by gcongr; exact pow_le_one₀ (norm_nonneg _) a1; exact hm v hv
      _ = ε := by ring
  · have c1 : coE w' c ≠ 0 := (map_ne_zero _).2 c0
    have e1 : coE w' (((u : 𝓞 K) ^ k * m * β : 𝓞 K) : K) - r w' = coE w' c * (coE w' (β : K) - r w' / coE w' c) := by
      push_cast
      rw [map_mul]
      field_simp
      rw [hc]
      ring
    rw [e1, norm_mul]
    calc _ ≤ ‖coE w' c‖ * R := by gcongr; exact hβ w'
      _ ≤ ε := hk w' e
theorem no_real : IsEmpty (AutomorphicRepresentationsGL.RP K) := ⟨fun w => by
  have := UnitaryBaseChange.Sf.isComplex_all (E := K) w.1
  exact (InfinitePlace.not_isReal_iff_isComplex.2 this) w.2⟩
theorem to_zero (b : Finset (Pl K) × ℕ → 𝓞 K) (h : ∀ p, ∀ v ∈ p.1, ‖toV v (b p : K)‖ ≤ 1 / ((p.2 : ℝ) + 1)) :
    Tendsto (fun p => algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (b p : K)) atTop (𝓝 0) := by
  refine AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.tendsto_nhds_of_unique_mapClusterPt (.of_forall fun p v => ?_) fun y _ hy => AutomorphicRepresentationsGL.ext_ev fun v => ?_
  · rw [AutomorphicRepresentationsGL.ev_alg]; exact SymplecticTransfer.norm_toCompletion_integer_le_one _
  have a := hy.continuousAt_comp (AutomorphicRepresentationsGL.ev_cont v).continuousAt
  have c : Tendsto (ev v ∘ fun p => algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (b p : K)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      (f := fun p : Finset (Pl K) × ℕ => p.2) (by rw [← prod_atTop_atTop_eq]; exact tendsto_snd))
    filter_upwards [eventually_ge_atTop (({v}, 0) : Finset (Pl K) × ℕ)] with p hp
    rw [Function.comp, AutomorphicRepresentationsGL.ev_alg]
    exact h p v (hp.1 (Finset.mem_singleton_self v))
  rw [map_zero]
  exact eq_of_nhds_neBot (a.clusterPt.mono c)
theorem dense_add (w : CP K) (T : AddSubgroup (AdeleRingProduct K)) (hc : IsClosed (T : Set (AdeleRingProduct K))) (h1 : ∀ a : K, φK K a ∈ T)
    (h2 : ∀ t : ℂ, (((0, Pi.single w t), 0) : AdeleRingProduct K) ∈ T) (x : AdeleRingProduct K) : x ∈ T := by
  have hE := no_real (K := K)
  have s1 : ∀ r : CP K → ℂ, (((0, r), 0) : AdeleRingProduct K) ∈ T := fun r => by
    choose b hb1 hb2 using fun p : Finset (Pl K) × ℕ => near w r p.1 (ε := 1 / ((p.2 : ℝ) + 1)) Nat.one_div_pos_of_nat
    have t : Tendsto (fun p => φK K (b p : K) + (((0, Pi.single w (r w - coE w (b p : K))), 0) : AdeleRingProduct K)) atTop (𝓝 ((0, r), 0)) := by
      refine Tendsto.prodMk_nhds (Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.2 fun w' => ?_)) ?_
      · exact tendsto_pi_nhds.2 fun a => hE.elim a
      · by_cases e : w' = w
        · subst e
          refine tendsto_const_nhds.congr fun p => ?_
          show _ = coE w' (b p : K) + (Pi.single w' (r w' - coE w' (b p : K)) : CP K → ℂ) w'
          simp
        · have z : Tendsto (fun p : Finset (Pl K) × ℕ => coE w' (b p : K) - r w') atTop (𝓝 0) := by
            refine squeeze_zero_norm (fun p => hb2 p w' e) (tendsto_one_div_add_atTop_nhds_zero_nat.comp
              (f := fun p : Finset (Pl K) × ℕ => p.2) (by rw [← prod_atTop_atTop_eq]; exact tendsto_snd))
          have z' := z.add_const (r w')
          simp only [sub_add_cancel, zero_add] at z'
          refine z'.congr fun p => ?_
          show _ = coE w' (b p : K) + (Pi.single w (r w - coE w (b p : K)) : CP K → ℂ) w'
          rw [Pi.single_eq_of_ne e, add_zero]
      · have := to_zero b hb1
        refine this.congr fun p => ?_
        show _ = algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) (b p : K) + 0
        rw [add_zero]
    exact hc.mem_of_tendsto t (.of_forall fun p => T.add_mem (h1 _) (h2 _))
  obtain ⟨⟨a, r⟩, f⟩ := x
  have e0 : a = 0 := Subsingleton.elim _ _
  subst e0
  have hm : Continuous fun q : AutomorphicRepresentationsGL.FiniteAdeles₄ K => (((0, r), q) : AdeleRingProduct K) := continuous_const.prodMk continuous_id
  have hcl : IsClosed ((fun q : AutomorphicRepresentationsGL.FiniteAdeles₄ K => (((0, r), q) : AdeleRingProduct K)) ⁻¹' (T : Set (AdeleRingProduct K))) := hc.preimage hm
  refine (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles (K := K)).induction_on (p := fun q => (((0, r), q) : AdeleRingProduct K) ∈ T) f hcl fun q => ?_
  have e : (((0, r), algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) q) : AdeleRingProduct K) = φK K q + ((0, r - fun w' => coE w' q), 0) := by
    refine Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext fun w' => ?_)) ?_
    · show r w' = coE w' q + (r w' - coE w' q)
      ring
    · show _ = algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) q + 0
      rw [add_zero]
  rw [e]
  exact T.add_mem (h1 q) (s1 _)
end LocallySymmetricDeRham.AdeleStrongApproximation
end
end
section
open scoped NumberField Topology Classical
open NumberField Filter Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (CP coE ev GA rationalToAdelicGL₄)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK jG tG ComapUnipotentRadical)
open LocalHarmonicAnalysis.CuspFormDecay (uX mk wc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.UnipotentCuspVanishing
variable {K : Type} [Field K] [NumberField K] [IsCMField K]
def NN (x : AdeleRingProduct K) : GA K (Fin (1 + 1)) := tG (uX (0 : Fin (1 + 1)) (of fun _ _ => x))
theorem adelicUnipotentElt_add (x y : AdeleRingProduct K) : NN (x + y) = NN x * NN y := by
  have : (of fun _ _ => x + y : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (AdeleRingProduct K)) = (of fun _ _ => x) + of fun _ _ => y := rfl
  rw [NN, this, LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_add]
  rfl
theorem adelicUnipotentElt_zero : NN (0 : AdeleRingProduct K) = 1 := by
  have : (of fun _ _ => 0 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (AdeleRingProduct K)) = 0 := rfl
  rw [NN, this, LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_zero]
  exact LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective ((LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _).trans (map_one _).symm)
theorem continuous_adelicUnipotentElt : Continuous (NN (K := K)) := by
  refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.continuous_iff.2 ?_
  have : (jG ∘ NN (K := K)) = fun x => uX (0 : Fin (1 + 1)) (of fun _ _ => x) := funext fun x => LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self _
  rw [this]
  exact LocalHarmonicAnalysis.CuspFormDecay.continuous_unipotentOfMatrix.comp (continuous_matrix fun _ _ => continuous_id)
theorem adelicUnipotentElt_rational (a : K) : NN (φK K a) = rationalToAdelicGL₄ K _ (uX (0 : Fin (1 + 1)) (of fun _ _ => a)) := by
  have : (of fun _ _ => φK K a : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (AdeleRingProduct K)) = (of fun _ _ => a).map (φK K) := rfl
  rw [NN, this, ← LocalHarmonicAnalysis.CuspFormDecay.map_unipotentOfMatrix]
  rfl
theorem invariant_adelicUnipotentElt_of_rational_of_place (φ : GA K (Fin (1 + 1)) → ℂ) (hφ : Continuous φ) (w : CP K)
    (hΓ : ∀ (γ : GL (Fin (1 + 1)) K) g, φ (rationalToAdelicGL₄ K _ γ * g) = φ g)
    (hw : ∀ (t : ℂ) g, φ (NN ((0, Pi.single w t), 0) * g) = φ g) (x : AdeleRingProduct K) (g) : φ (NN x * g) = φ g := by
  let T : AddSubgroup (AdeleRingProduct K) :=
    { carrier := {x | ∀ g, φ (NN x * g) = φ g}
      zero_mem' := fun g => by rw [adelicUnipotentElt_zero, one_mul]
      add_mem' := fun {a b} ha hb g => by rw [adelicUnipotentElt_add, mul_assoc, ha, hb]
      neg_mem' := fun {a} ha g => by
        have e : NN a * (NN (-a) * g) = g := by rw [← mul_assoc, ← adelicUnipotentElt_add, add_neg_cancel, adelicUnipotentElt_zero, one_mul]
        have := ha (NN (-a) * g)
        rw [e] at this
        exact this.symm }
  have hc : IsClosed (T : Set (AdeleRingProduct K)) := by
    have : (T : Set (AdeleRingProduct K)) = ⋂ g, {x | φ (NN x * g) = φ g} := by ext; simp [T]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (hφ.comp (continuous_adelicUnipotentElt.mul continuous_const)) continuous_const
  exact LocallySymmetricDeRham.AdeleStrongApproximation.dense_add w T hc (fun a g => by rw [adelicUnipotentElt_rational]; exact hΓ _ g) hw x g
theorem NN_of_mem_NH (u : GA K (Fin (1 + 1))) (h : u ∈ ComapUnipotentRadical (jG (K := K) (ι := Fin (1 + 1))) (0 : Fin (1 + 1))) :
    ∃ x, u = NN x := by
  have h1 : LocalHarmonicAnalysis.CuspFormDecay.uX (0 : Fin (1 + 1)) (jG u).val = jG u := LocalHarmonicAnalysis.CuspFormDecay.uX_val_eq_self_of_rad (SymplecticTransfer.mem_unipotentRadicalGL.1 h)
  refine ⟨(jG u).val 0 1, LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective ?_⟩
  rw [NN, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
  refine h1.symm.trans (Units.ext ?_)
  rw [LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_val, LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_val]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [LocalHarmonicAnalysis.CuspFormDecay.mk_apply]
  split_ifs with c
  · have : a = 0 ∧ b = 1 := by
      fin_cases a <;> fin_cases b <;> simp_all [wc]
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · rfl
theorem cusp_zero (s : SimpleTraceFormula.Soft K (1 + 1)) (φ : GA K (Fin (1 + 1)) → ℂ)
    (hc : SymplecticTransfer.Cuspidal (SimpleTraceFormula.Gam K (1 + 1) (Real.log 2)) (SimpleTraceFormula.AdelicUnipotentRadicals K (1 + 1)) φ) (hN : ∀ x g, φ (NN x * g) = φ g) (g) : φ g = 0 := by
  have := s.lgA
  have := s.cnt (Real.log 2)
  have hn : ComapUnipotentRadical (jG (K := K) (ι := Fin (1 + 1))) (0 : Fin (1 + 1)) ∈ SimpleTraceFormula.AdelicUnipotentRadicals K (1 + 1) := SimpleTraceFormula.CuspFormSmoothing.nh_jG_of_exists_lt 0 ⟨1, by decide⟩
  have : LocallyCompactSpace (ComapUnipotentRadical (jG (K := K) (ι := Fin (1 + 1))) (0 : Fin (1 + 1))) :=
    (s.closed _ hn).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨χ, -⟩ := LocalHarmonicAnalysis.FlathNumberField.exists_chi (K := K) (ι := Fin (1 + 1))
  obtain ⟨ν, E', q⟩ := SimpleTraceFormula.CuspFormSmoothing.exists_quotientMeasure_unipotent (Γ := SimpleTraceFormula.Gam K (1 + 1) (Real.log 2)) LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG (s.disc (Nat.succ_pos _) _ (Real.log_pos (by norm_num)))
    (SimpleTraceFormula.CuspFormSmoothing.exists_mem_lattice_eq_rational χ _) (0 : Fin (1 + 1))
  have h0 := hc _ hn ν E' q g
  have e : ∀ u : ComapUnipotentRadical (jG (K := K) (ι := Fin (1 + 1))) (0 : Fin (1 + 1)), φ (u.1 * g) = φ g := fun u => by
    obtain ⟨x, hx⟩ := NN_of_mem_NH u.1 u.2
    rw [hx, hN]
  simp only [e] at h0
  rw [setIntegral_const] at h0
  have h1 : ν.real E' = 1 := by simp [Measure.real, q.2.2.1]
  rw [h1, one_smul] at h0
  exact h0
end LocallySymmetricDeRham.UnipotentCuspVanishing
end
end
section
open scoped NumberField Topology Classical
open NumberField Filter Matrix MeasureTheory
open AdelicSymplecticBasics (Pl Fv toV)
open AutomorphicRepresentationsGL (CP coE ev GA rationalToAdelicGL₄)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct φK jG tG ComapUnipotentRadical eC)
open LocalHarmonicAnalysis.CuspFormDecay (uX mk wc)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.FixedFunctionVanishing
section gen
variable {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf]
  (g : Glob G Gf)
theorem j1_conj (x : G) (h : g.H) : g.j1 x * h = h * g.j1 ((g.e h).1⁻¹ * x * (g.e h).1) := by
  refine g.e.injective ?_
  have e1 : ∀ y, g.e (g.j1 y) = (y, 1) := fun y => g.e.apply_symm_apply _
  rw [map_mul, map_mul, e1, e1]
  exact Prod.ext (by simp [mul_assoc]) (by simp)
theorem fixed_fn (φ : C2S g.Γ g.μ g.D g.𝒩) (x : g.H) (e : g.π.ρ x (EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ) = EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ) (h) :
    φ.1 (h * x) = φ.1 h := by
  have e' : EisensteinContinuation.N.π0 (cuspidalL2Space_closed_invariant g.hD) x (EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ) = EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD) φ := e
  rw [EisensteinContinuation.N.π0_j _ g.hD] at e'
  have := EisensteinContinuation.N.hilbertEmbedding_injective _ g.hD e'
  exact congrFun (congrArg Subtype.val this) h
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem infinitePlaceMap_eq_self (w : (UnitaryTraceFormula.A0 E 1).I) : UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) w = w := Subtype.ext (by
  show InfinitePlace.mk (coE w) = w.1
  simp [coE])
theorem exists_j1_eq_adelicUnipotentElt_single (d : UnitaryTraceFormula.LatticeDatumChoices E 1) (w : CP E) (t : ℂ) : ∃ x : (UnitaryTraceFormula.A0 E 1).ArchimedeanGLProduct, (∀ i : (UnitaryTraceFormula.A0 E 1).I, i ≠ w → x i = 1) ∧
    d.g.j1 x = LocallySymmetricDeRham.UnipotentCuspVanishing.NN (((0, Pi.single w t), 0) : AdeleRingProduct E) := by
  refine ⟨UnitaryBaseChange.MatrixLatticeDatum.eI (UnitaryTraceFormula.A0 E 1) 1 (LocallySymmetricDeRham.UnipotentCuspVanishing.NN (((0, Pi.single w t), 0) : AdeleRingProduct E)).1, fun (i : (UnitaryTraceFormula.A0 E 1).I) hi => ?_, ?_⟩
  · rw [UnitaryBaseChange.MatrixLatticeDatum.archCoordinates_apply]
    have e : (LocallySymmetricDeRham.UnipotentCuspVanishing.NN (((0, Pi.single w t), 0) : AdeleRingProduct E)).1.2 (UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) i) = 1 := by
      rw [infinitePlaceMap_eq_self]
      show Matrix.GeneralLinearGroup.map (eC i) (uX (0 : Fin (1 + 1)) _) = 1
      rw [LocalHarmonicAnalysis.CuspFormDecay.map_unipotentOfMatrix]
      have : ((of fun _ _ => (((0, Pi.single w t), 0) : AdeleRingProduct E) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (AdeleRingProduct E)).map (eC i)) = 0 := by
        refine Matrix.ext fun a b => ?_
        show (Pi.single w t : CP E → ℂ) i = 0
        exact Pi.single_eq_of_ne hi _
      rw [this, LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_zero]
    rw [e, map_one]
    simp
  · show (UnitaryTraceFormula.eH E 1).symm (_, 1) = _
    rw [ContinuousMulEquiv.symm_apply_eq]
    refine Prod.ext rfl ?_
    rw [UnitaryTraceFormula.adelicEquiv_snd]
    have e : (LocallySymmetricDeRham.UnipotentCuspVanishing.NN (((0, Pi.single w t), 0) : AdeleRingProduct E)).2 = 1 := by
      show Matrix.GeneralLinearGroup.map (RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (uX (0 : Fin (1 + 1)) _) = 1
      rw [LocalHarmonicAnalysis.CuspFormDecay.map_unipotentOfMatrix]
      have : ((of fun _ _ => (((0, Pi.single w t), 0) : AdeleRingProduct E) : Matrix (Fin (1 + 1)) (Fin (1 + 1)) (AdeleRingProduct E)).map (RingHom.snd (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) = 0 := rfl
      rw [this, LocalHarmonicAnalysis.CuspFormDecay.unipotentOfMatrix_zero]
    rw [e, map_one]
theorem zero_of (d : UnitaryTraceFormula.LatticeDatumChoices E 1) (w : CP E) (f : GA E (Fin (1 + 1)) → ℂ) (hf : f ∈ SymplecticTransfer.C2 (SimpleTraceFormula.Gam E (1 + 1) (Real.log 2)) (SimpleTraceFormula.AdelicUnipotentRadicals E (1 + 1)) d.μ d.D)
    (hR : ∀ x : (UnitaryTraceFormula.A0 E 1).ArchimedeanGLProduct, (∀ i : (UnitaryTraceFormula.A0 E 1).I, i ≠ w → x i = 1) → ∀ h, f (h * d.g.j1 x) = f h) (h) : f h = 0 := by
  refine LocallySymmetricDeRham.UnipotentCuspVanishing.cusp_zero d.hS f hf.2.2.2 (LocallySymmetricDeRham.UnipotentCuspVanishing.invariant_adelicUnipotentElt_of_rational_of_place f hf.1 w (fun γ g => hf.2.1 _ (SimpleTraceFormula.CuspFormSmoothing.rat_gam _ γ) g) fun t g => ?_) h
  obtain ⟨x, hx, e⟩ := exists_j1_eq_adelicUnipotentElt_single d w t
  rw [← e]
  rw [show d.g.j1 x * g = g * d.g.j1 _ from j1_conj d.g x g]
  refine hR _ (fun i hi => ?_) g
  show ((d.g.e g).1 i)⁻¹ * x i * (d.g.e g).1 i = 1
  rw [hx i hi]
  simp
set_option maxHeartbeats 1000000 in
theorem zero_vec (d : UnitaryTraceFormula.LatticeDatumChoices E 1) (w : CP E) {v : d.g.π.E} (hv : ∃ φ : C2S d.g.Γ d.g.μ d.g.D d.g.𝒩, EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant d.g.hD) φ = v)
    (fix : ∀ x : (UnitaryTraceFormula.A0 E 1).ArchimedeanGLProduct, (∀ i : (UnitaryTraceFormula.A0 E 1).I, i ≠ w → x i = 1) → d.g.π.ρ (d.g.j1 x) v = v) : v = 0 := by
  obtain ⟨φ, rfl⟩ := hv
  have z : ∀ g, φ.1 g = 0 := zero_of d w φ.1 φ.2 (fun x hx g => fixed_fn d.g φ _ (fix x hx) g)
  have : φ = 0 := Subtype.ext (funext z)
  rw [this, map_zero]
end LocallySymmetricDeRham.FixedFunctionVanishing
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp GA CP IdeleGroup₃ scA coE principalIdele₂ Hecke)
open UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ScalarActionOnClosure
theorem archParameter_eq_of_entryMultiset_rho {φ : Multiset (ℤ × ℂ)} (p : AutomorphicRepresentationsGL.pz φ = UnitaryBaseChange.entryMultiset (fun j : Fin 2 => -(((0 : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB 2 j)))
    (q : AutomorphicRepresentationsGL.antiholomorphicExponents φ = UnitaryBaseChange.entryMultiset (fun j : Fin 2 => ((0 : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB 2 j)) (b : ∀ a ∈ φ, |a.2.re| < 1 / 2) :
    φ = {(1, 0), (-1, 0)} := by
  have r0 : AutomorphicRepresentationsGL.rhoB 2 0 = 1 / 2 := by simp [AutomorphicRepresentationsGL.rhoB]; norm_num
  have r1 : AutomorphicRepresentationsGL.rhoB 2 1 = -1 / 2 := by simp [AutomorphicRepresentationsGL.rhoB]; norm_num
  have m1 : UnitaryBaseChange.entryMultiset (fun j : Fin 2 => -(((0 : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB 2 j)) = {(-1 / 2 : ℂ), 1 / 2} := by
    simp [UnitaryBaseChange.entryMultiset, Fin.univ_val_map, r0, r1]; norm_num; rfl
  have m2 : UnitaryBaseChange.entryMultiset (fun j : Fin 2 => ((0 : ℤ) : ℂ) + AutomorphicRepresentationsGL.rhoB 2 j) = {(1 / 2 : ℂ), -1 / 2} := by
    simp [UnitaryBaseChange.entryMultiset, Fin.univ_val_map, r0, r1]; rfl
  rw [m1] at p
  rw [m2] at q
  have c : Multiset.card φ = 2 := by
    have := congrArg Multiset.card p
    simpa [AutomorphicRepresentationsGL.pz] using this
  obtain ⟨a, e, rfl⟩ := Multiset.card_eq_two.1 c
  obtain ⟨k, s⟩ := a
  obtain ⟨l, t⟩ := e
  have bs := b (k, s) (by simp)
  have bt := b (l, t) (by simp)
  simp only [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton] at p q
  have sp := congrArg Multiset.sum p
  have sq := congrArg Multiset.sum q
  have mp : s + (k : ℂ) / 2 ∈ (-1 / 2 : ℂ) ::ₘ ({1 / 2} : Multiset ℂ) := by rw [← p]; simp
  have mq : s - (k : ℂ) / 2 ∈ (1 / 2 : ℂ) ::ₘ ({-1 / 2} : Multiset ℂ) := by rw [← q]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton, Multiset.sum_cons, Multiset.sum_singleton] at mp mq sp sq
  have fin : ∀ {x : ℂ}, x = 1 / 2 → |x.re| < 1 / 2 → False := fun {x} e h => by
    rw [e] at h; norm_num at h
  have fin' : ∀ {x : ℂ}, x = -1 / 2 → |x.re| < 1 / 2 → False := fun {x} e h => by
    rw [e] at h; norm_num at h
  simp only at bs bt
  rcases mp with mp | mp <;> rcases mq with mq | mq
  ·
    have hs : s = 0 := by linear_combination (mp + mq) / 2
    have hk : (k : ℂ) = -1 := by linear_combination mp - mq
    have ht : t = 0 := by linear_combination (sp + sq) / 2 - hs
    have hl : (l : ℂ) = 1 := by linear_combination sp - sq - hk
    have hk' : k = -1 := by exact_mod_cast hk
    have hl' : l = 1 := by exact_mod_cast hl
    subst hs ht hk' hl'
    exact Multiset.pair_comm _ _
  · exact (fin' (by linear_combination (mp + mq) / 2) bs).elim
  · exact (fin (by linear_combination (mp + mq) / 2) bs).elim
  · have hs : s = 0 := by linear_combination (mp + mq) / 2
    have hk : (k : ℂ) = 1 := by linear_combination mp - mq
    have ht : t = 0 := by linear_combination (sp + sq) / 2 - hs
    have hl : (l : ℂ) = -1 := by linear_combination sp - sq - hk
    have hk' : k = 1 := by exact_mod_cast hk
    have hl' : l = -1 := by exact_mod_cast hl
    subst hs ht hk' hl'
    rfl
section gen
variable {G Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf]
  (g : Glob G Gf)
theorem act_fwd (V : Submodule ℂ (g.H → ℂ)) (x : g.H) (c : ℂ) (hV : ∀ φ ∈ V, ∀ h, φ (h * x) = c * φ h) :
    ∀ v ∈ fwd (cuspidalL2Space_closed_invariant g.hD) V, g.π.ρ x v = c • v := by
  intro v hv
  have hc : IsClosed {v : g.π.E | g.π.ρ x v = c • v} :=
    isClosed_eq (g.π.ρ x).continuous (continuous_const_smul _)
  refine closure_minimal (fun v hv => ?_) hc hv
  obtain ⟨φ, hφ, rfl⟩ := hv
  show EisensteinContinuation.N.π0 _ x (EisensteinContinuation.N.jH _ φ) = _
  rw [EisensteinContinuation.N.π0_j _ g.hD]
  have e : EisensteinContinuation.N.rtL (cuspidalL2Space_closed_invariant g.hD) x φ = c • φ := Subtype.ext (funext fun h => hV φ.1 hφ h)
  rw [e, map_smul]
theorem fixed_one {V : Submodule ℂ (g.H → ℂ)} {c : ℂ} {x : Gf} {v : g.π.E}
    (e : v = g.π.ρ (g.j2 x) v) (hV : ∀ φ ∈ V, ∀ h, φ (h * g.j2 x) = c * φ h)
    (hm : v ∈ fwd (cuspidalL2Space_closed_invariant g.hD) V) (h0 : v ≠ 0) : c = 1 := by
  rw [act_fwd g V _ c hV _ hm] at e
  have e3 : (c - 1) • v = 0 := by rw [sub_smul, one_smul, ← e, sub_self]
  rcases smul_eq_zero.1 e3 with h | h
  · exact sub_eq_zero.1 h
  · exact (h0 h).elim
end gen
end LocallySymmetricDeRham.ScalarActionOnClosure
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp GA CP IdeleGroup₃ scA coE principalIdele₂ Hecke)
open UnitaryBaseChange SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.HeckeWeightCentralChar
theorem hecke_fin {K : Type} [Field K] [NumberField K] (ω : Hecke K) (hf : ∀ z : IdeleGroup₃ K, z.1 = 1 → ω.χ z = 1) (z : IdeleGroup₃ K) : ω.χ z = 1 := by
  let val : ((AutomorphicRepresentationsGL.RP K → ℝˣ) × (AutomorphicRepresentationsGL.CP K → ℂˣ)) → (AutomorphicRepresentationsGL.RP K → ℝ) × (AutomorphicRepresentationsGL.CP K → ℂ) :=
    Prod.map (Pi.map fun _ => Units.val) (Pi.map fun _ => Units.val)
  have ho : IsOpenMap val := (IsOpenMap.piMap (fun _ => Units.isOpenMap_val) (by simp)).prodMap
    (IsOpenMap.piMap (fun _ => Units.isOpenMap_val) (by simp))
  have hd := (AutomorphicRepresentationsGL.dense_inf (K := K)).preimage ho
  have hF : Continuous fun x => ω.χ (x, 1) := ω.cont.comp (continuous_id.prodMk continuous_const)
  have e := Continuous.ext_on hd hF (continuous_const (y := (1 : ℂˣ))) (fun x hx => by
    obtain ⟨a, ha⟩ := hx
    have a0 : a ≠ 0 := by
      rintro rfl
      obtain ⟨v⟩ : Nonempty (InfinitePlace K) := inferInstance
      by_cases r : v.IsReal
      · have := congrFun (congrArg Prod.fst ha) ⟨v, r⟩
        simp only [map_zero] at this
        exact Units.ne_zero _ this.symm
      · have := congrFun (congrArg Prod.snd ha) ⟨v, InfinitePlace.not_isReal_iff_isComplex.1 r⟩
        simp only [map_zero] at this
        exact Units.ne_zero _ this.symm
    have h1 : (principalIdele₂ K (Units.mk0 a a0)).1 = x := Prod.ext
      (funext fun w => Units.ext (congrFun (congrArg Prod.fst ha) w)) (funext fun w => Units.ext (congrFun (congrArg Prod.snd ha) w))
    have h2 := ω.triv (Units.mk0 a a0)
    have h3 : principalIdele₂ K (Units.mk0 a a0) = (x, 1) * (1, (principalIdele₂ K (Units.mk0 a a0)).2) := Prod.ext (by simp [h1]) (by simp)
    rw [h3, map_mul, hf (1, _) rfl, mul_one] at h2
    exact h2)
  have h3 : z = (z.1, 1) * (1, z.2) := Prod.ext (by simp) (by simp)
  rw [h3, map_mul, hf (1, z.2) rfl, mul_one]
  exact congrFun e z.1
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (LocallySymmetricDeRham.GiTwo E)] [LG (LocallySymmetricDeRham.GLTwoFiniteAdelic E)]
theorem wt_X (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) {Z} (hZ : u.d.g.π.IrrSub Z) {X} (o : IsArchComponent u.d.g X Z) {y} (y0 : y ≠ 0)
    (hy : y ∈ part u.d.g u.i Z) :
    u.w.RelativeLieCochains (ur X) ≠ ⊥ ∧ ∀ c ∈ u.w.RelativeLieCochains (ur X), (∀ p, u.S.SmV (ur X) (c p)) → u.w.d (ur X) c = 0 := by
  have a1 := (FlathDecompositionLemmas.mem_part u.d.g).1 hy
  obtain ⟨ip, Pk⟩ := FlathDecompositionLemmas.pk' u.d.g u.glTwoFiniteAdelicGroupProperty hZ o
  obtain ⟨Tn, ne⟩ := FlathDecompositionLemmas.decomp hZ u.harm u.glTwoFiniteAdelicGroupProperty Pk y0 a1
  exact ⟨(Submodule.ne_bot_iff _).2 ⟨_, FlathDecompositionLemmas.adj_co hZ Tn (FlathDecompositionLemmas.h_co u.harm _), ne⟩,
    fun c hc' sm => HarmonicDataCorrespondence.closedX u.harm u.glTwoFiniteAdelicGroupProperty hZ o ⟨_, y0, a1⟩ hc' sm⟩
theorem infinitePlaceMap_apply_eq_self (w : (UnitaryTraceFormula.A0 E 1).I) : UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) w = w := Subtype.ext (by
  show InfinitePlace.mk (coE w) = w.1
  simp [coE])
theorem par_eq (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs) (w : CP E) :
    Pi.parC w = {(1, 0), (-1, 0)} := by
  have hZ := (u.glTwoCompatibility.irr _ _ cor).1
  obtain ⟨X, o⟩ := FlathDecompositionLemmas.exX u.d.g u.glTwoFiniteAdelicGroupProperty hZ
  obtain ⟨c0, c1⟩ := wt_X u hZ o y0 ((FlathDecompositionLemmas.mem_part _).2 hy)
  have o' := o
  rw [cor.2] at o'
  obtain ⟨Q, z, z0, q, P, -⟩ := UnitaryTraceFormula.MatrixAlgebraLatticeDatum.fam u.d cuspidalModelComparison_holds LocalHarmonicAnalysis.locAll.2.1 Pi cor.1 X o' (w : (UnitaryTraceFormula.A0 E 1).I)
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 q
  have oQ : OccursAlongFactor₂ X w Q := ⟨T, hT, T0⟩
  have e : UnitaryBaseChange.CuspidalSubspaceClosure.swp ((UnitaryTraceFormula.A0 E 1).φ w) (UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) w) (Pi.parC (UnitaryBaseChange.MatrixLatticeDatum.wI (UnitaryTraceFormula.A0 E 1) w)) = Pi.parC w := by
    have : ∀ w' : CP E, w' = w → UnitaryBaseChange.CuspidalSubspaceClosure.swp (coE w) w' (Pi.parC w') = Pi.parC w := by rintro _ rfl; exact if_pos rfl
    exact this _ (infinitePlaceMap_apply_eq_self w)
  rw [e] at P
  have P' : AutomorphicRepresentationsGL.HasComplexParameter (MonoidHom.id _) (kFiniteCoefficientSpan Q z) (Pi.parC w) := by rw [UnitaryBaseChange.ConjugateCoefficientVector.kFiniteCoefficientSpan_eq]; exact P
  obtain ⟨b1, b2⟩ := u.wt.wt X c0 c1 w Q oQ z z0 _ P'
  exact LocallySymmetricDeRham.ScalarActionOnClosure.archParameter_eq_of_entryMultiset_rho b1 b2 (u.glTwoCompatibility.inf _ _ cor X o w Q oQ z z0 _ P').2.2
theorem j2_sc (d : UnitaryTraceFormula.LatticeDatumChoices E 1) (z : IdeleGroup₃ E) (hz : z.1 = 1) :
    d.g.j2 ((UnitaryTraceFormula.e0 E (1 + 1)).symm (Matrix.GeneralLinearGroup.scalar _ z.2)) = scA z := by
  refine Prod.ext ?_ ?_
  · rw [show ((scA z : GA E (Fin (1 + 1)))).1 = 1 from ?_]
    · exact map_one _
    · refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
      · show Matrix.GeneralLinearGroup.scalar _ (z.1.1 w) = 1
        rw [hz]; exact map_one _
      · show Matrix.GeneralLinearGroup.scalar _ (z.1.2 w) = 1
        rw [hz]; exact map_one _
  · exact (UnitaryTraceFormula.e0 E (1 + 1)).apply_symm_apply _
theorem sc_mem {J} (z : IdeleGroup₃ E) : (UnitaryTraceFormula.e0 E (1 + 1)).symm (Matrix.GeneralLinearGroup.scalar _ z.2) ∈ (LocallySymmetricDeRham.levelWithCentre (E := E) J).K := by
  have e : LocallySymmetricDeRham.projPGLTwo E ((UnitaryTraceFormula.e0 E (1 + 1)).symm (Matrix.GeneralLinearGroup.scalar _ z.2)) = 1 := by
    show Matrix.ProjGenLinGroup.mk ((UnitaryTraceFormula.e0 E (1 + 1)) _) = 1
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_center_iff.2 fun g => (AutomorphicRepresentationsGL.scalar_comm _ g).symm)
  show LocallySymmetricDeRham.projPGLTwo E _ ∈ ArithmeticGroupCohomology.prodSubgroupPGL J
  rw [e]
  exact one_mem _
set_option maxHeartbeats 1600000 in
theorem cc_one (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) {J} {Zs Pi y} (cor : u.d.cor Zs Pi) (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Zs)
    (iso : LocallySymmetricDeRham.IsIsotypicVector (LocallySymmetricDeRham.levelWithCentre J) u.M y) : Pi.IsCC (Hecke.one E) := by
  obtain ⟨ω, hω⟩ := Pi.exists_cc
  obtain ⟨p, hp⟩ : ∃ p, u.i y p ≠ 0 := by
    by_contra c
    exact y0 (u.harm.inj ((funext fun p => not_not.1 fun h => c ⟨p, h⟩).trans (map_zero _).symm))
  have hm : u.i y p ∈ LocalHarmonicAnalysis.fwd (cuspidalL2Space_closed_invariant u.d.g.hD) Pi.1 := by
    have := hy p
    rw [cor.2] at this
    exact this
  have key : ∀ z : IdeleGroup₃ E, z.1 = 1 → ω.χ z = 1 := fun z hz => by
    have hK := sc_mem (J := J) z
    have m' : u.M.π ((UnitaryTraceFormula.e0 E (1 + 1)).symm (Matrix.GeneralLinearGroup.scalar _ z.2)) y = y := (iso ⟨_, hK⟩).trans (one_smul _ _)
    have e := u.harm.eqv ((UnitaryTraceFormula.e0 E (1 + 1)).symm (Matrix.GeneralLinearGroup.scalar _ z.2)) y p
    rw [m'] at e
    have := LocallySymmetricDeRham.ScalarActionOnClosure.fixed_one u.d.g (V := Pi.1) (c := ω.χ z) e (fun φ hφ h => by
      rw [j2_sc u.d z hz, ← AutomorphicRepresentationsGL.adelicScalar_comm]; exact hω φ hφ z h) hm hp
    exact Units.ext this
  have : ω = Hecke.one E := Hecke.ext' fun z => by
    rw [hecke_fin ω key z]; rfl
  exact this ▸ hω
theorem wt2 : LocallySymmetricDeRham.WeightStatementGL2 := by
  intro E _ _ _ _ u h hr J hJ Zs Pi y cor y0 hy iso
  exact ⟨(u.glTwoCompatibility.irr _ _ cor).2, par_eq u cor y0 hy, cc_one u cor y0 hy iso⟩
end LocallySymmetricDeRham.HeckeWeightCentralChar
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator
open UnitaryBaseChange Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ExteriorAdjointBlocks
section lam
variable {ι : Type} [Fintype ι] [LinearOrder ι]
theorem Lam_col (a : Matrix ι ι ℝ) (B : Finset ι) (hb : ∀ i j, i ∉ B → j ∈ B → a i j = 0) (P Q : Finset ι) (hP : Disjoint P B)
    (hQ : ¬ Disjoint Q B) : Lam a P Q = 0 := by
  by_cases h : Q.card = P.card
  · rw [ExteriorMultiplicationMatrices.Lam_apply, dif_pos h]
    obtain ⟨j, hjQ, hjB⟩ := Finset.not_disjoint_iff.1 hQ
    have hr : j ∈ Set.range (Q.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hjQ
    obtain ⟨c, hc⟩ := hr
    refine Matrix.det_eq_zero_of_column_eq_zero c fun r => ?_
    rw [submatrix_apply, hc]
    exact hb _ _ (Finset.disjoint_left.1 hP (Finset.orderEmbOfFin_mem _ _ _)) hjB
  · rw [ExteriorMultiplicationMatrices.Lam_apply, dif_neg h]
theorem Lam_row (a : Matrix ι ι ℝ) (B : Finset ι) (hb : ∀ i j, i ∈ B → j ∉ B → a i j = 0) (P Q : Finset ι) (hP : ¬ Disjoint P B)
    (hQ : Disjoint Q B) : Lam a P Q = 0 := by
  have := Lam_col aᵀ B (fun i j hi hj => hb j i hj hi) Q P hQ hP
  rw [ExteriorMultiplicationMatrices.Lam_transpose'] at this
  exact this
theorem Lam_id (a : Matrix ι ι ℝ) (P Q : Finset ι) (hb : ∀ i ∈ P, ∀ j ∈ Q, a i j = (1 : Matrix ι ι ℝ) i j) :
    Lam a P Q = (1 : Matrix (Finset ι) (Finset ι) ℝ) P Q := by
  rw [← ExteriorMultiplicationMatrices.Lam_one', ExteriorMultiplicationMatrices.Lam_apply, ExteriorMultiplicationMatrices.Lam_apply]
  by_cases h : Q.card = P.card
  · rw [dif_pos h, dif_pos h]
    congr 1
    refine Matrix.ext fun r c => ?_
    exact hb _ (Finset.orderEmbOfFin_mem _ _ _) _ (Finset.orderEmbOfFin_mem _ _ _)
  · rw [dif_neg h, dif_neg h]
end lam
section blk
variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ} {G ι κ : Type} [Group G] [TopologicalSpace G]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G (I → Matrix (Fin N) (Fin N) ℂ) ι κ}
theorem li (nrm : ∃ c : ℝ, 0 < c ∧ ∀ y, y ⬝ᵥ y = c * ∑ i, ((LocallySymmetricDeRham.noncompactCombination S y i)ᴴ * LocallySymmetricDeRham.noncompactCombination S y i).trace.re) {y : ι → ℝ}
    (h : LocallySymmetricDeRham.noncompactCombination S y = 0) : y = 0 := by
  obtain ⟨c, -, hc⟩ := nrm
  have := hc y
  simp only [h, Pi.zero_apply, mul_zero, Matrix.trace_zero, Complex.zero_re, Finset.sum_const_zero] at this
  exact dotProduct_self_eq_zero.1 this
theorem vecY_apply₂ (y : ι → ℝ) (p : I) : LocallySymmetricDeRham.noncompactCombination S y p = ∑ i, y i • (S.Y i).1 p := by
  simp [LocallySymmetricDeRham.noncompactCombination, Finset.sum_apply]
theorem r_mul_Y_eq_sum_adp_mul (k : G) (hk : k ∈ S.K) (j : ι) (p : I) :
    S.r k p * (S.Y j).1 p = (∑ i, S.adp k i j • (S.Y i).1 p) * S.r k p := by
  have := congrFun (S.adjointNoncompactEq k hk j) p
  simpa [Finset.sum_apply] using this
variable (nrm : ∃ c : ℝ, 0 < c ∧ ∀ y, y ⬝ᵥ y = c * ∑ i, ((LocallySymmetricDeRham.noncompactCombination S y i)ᴴ * LocallySymmetricDeRham.noncompactCombination S y i).trace.re)
  (pl : ι → I) (plY : ∀ j i, i ≠ pl j → (S.Y j).1 i = 0) (hu : ∀ x p, IsUnit (S.r x p))
include nrm plY hu
theorem adp_eq_zero_of_place_ne {k : G} (hk : k ∈ S.K) {i j : ι} (h : pl i ≠ pl j) : S.adp k i j = 0 := by
  have hy : LocallySymmetricDeRham.noncompactCombination S (fun i => if pl i = pl j then 0 else S.adp k i j) = 0 := by
    refine funext fun p => ?_
    rw [vecY_apply₂]
    by_cases e : p = pl j
    · refine Finset.sum_eq_zero fun i' _ => ?_
      by_cases e' : pl i' = pl j
      · simp [e']
      · rw [plY i' p (by rw [e]; exact fun c => e' c.symm), smul_zero]
    · have h1 := r_mul_Y_eq_sum_adp_mul k hk j p
      rw [plY j p e, mul_zero] at h1
      have h2 : ∑ i, S.adp k i j • (S.Y i).1 p = 0 := by
        obtain ⟨q, hq⟩ := hu k p
        have := congrArg (· * (↑q⁻¹ : Matrix (Fin N) (Fin N) ℂ)) h1
        simpa [← hq, mul_assoc] using this.symm
      show _ = (0 : Matrix (Fin N) (Fin N) ℂ)
      refine Eq.trans ?_ h2
      refine Finset.sum_congr rfl fun i' _ => ?_
      by_cases e' : pl i' = pl j
      · rw [plY i' p (by rw [e']; exact e)]; simp
      · simp [e']
  have := congrFun (li nrm hy) i
  simpa [h] using this
theorem adp_eq_one_apply_off_place {k : G} (hk : k ∈ S.K) {w : I} (h1 : ∀ p, p ≠ w → S.r k p = 1) {j : ι} (hj : pl j ≠ w) (i : ι) :
    S.adp k i j = (1 : Matrix ι ι ℝ) i j := by
  have hy : LocallySymmetricDeRham.noncompactCombination S (fun i => S.adp k i j - (1 : Matrix ι ι ℝ) i j) = 0 := by
    refine funext fun p => ?_
    rw [vecY_apply₂]
    simp only [sub_smul, Finset.sum_sub_distrib, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Pi.zero_apply]
    by_cases e : p = w
    · have a1 := r_mul_Y_eq_sum_adp_mul k hk j p
      rw [plY j p (by rw [e]; exact fun c => hj c.symm), mul_zero] at a1
      have h2 : ∑ i, S.adp k i j • (S.Y i).1 p = 0 := by
        obtain ⟨q, hq⟩ := hu k p
        have := congrArg (· * (↑q⁻¹ : Matrix (Fin N) (Fin N) ℂ)) a1
        simpa [← hq, mul_assoc] using this.symm
      rw [h2, plY j p (by rw [e]; exact fun c => hj c.symm), sub_zero]
    · have a1 := r_mul_Y_eq_sum_adp_mul k hk j p
      rw [h1 p e, one_mul, mul_one] at a1
      rw [← a1, sub_self]
  have := congrFun (li nrm hy) i
  simpa [sub_eq_zero] using this
end blk
end LocallySymmetricDeRham.ExteriorAdjointBlocks
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator Kronecker
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.CochainCompactFixed
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] [Unique δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
theorem co_eq {π : UnitaryContinuousRep G} {c} (hc : c ∈ w.RelativeLieCochains π) {k : G} (hk : k ∈ S.K) (p) :
    ∑ q, (((Lam (S.adp k)).map Complex.ofReal ⊗ₖ w.W k) p q) • π.ρ k (c q) = c p := by
  have h1 := (Submodule.mem_iInf _).1 hc k
  have h2 := (Submodule.mem_iInf _).1 h1 hk
  have h3 := LinearMap.mem_ker.1 h2
  rw [LinearMap.sub_apply, sub_eq_zero] at h3
  exact congrFun h3 p
theorem co_of {π : UnitaryContinuousRep G} {c} (h : ∀ k ∈ S.K, ∀ p, ∑ q, (((Lam (S.adp k)).map Complex.ofReal ⊗ₖ w.W k) p q) • π.ρ k (c q) = c p) :
    c ∈ w.RelativeLieCochains π := by
  refine (Submodule.mem_iInf _).2 fun k => (Submodule.mem_iInf _).2 fun hk => LinearMap.mem_ker.2 ?_
  rw [LinearMap.sub_apply, sub_eq_zero]
  exact funext fun p => h k hk p
theorem kron (w1 : ∀ x, w.W x = 1) (k : G) (P Q : Finset ι) (d d' : δ) :
    ((Lam (S.adp k)).map Complex.ofReal ⊗ₖ w.W k) (P, d) (Q, d') = ((Lam (S.adp k) P Q : ℝ) : ℂ) := by
  rw [w1, kroneckerMap_apply, Subsingleton.elim d d']
  simp
def cut (B : Finset ι) {E : Type} [Zero E] (c : Finset ι × δ → E) : Finset ι × δ → E := fun p => if Disjoint p.1 B then c p else 0
theorem cut_co {π : UnitaryContinuousRep G} (w1 : ∀ x, w.W x = 1) (B : Finset ι)
    (hb : ∀ k ∈ S.K, ∀ i j, (i ∈ B ∧ j ∉ B ∨ i ∉ B ∧ j ∈ B) → S.adp k i j = 0) {c} (hc : c ∈ w.RelativeLieCochains π) : cut B c ∈ w.RelativeLieCochains π := by
  refine co_of fun k hk p => ?_
  obtain ⟨P, d⟩ := p
  have e := co_eq hc hk (P, d)
  by_cases hP : Disjoint P B
  · show _ = if Disjoint P B then _ else _
    rw [if_pos hP, ← e]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨Q, d'⟩ := q
    simp only [cut]
    by_cases hQ : Disjoint Q B
    · rw [if_pos hQ]
    · rw [if_neg hQ, kron w1, LocallySymmetricDeRham.ExteriorAdjointBlocks.Lam_col _ B (fun i j hi hj => hb k hk i j (Or.inr ⟨hi, hj⟩)) P Q hP hQ]
      simp
  · show _ = if Disjoint P B then _ else _
    rw [if_neg hP]
    refine Finset.sum_eq_zero fun q _ => ?_
    obtain ⟨Q, d'⟩ := q
    simp only [cut]
    by_cases hQ : Disjoint Q B
    · rw [kron w1, LocallySymmetricDeRham.ExteriorAdjointBlocks.Lam_row _ B (fun i j hi hj => hb k hk i j (Or.inl ⟨hi, hj⟩)) P Q hP hQ]
      simp
    · rw [if_neg hQ]
      simp
theorem harm_cut (h : IsHarm g w s₀ M i I) (w1 : ∀ x, w.W x = 1) (B : Finset ι)
    (hb : ∀ k ∈ S.K, ∀ i j, (i ∈ B ∧ j ∉ B ∨ i ∉ B ∧ j ∈ B) → S.adp k i j = 0) {Z} (hZ : g.π.IrrSub Z) {y} (y0 : y ≠ 0)
    (hy : ∀ p, i y p ∈ Z) : cut B (i y) ∈ LinearMap.range i ∧ w.d g.π1 (cut B (i y)) = 0 := by
  refine h.closed Z hZ ⟨y, y0, hy⟩ _ (cut_co w1 B hb (FlathDecompositionLemmas.h_co h y)) fun p => ?_
  by_cases hp : Disjoint p.1 B
  · simp only [cut, if_pos hp]
    exact ⟨hy p, (((h.range _).1 ⟨y, rfl⟩).2 p).1⟩
  · simp only [cut, if_neg hp]
    exact ⟨zero_mem _, zero_mem _⟩
theorem dW0 (w1 : ∀ x, w.W x = 1) (Z) : w.dW Z = 0 := by
  refine Matrix.ext fun a b => (w.hasDerivAtCoefficient Z a b).unique ?_
  simp only [w1]
  exact hasDerivAt_const _ _
theorem d_at (w1 : ∀ x, w.W x = 1) (π : UnitaryContinuousRep G) (c) (Q : Finset ι) (d : δ) :
    w.d π c (Q, d) = ∑ i, ∑ R, (eps ℂ i Q R) • S.DL π (S.Y i) (c (R, d)) := by
  simp only [Sym.CoefficientSystem.d, Finset.sum_apply, Pi.add_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dW0 w1]
  show (∑ q, (eps ℂ j ⊗ₖ (1 : Matrix δ δ ℂ)) (Q, d) q • S.DL π (S.Y j) (c q)) + ∑ q, (eps ℂ j ⊗ₖ (0 : Matrix δ δ ℂ)) (Q, d) q • c q = _
  simp only [Fintype.sum_prod_type, kroneckerMap_apply, Matrix.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp [Subsingleton.elim _ d]
theorem eps_ne {a : ι} {P Q : Finset ι} (h : eps ℂ a P Q ≠ 0) : a ∉ Q ∧ P = insert a Q := by
  by_contra c
  exact h (if_neg c)
theorem DL_apply_zero (π : UnitaryContinuousRep G) (Z) : S.DL π Z 0 = 0 := by simp [Sym.DL]
theorem deriv_component_eq_zero_of_disjoint (h : IsHarm g w s₀ M i I) (w1 : ∀ x, w.W x = 1) (B : Finset ι)
    (hb : ∀ k ∈ S.K, ∀ i j, (i ∈ B ∧ j ∉ B ∨ i ∉ B ∧ j ∈ B) → S.adp k i j = 0) {Z} (hZ : g.π.IrrSub Z) {y} (y0 : y ≠ 0)
    (hy : ∀ p, i y p ∈ Z) {P : Finset ι} (hP : Disjoint P B) {j : ι} (hj : j ∈ B) (d : δ) : S.DL g.π1 (S.Y j) (i y (P, d)) = 0 := by
  have hd := congrFun (harm_cut h w1 B hb hZ y0 hy).2 (insert j P, d)
  rw [d_at w1] at hd
  have jP : j ∉ P := Finset.disjoint_right.1 hP hj
  have key : ∀ i' R, eps ℂ i' (insert j P) R • S.DL g.π1 (S.Y i') (cut B (i y) (R, d)) ≠ 0 → i' = j ∧ R = P := fun i' R hne => by
    have h1 : eps ℂ i' (insert j P) R ≠ 0 := left_ne_zero_of_smul hne
    obtain ⟨a1, a2⟩ := eps_ne h1
    have h2 : Disjoint R B := by
      by_contra c
      apply hne
      simp only [cut, if_neg c]
      rw [DL_apply_zero, smul_zero]
    have ji : j = i' := by
      have : j ∈ insert i' R := a2 ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 this with e | e
      · exact e
      · exact (Finset.disjoint_right.1 h2 hj e).elim
    subst ji
    refine ⟨rfl, ?_⟩
    have := congrArg (fun s => s.erase j) a2
    simpa [Finset.erase_insert jP, Finset.erase_insert a1] using this.symm
  rw [Finset.sum_eq_single j (fun b _ hb' => Finset.sum_eq_zero fun R _ => by
      by_contra c; exact hb' (key b R c).1) (by simp),
    Finset.sum_eq_single P (fun R _ hR => by by_contra c; exact hR (key j R c).2) (by simp)] at hd
  have e1 : eps ℂ j (insert j P) P ≠ 0 := by
    have : eps ℂ j (insert j P) P = (-1) ^ (P.filter (· < j)).card := if_pos ⟨jP, rfl⟩
    rw [this]
    exact pow_ne_zero _ (by norm_num)
  have := (smul_eq_zero.1 hd).resolve_left e1
  simpa [cut, hP] using this
theorem k_fix (h : IsHarm g w s₀ M i I) (w1 : ∀ x, w.W x = 1) (B : Finset ι)
    (hb : ∀ k ∈ S.K, ∀ i j, (i ∈ B ∧ j ∉ B ∨ i ∉ B ∧ j ∈ B) → S.adp k i j = 0) {k : G} (hk : k ∈ S.K)
    (hid : ∀ i j, j ∉ B → S.adp k i j = (1 : Matrix ι ι ℝ) i j) (y) {P : Finset ι} (hP : Disjoint P B) (d : δ) :
    g.π1.ρ k (i y (P, d)) = i y (P, d) := by
  have e := co_eq (FlathDecompositionLemmas.h_co h y) hk (P, d)
  rw [Fintype.sum_prod_type, Finset.sum_eq_single P] at e
  · have l : Lam (S.adp k) P P = 1 := by
      rw [LocallySymmetricDeRham.ExteriorAdjointBlocks.Lam_id _ P P (fun a ha b hb' => hid a b (Finset.disjoint_left.1 hP hb'))]; simp
    simp only [kron w1, l] at e
    obtain rfl : d = default := Subsingleton.elim _ _
    simpa using e
  · intro Q _ hQ
    refine Finset.sum_eq_zero fun d' _ => ?_
    rw [kron w1]
    by_cases hd : Disjoint Q B
    · rw [LocallySymmetricDeRham.ExteriorAdjointBlocks.Lam_id _ P Q (fun a ha b hb' => hid a b (Finset.disjoint_left.1 hd hb')), Matrix.one_apply_ne (fun c => hQ c.symm)]
      simp
    · rw [LocallySymmetricDeRham.ExteriorAdjointBlocks.Lam_col _ B (fun i j hi hj => hb k hk i j (Or.inr ⟨hi, hj⟩)) P Q hP hd]
      simp
  · simp
end LocallySymmetricDeRham.CochainCompactFixed
end
end
section
open scoped Matrix Classical
open UnitaryBaseChange UnitaryBaseChange.EulerPoincareKernelHomotopy Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.CommutingWedgeOperators
variable {ι : Type} [Fintype ι] [LinearOrder ι] {V : Type} [AddCommGroup V] [Module ℂ V]
def ac (M : Matrix (Finset ι) (Finset ι) ℝ) (c : Finset ι → V) : Finset ι → V := fun P => ∑ Q, ((M P Q : ℝ) : ℂ) • c Q
theorem ac_one (c : Finset ι → V) : ac 1 c = c := funext fun P => by
  simp [ac, Matrix.one_apply]
theorem ac_mul (M N : Matrix (Finset ι) (Finset ι) ℝ) (c : Finset ι → V) : ac (M * N) c = ac M (ac N c) := funext fun P => by
  simp only [ac, Matrix.mul_apply, Finset.smul_sum, Complex.ofReal_sum, Finset.sum_smul, smul_smul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
theorem ac_sub (M N : Matrix (Finset ι) (Finset ι) ℝ) (c : Finset ι → V) : ac (M - N) c = ac M c - ac N c := funext fun P => by
  simp [ac, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
theorem ac_smul (r : ℝ) (M : Matrix (Finset ι) (Finset ι) ℝ) (c : Finset ι → V) : ac (r • M) c = (r : ℂ) • ac M c := funext fun P => by
  simp only [ac, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Pi.smul_apply, Finset.smul_sum, smul_smul]
theorem ac_zero' (c : Finset ι → V) : ac 0 c = 0 := funext fun P => by simp [ac]
theorem ac_zero (M : Matrix (Finset ι) (Finset ι) ℝ) : ac M (0 : Finset ι → V) = 0 := funext fun P => by simp [ac]
def ex2 (b : ι → ℝ) : ExteriorAlgebraEndMatrix ι := ∑ l, b l • eps ℝ l
theorem io_mul_ex2_anticommutator (a b : ι → ℝ) : io a * ex2 b = (a ⬝ᵥ b) • (1 : ExteriorAlgebraEndMatrix ι) - ex2 b * io a := by
  simp only [ex2, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, io_mul_eps, smul_sub, Finset.sum_sub_distrib, smul_smul, dotProduct, Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]
theorem Lam_ex (a : Matrix ι ι ℝ) (b : ι → ℝ) : Lam a * ex2 b = ex2 (a *ᵥ b) * Lam a := by
  simp only [ex2, Finset.mul_sum, mul_smul_comm, ExteriorMultiplicationMatrices.Lam_eps', Finset.sum_mul, smul_mul_assoc, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
theorem eps_deg {a : ι} {P Q : Finset ι} (h : eps ℝ a P Q ≠ 0) : P.card = Q.card + 1 := by
  have : a ∉ Q ∧ P = insert a Q := by
    by_contra c
    exact h (if_neg c)
  rw [this.2, Finset.card_insert_of_notMem this.1]
theorem ex_deg (b : ι → ℝ) {k : ℕ} {c : Finset ι → V} (h : ∀ Q : Finset ι, Q.card ≠ k → c Q = 0) (P : Finset ι) (hP : P.card ≠ k + 1) :
    ac (ex2 b) c P = 0 := by
  refine Finset.sum_eq_zero fun Q _ => ?_
  by_cases hq : Q.card = k
  · have : ex2 b P Q = 0 := by
      simp only [ex2, Matrix.sum_apply, Matrix.smul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases e : eps ℝ l P Q = 0
      · simp [e]
      · exact (hP (by rw [eps_deg e, hq])).elim
    simp [this]
  · simp [h Q hq]
variable {r : ℕ} (z : Fin r → ι → ℝ) (orth : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0)
def ExteriorMulListProduct (L : List (Fin r)) : ExteriorAlgebraEndMatrix ι := (L.map fun j => ex2 (z j)).prod
include orth
theorem ac_WL_ne_zero_and_degree {c : Finset ι → V} {k : ℕ} (c0 : c ≠ 0) (hd : ∀ Q : Finset ι, Q.card ≠ k → c Q = 0) (hc : ∀ j, ac (io (z j)) c = 0)
    (L : List (Fin r)) (hL : L.Nodup) : (∀ m, m ∉ L → ac (io (z m)) (ac (ExteriorMulListProduct z L) c) = 0) ∧ ac (ExteriorMulListProduct z L) c ≠ 0 ∧
      ∀ Q : Finset ι, Q.card ≠ k + L.length → ac (ExteriorMulListProduct z L) c Q = 0 := by
  induction L with
  | nil =>
    simp only [ExteriorMulListProduct, List.map_nil, List.prod_nil, ac_one]
    exact ⟨fun m _ => hc m, c0, hd⟩
  | cons l L ih =>
    obtain ⟨a1, a2, a3⟩ := ih (List.nodup_cons.1 hL).2
    have e : ExteriorMulListProduct z (l :: L) = ex2 (z l) * ExteriorMulListProduct z L := by simp [ExteriorMulListProduct]
    have nl := (List.nodup_cons.1 hL).1
    rw [e, ac_mul]
    refine ⟨fun m hm => ?_, fun h0 => ?_, fun Q hQ => ?_⟩
    · have ml : m ≠ l := fun x => hm (x ▸ List.mem_cons_self)
      have nm : m ∉ L := fun x => hm (List.mem_cons_of_mem _ x)
      rw [← ac_mul, io_mul_ex2_anticommutator, orth, if_neg ml, zero_smul, zero_sub, show -(ex2 (z l) * io (z m)) = 0 - ex2 (z l) * io (z m) by simp, ac_sub, ac_mul,
        a1 m nm, ac_zero, ac_zero', sub_zero]
    · apply a2
      have h1 := congrArg (ac (io (z l))) h0
      rw [← ac_mul, io_mul_ex2_anticommutator, orth, if_pos rfl, ac_sub, ac_mul, a1 l nl, ac_zero, sub_zero, one_smul, ac_one, ac_zero] at h1
      exact h1
    · exact ex_deg _ a3 Q (by simpa [add_assoc, add_comm 1] using hQ)
omit orth in
theorem star_step {st : ExteriorAlgebraEndMatrix ι} (h1 : stᵀ * st = 1) (h2 : ∀ P Q, st P Q ≠ 0 → P = Qᶜ) {d : Finset ι → V} (d0 : d ≠ 0) {n : ℕ}
    (deg : ∀ Q : Finset ι, Q.card ≠ n → d Q = 0) : ac st d ≠ 0 ∧ ∀ P : Finset ι, P.card + n ≠ Fintype.card ι → ac st d P = 0 := by
  refine ⟨fun h0 => d0 ?_, fun P hP => Finset.sum_eq_zero fun Q _ => ?_⟩
  · have := congrArg (ac stᵀ) h0
    rwa [← ac_mul, h1, ac_one, ac_zero] at this
  · by_cases e : st P Q = 0
    · simp [e]
    · by_cases hq : Q.card = n
      · exfalso
        apply hP
        rw [h2 P Q e, Finset.card_compl, hq, ← hq]
        exact Nat.sub_add_cancel (Finset.card_le_univ Q)
      · simp [deg Q hq]
def MM (st : ExteriorAlgebraEndMatrix ι) : ExteriorAlgebraEndMatrix ι := st * ExteriorMulListProduct z (List.finRange r)
theorem ac_MM_ne_zero_and_degree {st : ExteriorAlgebraEndMatrix ι} (h1 : stᵀ * st = 1) (h2 : ∀ P Q, st P Q ≠ 0 → P = Qᶜ) {c : Finset ι → V} {k : ℕ} (c0 : c ≠ 0)
    (hd : ∀ Q : Finset ι, Q.card ≠ k → c Q = 0) (hc : ∀ j, ac (io (z j)) c = 0) :
    ac (MM z st) c ≠ 0 ∧ ∀ P : Finset ι, P.card + (k + r) ≠ Fintype.card ι → ac (MM z st) c P = 0 := by
  obtain ⟨-, a2, a3⟩ := ac_WL_ne_zero_and_degree z orth c0 hd hc _ (List.nodup_finRange r)
  rw [MM, ac_mul]
  rw [List.length_finRange] at a3
  exact star_step h1 h2 a2 a3
omit orth in
theorem Lam_mul_WL_comm (a : Matrix ι ι ℝ) (ha : ∀ j, a *ᵥ z j = z j) (L : List (Fin r)) : Lam a * ExteriorMulListProduct z L = ExteriorMulListProduct z L * Lam a := by
  induction L with
  | nil => simp [ExteriorMulListProduct]
  | cons l L ih =>
    have e : ExteriorMulListProduct z (l :: L) = ex2 (z l) * ExteriorMulListProduct z L := by simp [ExteriorMulListProduct]
    rw [e, ← mul_assoc, Lam_ex, ha, mul_assoc, ih, mul_assoc]
omit orth in
theorem Lam_mul_MM_comm (a : Matrix ι ι ℝ) (ha : ∀ j, a *ᵥ z j = z j) {st : ExteriorAlgebraEndMatrix ι} (hs : st * Lam a = Lam a * st) :
    Lam a * MM z st = MM z st * Lam a := by
  rw [MM, ← mul_assoc, ← hs, mul_assoc, Lam_mul_WL_comm z a ha, mul_assoc]
end LocallySymmetricDeRham.CommutingWedgeOperators
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator Kronecker
open NumberField MeasureTheory Filter
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula Matrix
open AutomorphicRepresentationsGL (CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.ExpStabiliserFixed
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (LocallySymmetricDeRham.GiTwo E)] [LG (LocallySymmetricDeRham.GLTwoFiniteAdelic E)]
theorem ex_at (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) (Z : u.S.g) (t : ℝ) (p : CP E) :
    u.S.r (u.S.ex Z t) p = NormedSpace.exp (t • Z.1 p) := by
  rw [u.S.r_ex]
  let _ := NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ)
  exact Pi.coe_exp _ p
theorem ex_one (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) (Z : u.S.g) (t : ℝ) {p : CP E} (h : Z.1 p = 0) : u.S.r (u.S.ex Z t) p = 1 := by
  rw [ex_at, h, smul_zero, NormedSpace.exp_zero]
def prW (w : CP E) : LocallySymmetricDeRham.GiTwo E →* LocallySymmetricDeRham.GiTwo E where
  toFun x := fun p => if p = w then x w else 1
  map_one' := funext fun p => by
    show (if p = w then (1 : GL (Fin (1 + 1)) ℂ) else 1) = 1
    split_ifs <;> rfl
  map_mul' x y := funext fun p => by
    show (if p = w then x w * y w else 1) = (if p = w then x w else 1) * (if p = w then y w else 1)
    split_ifs
    · rfl
    · simp
theorem placeProjection_apply (w : CP E) (x : LocallySymmetricDeRham.GiTwo E) (p : (UnitaryTraceFormula.A0 E 1).I) : prW w x p = if p = w then x w else 1 := rfl
theorem exists_placeProjection_exp_eq_exp (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) (w : CP E) (Z : u.S.g) (t : ℝ) : ∃ Z' : u.S.g, (∀ p, p ≠ w → Z'.1 p = 0) ∧ prW w (u.S.ex Z t) = u.S.ex Z' t := by
  refine ⟨⟨Pi.single w (Z.1 w), Submodule.eq_top_iff'.1 u.top _⟩, fun p hp => Pi.single_eq_of_ne hp _, u.S.emb.injective (funext fun p => ?_)⟩
  rw [ex_at, u.r]
  refine (congrArg Units.val (placeProjection_apply w (u.S.ex Z t) p)).trans ?_
  split_ifs with h0
  · have h : p = w := h0
    subst h
    show _ = NormedSpace.exp (t • (Pi.single p (Z.1 p) : CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) p)
    rw [Pi.single_eq_same, ← ex_at, u.r]
  · have h : ¬ p = w := h0
    show _ = NormedSpace.exp (t • (Pi.single w (Z.1 w) : CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ) p)
    rw [Pi.single_eq_of_ne h, smul_zero, NormedSpace.exp_zero]
    rfl
variable (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) (w : CP E) {π : UnitaryContinuousRep (LocallySymmetricDeRham.GiTwo E)} {v : π.E} (sm : u.S.SmV π v)
  (hY : ∀ j, u.pl j = w → u.S.DL π (u.S.Y j) v = 0)
  (hK : ∀ k ∈ u.S.K, (∀ p, p ≠ w → u.S.r k p = 1) → π.ρ k v = v)
include sm hY hK
theorem DL_eq_zero_of_supported_at_place (Z : u.S.g) (hZ : ∀ p, p ≠ w → Z.1 p = 0) : u.S.DL π Z v = 0 := by
  have sm' : v ∈ SmoothVectorEstimates.SmoothVectors₄ u.S π := sm
  obtain ⟨D, -, -, hD, -⟩ := SmoothVectorEstimates.jet sm'
  rw [hD]
  obtain ⟨y, x, e⟩ := u.S.span Z.1 Z.2
  have dX : ∀ a, u.plucker₂ a = w → D (u.S.X a).1 = 0 := fun a ha => by
    rw [← hD]
    have c : ∀ t, π.ρ (u.S.ex (u.S.X a) t) v = v := fun t =>
      hK _ (u.S.exK a t) fun p hp => ex_one u _ t (u.plX a p (by rw [ha]; exact hp))
    show deriv _ 0 = 0
    simp only [c]
    exact deriv_const _ _
  have dY : ∀ j, u.pl j = w → D (u.S.Y j).1 = 0 := fun j hj => by rw [← hD]; exact hY j hj
  set T : CP E → Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℂ := ∑ j ∈ Finset.univ.filter (fun j => u.pl j ≠ w), y j • (u.S.Y j).1 +
    ∑ a ∈ Finset.univ.filter (fun a => u.plucker₂ a ≠ w), x a • (u.S.X a).1 with hT
  have hT0 : T = 0 := by
    refine funext fun p => ?_
    simp only [hT, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply]
    by_cases hp : p = w
    · subst hp
      rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro a ha
        rw [u.plX a p (fun c => (Finset.mem_filter.1 ha).2 c.symm), smul_zero]
      · intro j hj
        rw [u.plY j p (fun c => (Finset.mem_filter.1 hj).2 c.symm), smul_zero]
    · have e' := congrFun e p
      rw [hZ p hp] at e'
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply] at e'
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => u.pl j = w), ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => u.plucker₂ a = w),
        Finset.sum_eq_zero (s := Finset.univ.filter fun j => u.pl j = w), Finset.sum_eq_zero (s := Finset.univ.filter fun a => u.plucker₂ a = w),
        zero_add, zero_add] at e'
      · exact e'.symm
      · intro a ha
        rw [u.plX a p (by rw [(Finset.mem_filter.1 ha).2]; exact hp), smul_zero]
      · intro j hj
        rw [u.plY j p (by rw [(Finset.mem_filter.1 hj).2]; exact hp), smul_zero]
  have e2 : Z.1 = ∑ j ∈ Finset.univ.filter (fun j => u.pl j = w), y j • (u.S.Y j).1 +
      ∑ a ∈ Finset.univ.filter (fun a => u.plucker₂ a = w), x a • (u.S.X a).1 + T := by
    rw [hT, e, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => u.pl j = w), ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => u.plucker₂ a = w)]
    simp only [ne_eq]
    abel
  rw [e2, hT0, add_zero, map_add, map_sum, map_sum]
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro a ha
    rw [map_smul, dX a (Finset.mem_filter.1 ha).2, smul_zero]
  · intro j hj
    rw [map_smul, dY j (Finset.mem_filter.1 hj).2, smul_zero]
set_option maxHeartbeats 1000000 in
theorem ex_fix (Z : u.S.g) (hZ : ∀ p, p ≠ w → Z.1 p = 0) (t : ℝ) : π.ρ (u.S.ex Z t) v = v := by
  have sm' : v ∈ SmoothVectorEstimates.SmoothVectors₄ u.S π := sm
  have z := DL_eq_zero_of_supported_at_place u w sm hY hK Z hZ
  have d : ∀ s, HasDerivAt (fun t => π.ρ (u.S.ex Z t) v) 0 s := fun s => by
    have h1 := SmoothVectorEstimates.hD sm' Z (u.S.ex Z s)
    rw [z, map_zero] at h1
    have h1' : HasDerivAt (fun t => π.ρ (u.S.ex Z s * u.S.ex Z t) v) 0 (s - s) := by rw [sub_self]; exact h1
    have h2 := HasDerivAt.comp_sub_const s s h1'
    refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show π.ρ (u.S.ex Z t) v = π.ρ (u.S.ex Z s * u.S.ex Z (t - s)) v
    rw [← u.S.toLG.ex_add, add_sub_cancel]
  have c : π.ρ (u.S.ex Z t) v = π.ρ (u.S.ex Z 0) v :=
    is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  rw [c, u.S.toLG.ex_zero]
  simp
theorem st_fix (x : LocallySymmetricDeRham.GiTwo E) : π.ρ (prW w x) v = v := by
  have hx := u.S.genG x
  refine Subgroup.closure_induction (p := fun x _ => π.ρ (prW w x) v = v) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨Z, t, rfl⟩
    obtain ⟨Z', h1, h2⟩ := exists_placeProjection_exp_eq_exp u w Z t
    rw [h2]
    exact ex_fix u w sm hY hK Z' h1 t
  · simp
  · intro a b _ _ ha hb
    rw [map_mul, map_mul]
    show π.ρ _ (π.ρ _ v) = v
    rw [hb, ha]
  · intro a _ ha
    rw [map_inv, map_inv]
    nth_rewrite 1 [← ha]
    simp
theorem st_fix' (x : LocallySymmetricDeRham.GiTwo E) (hx : ∀ p : (UnitaryTraceFormula.A0 E 1).I, p ≠ w → x p = 1) : π.ρ x v = v := by
  have : prW w x = x := funext fun p => by
    show (if p = w then _ else _) = _
    by_cases h : p = w
    · rw [if_pos h, h]
    · rw [if_neg h, hx p h]
  rw [← this]
  exact st_fix u w sm hY hK x
end LocallySymmetricDeRham.ExpStabiliserFixed
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator Kronecker
open NumberField MeasureTheory Filter
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula Matrix
open AutomorphicRepresentationsGL (CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.CochainDegreeLowerBound
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (LocallySymmetricDeRham.GiTwo E)] [LG (LocallySymmetricDeRham.GLTwoFiniteAdelic E)]
theorem hu (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) (x : LocallySymmetricDeRham.GiTwo E) (p : CP E) : IsUnit (u.S.r x p) := by
  rw [u.r]; exact (x p).isUnit
theorem hb (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) (w : CP E) : ∀ k ∈ u.S.K, ∀ i j, (i ∈ Finset.univ.filter (fun j => u.pl j = w) ∧ j ∉ Finset.univ.filter (fun j => u.pl j = w) ∨
    i ∉ Finset.univ.filter (fun j => u.pl j = w) ∧ j ∈ Finset.univ.filter (fun j => u.pl j = w)) → u.S.adp k i j = 0 := fun k hk i j h => by
  refine LocallySymmetricDeRham.ExteriorAdjointBlocks.adp_eq_zero_of_place_ne u.lie.nrm u.pl u.plY (hu u) hk ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a]; exact fun c => b c.symm
  · rw [b]; exact a
set_option maxHeartbeats 1000000 in
theorem low (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) {h} (hr : LocallySymmetricDeRham.HarmonicRepresentative (S := u.S) u.d.g u.i h) {Z} (hZ : u.d.g.π.IrrSub Z) {y} (y0 : y ≠ 0) (hy : ∀ p, u.i y p ∈ Z)
    {P : Finset u.ι} (hP : u.i y (P, default) ≠ 0) : Fintype.card (CP E) ≤ P.card := by
  by_contra hc
  push Not at hc
  obtain ⟨w, hw⟩ : ∃ w, w ∉ P.image u.pl := by
    by_contra c
    push Not at c
    have : (P.image u.pl) = Finset.univ := Finset.eq_univ_of_forall c
    have h2 := Finset.card_image_le (s := P) (f := u.pl)
    rw [this, Finset.card_univ] at h2
    omega
  have hD : Disjoint P (Finset.univ.filter (fun j => u.pl j = w)) := Finset.disjoint_left.2 fun j hj hm =>
    hw (Finset.mem_image.2 ⟨j, hj, (Finset.mem_filter.1 hm).2⟩)
  have sm := (((u.harm.range _).1 ⟨y, rfl⟩).2 (P, default)).2.1
  have fix := LocallySymmetricDeRham.ExpStabiliserFixed.st_fix' u w sm
    (fun j hj => LocallySymmetricDeRham.CochainCompactFixed.deriv_component_eq_zero_of_disjoint u.harm u.w1 _ (hb u w) hZ y0 hy hD (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩) default)
    (fun k hk h1 => LocallySymmetricDeRham.CochainCompactFixed.k_fix u.harm u.w1 _ (hb u w) hk (fun i j hj => LocallySymmetricDeRham.ExteriorAdjointBlocks.adp_eq_one_apply_off_place u.lie.nrm u.pl u.plY (hu u) hk h1
      (fun c => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, c⟩)) i) y hD default)
  obtain ⟨φ, e1, e2⟩ := hr.rep y P
  exact hP (LocallySymmetricDeRham.FixedFunctionVanishing.zero_vec u.d w ⟨φ, e1⟩ fix)
end LocallySymmetricDeRham.CochainDegreeLowerBound
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator Kronecker InnerProductSpace
open NumberField MeasureTheory Filter
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula Matrix
open AutomorphicRepresentationsGL (CP)
open LocallySymmetricDeRham.CommutingWedgeOperators (ac)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.DegreeZeroCochains
section gen
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] [Unique δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
theorem ex_part (h : IsHarm g w s₀ M i I) {y : M.Y} (y0 : y ≠ 0) : ∃ Z, g.π.IrrSub Z ∧ ∃ (_ : Z.HasOrthogonalProjection) (e : Module.End ℂ M.Y),
    (∀ y p, i (e y) p = Z.starProjection (i y p)) ∧ e y ≠ 0 := by
  by_contra hc
  let N : Submodule ℂ M.Y :=
    { carrier := {x | ∀ p q, ⟪i x p, i y q⟫_ℂ = 0}
      add_mem' := fun {a b} ha hb p q => by simp [inner_add_left, ha p q, hb p q]
      zero_mem' := fun p q => by simp
      smul_mem' := fun c a ha p q => by simp [inner_smul_left, ha p q] }
  have hN : (⊤ : Submodule ℂ M.Y) ≤ N := by
    rw [← h.span]
    refine iSup₂_le fun Z hZ x hx p q => ?_
    have hx' := (FlathDecompositionLemmas.mem_part g).1 hx
    by_cases x0 : x = 0
    · simp [x0]
    obtain ⟨o, e, ie, -⟩ := HarmonicDataCorrespondence.exists_projection_harmonicCochains h hZ ⟨x, x0, hx'⟩
    have e0 : e y = 0 := by
      by_contra c
      exact hc ⟨Z, hZ, o, e, ie, c⟩
    have z : Z.starProjection (i y q) = 0 := by
      rw [← ie, e0, map_zero]; rfl
    have := (Submodule.starProjection_apply_eq_zero_iff _).1 z
    exact (Submodule.mem_orthogonal _ _).1 this _ (hx' p)
  have hy : y ∈ N := hN Submodule.mem_top
  exact y0 (h.inj (funext fun q => by simpa using hy q q))
theorem lin_zero {h : M.Y →ₗ[ℂ] LocallySymmetricDeRham.Frm G Gf ι} (hr : LocallySymmetricDeRham.HarmonicRepresentative (S := S) g i h) (y : M.Y) (a : Finset ι → ℂ)
    (ha : ∀ x, ∑ Q, a Q * h y x Q = 0) : ∑ Q, a Q • i y (Q, default) = 0 := by
  choose φ e1 e2 using fun Q => hr.rep y Q
  have z : ∑ Q, a Q • φ Q = 0 := Subtype.ext (funext fun x => by
    have := ha (g.e x)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e2]
    exact this)
  have := congrArg (EisensteinContinuation.N.jH (cuspidalL2Space_closed_invariant g.hD)) z
  simpa only [map_sum, map_smul, map_zero, e1] using this
theorem deg_zero {h : M.Y →ₗ[ℂ] LocallySymmetricDeRham.Frm G Gf ι} (hr : LocallySymmetricDeRham.HarmonicRepresentative (S := S) g i h) (y : M.Y) {k} (hd : LocallySymmetricDeRham.HasDegree₂ k (h y)) {P : Finset ι} (hP : P.card ≠ k) :
    i y (P, default) = 0 := by
  have := lin_zero hr y (fun Q => if Q = P then 1 else 0) (fun x => by simp [hd x P hP])
  simpa using this
theorem mat_co {π : UnitaryContinuousRep G} (w1 : ∀ x, w.W x = 1) (Mt : Matrix (Finset ι) (Finset ι) ℝ)
    (hM : ∀ k ∈ S.K, Lam (S.adp k) * Mt = Mt * Lam (S.adp k)) {c} (hc : c ∈ w.RelativeLieCochains π) :
    (fun p : Finset ι × δ => ac Mt (fun Q => c (Q, default)) p.1) ∈ w.RelativeLieCochains π := by
  refine LocallySymmetricDeRham.CochainCompactFixed.co_of fun k hk p => ?_
  obtain ⟨P, d⟩ := p
  have hL : ac (Lam (S.adp k)) (fun Q => π.ρ k (c (Q, default))) = fun Q => c (Q, default) := funext fun Q => by
    have e := LocallySymmetricDeRham.CochainCompactFixed.co_eq hc hk (Q, default)
    simp only [Fintype.sum_prod_type, LocallySymmetricDeRham.CochainCompactFixed.kron w1, Finset.univ_unique, Finset.sum_singleton] at e
    exact e
  have e1 : (fun Q => π.ρ k (ac Mt (fun Q => c (Q, default)) Q)) = ac Mt (fun Q => π.ρ k (c (Q, default))) := funext fun Q => by
    simp only [ac, map_sum, map_smul]
  have e2 := congrFun (LocallySymmetricDeRham.CommutingWedgeOperators.ac_mul (Lam (S.adp k)) Mt (fun Q => π.ρ k (c (Q, default)))) P
  rw [hM k hk, LocallySymmetricDeRham.CommutingWedgeOperators.ac_mul, hL, ← e1] at e2
  simp only [Fintype.sum_prod_type, LocallySymmetricDeRham.CochainCompactFixed.kron w1, Finset.univ_unique, Finset.sum_singleton]
  exact e2.symm
end gen
end LocallySymmetricDeRham.DegreeZeroCochains
end
end
section
open scoped NumberField Matrix Topology Classical Matrix.Norms.Operator Kronecker InnerProductSpace
open NumberField MeasureTheory Filter
open UnitaryBaseChange LocalHarmonicAnalysis SimpleTraceFormula Matrix
open AutomorphicRepresentationsGL (CP)
open LocallySymmetricDeRham.CommutingWedgeOperators (ac)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham.CohomologyDegreeRange
theorem contr_at {ι : Type} [Fintype ι] [LinearOrder ι] (v : ι → ℝ) (P Q : Finset ι) : LocallySymmetricDeRham.contr v P Q = ((UnitaryBaseChange.EulerPoincareKernelHomotopy.io v P Q : ℝ) : ℂ) := by
  have e : ∀ i : ι, eps ℂ i = (eps ℝ i).map Complex.ofReal := fun i => (UnitaryBaseChange.eps_map Complex.ofRealHom i).symm
  simp only [LocallySymmetricDeRham.contr, UnitaryBaseChange.EulerPoincareKernelHomotopy.io, Matrix.sum_apply, Matrix.smul_apply, e, Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
section abs
variable {G A ι κ Gf δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] [Fintype δ] [DecidableEq δ] [Unique δ] {g : Glob G Gf}
  {S : Sym G A ι κ} {w : S.CoefficientSystem δ} {s₀ : G} {M : AutomorphicComparison.Rp Gf} {i : M.Y →ₗ[ℂ] (Finset ι × δ → g.π.E)} {I : Module.End ℂ M.Y}
theorem gen (hh : IsHarm g w s₀ M i I) (w1 : ∀ x, w.W x = 1) {h : M.Y →ₗ[ℂ] LocallySymmetricDeRham.Frm G Gf ι} (hr : LocallySymmetricDeRham.HarmonicRepresentative (S := S) g i h) {D : ℕ}
    (lowP : ∀ Z, g.π.IrrSub Z → ∀ y, y ≠ 0 → (∀ p, i y p ∈ Z) → ∀ P : Finset ι, i y (P, default) ≠ 0 → D ≤ P.card)
    {r : ℕ} (z : Fin r → ι → ℝ) (orth : ∀ i j, z i ⬝ᵥ z j = if i = j then 1 else 0) {st : Matrix (Finset ι) (Finset ι) ℝ}
    (s1 : stᵀ * st = 1) (s2 : ∀ P Q, st P Q ≠ 0 → P = Qᶜ)
    (hM : ∀ k ∈ S.K, Lam (S.adp k) * LocallySymmetricDeRham.CommutingWedgeOperators.MM z st = LocallySymmetricDeRham.CommutingWedgeOperators.MM z st * Lam (S.adp k)) {y : M.Y} {k : ℕ} (y0 : y ≠ 0)
    (hd : LocallySymmetricDeRham.HasDegree₂ k (h y)) (hb : ∀ j x, LocallySymmetricDeRham.contr (z j) *ᵥ h y x = 0) : D ≤ k ∧ D + (k + r) ≤ Fintype.card ι := by
  obtain ⟨Z, hZ, o, e, ie, ey⟩ := LocallySymmetricDeRham.DegreeZeroCochains.ex_part hh y0
  have hmem : ∀ p, i (e y) p ∈ Z := fun p => by rw [ie]; exact Submodule.starProjection_apply_mem _ _
  have hdg : ∀ Q : Finset ι, Q.card ≠ k → i (e y) (Q, default) = 0 := fun Q hQ => by
    rw [ie, LocallySymmetricDeRham.DegreeZeroCochains.deg_zero hr y hd hQ, map_zero]
  obtain ⟨p, hp⟩ : ∃ p, i (e y) p ≠ 0 := by
    by_contra c
    exact ey (hh.inj ((funext fun p => not_not.1 fun h => c ⟨p, h⟩).trans (map_zero _).symm))
  obtain ⟨P, d⟩ := p
  obtain rfl : d = default := Subsingleton.elim _ _
  have hk : P.card = k := by
    by_contra c
    exact hp (hdg P c)
  have lowk := lowP Z hZ _ ey hmem P hp
  refine ⟨hk ▸ lowk, ?_⟩
  set c : Finset ι → g.π.E := fun Q => i (e y) (Q, default) with hc
  have c0 : c ≠ 0 := fun z => hp (congrFun z P)
  have hcz : ∀ j, ac (UnitaryBaseChange.EulerPoincareKernelHomotopy.io (z j)) c = 0 := fun j => funext fun Q => by
    have zz := LocallySymmetricDeRham.DegreeZeroCochains.lin_zero hr y (fun R => ((UnitaryBaseChange.EulerPoincareKernelHomotopy.io (z j) Q R : ℝ) : ℂ)) (fun x => by
      have := congrFun (hb j x) Q
      simpa only [mulVec, dotProduct, contr_at, Pi.zero_apply] using this)
    have z2 := congrArg Z.starProjection zz
    simp only [map_sum, map_smul, map_zero] at z2
    simp only [ac, hc, ie]
    exact z2
  obtain ⟨n1, n2⟩ := LocallySymmetricDeRham.CommutingWedgeOperators.ac_MM_ne_zero_and_degree z orth s1 s2 c0 hdg hcz
  have hco := LocallySymmetricDeRham.DegreeZeroCochains.mat_co w1 _ hM (FlathDecompositionLemmas.h_co hh (e y))
  have hcl := hh.closed Z hZ ⟨e y, ey, hmem⟩ _ hco fun p => ⟨Submodule.sum_mem _ fun Q _ => Submodule.smul_mem _ _ (hmem _),
    Submodule.sum_mem _ fun Q _ => Submodule.smul_mem _ _ (((hh.range _).1 ⟨e y, rfl⟩).2 _).1⟩
  obtain ⟨y2, e2⟩ := hcl.1
  obtain ⟨P2, h2⟩ := Function.ne_iff.1 n1
  have hy2 : i y2 (P2, default) ≠ 0 := by rw [e2]; exact h2
  have y20 : y2 ≠ 0 := fun z => hy2 (by rw [z, map_zero]; rfl)
  have hm2 : ∀ p, i y2 p ∈ Z := fun p => by
    rw [e2]
    exact Submodule.sum_mem _ fun Q _ => Submodule.smul_mem _ _ (hmem _)
  have low2 := lowP Z hZ _ y20 hm2 P2 hy2
  have deg2 : P2.card + (k + r) = Fintype.card ι := by
    by_contra c
    exact h2 (n2 P2 c)
  omega
end abs
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (LocallySymmetricDeRham.GiTwo E)] [LG (LocallySymmetricDeRham.GLTwoFiniteAdelic E)]
theorem comm_Z (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) {k : LocallySymmetricDeRham.GiTwo E} (j : Fin (Fintype.card (CP E))) : (u.z.Z j).1 * u.S.r k = u.S.r k * (u.z.Z j).1 := by
  have d := u.S.toLG.ex_d (u.z.Z j) 0
  rw [u.S.toLG.ex_zero, map_one, one_mul] at d
  have d1 := d.mul_const (u.S.r k)
  have d2 := d.const_mul (u.S.r k)
  refine d1.unique (d2.congr_of_eventuallyEq (.of_forall fun t => ?_))
  show u.S.r (u.S.ex (u.z.Z j) t) * u.S.r k = u.S.r k * u.S.r (u.S.ex (u.z.Z j) t)
  rw [← map_mul, ← map_mul, u.z.comm]
theorem r_mul_vecY (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) {k : LocallySymmetricDeRham.GiTwo E} (hk : k ∈ u.S.K) (y : u.ι → ℝ) :
    u.S.r k * LocallySymmetricDeRham.noncompactCombination u.S y = LocallySymmetricDeRham.noncompactCombination u.S (u.S.adp k *ᵥ y) * u.S.r k := by
  simp only [LocallySymmetricDeRham.noncompactCombination, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, u.S.adjointNoncompactEq k hk, mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
theorem adp_mulVec_z_eq_self (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) {k : LocallySymmetricDeRham.GiTwo E} (hk : k ∈ u.S.K) (j) : u.S.adp k *ᵥ u.z.z j = u.z.z j := by
  have e := r_mul_vecY u hk (u.z.z j)
  rw [← u.z.hZ, ← comm_Z] at e
  have e2 : LocallySymmetricDeRham.noncompactCombination u.S (u.S.adp k *ᵥ u.z.z j - u.z.z j) = 0 := by
    have := congrArg (· * u.S.r k⁻¹) e
    simp only [mul_assoc, u.S.toLG.rr', mul_one] at this
    have s : ∀ a b : u.ι → ℝ, LocallySymmetricDeRham.noncompactCombination u.S (a - b) = LocallySymmetricDeRham.noncompactCombination u.S a - LocallySymmetricDeRham.noncompactCombination u.S b := fun a b => by
      simp only [LocallySymmetricDeRham.noncompactCombination, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
    rw [s, ← this, u.z.hZ, sub_self]
  exact sub_eq_zero.1 (LocallySymmetricDeRham.ExteriorAdjointBlocks.li u.lie.nrm e2)
theorem rng : LocallySymmetricDeRham.DegreeRangeGLTwo := by
  intro hEP hStar hCalc hH E _ _ _ _ u h hr y k y0 hd hb
  obtain ⟨st, s1, s2, s3, -⟩ := hStar u.ι
  have hM : ∀ k ∈ u.S.K, Lam (u.S.adp k) * LocallySymmetricDeRham.CommutingWedgeOperators.MM u.z.z st = LocallySymmetricDeRham.CommutingWedgeOperators.MM u.z.z st * Lam (u.S.adp k) := fun k hk =>
    LocallySymmetricDeRham.CommutingWedgeOperators.Lam_mul_MM_comm u.z.z _ (adp_mulVec_z_eq_self u hk) (s3 _ (u.S.adjointP_orthogonal k hk) (u.S.det_adp_eq_one hk))
  obtain ⟨a, b⟩ := gen u.harm u.w1 hr (fun Z hZ y y0 hy P hP => LocallySymmetricDeRham.CochainDegreeLowerBound.low u hr hZ y0 hy hP) u.z.z u.z.orth s1 s2 hM y0 hd (fun j x => (hb j x).1)
  have dm := u.dim
  exact ⟨a, by omega⟩
end LocallySymmetricDeRham.CohomologyDegreeRange
end
end
section
namespace LocallySymmetricDeRham
theorem rng2_holds : DegreeRangeGLTwo := CohomologyDegreeRange.rng
theorem weightStatementGL2_holds : WeightStatementGL2 := HeckeWeightCentralChar.wt2
end LocallySymmetricDeRham
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator NumberField
open NumberField
open AutomorphicRepresentationsGL (Cusp CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis SimpleTraceFormula
section gen
variable {H : Type} [Group H] [TopologicalSpace H] {π : UnitaryContinuousRep H} {Z : Submodule ℂ π.E}
theorem fix_all (hZ : π.IrrSub Z) (F : Set H) (hF : ∀ x ∈ F, ∀ h, ∃ x' ∈ F, x * h = h * x') {v} (hv : v ∈ Z) (v0 : v ≠ 0)
    (fix : ∀ x ∈ F, π.ρ x v = v) : ∀ z ∈ Z, ∀ x ∈ F, π.ρ x z = z := by
  let N : Submodule ℂ π.E :=
    { carrier := {z | z ∈ Z ∧ ∀ x ∈ F, π.ρ x z = z}
      zero_mem' := ⟨zero_mem _, fun _ _ => map_zero _⟩
      add_mem' := fun a b => ⟨add_mem a.1 b.1, fun x h => by rw [map_add, a.2 x h, b.2 x h]⟩
      smul_mem' := fun c _ a => ⟨Submodule.smul_mem _ c a.1, fun x h => by rw [map_smul, a.2 x h]⟩ }
  have cl : IsClosed (N : Set π.E) := by
    have : (N : Set π.E) = (Z : Set π.E) ∩ ⋂ x ∈ F, {z | π.ρ x z = z} := by
      ext z
      simp [N]
    rw [this]
    exact hZ.1.1.inter (isClosed_biInter fun x _ => isClosed_eq (π.ρ x).continuous continuous_id)
  have ci : π.IsClosedInvariant N := ⟨cl, fun h z hz => ⟨hZ.1.2 h z hz.1, fun x hx => by
    obtain ⟨x', h', e⟩ := hF x hx h
    rw [← π.mul, e, π.mul, hz.2 _ h']⟩⟩
  rcases hZ.2.2 N (fun z hz => hz.1) ci with e | e
  · have : v ∈ N := ⟨hv, fix⟩
    rw [e] at this
    exact (v0 ((Submodule.mem_bot ℂ).1 this)).elim
  · intro z hz
    have : z ∈ N := by rw [e]; exact hz
    exact this.2
end gen
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (LocallySymmetricDeRham.GiTwo E)] [LG (LocallySymmetricDeRham.GLTwoFiniteAdelic E)] (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E)
def IsSupportedAtComplexPlace (w : CP E) (x : LocallySymmetricDeRham.GiTwo E) : Prop := ∀ p : (UnitaryTraceFormula.A0 E 1).I, p ≠ w → x p = 1
theorem GW_conjugate {w : CP E} {x : LocallySymmetricDeRham.GiTwo E} (h : IsSupportedAtComplexPlace w x) (y : LocallySymmetricDeRham.GiTwo E) : IsSupportedAtComplexPlace w (y⁻¹ * x * y) := fun p hp => by
  show (y p)⁻¹ * x p * y p = 1
  rw [h p hp, mul_one, inv_mul_cancel]
theorem fwd_ne {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] {Γ : Subgroup H} [Countable Γ] {μ : Measure H}
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H} {𝒩 : Set (Subgroup H)} {σ : Submodule ℂ (H → ℂ)}
    (hσ : SymplecticTransfer.ClosedInv Γ 𝒩 μ D σ) (σ' : Submodule ℂ (H → ℂ)) (h : fwd hσ σ' ≠ ⊥) : ∃ φ : σ, φ.1 ∈ σ' ∧ EisensteinContinuation.N.jH hσ φ ≠ 0 := by
  by_contra! c
  apply h
  have : ((σ'.comap σ.subtype).map (EisensteinContinuation.N.jH hσ)) = ⊥ := eq_bot_iff.2 (by
    rintro _ ⟨φ, hφ, rfl⟩
    exact (Submodule.mem_bot ℂ).2 (c φ hφ))
  rw [fwd, this]
  exact eq_bot_iff.2 (Submodule.topologicalClosure_minimal _ le_rfl (by simpa using isClosed_singleton))
theorem eq_zero_of_fixed_by_complexPlace (Pi : Cusp E (Fin (1 + 1))) (hZ : u.d.g.π.IrrSub (u.d.Zs Pi)) (w : CP E) {v} (hv : v ∈ u.d.Zs Pi)
    (fix : ∀ x, IsSupportedAtComplexPlace w x → u.d.g.π.ρ (u.d.g.j1 x) v = v) : v = 0 := by
  by_contra v0
  have al := fix_all hZ (u.d.g.j1 '' {x | IsSupportedAtComplexPlace w x}) (by
    rintro _ ⟨x, hx, rfl⟩ h
    exact ⟨_, ⟨_, GW_conjugate hx _, rfl⟩, FixedFunctionVanishing.j1_conj _ _ _⟩) hv v0 (by
    rintro _ ⟨x, hx, rfl⟩
    exact fix x hx)
  obtain ⟨φ, hφ, y0⟩ := fwd_ne (cuspidalL2Space_closed_invariant (u.d.hD u.d.μ)) Pi.1 hZ.2.1
  exact y0 (FixedFunctionVanishing.zero_vec u.d w ⟨φ, rfl⟩ fun x hx =>
    al _ (Submodule.le_topologicalClosure _ ⟨φ, hφ, rfl⟩) _ ⟨x, hx, rfl⟩)
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis SimpleTraceFormula
section tens
variable {I : Type} [Fintype I] [DecidableEq I]
def t2 (Z Z' : I → M2) : ℝ := ∑ i, (Z i * Z' i).trace.re
theorem t2_add (Z Z' Z'' : I → M2) : t2 (Z + Z') Z'' = t2 Z Z'' + t2 Z' Z'' := by
  simp [t2, add_mul, Matrix.trace_add, Finset.sum_add_distrib]
theorem t2_comm (Z Z' : I → M2) : t2 Z Z' = t2 Z' Z := by
  simp only [t2, Matrix.trace_mul_comm (Z _)]
theorem traceForm_single_left (w : I) (H : M2) (Z : I → M2) : t2 (sg w H) Z = (H * Z w).trace.re := by
  simp only [t2, sg]
  rw [Finset.sum_eq_single w (fun b _ h => by simp [h]) (by simp)]
  simp
theorem herm_real {H Y : M2} (hH : Hᴴ = H) (hY : Yᴴ = Y) : (((H * Y).trace.re : ℝ) : ℂ) = (H * Y).trace := by
  have e : conj (H * Y).trace = (H * Y).trace := by
    have := Matrix.trace_conjTranspose (H * Y)
    rw [conjTranspose_mul, hH, hY, Matrix.trace_mul_comm] at this
    exact this.symm
  exact Complex.conj_eq_iff_re.1 e
end tens
section lie
variable {G I ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Fintype I] [DecidableEq I]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G (I → M2) ι κ} (hg : S.g = ⊤) (lie : LocallySymmetricDeRham.MatrixLieAlgebraData (I := I) S)
  {pl : ι → I} (plY : ∀ j i, i ≠ pl j → (S.Y j).1 i = 0)
include lie
theorem herm_v (y : ι → ℝ) (i : I) : (LocallySymmetricDeRham.noncompactCombination S y i)ᴴ = LocallySymmetricDeRham.noncompactCombination S y i := ((lie.herm _).1 ⟨y, rfl⟩).2 i
theorem herm_Y (j : ι) (i : I) : ((S.Y j).1 i)ᴴ = (S.Y j).1 i := by
  have := herm_v lie (Pi.single j 1) i
  have e : LocallySymmetricDeRham.noncompactCombination S (Pi.single j 1) = (S.Y j).1 := by
    simp [LocallySymmetricDeRham.noncompactCombination, Pi.single_apply]
  rwa [e] at this
theorem coord : ∃ c : ℝ, 0 < c ∧ ∀ (y : ι → ℝ) j, y j = c * t2 (LocallySymmetricDeRham.noncompactCombination S y) (S.Y j).1 := by
  obtain ⟨c, c0, hc⟩ := lie.nrm
  have q : ∀ y, y ⬝ᵥ y = c * t2 (LocallySymmetricDeRham.noncompactCombination S y) (LocallySymmetricDeRham.noncompactCombination S y) := fun y => by
    rw [hc y, t2]
    simp only [herm_v lie]
  have add : ∀ y y' : ι → ℝ, LocallySymmetricDeRham.noncompactCombination S (y + y') = LocallySymmetricDeRham.noncompactCombination S y + LocallySymmetricDeRham.noncompactCombination S y' := fun y y' => by
    simp [LocallySymmetricDeRham.noncompactCombination, add_smul, Finset.sum_add_distrib]
  have pol : ∀ y y', y ⬝ᵥ y' = c * t2 (LocallySymmetricDeRham.noncompactCombination S y) (LocallySymmetricDeRham.noncompactCombination S y') := fun y y' => by
    have a := q (y + y')
    rw [add, t2_add, t2_comm (LocallySymmetricDeRham.noncompactCombination S y), t2_comm (LocallySymmetricDeRham.noncompactCombination S y'), t2_add, t2_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_comm y' y, t2_comm (LocallySymmetricDeRham.noncompactCombination S y') (LocallySymmetricDeRham.noncompactCombination S y)] at a
    linear_combination (1 / 2) * a - (1 / 2) * q y - (1 / 2) * q y'
  refine ⟨c, c0, fun y j => ?_⟩
  have := pol y (Pi.single j 1)
  have e : LocallySymmetricDeRham.noncompactCombination S (Pi.single j 1) = (S.Y j).1 := by
    simp [LocallySymmetricDeRham.noncompactCombination, Pi.single_apply]
  rw [e] at this
  simpa using this
include hg plY
theorem herm_sum {w : I} (c : ℝ) (hc : ∀ (y : ι → ℝ) j, y j = c * t2 (LocallySymmetricDeRham.noncompactCombination S y) (S.Y j).1) {H : M2} (hH : Hᴴ = H) :
    H = ∑ j ∈ Finset.univ.filter (pl · = w), ((c : ℂ) * (H * (S.Y j).1 w).trace) • (S.Y j).1 w := by
  have m : sg w H ∈ Set.range (LocallySymmetricDeRham.noncompactCombination S) := (lie.herm _).2 ⟨by rw [hg]; trivial, fun i => by
    by_cases e : i = w <;> simp [sg, e, hH]⟩
  obtain ⟨y, hy⟩ := m
  have a : H = LocallySymmetricDeRham.noncompactCombination S y w := by rw [hy]; simp [sg]
  rw [ExteriorAdjointBlocks.vecY_apply₂] at a
  rw [Finset.sum_filter]
  nth_rw 1 [a]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases e : pl j = w
  · rw [if_pos e, hc y j, hy, traceForm_single_left, ← Complex.coe_smul]
    congr 1
    push_cast
    rw [herm_real hH (herm_Y lie j w)]
  · rw [if_neg e, plY j w (fun h => e h.symm), smul_zero]
theorem all_sum {w : I} (c : ℝ) (hc : ∀ (y : ι → ℝ) j, y j = c * t2 (LocallySymmetricDeRham.noncompactCombination S y) (S.Y j).1) (Z : M2) :
    Z = ∑ j ∈ Finset.univ.filter (pl · = w), ((c : ℂ) * (Z * (S.Y j).1 w).trace) • (S.Y j).1 w := by
  have h1 := herm_sum hg lie plY (w := w) c hc (hm1_s Z)
  have h2 := herm_sum hg lie plY (w := w) c hc (hm2_s Z)
  conv_lhs => rw [hm_eq Z, h1, h2]
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_rhs => rw [hm_eq Z]
  rw [add_mul, Matrix.trace_add, smul_mul_assoc, Matrix.trace_smul, mul_add, add_smul, smul_smul]
  congr 2
  simp only [smul_eq_mul]
  ring
end lie
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis SimpleTraceFormula
theorem tr_single (a b : Fin (1 + 1)) (M : M2) : (Matrix.single b a (1 : ℂ) * M).trace = M a b := by
  simp [Matrix.trace, Matrix.single_mul_apply_same, Matrix.mul_apply, Matrix.single_apply, s2a]
  fin_cases a <;> fin_cases b <;> simp
variable {G I ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Fintype I] [DecidableEq I]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G (I → M2) ι κ} (hg : S.g = ⊤) (lie : LocallySymmetricDeRham.MatrixLieAlgebraData (I := I) S)
  {pl : ι → I} (plY : ∀ j i, i ≠ pl j → (S.Y j).1 i = 0) {plucker₂ : κ → I} (plX : ∀ j i, i ≠ plucker₂ j → (S.X j).1 i = 0)
  {π : UnitaryContinuousRep G} (gl : ∀ w, GelfandInvariantsVanish (SmoothVectorActionAtPlace S hg π w))
include hg lie plY in
theorem sum_Y_mul_Y_eq_inv_mul_ite (w : I) (a b e d) (c : ℝ) (c0 : 0 < c) (hc : ∀ (y : ι → ℝ) j, y j = c * t2 (LocallySymmetricDeRham.noncompactCombination S y) (S.Y j).1) :
    ∑ j ∈ Finset.univ.filter (pl · = w), (S.Y j).1 (pl j) a b * (S.Y j).1 (pl j) e d = (c : ℂ)⁻¹ * if a = d ∧ b = e then 1 else 0 := by
  have h := congrFun (congrFun (all_sum hg lie plY (w := w) c hc (Matrix.single b a 1)) e) d
  simp only [tr_single, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply] at h
  have c1 : (c : ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  have e1 : ∑ j ∈ Finset.univ.filter (pl · = w), (S.Y j).1 (pl j) a b * (S.Y j).1 (pl j) e d =
      (c : ℂ)⁻¹ * ∑ j ∈ Finset.univ.filter (pl · = w), (c : ℂ) * (S.Y j).1 w a b * (S.Y j).1 w e d := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
    field_simp
  rw [e1, ← h]
  congr 1
  by_cases p : a = d <;> by_cases q : b = e <;> simp [p, q, eq_comm]
def placeData : PlacewiseSL2Data ι I (SmoothVectors₄ S π) where
  pl := pl
  T := TT S hg π gl
  y j := (S.Y j).1 (pl j)
  κ := ((Classical.choose (coord lie) : ℝ) : ℂ)⁻¹
  κ0 := inv_ne_zero (by exact_mod_cast (Classical.choose_spec (coord lie)).1.ne')
  ten w a b c d := sum_Y_mul_Y_eq_inv_mul_ite hg lie plY w a b c d _ (Classical.choose_spec (coord lie)).1 (Classical.choose_spec (coord lie)).2
  com w w' h := ops_subset_cen_of_ne S hg π gl h
include plY in
theorem Y_eq_placeLieElement (j : ι) : S.Y j = pg S hg (pl j) ((S.Y j).1 (pl j)) := Subtype.ext (funext fun i => by
  show _ = sg (pl j) _ i
  by_cases e : i = pl j
  · subst e; simp [sg]
  · simp [sg, e, plY j i e])
include plX in
theorem X_eq_placeLieElement (j : κ) : S.X j = pg S hg (plucker₂ j) ((S.X j).1 (plucker₂ j)) := Subtype.ext (funext fun i => by
  show _ = sg (plucker₂ j) _ i
  by_cases e : i = plucker₂ j
  · subst e; simp [sg]
  · simp [sg, e, plX j i e])
include lie plY in
theorem Po_Y_eq_D (j : ι) : (TT S hg π gl (pl j)).NoncompactPartAction ((S.Y j).1 (pl j)) = D S π (S.Y j) := by
  rw [← eq_Po_of_hermitian _ (herm_Y lie j (pl j)), Dw_apply_eq_D_pg, ← Y_eq_placeLieElement hg plY]
include lie in
theorem skew_X (a : κ) (i : I) : ((S.X a).1 i)ᴴ = -(S.X a).1 i :=
  ((lie.skew _).1 ⟨Pi.single a 1, by simp [Pi.single_apply]⟩).2 i
include lie plX in
theorem Jo_X_eq_D (a : κ) : (TT S hg π gl (plucker₂ a)).CompactPartAction ((S.X a).1 (plucker₂ a)) = D S π (S.X a) := by
  rw [← eq_Jo_of_skewHermitian _ (skew_X lie a (plucker₂ a)), Dw_apply_eq_D_pg, ← X_eq_placeLieElement hg plX]
include lie plY plX in
theorem c_supp (a : κ) (i j : ι) (h : pl j ≠ plucker₂ a) : S.c a i j = 0 := by
  have e := S.brXY a j
  have z : (S.X a).1 * (S.Y j).1 - (S.Y j).1 * (S.X a).1 = 0 := funext fun p => by
    show (S.X a).1 p * (S.Y j).1 p - (S.Y j).1 p * (S.X a).1 p = 0
    by_cases q : p = plucker₂ a
    · rw [plY j p (fun f => h (f.symm.trans q)), mul_zero, zero_mul, sub_zero]
    · rw [plX a p q, mul_zero, zero_mul, sub_zero]
  rw [z] at e
  exact congrFun (ExteriorAdjointBlocks.li lie.nrm (y := fun i => S.c a i j) e.symm) i
def compactDirections : (placeData hg lie plY gl).CompactDirections₂ κ where
  X a := (S.X a).1 (plucker₂ a)
  pk := plucker₂
  M a := (S.c a).map Complex.ofReal
  anti a i j := by
    have := congrFun (congrFun (S.c_anti a) j) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
    simp [Matrix.map_apply, this]
  supp a i j h := by
    simp [Matrix.map_apply, c_supp lie plY plX a i j h]
  br a j h := by
    have e := congrFun (S.brXY a j) (plucker₂ a)
    have h' : pl j = plucker₂ a := h
    show (S.X a).1 (plucker₂ a) * (S.Y j).1 (pl j) - (S.Y j).1 (pl j) * (S.X a).1 (plucker₂ a) =
      ∑ i ∈ Finset.univ.filter (pl · = plucker₂ a), (S.c a i j : ℂ) • (S.Y i).1 (pl i)
    rw [h', Finset.sum_filter]
    refine Eq.trans e ?_
    simp only [Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases q : pl i = plucker₂ a
    · rw [if_pos q, q, Complex.coe_smul]
    · rw [if_neg q, plY i _ (fun f => q f.symm), smul_zero]
include lie plY plX in
open PlacewiseSL2Data in
theorem ex_coch {v : SmoothVectors₄ S π} (v0 : v ≠ 0) (hgd : ∀ w, (TT S hg π gl w).Gd v) : ∃ x : Finset ι → SmoothVectors₄ S π, x ≠ 0 ∧
    (∀ P : Finset ι, P.card ≠ Fintype.card I → x P = 0) ∧ (∑ i, ee _ i (mL (D S π (S.Y i)) x) = 0) ∧
    (∑ i, ff _ i (mL (D S π (S.Y i)) x) = 0) ∧
    (∀ a, mE (dLam ((S.c a).map Complex.ofReal)) x + mL (D S π (S.X a)) x = 0) ∧
    ∀ z : ι → ℂ, (∀ w, (TT S hg π gl w).LoweringPolynomialOperator (∑ j ∈ Finset.univ.filter (pl · = w), z j • (S.Y j).1 w) = 0) → ∑ k, z k • ff _ k x = 0 := by
  obtain ⟨x, I0⟩ := ex_inv (compactDirections hg lie plY plX gl) v0 hgd Finset.univ.toList (Finset.nodup_toList _)
  have mem : ∀ w : I, w ∈ (Finset.univ.toList : List I) := fun w => Finset.mem_toList.2 (Finset.mem_univ _)
  refine ⟨x, I0.ne, fun P h => I0.deg P (by simpa using h), ?_, ?_, fun a => ?_, fun z hz => I0.hz z fun w => ?_⟩
  · have := I0.cl
    rw [dT] at this
    simp only [mem, if_true] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (placeData hg lie plY gl).Pi' i = D S π (S.Y i) := Po_Y_eq_D hg lie plY gl i
    rw [e]
  · have := I0.co
    rw [sT] at this
    simp only [mem, if_true] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (placeData hg lie plY gl).Pi' i = D S π (S.Y i) := Po_Y_eq_D hg lie plY gl i
    rw [e]
  · have := I0.kk a (mem _)
    rw [← Jo_X_eq_D hg lie plX gl a]
    exact this
  · have e : ∑ j ∈ (placeData hg lie plY gl).ats w, z j • (placeData hg lie plY gl).y j = ∑ j ∈ Finset.univ.filter (pl · = w), z j • (S.Y j).1 w :=
      Finset.sum_congr rfl fun j hj => by
        have : pl j = w := (Finset.mem_filter.1 hj).2
        show z j • (S.Y j).1 (pl j) = _
        rw [this]
    rw [e]
    exact hz w
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates UnitaryBaseChange.UCs LocalHarmonicAnalysis
section til
variable {ι δ E : Type} [Fintype ι] [LinearOrder ι] [Fintype δ] [DecidableEq δ] [Unique δ] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def trivialCoefficientCochain (c : Finset ι → E) : Finset ι × δ → E := fun p => c p.1
theorem EE_til_eq_til_mE (B : Matrix (Finset ι) (Finset ι) ℂ) (c : Finset ι → E) : LeftKroneckerOperator δ E B (trivialCoefficientCochain c) = trivialCoefficientCochain (mE B c) := funext fun p => by
  obtain ⟨P, d⟩ := p
  show ∑ q : Finset ι × δ, (B ⊗ₖ (1 : Matrix δ δ ℂ)) (P, d) q • (1 : End ℂ E) (trivialCoefficientCochain c q) = ∑ Q, B P Q • c Q
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Q _ => ?_
  rw [Fintype.sum_unique]
  have : d = default := Subsingleton.elim _ _
  simp [this, trivialCoefficientCochain, kroneckerMap_apply]
theorem PP_til_eq_til_mL (M : End ℂ E) (c : Finset ι → E) : PP (Finset ι) δ M (trivialCoefficientCochain c) = trivialCoefficientCochain (mL M c) := funext fun p => by
  rw [PP_apply₂]; rfl
theorem trivialCoefficientCochain_zero : (trivialCoefficientCochain (0 : Finset ι → E) : Finset ι × δ → E) = 0 := rfl
theorem trivialCoefficientCochain_add (c c' : Finset ι → E) : (trivialCoefficientCochain (c + c') : Finset ι × δ → E) = trivialCoefficientCochain c + trivialCoefficientCochain c' := rfl
theorem trivialCoefficientCochain_neg (c : Finset ι → E) : (trivialCoefficientCochain (-c) : Finset ι × δ → E) = -trivialCoefficientCochain c := rfl
theorem trivialCoefficientCochain_sum {J : Type} (s : Finset J) (c : J → Finset ι → E) : (trivialCoefficientCochain (∑ j ∈ s, c j) : Finset ι × δ → E) = ∑ j ∈ s, trivialCoefficientCochain (c j) :=
  funext fun p => by simp [trivialCoefficientCochain, Finset.sum_apply]
end til
variable {G A ι κ δ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SimpleTraceFormula.LG G] [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G} [Fintype δ] [DecidableEq δ]
  (w : S.CoefficientSystem δ)
theorem kuga_formula_casimir {x} (hx : x ∈ SmoothInvariantCochains π w) :
    dd π w (ds π w x) + ds π w (dd π w x) = (w.cas : ℂ) • x - PP _ _ (CasimirOnSmoothVectors S π) x := by
  have ba : ∀ Z Z', bb π w Z * aa π w Z' = WW _ _ (w.dW Z * w.dW Z') - PP _ _ (D S π Z * D S π Z') +
      (WW _ _ (w.dW Z) * PP _ _ (D S π Z') - WW _ _ (w.dW Z') * PP _ _ (D S π Z)) := fun Z Z' => by
    simp only [aa, bb, mul_add, sub_mul, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul]; abel
  have := kuga_ring (fun i => LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i)) (fun i => LeftKroneckerOperator δ _ (eps ℂ i)ᵀ) (fun i => aa π w (S.Y i))
    (fun i => bb π w (S.Y i)) (fun a => bb π w (S.X a)) (fun a i j => S.c a i j) (fun _ _ => aE w _ _) (fun _ _ => bE w _ _)
    (fun i j => by rw [leftKroneckerOperator_mul, leftKroneckerOperator_mul, ← map_add, eps_iota]; split_ifs <;> simp [leftKroneckerOperator_one]) (fun i j => by
      simp only [bb, smul_sub, Finset.sum_sub_distrib, ← map_smul, ← map_sum, ← dW_Y_commutator, ← D_Y_commutator]
      simp only [aa, mul_add, sub_mul, add_mul, mul_sub, diagonalOperator_comm_rightKronecker, rightKroneckerOperator_mul, diagonalOperator_mul, map_sub]; abel)
    fun _ _ _ => by rw [leftKroneckerOperator_mul, bE]
  have e : ∀ a, ∑ i, ∑ j, (S.c a i j : ℂ) • (LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i) * LeftKroneckerOperator δ _ (eps ℂ j)ᵀ) =
      LeftKroneckerOperator _ _ (dLam ((S.c a).map Complex.ofReal)) := fun a => by simp only [dLam, leftKroneckerOperator_mul, map_sum, map_smul, map_apply]
  have h := congrArg (fun T => T x) (show dd π w * ds π w + ds π w * dd π w = _ from this)
  simp only [e, LinearMap.add_apply, LinearMap.sum_apply _ _ x, Module.End.mul_apply _ _ x, X_id w hx, map_neg] at h
  refine h.trans ?_
  have : ∑ i, bb π w (S.Y i) * aa π w (S.Y i) - ∑ a, bb π w (S.X a) * aa π w (S.X a) = (w.cas : ℂ) • 1 - PP _ _ (CasimirOnSmoothVectors S π) := by
    simp only [ba, sub_self, add_zero, Finset.sum_sub_distrib, ← map_sum]
    rw [sub_sub_sub_comm, ← map_sub, ← map_sub, w.casimirEq, ← CasimirOnSmoothVectors]
    simp only [map_smul, WW_map_one₂]
  simpa [sub_eq_add_neg] using congrArg (fun T => T x) this
variable [Unique δ] (w1 : ∀ x, w.W x = 1)
include w1
section
variable {x : Finset ι → SmoothVectors₄ S π}
theorem dd_til_eq_zero (h : ∑ i, ee _ i (mL (D S π (S.Y i)) x) = 0) : dd π w (trivialCoefficientCochain x) = 0 := by
  have : ∀ i, (LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i) * aa π w (S.Y i) : End ℂ (Finset ι × δ → SmoothVectors₄ S π)) (trivialCoefficientCochain x) = trivialCoefficientCochain (ee _ i (mL (D S π (S.Y i)) x)) := fun i => by
    simp only [Module.End.mul_apply, aa, CochainCompactFixed.dW0 w1, map_zero, add_zero, PP_til_eq_til_mL, EE_til_eq_til_mE]
  simp only [dd, LinearMap.sum_apply, this]
  rw [← trivialCoefficientCochain_sum, h, trivialCoefficientCochain_zero]
theorem ds_til_eq_zero (h : ∑ i, ff _ i (mL (D S π (S.Y i)) x) = 0) : ds π w (trivialCoefficientCochain x) = 0 := by
  have : ∀ i, (LeftKroneckerOperator δ (SmoothVectors₄ S π) (eps ℂ i)ᵀ * bb π w (S.Y i) : End ℂ (Finset ι × δ → SmoothVectors₄ S π)) (trivialCoefficientCochain x) = -trivialCoefficientCochain (ff _ i (mL (D S π (S.Y i)) x)) := fun i => by
    simp only [Module.End.mul_apply, bb, CochainCompactFixed.dW0 w1, map_zero, zero_sub, LinearMap.neg_apply, PP_til_eq_til_mL, map_neg, EE_til_eq_til_mE]
  simp only [ds, LinearMap.sum_apply, this, Finset.sum_neg_distrib]
  rw [← trivialCoefficientCochain_sum, h, trivialCoefficientCochain_zero, neg_zero]
theorem trivialCoefficientCochain_mem_Cs (hK : ∀ (Z : S.g) (y : κ → ℝ), Z.1 = ∑ a, y a • (S.X a).1 → ∀ t, S.ex Z t ∈ S.K)
    (h : ∀ a, mE (dLam ((S.c a).map Complex.ofReal)) x + mL (D S π (S.X a)) x = 0) : trivialCoefficientCochain x ∈ SmoothInvariantCochains π w := by
  have h' : ∀ a, LeftKroneckerOperator δ _ (dLam ((S.c a).map Complex.ofReal)) (trivialCoefficientCochain x) + aa π w (S.X a) (trivialCoefficientCochain x) = 0 := fun a => by
    simp only [aa, CochainCompactFixed.dW0 w1, map_zero, add_zero, PP_til_eq_til_mL, EE_til_eq_til_mE]
    rw [← trivialCoefficientCochain_add, h, trivialCoefficientCochain_zero]
  have fix : ∀ k ∈ S.K, k ∈ S.K ∧ SmoothCochainAction π w k (trivialCoefficientCochain x) = trivialCoefficientCochain x := fun k hk => by
    have := S.genK k hk
    refine Subgroup.closure_induction (p := fun k _ => k ∈ S.K ∧ SmoothCochainAction π w k (trivialCoefficientCochain x) = trivialCoefficientCochain x) ?_ ?_ ?_ ?_ this
    · rintro _ ⟨Z, t, y, e, rfl⟩
      exact ⟨hK Z y e t, exp_fix w Z y e (hK Z y e) (by simp [CochainCompactFixed.dW0 w1]) h' t⟩
    · exact ⟨one_mem _, by rw [RV_map_one]; rfl⟩
    · rintro a b _ _ ⟨ha, ea⟩ ⟨hb, eb⟩
      exact ⟨mul_mem ha hb, by rw [RV_map_mul₂ w ha hb, Module.End.mul_apply, eb, ea]⟩
    · rintro a _ ⟨ha, ea⟩
      refine ⟨inv_mem ha, ?_⟩
      have := congrArg (SmoothCochainAction π w a⁻¹) ea
      rw [← Module.End.mul_apply, ← RV_map_mul₂ w (inv_mem ha) ha, inv_mul_cancel, RV_map_one] at this
      exact this.symm
  exact (mem_Cs w).2 fun k hk => (fix k hk).2
end
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator NumberField
open NumberField
open AutomorphicRepresentationsGL (Cusp CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis SimpleTraceFormula
theorem ent_gen {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {γ : ℝ → W} {M : W} (d : HasDerivAt γ M 0)
    (L : W →ₗ[ℝ] ℂ) (h : ∀ t, L (γ t) = 0) : L M = 0 := by
  have c := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt (0 : ℝ) d
  have z : (⇑(LinearMap.toContinuousLinearMap L) ∘ γ) = fun _ => 0 := funext fun t => h t
  rw [z] at c
  exact c.unique (hasDerivAt_const _ _)
theorem scal_M (M : M2) (h : ∀ t : ℝ, ∃ s : ℂ, NormedSpace.exp (t • M) = s • (1 : M2)) : Tw.tt M = 0 ∧ M 0 1 = 0 ∧ M 1 0 = 0 := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ M2
  have d := hasDerivAt_exp_smul_const (𝕂 := ℝ) M (0 : ℝ)
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at d
  have ent : ∀ L : M2 →ₗ[ℝ] ℂ, (∀ s : ℂ, L (s • (1 : M2)) = 0) → L M = 0 := fun L hL =>
    ent_gen d L fun t => by
      obtain ⟨s, e⟩ := h t
      exact (congrArg L e).trans (hL s)
  refine ⟨ent ⟨⟨fun A => A 0 0 - A 1 1, ?_⟩, ?_⟩ ?_, ent ⟨⟨fun A => A 0 1, ?_⟩, ?_⟩ ?_, ent ⟨⟨fun A => A 1 0, ?_⟩, ?_⟩ ?_⟩
  · intro x y; simp; ring
  · intro r x; simp; ring
  · intro s
    show (s • (1 : M2)) 0 0 - (s • (1 : M2)) 1 1 = 0
    simp
  · intro x y; simp
  · intro r x; simp
  · intro s
    show (s • (1 : M2)) 0 1 = 0
    simp
  · intro x y; simp
  · intro r x; simp
  · intro s
    show (s • (1 : M2)) 1 0 = 0
    simp
theorem singleGL_eq_same {J : Type} [DecidableEq J] (w : J) (g : GL (Fin (1 + 1)) ℂ) : (singleTerm₂ w g) w = g := Pi.mulSingle_eq_same _ _
theorem singleGL_eq_of_ne {J : Type} [DecidableEq J] (w p : J) (e : p ≠ w) (g : GL (Fin (1 + 1)) ℂ) : (singleTerm₂ w g) p = 1 := Pi.mulSingle_eq_of_ne e _
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (LocallySymmetricDeRham.GiTwo E)] [LG (LocallySymmetricDeRham.GLTwoFiniteAdelic E)] (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E)
theorem ex_K (Z : u.S.g) (hZ : ∀ i, (Z.1 i)ᴴ = -Z.1 i) (t : ℝ) : u.S.ex Z t ∈ u.S.K := by
  refine (u.K _).2 fun (i : CP E) => ?_
  have a := AutomorphicRepresentationsGL.Loc.mem_unitaryMaximalCompact.1 (Sy.exp_skewHermitian_mem_unitary (hZ i) t)
  have e : ((u.S.ex Z t) i).val = (AutomorphicRepresentationsGL.matrixExpGL (Z.1 i) t).val := by
    have h1 := u.r (u.S.ex Z t) i
    have h2 := ExpStabiliserFixed.ex_at u Z t i
    rw [AutomorphicRepresentationsGL.Loc.expG_val]
    refine h1.symm.trans (h2.trans ?_)
    congr 1
  rw [e]; exact a
theorem exp_placeLieElement_eq_singleGL [DecidableEq (CP E)] (w : CP E) (M : M2) (t : ℝ) :
    u.S.ex (pg u.S u.top w M) t = @singleTerm₂ (UnitaryTraceFormula.A0 E 1).I (UnitaryTraceFormula.A0 E 1).dec (1 + 1) w (AutomorphicRepresentationsGL.matrixExpGL M t) := by
  refine u.S.emb.injective (funext fun (p : CP E) => ?_)
  have h1 := ExpStabiliserFixed.ex_at u (pg u.S u.top w M) t p
  have h2 := u.r (@singleTerm₂ (UnitaryTraceFormula.A0 E 1).I (UnitaryTraceFormula.A0 E 1).dec (1 + 1) w (AutomorphicRepresentationsGL.matrixExpGL M t)) p
  refine h1.trans (Eq.trans ?_ h2.symm)
  by_cases e : p = w
  · subst e
    have a : (pg u.S u.top p M).1 p = M := by simp [pg, sg]
    have b : (@singleTerm₂ (UnitaryTraceFormula.A0 E 1).I (UnitaryTraceFormula.A0 E 1).dec (1 + 1) p (AutomorphicRepresentationsGL.matrixExpGL M t)) p = AutomorphicRepresentationsGL.matrixExpGL M t := @singleGL_eq_same (UnitaryTraceFormula.A0 E 1).I (UnitaryTraceFormula.A0 E 1).dec p _
    rw [a, b, AutomorphicRepresentationsGL.Loc.expG_val]
    congr 1
  · have a : (pg u.S u.top w M).1 p = 0 := by simp [pg, sg, e]
    have b : (@singleTerm₂ (UnitaryTraceFormula.A0 E 1).I (UnitaryTraceFormula.A0 E 1).dec (1 + 1) w (AutomorphicRepresentationsGL.matrixExpGL M t)) p = 1 := @singleGL_eq_of_ne (UnitaryTraceFormula.A0 E 1).I (UnitaryTraceFormula.A0 E 1).dec w p e _
    rw [a, b, smul_zero, NormedSpace.exp_zero]
    rfl
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
section
open Matrix Module Filter Topology MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator NumberField
open NumberField
open AutomorphicRepresentationsGL (Cusp CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace LocallySymmetricDeRham.CommutingSl2Cochains
open UnitaryBaseChange UnitaryBaseChange.Wt UnitaryBaseChange.SmoothVectorEstimates LocalHarmonicAnalysis SimpleTraceFormula
section gen
variable {G A ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G A ι κ} {π : UnitaryContinuousRep G}
theorem exp_apply_eq_self_of_deriv_eq_zero {v : π.E} (h : v ∈ SmoothVectors₄ S π) {Z : S.g} (z : S.DL π Z v = 0) (t : ℝ) : π.ρ (S.ex Z t) v = v := by
  have d : ∀ s, HasDerivAt (fun t => π.ρ (S.ex Z t) v) 0 s := fun s => by
    have h1 := SmoothVectorEstimates.hD h Z (S.ex Z s)
    rw [z, map_zero] at h1
    have h1' : HasDerivAt (fun t => π.ρ (S.ex Z s * S.ex Z t) v) 0 (s - s) := by rw [sub_self]; exact h1
    have h2 := HasDerivAt.comp_sub_const s s h1'
    refine h2.congr_of_eventuallyEq (.of_forall fun t => ?_)
    show π.ρ (S.ex Z t) v = π.ρ (S.ex Z s * S.ex Z (t - s)) v
    rw [← S.toLG.ex_add, add_sub_cancel]
  have c : π.ρ (S.ex Z t) v = π.ρ (S.ex Z 0) v :=
    is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  rw [c, S.toLG.ex_zero]
  simp
theorem fixed_by_projection_of_fixed_by_exp (pr : G →* G) {v : π.E} (hp : ∀ Z t, ∃ Z', π.ρ (S.ex Z' t) v = v ∧ pr (S.ex Z t) = S.ex Z' t) (x : G) :
    π.ρ (pr x) v = v := by
  have hx := S.genG x
  refine Subgroup.closure_induction (p := fun x _ => π.ρ (pr x) v = v) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨Z, t, rfl⟩
    obtain ⟨Z', h1, h2⟩ := hp Z t
    rw [h2]
    exact h1
  · simp
  · intro a b _ _ ha hb
    rw [map_mul, map_mul]
    show π.ρ _ (π.ρ _ v) = v
    rw [hb, ha]
  · intro a _ ha
    rw [map_inv, map_inv]
    nth_rewrite 1 [← ha]
    simp
end gen
theorem inj_of {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {X : SymplecticTransfer.URep G} {σ : UnitaryContinuousRep H} {j : G →* H}
    {T : X.E →L[ℂ] σ.E} (hT : T ∈ BoundedIntertwiners X σ j) (T0 : T ≠ 0) {v : X.E} (z : T v = 0) : v = 0 := by
  have k : LinearMap.ker T.toLinearMap = ⊥ ∨ LinearMap.ker T.toLinearMap = ⊤ := X.irr _ (by
    show IsClosed ((T : X.E → σ.E) ⁻¹' {0})
    exact isClosed_singleton.preimage T.continuous) fun g x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      show T (X.ρ g x) = 0
      have : T x = 0 := hx
      rw [hT g x, this, map_zero]
  rcases k with k | k
  · exact (Submodule.mem_bot ℂ).1 (k ▸ (LinearMap.mem_ker.2 z : v ∈ LinearMap.ker T.toLinearMap))
  · exfalso; apply T0
    exact ContinuousLinearMap.ext fun x => (LinearMap.mem_ker.1 (k ▸ Submodule.mem_top : x ∈ LinearMap.ker T.toLinearMap))
section gen2
variable {G I ι κ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G] [Fintype I] [DecidableEq I]
  [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {S : Sym G (I → M2) ι κ} {hg : S.g = ⊤} {π : UnitaryContinuousRep G}
theorem z_fix {w : I} {v : SmoothVectors₄ S π} (hv : ∀ M, SmoothVectorActionAtPlace S hg π w M v = 0) (Z : S.g) (hZ : ∀ p, p ≠ w → Z.1 p = 0) (t : ℝ) :
    π.ρ (S.ex Z t) v.1 = v.1 := by
  have eZ : Z = pg S hg w (Z.1 w) := Subtype.ext (funext fun p => by
    show _ = sg w _ p
    by_cases e : p = w
    · subst e; simp [sg]
    · simp [sg, e, hZ p e])
  have z : S.DL π Z v.1 = 0 := by
    have := hv (Z.1 w)
    rw [Dw_apply_eq_D_pg, ← eZ] at this
    exact congrArg Subtype.val this
  exact exp_apply_eq_self_of_deriv_eq_zero v.2 z t
end gen2
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] [LG (LocallySymmetricDeRham.GiTwo E)] [LG (LocallySymmetricDeRham.GLTwoFiniteAdelic E)] (u : LocallySymmetricDeRham.GLTwoHarmonicDatum E) [DecidableEq (CP E)]
  {X : SymplecticTransfer.URep (LocallySymmetricDeRham.GiTwo E)}
theorem placeProjection_eq_self_of_isSupported {w : CP E} {x : LocallySymmetricDeRham.GiTwo E} (hx : IsSupportedAtComplexPlace w x) : ExpStabiliserFixed.prW w x = x := funext fun (p : (UnitaryTraceFormula.A0 E 1).I) => by
  rw [ExpStabiliserFixed.placeProjection_apply]
  by_cases h : p = w
  · rw [if_pos h, h]
  · rw [if_neg h, hx p h]
theorem noFix {Pi : Cusp E (Fin (1 + 1))} (hZ : u.d.g.π.IrrSub (u.d.Zs Pi)) {T : X.E →L[ℂ] u.d.g.π.E} (hT : T ∈ BoundedIntertwiners X u.d.g.π u.d.g.j1)
    (T0 : T ≠ 0) (TZ : ∀ x, T x ∈ u.d.Zs Pi) (w : CP E) (v : SmoothVectors₄ u.S (ur X)) (hv : ∀ M, SmoothVectorActionAtPlace u.S u.top (ur X) w M v = 0) : v = 0 := by
  have st := fixed_by_projection_of_fixed_by_exp (S := u.S) (π := ur X) (ExpStabiliserFixed.prW w) (v := v.1) fun Z t => by
    obtain ⟨Z', h1, h2⟩ := ExpStabiliserFixed.exists_placeProjection_exp_eq_exp u w Z t
    exact ⟨Z', z_fix hv Z' h1 t, h2⟩
  have z : T v.1 = 0 := eq_zero_of_fixed_by_complexPlace u Pi hZ w (TZ _) fun x hx => by
    rw [← hT x v.1]
    have := st x
    rw [placeProjection_eq_self_of_isSupported hx] at this
    exact congrArg T this
  exact Subtype.ext (inj_of hT T0 z)
end LocallySymmetricDeRham.CommutingSl2Cochains
end
end
