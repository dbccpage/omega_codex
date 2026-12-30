import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.CongruenceSubgroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
import Gln.Functoriality.SmallRank.GroupTheory.ArithmeticGroups.ReductionTheoryPGL2
set_option autoImplicit false
set_option maxHeartbeats 400000
open NumberField MeasureTheory MeasureTheory.Measure IsDedekindDomain
open scoped NNReal ENNReal Pointwise
noncomputable section
namespace ArtinAllFieldsLemmas.CongruenceUnimodularity
open ArtinAllFieldsProofs.P3_11

variable {E : Type} [Field E] [NumberField E] {N : ℕ}

theorem places_finite {p : ℕ} (hp : p ≠ 0) :
    {w : AdelicSymplecticBasics.Pl E | (p : 𝓞 E) ∈ w.asIdeal}.Finite := by
  have h : (Ideal.span {(p : 𝓞 E)}) ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using hp
  refine (Ideal.finite_factors h).subset fun w hw => ?_
  exact Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hw)

theorem cong_open (p b : ℕ) (hp : p ≠ 0) (hb : 0 < b) (w : AdelicSymplecticBasics.Pl E) (h : (p : 𝓞 E) ∈ w.asIdeal) :
    IsOpen (SchwartzCongruenceSubgroups.cong N w ((p : w.adicCompletionIntegers E) ^ b) :
      Set (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) := by
  have hne : (p : AdelicSymplecticBasics.Fv E w) ^ b ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp)
  have hO : IsOpen ((fun y => (p : AdelicSymplecticBasics.Fv E w) ^ b * y) '' (w.adicCompletionIntegers E : Set (AdelicSymplecticBasics.Fv E w))) :=
    (Homeomorph.mulLeft₀ _ hne).isOpenMap _ (Valued.isOpen_valuationSubring _)
  have e : (SchwartzCongruenceSubgroups.cong N w ((p : w.adicCompletionIntegers E) ^ b) :
      Set (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) = ⋂ i, ⋂ j, (fun g : GL (Fin N) (AdelicSymplecticBasics.Fv E w) =>
        g.val i j - (if i = j then 1 else 0)) ⁻¹'
        ((fun y => (p : AdelicSymplecticBasics.Fv E w) ^ b * y) '' (w.adicCompletionIntegers E : Set (AdelicSymplecticBasics.Fv E w))) := by
    ext g
    simp only [SetLike.mem_coe, SchwartzCongruenceSubgroups.mem_cong p b hb w h, Set.mem_iInter, Set.mem_preimage,
      Set.mem_image]
    exact forall_congr' fun i => forall_congr' fun j => exists_congr fun y =>
      and_congr_right fun _ => ⟨fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    hO.preimage ((Units.continuous_val.matrix_elem i j).sub continuous_const)

theorem cong_le (w : AdelicSymplecticBasics.Pl E) (q : w.adicCompletionIntegers E) :
    SchwartzCongruenceSubgroups.cong N w q ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin N) := by
  rintro _ ⟨A, -, rfl⟩
  rw [SymplecticTransfer.mem_integralGLSubgroup]
  constructor
  · exact fun i j => (SymplecticTransfer.mem_int_iff _).1 (A.val i j).2
  · rw [← map_inv]
    exact fun i j => (SymplecticTransfer.mem_int_iff _).1 ((A⁻¹).val i j).2

open Classical in
theorem J_compact_open (p b : ℕ) (hp : p ≠ 0) (hb : 0 < b)
    (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) (hKt : ArithmeticGroupCohomology.IsLev Kt)
    (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))
    (hJ : ∀ g, g ∈ J ↔ ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal → ∀ i j, ∃ y ∈ w.adicCompletionIntegers E,
      (ArithmeticGroupCohomology.localComponentGL w g).val i j = (if i = j then 1 else 0) + (p : AdelicSymplecticBasics.Fv E w) ^ b * y) ∧
      ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g ∈ Kt w)) :
    IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) ∧ IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by
  let K' : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w)) := fun w =>
    if (p : 𝓞 E) ∈ w.asIdeal then SchwartzCongruenceSubgroups.cong N w ((p : w.adicCompletionIntegers E) ^ b) else Kt w
  have hL : ArithmeticGroupCohomology.IsLev K' := by
    refine ⟨fun w => ?_, (hKt.2.union (places_finite (E := E) hp)).subset fun w hw => ?_⟩
    · by_cases h : (p : 𝓞 E) ∈ w.asIdeal
      · simp only [K', if_pos h]; exact ⟨cong_open p b hp hb w h, cong_le w _⟩
      · simp only [K', if_neg h]; exact hKt.1 w
    · by_cases h : (p : 𝓞 E) ∈ w.asIdeal
      · exact Or.inr h
      · exact Or.inl (by simpa [K', h] using hw)
  have e : J = ArithmeticGroupCohomology.prodGL K' := by
    ext g
    rw [hJ, ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf]
    refine forall_congr' fun w => ?_
    by_cases h : (p : 𝓞 E) ∈ w.asIdeal
    · simp [K', h, SchwartzCongruenceSubgroups.mem_cong p b hb w h]
    · simp [K', h]
  have ho := ModularityOverCMFields.PGLTwoReductionCM.prodGL_open hL
  rw [e]
  refine ⟨AutomorphicRepresentationsGL.Loc.Kf_compact.of_isClosed_subset ((ArithmeticGroupCohomology.prodGL K').isClosed_of_isOpen ho) fun g hg => ?_, ho⟩
  exact AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => (hL.1 w).2 (Subgroup.mem_iInf.1 hg w)

section uni

theorem commute_jF_of_central (v : AdelicSymplecticBasics.Pl E) (x : GL (Fin N) (AdelicSymplecticBasics.Fv E v)) (hx : ∀ y, y * x = x * y)
    (g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : g * (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x).2 = (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v x).2 * g := by
  refine AutomorphicRepresentationsGL.Loc.gl_ext fun w => ?_
  by_cases e : w = v
  · subst e; rw [map_mul, map_mul, AutomorphicRepresentationsGL.Loc.cp_jF_snd, hx]
  · rw [map_mul, map_mul, AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e, one_mul, mul_one]

variable [MeasurableSpace (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))] [BorelSpace (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))]
  [LocallyCompactSpace (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))]

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem mod_Kf {k : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)} (hk : k ∈ AutomorphicRepresentationsGL.Loc.Kf E (Fin N)) : modularCharacter k = 1 := by
  let μ : Measure (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := haar
  have hc : IsCompact (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := AutomorphicRepresentationsGL.Loc.Kf_compact
  have ho : IsOpen (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := ModularityOverCMFields.PGLTwoReductionCM.Kf_open
  have h := measure_isMulInvariant_eq_smul_of_isCompact_closure (μ.map (· * k)) μ
    (hc.closure : IsCompact (closure (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)))))
  rw [← modularCharacterFun_eq_haarScalarFactor μ] at h
  simp only [map_apply (measurable_mul_const k) ho.measurableSet] at h
  rw [show (· * k) ⁻¹' (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) = AutomorphicRepresentationsGL.Loc.Kf E (Fin N) from
    Set.ext fun x => Subgroup.mul_mem_cancel_right _ hk] at h
  have h0 : μ (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set _) ≠ 0 := ho.measure_ne_zero μ ⟨1, one_mem _⟩
  have h1 : μ (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set _) ≠ ⊤ := hc.measure_lt_top.ne
  rw [ENNReal.smul_def, smul_eq_mul] at h
  have h2 : ((modularCharacterFun k : ℝ≥0) : ℝ≥0∞) * μ (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set _) =
      1 * μ (AutomorphicRepresentationsGL.Loc.Kf E (Fin N) : Set _) := by rw [one_mul]; exact h.symm
  rw [ENNReal.mul_left_inj h0 h1, ENNReal.coe_eq_one] at h2
  exact h2

theorem mod_triv (g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : modularCharacter g = 1 := by
  induction g using AutomorphicRepresentationsGL.Loc.gl_ind with
  | h1 k hk => exact mod_Kf hk
  | h2 v x y hy =>
    rw [map_mul, hy, mul_one]
    let j : GL (Fin N) (AdelicSymplecticBasics.Fv E v) →* GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := (MonoidHom.snd _ _).comp (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v)
    refine SymplecticTransfer.char_triv_GL (modularCharacter.comp j) (fun k hk => mod_Kf (AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => ?_)) ?_ x
    · by_cases e : w = v
      · subst e; exact (AutomorphicRepresentationsGL.Loc.cp_jF_snd w k).symm ▸ hk
      · exact (AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ e k).symm ▸ one_mem _
    · set z := j (SymplecticTransfer.tμ N v fun _ => 1) with hz
      change modularCharacter z = 1
      have hc : ∀ g, g * z = z * g := commute_jF_of_central v _ (SymplecticTransfer.tμ_const_comm 1)
      let μ : Measure (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := haar
      change modularCharacterFun z = 1
      rw [modularCharacterFun_eq_haarScalarFactor μ]
      have : μ.map (· * z) = μ := by simp only [hc]; exact map_mul_left_eq_self _ z
      simp only [this, haarScalarFactor_self]

theorem integral_shift_real (μ : Measure (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) [μ.IsHaarMeasure]
    {f : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) (g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    ∫ x, f (x * g) ∂μ = ∫ x, f x ∂μ := by
  have h := integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport (μ.map (· * g)) μ hf hs
  rw [← modularCharacterFun_eq_haarScalarFactor μ, show modularCharacterFun g = 1 from mod_triv g, one_smul] at h
  rw [← h, integral_map (measurable_mul_const g).aemeasurable hf.aestronglyMeasurable]

theorem integral_shift (μ : Measure (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) [μ.IsHaarMeasure]
    {f : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) → ℂ} (hf : Continuous f) (hs : HasCompactSupport f) (g : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :
    ∫ x, f (x * g) ∂μ = ∫ x, f x ∂μ := by
  have i1 : Integrable f μ := hf.integrable_of_hasCompactSupport hs
  have i2 : Integrable (fun x => f (x * g)) μ :=
    (hf.comp (continuous_mul_const g)).integrable_of_hasCompactSupport
      (hs.comp_homeomorph (Homeomorph.mulRight g))
  refine Complex.ext ?_ ?_
  · rw [← RCLike.re_to_complex, ← RCLike.re_to_complex, ← integral_re i2, ← integral_re i1]
    exact integral_shift_real μ (Complex.continuous_re.comp hf) (hs.comp_left Complex.zero_re) g
  · rw [← RCLike.im_to_complex, ← RCLike.im_to_complex, ← integral_im i2, ← integral_im i1]
    exact integral_shift_real μ (Complex.continuous_im.comp hf) (hs.comp_left Complex.zero_im) g

end uni
end ArtinAllFieldsLemmas.CongruenceUnimodularity
