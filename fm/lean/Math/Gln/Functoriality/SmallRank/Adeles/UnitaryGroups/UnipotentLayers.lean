import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.IntegrationFormulasAbstract
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.SiegelSetsEmbedding
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.FourierExpansionStatement
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.OddMatrixIdentities
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.Functoriality.SmallRank.AutomorphicForms.SiegelEisenstein.ParabolicDoubleCosets
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnipotentLayerIntegration
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (jH mem_adelicColumnRadical jH_mk1_eq_self mk1 rG)
open LocalHarmonicAnalysis.Four (rad_col unitriangular_of_columnUnipotent wV)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem unitriangular_jH (v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1) : UniT (jH v.1) := unitriangular_of_columnUnipotent (mem_adelicColumnRadical.1 v.2)
theorem col_of_uni {A : Type} [CommRing A] {u : GL (Fin n) A} (h : UniT u) : CellEstimates.MirabolicSeriesAndConstantTerms.Col 1 u := fun i j hj => by
  have := h i j (by rcases hj with hj | hj <;> simp only [Fin.le_def] <;> omega)
  rw [this, one_apply]
  simp [eq_comm]
theorem emb_mem_NG₂ (x : SiegelUnipotentRadical n (AdeleRingProduct E)) : emb x.1 ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := by
  obtain ⟨b, e⟩ := mem_siegelRadical_iff₂.1 x.2
  rw [← e]
  exact UQ_le_NG_of_le n le_rfl (emb_siegelUnipotent₂ b ▸ oddUnipotent_mem_UQ _ _ _)
variable (E n) in
def mm : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1 →* OddUnitaryBorelRadical n (AdeleRingProduct E) := MonoidHom.mk' (fun v => ⟨mG (jH v.1), oddLevi_mem_NG_iff.2 (unitriangular_jH v)⟩) fun a b =>
  Subtype.ext (by simp [oddLevi_mul])
variable (E n) in
def ee : SiegelUnipotentRadical n (AdeleRingProduct E) →* OddUnitaryBorelRadical n (AdeleRingProduct E) := MonoidHom.mk' (fun x => ⟨emb x.1, emb_mem_NG₂ x⟩) fun a b => Subtype.ext (by simp)
variable (E n) in
def uu (t : Fin n → AdeleRingProduct E) : OddUnitaryBorelRadical n (AdeleRingProduct E) := ⟨uX t, vectorUnipotent_mem_NG t⟩
variable (E n) in
def cc (s t : Fin n → AdeleRingProduct E) : SiegelUnipotentRadical n (AdeleRingProduct E) := ⟨nH (Four.cz s t), mem_siegelRadical_iff₂.2 ⟨_, rfl⟩⟩
variable (E n) in
def aa (v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1) (s : Fin n → AdeleRingProduct E) : Fin n → AdeleRingProduct E := s ᵥ* (jH v.1).valᴴ
theorem mH_conj_mem_UH₂ (a : GL (Fin n) (AdeleRingProduct E)) {x : EvenUnitaryGroup n (AdeleRingProduct E)} (hx : x ∈ SiegelUnipotentRadical n (AdeleRingProduct E)) : mH a * x * (mH a)⁻¹ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := by
  obtain ⟨b, e⟩ := mem_siegelRadical_iff₂.1 hx
  rw [← e, evenLevi_conj_evenUnipotent]
  exact mem_siegelRadical_iff₂.2 ⟨_, rfl⟩
variable (E n) in
def bb (v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1) (x : SiegelUnipotentRadical n (AdeleRingProduct E)) : SiegelUnipotentRadical n (AdeleRingProduct E) := ⟨mH (jH v.1) * x.1 * (mH (jH v.1))⁻¹, mH_conj_mem_UH₂ _ x.2⟩
theorem lay : UnipotentLayerLaws (mm E n) (uu E n) (ee E n) (cc E n) (aa E n) (bb E n) where
  comm x t := Subtype.ext (by
    obtain ⟨b, e⟩ := mem_siegelRadical_iff₂.1 x.2
    show emb x.1 * uX t = uX t * emb x.1
    rw [← e]; exact emb_siegelUnipotent_comm_radicalSection t b)
  mul s t := Subtype.ext (Four.heisenbergSection_mul s t)
  mu v s := Subtype.ext (oddLevi_mul_vectorUnipotent _ _)
  me v x := Subtype.ext (by
    show mG (jH v.1) * emb x.1 * (mG (jH v.1))⁻¹ = emb (mH (jH v.1) * x.1 * (mH (jH v.1))⁻¹)
    simp [mG, map_mul, map_inv])
  surj g := by
    obtain ⟨u, y, b, h, hu, e⟩ := mem_oddUnitaryBorelRadical_iff_mul_levi.1 g.2
    obtain ⟨c, -, e2⟩ := exists_oddUnipotent_eq_vectorUnipotent_mul y b h
    have hc := col_of_uni hu
    have hR : Rad (wV n 1) u.val := rad_col.2 hc
    refine ⟨⟨mk1 u hR.det, mem_adelicColumnRadical.2 (by rw [jH_mk1_eq_self]; exact hc)⟩, y, ⟨nH c, mem_siegelRadical_iff₂.2 ⟨_, rfl⟩⟩, Subtype.ext ?_⟩
    show g.1 = emb (nH c) * uX y * mG (jH (mk1 u hR.det))
    rw [jH_mk1_eq_self, e, e2, emb_siegelUnipotent_comm_radicalSection]
theorem continuous_mm₃ : Continuous (mm E n) := by
  refine Continuous.subtype_mk (emb_cont.comp (continuous_siegelLevi₃.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.continuous.comp continuous_subtype_val))) _
theorem continuous_ee₃ : Continuous (ee E n) :=
  Continuous.subtype_mk (emb_cont.comp continuous_subtype_val) _
theorem continuous_uu₄ : Continuous (uu E n) := Continuous.subtype_mk Four.continuous_uX _
theorem measurable_Ph : Measurable (UnipotentProductMap (mm E n) (uu E n) (ee E n)) :=
  Continuous.measurable (by
    unfold UnipotentProductMap
    exact (continuous_ee₃.comp (by fun_prop)).mul (continuous_uu₄.comp (by fun_prop)) |>.mul (continuous_mm₃.comp (by fun_prop)))
end UnitaryWhittaker.UnipotentLayerIntegration
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnipotentLayerIntegration
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (jH mem_adelicColumnRadical jH_mk1_eq_self mk1 rG jH_rG_eq_map mem_ΓL)
open LocalHarmonicAnalysis.Four (rad_col unitriangular_of_columnUnipotent wV)
open UnitaryWhittaker.SiegelBruhatDecomposition (iH mem_ΓH φK_inj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def ct (γ : GL (Fin n) E) : GL (Fin n) E :=
  ⟨γ.valᴴ, (γ⁻¹).valᴴ, by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one],
    by rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one]⟩
theorem act_eq (γ : GL (Fin n) E) (t : Fin n → AdeleRingProduct E) :
    t ᵥ* (GeneralLinearGroup.map (φK E) γ).valᴴ = RankinSelbergTheory.act t (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (ct γ)) := by
  have h : LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ (AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (ct γ)) = (GeneralLinearGroup.map (φK E) γ).valᴴ := by
    have := congrArg Units.val (LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map (K := E) (ι := Fin n) (ct γ))
    refine this.trans ?_
    refine Matrix.ext fun i j => ?_
    show φK E (star (γ.val j i)) = star (φK E (γ.val j i))
    exact φK_star _
  rw [RankinSelbergTheory.act, h]
theorem ha {δ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1} (hδ : δ ∈ (AutomorphicRepresentationsGL.Γ1 E (Fin n)).subgroupOf (LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1)) {G : (Fin n → AdeleRingProduct E) → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ t, G (aa E n δ t) ∂(RankinSelbergTheory.μV E (Fin n)) = ∫⁻ t, G t ∂(RankinSelbergTheory.μV E (Fin n)) := by
  obtain ⟨γ, e⟩ := mem_ΓL.1 (Subgroup.mem_subgroupOf.1 hδ)
  set g := AutomorphicRepresentationsGL.rationalToAdelicGL₄ E (Fin n) (ct γ)
  have h := addEquivAddHaarChar_smul_map (RankinSelbergTheory.μV E (Fin n)) (RankinSelbergTheory.actContinuousAddEquiv g)
  have h1 : addEquivAddHaarChar (RankinSelbergTheory.actContinuousAddEquiv g) = 1 := by
    have : ((addEquivAddHaarChar (RankinSelbergTheory.actContinuousAddEquiv g) : NNReal) : ℝ) = 1 := RankinSelbergTheory.Δ_rat (K := E) (ι := Fin n) (ct γ)
    exact NNReal.coe_eq_one.1 this
  rw [h1, one_smul] at h
  have e2 : ∀ t, aa E n δ t = RankinSelbergTheory.actContinuousAddEquiv g t := fun t => by
    show t ᵥ* (jH δ.1).valᴴ = _
    rw [← e, jH_rG_eq_map, act_eq]; rfl
  simp only [e2]
  conv_rhs => rw [← h]
  have hm : Measurable (RankinSelbergTheory.actContinuousAddEquiv g) := (RankinSelbergTheory.actContinuousAddEquiv g).continuous_toFun.measurable
  rw [lintegral_map hG hm]
theorem hb {νU : Measure (SiegelUnipotentRadical n (AdeleRingProduct E))} {FU} (q : IsQ (ΓH E n) (SiegelUnipotentRadical n (AdeleRingProduct E)) νU FU) {δ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1}
    (hδ : δ ∈ (AutomorphicRepresentationsGL.Γ1 E (Fin n)).subgroupOf (LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1)) {G : SiegelUnipotentRadical n (AdeleRingProduct E) → ℝ≥0∞}
    (hG : Measurable G) : ∫⁻ t, G (bb E n δ t) ∂νU = ∫⁻ t, G t ∂νU := by
  obtain ⟨γ, e⟩ := mem_ΓL.1 (Subgroup.mem_subgroupOf.1 hδ)
  set a := jH δ.1
  have hU : ∀ u, u ∈ SiegelUnipotentRadical n (AdeleRingProduct E) ↔ UnitaryLift.mH a * u * (UnitaryLift.mH a)⁻¹ ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := fun u => ⟨mH_conj_mem_UH₂ a, fun h => by
    have := mH_conj_mem_UH₂ a⁻¹ h
    simpa [mul_assoc, map_inv] using this⟩
  have hg : UnitaryLift.mH a ∈ ΓH E n := mem_ΓH.2 ⟨UnitaryLift.mH γ, by
    show mapH _ _ _ = _
    rw [mapEvenUnitary_siegelLevi, ← jH_rG_eq_map, e]⟩
  have e1 := q.meas_eq (q.iso (conjSubgroupEquiv₂ _ hU) fun u => conj_mem_iff hg u.1)
  conv_rhs => rw [e1]
  have hm : Measurable (conjSubgroupEquiv₂ (UnitaryLift.mH a) hU) := (conjSubgroupEquiv₂ (UnitaryLift.mH a) hU).continuous_toFun.measurable
  rw [lintegral_map hG hm]
  rfl
end UnitaryWhittaker.UnipotentLayerIntegration
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnipotentLayerIntegration
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (jH mem_adelicColumnRadical jH_mk1_eq_self mk1 rG jH_rG_eq_map mem_ΓL)
open LocalHarmonicAnalysis.Four (rad_col unitriangular_of_columnUnipotent wV)
open UnitaryWhittaker.SiegelBruhatDecomposition (iH mem_ΓH φK_inj)
open UnitaryWhittaker.UnitaryUnfolding (rationalVectorLattice)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
abbrev RationalPointsGLUnipotent (E : Type) [Field E] [NumberField E] (n : ℕ) := (AutomorphicRepresentationsGL.Γ1 E (Fin n)).subgroupOf (LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1)
abbrev RationalPointsSiegelRadical (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := (ΓH E n).subgroupOf (SiegelUnipotentRadical n (AdeleRingProduct E))
abbrev RationalUnitaryUnipotent (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) := (ΓG E n).subgroupOf (OddUnitaryBorelRadical n (AdeleRingProduct E))
instance : Countable (RationalPointsGLUnipotent E n) := by
  have : Countable (GL (Fin n) E) := AutomorphicRepresentationsGL.glCount
  have h : ∀ g : RationalPointsGLUnipotent E n, ∃ γ : GL (Fin n) E, rG γ = g.1.1 := fun g => mem_ΓL.1 (Subgroup.mem_subgroupOf.1 g.2)
  choose f hf using h
  exact Function.Injective.countable (f := f) fun a b e => Subtype.ext (Subtype.ext (by rw [← hf a, ← hf b, e]))
instance : Countable (RationalPointsSiegelRadical E n) :=
  Function.Injective.countable (f := fun g : RationalPointsSiegelRadical E n => (⟨g.1.1, Subgroup.mem_subgroupOf.1 g.2⟩ : ΓH E n))
    fun a b e => Subtype.ext (Subtype.ext (congrArg (fun x : ΓH E n => x.1) e))
instance : Countable (GG n E) := by
  have : Countable (GL (OddUnitaryIndex n) E) := AutomorphicRepresentationsGL.glCount
  exact inferInstanceAs (Countable (UG (OddFormMatrix n E)))
instance : Countable (ΓG E n) := (Set.countable_range (rationalPointsToAdelic₂ (E := E) (n := n))).to_subtype
instance : Countable (RationalUnitaryUnipotent E n) := by
  have h : ∀ g : RationalUnitaryUnipotent E n, ∃ γ : GG n E, rationalPointsToAdelic₂ γ = g.1.1 := fun g => Subgroup.mem_subgroupOf.1 g.2
  choose f hf using h
  exact Function.Injective.countable (f := f) fun a b e => Subtype.ext (Subtype.ext (by rw [← hf a, ← hf b, e]))
theorem ratG_uX [Invertible (2 : E)] (q : Fin n → E) : rationalPointsToAdelic₂ (uX q) = uX (RankinSelbergTheory.rv q) := by
  have h2 : φK E 2⁻¹ = ⅟(2 : AdeleRingProduct E) :=
    (invOf_eq_right_inv (by rw [← map_ofNat (φK E) 2, ← map_mul, mul_inv_cancel₀ two_ne_zero, map_one])).symm
  refine Subtype.ext (Units.ext ?_)
  show (UnitaryLift.mat (uG q (Four.bX q) (Four.bX_add_conjTranspose q))).map (φK E) = UnitaryLift.mat (uG (RankinSelbergTheory.rv q) (Four.bX (RankinSelbergTheory.rv q)) (Four.bX_add_conjTranspose _))
  rw [Four.mat_heisenbergElement, Four.mat_heisenbergElement]
  refine Matrix.ext ?_
  rintro ((i | i) | i) ((j | j) | j) <;>
    simp [Four.bX, vecMulVec_apply, one_apply, RankinSelbergTheory.rv, φK_star, h2, apply_ite (φK E)]
theorem mm_mul_uu_mul_ee_mem_Gn (q : RationalPointsGLUnipotent E n × rationalVectorLattice E n × RationalPointsSiegelRadical E n) : mm E n q.1.1 * (uu E n q.2.1.1 * ee E n q.2.2.1) ∈ RationalUnitaryUnipotent E n := by
  obtain ⟨⟨δ, hδ⟩, ⟨l, hl⟩, ⟨ξ, hξ⟩⟩ := q
  obtain ⟨γ, e⟩ := mem_ΓL.1 (Subgroup.mem_subgroupOf.1 hδ)
  obtain ⟨r, rfl⟩ := hl
  obtain ⟨h, e3⟩ := mem_ΓH.1 (Subgroup.mem_subgroupOf.1 hξ)
  refine Subgroup.mem_subgroupOf.2 (mul_mem ?_ (mul_mem (Four.vectorUnipotent_rational_mem_rationalPoints r) ?_))
  · refine ⟨mG γ, ?_⟩
    show oddUnitaryMap _ _ _ = mG (jH δ.1)
    rw [mapOddUnitary_oddLevi, ← e, jH_rG_eq_map]
  · refine ⟨emb h, ?_⟩
    show oddUnitaryMap _ _ _ = emb ξ.1
    rw [mapOddUnitary_emb, ← e3]; rfl
theorem levi_unipotent_decomposition_unique {A : Type} [CommRing A] [StarRing A] [Invertible (2 : A)] {a a' : GL (Fin n) A} {x y : Fin n → A} {b c : Skew n A}
    (h : mG a * (uX x * emb (nH b)) = mG a' * (uX y * emb (nH c))) : a = a' ∧ x = y ∧ b = c := by
  have m1 : uX x * emb (nH b) ∈ UQ n n A := (mem_oddUnitaryParabolicRadical_iff_section_mul).2 ⟨_, _, rfl⟩
  have m2 : uX y * emb (nH c) ∈ UQ n n A := (mem_oddUnitaryParabolicRadical_iff_section_mul).2 ⟨_, _, rfl⟩
  have e : mG (a'⁻¹ * a) = uX y * emb (nH c) * (uX x * emb (nH b))⁻¹ := by
    rw [oddLevi_mul, oddLevi_inv, eq_mul_inv_iff_mul_eq, mul_assoc, h]; group
  obtain ⟨y', b', h', e2⟩ := mem_oddUnitaryParabolicRadical_iff.1 (e ▸ mul_mem m2 (inv_mem m1) : mG (a'⁻¹ * a) ∈ UQ n n A)
  have e3 := congrArg (fun g : GG n A => UnitaryLift.mat g) e2
  simp only [mat_oddLevi, mat_oddUnipotent] at e3
  have e4 := (fromBlocks_inj.1 (fromBlocks_inj.1 e3).1).1
  have e5 : a'⁻¹ * a = 1 := Units.ext e4
  obtain rfl : a = a' := by rw [inv_mul_eq_one] at e5; exact e5.symm
  obtain ⟨r1, r2⟩ := vectorUnipotent_mul_emb_evenUnipotent_inj (mul_left_cancel h)
  exact ⟨rfl, r1, r2⟩
theorem uni_map {u : GL (Fin n) E} (h : UniT u) : UniT (GeneralLinearGroup.map (φK E) u) := fun i j e => by
  show φK E (u.val i j) = _
  rw [h i j e, one_apply, one_apply, apply_ite (φK E), map_one, map_zero]
theorem mem_NG_of_ratG_mem {g : GG n E} (h : rationalPointsToAdelic₂ g ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) : g ∈ OddUnitaryBorelRadical n E := by
  refine UnitaryLift.mem_unitaryRadical_iff.2 fun a c w => φK_inj (E := E) ?_
  have := UnitaryLift.mem_unitaryRadical_iff.1 h a c w
  refine this.trans ?_
  rw [one_apply, one_apply, apply_ite (φK E), map_one, map_zero]
theorem bij_q : Function.Bijective fun q : RationalPointsGLUnipotent E n × rationalVectorLattice E n × RationalPointsSiegelRadical E n =>
    (⟨mm E n q.1.1 * (uu E n q.2.1.1 * ee E n q.2.2.1), mm_mul_uu_mul_ee_mem_Gn q⟩ : RationalUnitaryUnipotent E n) := by
  constructor
  · rintro ⟨⟨δ, hδ⟩, ⟨l, hl⟩, ⟨ξ, hξ⟩⟩ ⟨⟨δ', hδ'⟩, ⟨l', hl'⟩, ⟨ξ', hξ'⟩⟩ e
    obtain ⟨b, hb⟩ := mem_siegelRadical_iff₂.1 ξ.2
    obtain ⟨b', hb'⟩ := mem_siegelRadical_iff₂.1 ξ'.2
    have e' : mG (jH δ.1) * (uX l * emb ξ.1) = mG (jH δ'.1) * (uX l' * emb ξ'.1) := congrArg (fun x : RationalUnitaryUnipotent E n => x.1.1) e
    rw [← hb, ← hb'] at e'
    obtain ⟨a1, a2, a3⟩ := levi_unipotent_decomposition_unique e'
    obtain rfl : δ = δ' := Subtype.ext (LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicGL_embedding_injective a1)
    obtain rfl : ξ = ξ' := Subtype.ext (by rw [← hb, ← hb', a3])
    obtain rfl := a2
    rfl
  · rintro ⟨⟨γ, hN⟩, hγ⟩
    obtain ⟨g, rfl⟩ := Subgroup.mem_subgroupOf.1 hγ
    letI : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
    obtain ⟨u, y, b, h, hu, e⟩ := mem_oddUnitaryBorelRadical_iff_levi_mul.1 (mem_NG_of_ratG_mem hN)
    obtain ⟨c, -, e2⟩ := exists_oddUnipotent_eq_vectorUnipotent_mul y b h
    have hV : rG u ∈ LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1 := mem_adelicColumnRadical.2 (by rw [jH_rG_eq_map]; exact col_of_uni (uni_map hu))
    have hU : iH (nH c) ∈ SiegelUnipotentRadical n (AdeleRingProduct E) := mem_siegelRadical_iff₂.2 ⟨_, (mapEvenUnitary_siegelUnipotent _ _ _).symm⟩
    refine ⟨(⟨⟨rG u, hV⟩, Subgroup.mem_subgroupOf.2 (mem_ΓL.2 ⟨u, rfl⟩)⟩, ⟨RankinSelbergTheory.rv y, y, rfl⟩,
      ⟨⟨iH (nH c), hU⟩, Subgroup.mem_subgroupOf.2 (mem_ΓH.2 ⟨_, rfl⟩)⟩), ?_⟩
    refine Subtype.ext (Subtype.ext ?_)
    show mG (jH (rG u)) * (uX (RankinSelbergTheory.rv y) * emb (iH (nH c))) = rationalPointsToAdelic₂ g
    rw [e, e2, map_mul, map_mul, ratG_uX, jH_rG_eq_map]
    congr 1
    · exact (mapOddUnitary_oddLevi _ _ _).symm
    · congr 1
      exact (mapOddUnitary_emb _ _ _).symm
end UnitaryWhittaker.UnipotentLayerIntegration
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnipotentLayerIntegration
open SymplecticTransfer UnitaryLift
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (jH)
variable {n : ℕ}
section gen
variable {A : Type} [CommRing A] [StarRing A] (t : Fin n → A) (b h) (a : GL (Fin n) A) (i j : Fin n)
theorem mat_uG_mul_mG_inl_inl : UnitaryLift.mat (uG t b h * mG a) (.inl (.inl i)) (.inl (.inl j)) = a.val i j := by
  simp [mat_mul, mat_oddLevi, mat_oddUnipotent, Matrix.mul_apply, Fintype.sum_sum_type, one_apply, -Matrix.coe_units_inv]
theorem mat_uG_mul_mG_inl_inr : UnitaryLift.mat (uG t b h * mG a) (.inl (.inr i)) (.inl (.inr j)) = (a⁻¹).valᴴ i j := by
  simp [mat_mul, mat_oddLevi, mat_oddUnipotent, Matrix.mul_apply, Fintype.sum_sum_type, one_apply, -Matrix.coe_units_inv]
theorem mat_uG_mul_mG_inr : UnitaryLift.mat (uG t b h * mG a) (.inr ()) (.inl (.inr j)) = (t ᵥ* (a⁻¹).valᴴ) j := by
  simp [mat_mul, mat_oddLevi, mat_oddUnipotent, Matrix.mul_apply, Fintype.sum_sum_type, one_apply, vecMul, dotProduct, -Matrix.coe_units_inv]
theorem vec_back : (t ᵥ* (a⁻¹).valᴴ) ᵥ* a.valᴴ = t := by
  rw [vecMul_vecMul, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, vecMul_one]
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem exists_emb_nH_mul_uX_eq_uG (c : Skew n (AdeleRingProduct E)) (t : Fin n → AdeleRingProduct E) : ∃ b h, emb (UnitaryLift.nH c) * uX t = uG t b h :=
  ⟨_, Four.add_skew (Four.bX_add_conjTranspose t) c, by rw [Four.uX_eq_uG, Four.emb_nH_mul_uG _ _ _ _ (Four.add_skew (Four.bX_add_conjTranspose t) c)]⟩
theorem prop (K : Set (OddUnitaryBorelRadical n (AdeleRingProduct E))) (hK : IsCompact K) : ∃ (Cv : Set (LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1)) (Ct : Set (Fin n → AdeleRingProduct E))
    (Cu : Set (SiegelUnipotentRadical n (AdeleRingProduct E))), IsCompact Cv ∧ IsCompact Ct ∧ IsCompact Cu ∧
      ∀ v t x, UnipotentProductMap (mm E n) (uu E n) (ee E n) (v, t, x) ∈ K → v ∈ Cv ∧ t ∈ Ct ∧ x ∈ Cu := by
  have ce : ∀ a c, Continuous fun g : OddUnitaryBorelRadical n (AdeleRingProduct E) => UnitaryLift.mat g.1 a c := fun a c =>
    (continuous_id.matrix_elem a c).comp (UnitaryWhittaker.mat_cont.comp continuous_subtype_val)
  set f1 : OddUnitaryBorelRadical n (AdeleRingProduct E) → Matrix (Fin n) (Fin n) (AdeleRingProduct E) := fun g => of fun i j => UnitaryLift.mat g.1 (.inl (.inl i)) (.inl (.inl j))
  set f2 : OddUnitaryBorelRadical n (AdeleRingProduct E) → Matrix (Fin n) (Fin n) (AdeleRingProduct E) := fun g => of fun i j => UnitaryLift.mat g.1 (.inl (.inr i)) (.inl (.inr j))
  set f3 : OddUnitaryBorelRadical n (AdeleRingProduct E) → Fin n → AdeleRingProduct E := fun g j => UnitaryLift.mat g.1 (.inr ()) (.inl (.inr j))
  have c1 : Continuous f1 := continuous_matrix fun i j => ce _ _
  have c2 : Continuous fun g => (f2 g)ᴴ := (continuous_matrix fun i j => ce _ _ : Continuous f2).matrix_conjTranspose
  have c3 : Continuous f3 := continuous_pi fun j => ce _ _
  have emV : IsClosedEmbedding fun v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1 => jH v.1 :=
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosedEmbedding_jH.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.isClosed_adelicUnipotentRadicalGL _).isClosedEmbedding_subtypeVal
  set Cv : Set (LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1) := (fun v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1 => ((jH v.1).val, ((jH v.1)⁻¹).val)) ⁻¹' ((f1 '' K) ×ˢ ((fun g => (f2 g)ᴴ) '' K))
  have hCv : IsCompact Cv :=
    (gl_closedEmb.comp emV).isCompact_preimage ((hK.image c1).prod (hK.image c2))
  set Ct : Set (Fin n → AdeleRingProduct E) := (fun p : (Fin n → AdeleRingProduct E) × LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1 => p.1 ᵥ* (jH p.2.1).valᴴ) '' ((f3 '' K) ×ˢ Cv)
  have hCt : IsCompact Ct := ((hK.image c3).prod hCv).image (Continuous.matrix_vecMul continuous_fst
    (Units.continuous_val.comp (emV.continuous.comp continuous_snd)).matrix_conjTranspose)
  set K' : Set (AdelicOddUnitary E n) := (fun p : OddUnitaryBorelRadical n (AdeleRingProduct E) × LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1 × (Fin n → AdeleRingProduct E) => p.1.1 * (mG (jH p.2.1.1))⁻¹ * (uX p.2.2)⁻¹) ''
    (K ×ˢ (Cv ×ˢ Ct))
  have hK' : IsCompact K' := (hK.prod (hCv.prod hCt)).image (by
    have h1 : Continuous fun v : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n E 1 => mG (jH v.1) := continuous_subtype_val.comp continuous_mm₃
    exact ((continuous_subtype_val.comp continuous_fst).mul (h1.comp (continuous_fst.comp continuous_snd)).inv).mul
      (Four.continuous_uX.comp (continuous_snd.comp continuous_snd)).inv)
  have emU : IsClosedEmbedding fun x : SiegelUnipotentRadical n (AdeleRingProduct E) => emb x.1 :=
    emb_closedEmb.comp (UnitaryWhittaker.isClosed_unipotentRadical _).isClosedEmbedding_subtypeVal
  refine ⟨Cv, Ct, _, hCv, hCt, emU.isCompact_preimage hK', fun v t x hg => ?_⟩
  obtain ⟨c, hc⟩ := mem_siegelRadical_iff₂.1 x.2
  obtain ⟨b, h, e⟩ := exists_emb_nH_mul_uX_eq_uG c t
  set a := jH v.1
  have eg : (UnipotentProductMap (mm E n) (uu E n) (ee E n) (v, t, x)).1 = uG t b h * mG a := by
    rw [← e, hc]; rfl
  have hv : v ∈ Cv := by
    refine ⟨⟨_, hg, ?_⟩, ⟨_, hg, ?_⟩⟩
    · exact Matrix.ext fun i j => by simp only [f1, eg]; exact mat_uG_mul_mG_inl_inl _ _ _ _ _ _
    · have e2 : f2 (UnipotentProductMap (mm E n) (uu E n) (ee E n) (v, t, x)) = (a⁻¹).valᴴ :=
        Matrix.ext fun i j => by simp only [f2, eg]; exact mat_uG_mul_mG_inl_inr _ _ _ _ _ _
      show (f2 (UnipotentProductMap (mm E n) (uu E n) (ee E n) (v, t, x)))ᴴ = _
      rw [e2, conjTranspose_conjTranspose]
  have ht : t ∈ Ct := ⟨(f3 (UnipotentProductMap (mm E n) (uu E n) (ee E n) (v, t, x)), v), ⟨⟨_, hg, rfl⟩, hv⟩, by
    have e3 : f3 (UnipotentProductMap (mm E n) (uu E n) (ee E n) (v, t, x)) = t ᵥ* (a⁻¹).valᴴ :=
      funext fun j => by simp only [f3, eg]; exact mat_uG_mul_mG_inr _ _ _ _ _
    show f3 (UnipotentProductMap (mm E n) (uu E n) (ee E n) (v, t, x)) ᵥ* a.valᴴ = t
    rw [e3]; exact vec_back _ _⟩
  refine ⟨hv, ht, ⟨(_, v, t), ⟨hg, hv, ht⟩, ?_⟩⟩
  show (emb x.1 * uX t * mG a) * (mG a)⁻¹ * (uX t)⁻¹ = emb x.1
  group
end UnitaryWhittaker.UnipotentLayerIntegration
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnfoldingIntegrals
open SymplecticTransfer UnitaryLift UnitaryWhittaker.UnipotentLayerIntegration
set_option synthInstance.maxHeartbeats 400000 in
theorem stMeasN' (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : StMeasN' E n := by
  intro ν F q νU FU qU FX hFX hX1 h hc hi
  have q1 := LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (n := n) (F := E) 1
  have := q.1
  have := q.isRight
  have := qU.1
  have := qU.isRight
  have := q1.1
  have := q1.isRight
  obtain ⟨K, hK, hFK⟩ := q.2.2.2
  exact UnipotentLayerIntegration.main (lay (E := E) (n := n)) measurable_Ph prop q1.2.1 hFX qU.2.1 (fun δ hδ G hG => ha hδ hG)
    (fun δ hδ G hG => hb qU hδ hG) mm_mul_uu_mul_ee_mem_Gn bij_q ν q.2.1 q.2.2.1 q1.2.2.1 hX1 qU.2.2.1 hK hFK
    (G := fun u => h u.1) (hc.comp continuous_subtype_val)
    (fun γ hγ x => hi γ.1 ⟨Subgroup.mem_subgroupOf.1 hγ, γ.2⟩ x.1 x.2)
theorem tMeasN' : TMeasN' := fun _ E _ _ _ n _ _ => stMeasN' E n
end UnitaryWhittaker.UnfoldingIntegrals
end
end
