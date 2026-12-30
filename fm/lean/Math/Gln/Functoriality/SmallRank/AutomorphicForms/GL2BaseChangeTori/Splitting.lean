import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.SplittingStatement
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.EllipticCentraliserCocompact
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SplitCentreIntegral
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglands.ApproximateIdentities
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ProductFunctions
import Gln.Functoriality.SmallRank.PadicGroups.Iwahori.MinusculeOperators
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.SchwartzBruhatPureTensors
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.PartialFourierTransforms
import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.LocalTorusAction
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem exists_isSplittingAt (S : Finset (Pl K)) : ∃ s : Spl (G K n) (G1 n S), IsSplittingAt s := by
  obtain ⟨e, he⟩ := (SimpleTraceFormula.soft K n).spl S
  refine ⟨⟨(MonoidHom.snd _ _).comp (e.toMonoidHom.comp (MonoidHom.snd _ _)),
    (MonoidHom.inr _ _).comp (e.symm.toMonoidHom.comp (MonoidHom.inr _ _)), ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact continuous_snd.comp (e.continuous.comp continuous_snd)
  · exact continuous_const.prodMk (e.symm.continuous.comp (continuous_const.prodMk continuous_id))
  · intro a
    show (e (e.symm (1, a))).2 = a
    simp
  · intro a y hy
    have hy' : (e y.2).2 = 1 := hy
    refine Prod.ext ?_ (e.injective ?_)
    · show 1 * y.1 = y.1 * 1
      simp
    · show e (e.symm (1, a) * y.2) = e (y.2 * e.symm (1, a))
      simp only [map_mul, e.apply_symm_apply]
      exact Prod.ext (by simp) (by simp [hy'])
  · exact fun x v => (he x.2).1 v
  · refine fun a => ⟨rfl, fun w hw => ?_⟩
    have := (he (e.symm (1, a))).2 w hw
    rw [e.apply_symm_apply] at this
    exact this.symm.trans (map_one _)
theorem det_j {S : Finset (Pl K)} {s : Spl (G K n) (G1 n S)} (h : IsSplittingAt s) (a : G1 n S) :
    adelicDet (s.j a) = ∏ v : S, localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v)) := by
  refine Prod.ext ?_ (Units.ext (ext_ev fun w => ?_))
  · rw [Prod.fst_prod, Finset.prod_eq_one (f := fun v : S => (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v))).1) fun _ _ => rfl]
    simp only [adelicDet, (h.2 a).1]
    exact Prod.ext (funext fun _ => map_one _) (funext fun _ => map_one _)
  · have e : ev w (adelicDet (s.j a)).2.val = (cp w (s.j a).2).val.det := (RingHom.map_det (ev w) _)
    rw [e, Prod.snd_prod, Units.coe_prod, map_prod]
    by_cases hw : w ∈ S
    · rw [Finset.prod_eq_single (⟨w, hw⟩ : S) (fun v _ hv => ?_) (by simp)]
      · rw [← h.1 (s.j a) ⟨w, hw⟩, s.pj]
        exact (ev_update_self _ _ _).symm
      · exact (ev_update_ne (fun e => hv (Subtype.ext e.symm)) _ _).trans (map_one _)
    · rw [(h.2 a).2 w hw, Finset.prod_eq_one fun v _ => ?_]
      · simp
      · exact (ev_update_ne (fun e : w = v.1 => hw (e ▸ v.2)) _ _).trans (map_one _)
theorem mem_adelicCentraliser_iff_commute (γ : SquareMatrix₅ K n) (h : γ.det ≠ 0) (x : G K n) : x ∈ AdelicCentraliser γ ↔ Commute x (γG γ h) := by
  show Commute (adelicMatrixHom₂ x) (adelicMatrixHom₂ (γG γ h)) ↔ _
  exact ⟨fun e => RankinSelbergTheory.vG_injective (by rw [map_mul, map_mul]; exact e), fun e => e.map adelicMatrixHom₂⟩
theorem sec : SplittingAndTorusExistence := fun K _ _ n => by
  refine ⟨exists_isSplittingAt, fun S s h a => ⟨fun χ => by rw [det_j h, map_prod], ?_⟩, fun γ h hn hi => ?_⟩
  · rw [ad, det_j h]
    induction (Finset.univ : Finset S) using Finset.induction_on with
    | empty => simp [ideleNorm_one₂]
    | insert v t hv ih => rw [Finset.prod_insert hv, Finset.prod_insert hv, ideleNorm_mul₃, ih, ideleNorm_localIdeleInclusion]; rfl
  · have e : AdelicCentraliser γ = SimpleTraceFormula.ElementCentralizer (γG γ h) := Subgroup.ext fun x => (mem_adelicCentraliser_iff_commute γ h x).trans (by
      rw [Subgroup.mem_centralizer_singleton_iff]; rfl)
    obtain ⟨h1, h2, -⟩ := (SimpleTraceFormula.ap SimpleTraceFormula.soft SimpleTraceFormula.conjugationProperFinitePlace_holds K n hn).2.2.2 1 one_pos (GeneralLinearGroup.mkOfDetNeZero γ h) hi
    exact ⟨mem_adelicCentraliser_iff_commute γ h, e ▸ h2, e ▸ h1⟩
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
section abs
variable {A A₁ : Type} [Group A] [TopologicalSpace A] [Group A₁] [TopologicalSpace A₁] (s : Spl A A₁)
theorem Spl.j_r (x : A) : s.j (s.p x) * (s.r x).1 = x := by simp [Spl.r]
theorem Spl.r_mul (x y : A) : s.r (x * y) = s.r x * s.r y := Subtype.ext (by
  have h := (s.com (s.p y)⁻¹ _ (s.r x).2).eq
  simp only [Spl.r, map_mul, map_inv, Subgroup.coe_mul, _root_.mul_inv_rev] at h ⊢
  rw [← mul_assoc ((s.j (s.p x))⁻¹ * x), ← h]; group)
theorem Spl.r_j (a : A₁) : s.r (s.j a) = 1 := Subtype.ext (by simp [Spl.r, s.pj])
theorem Spl.r_k (y : s.p.ker) : s.r y.1 = y := Subtype.ext (by simp [Spl.r, show s.p y.1 = 1 from y.2])
theorem Spl.r_inv (x : A) : s.r x⁻¹ = (s.r x)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← s.r_mul, inv_mul_cancel, ← map_one s.j, s.r_j])
theorem Spl.projection_inclusion_mul_ker (a : A₁) (y : s.p.ker) : s.p (s.j a * y.1) = a := by simp [s.pj, show s.p y.1 = 1 from y.2]
theorem Spl.retraction_inclusion_mul_ker (a : A₁) (y : s.p.ker) : s.r (s.j a * y.1) = y := by rw [s.r_mul, s.r_j, s.r_k, one_mul]
theorem Spl.lg [MeasurableSpace A] [LG A] [MeasurableSpace A₁] [LG A₁] : LG s.p.ker := SimpleTraceFormula.LG.sub _ (isClosed_singleton.preimage s.cp)
theorem cont_d [MeasurableSpace A] [LG A] : Continuous (fun z : s.p.ker × s.p.ker => z.1.1) ∧ Continuous (fun z : s.p.ker × s.p.ker => z.2.1) ∧
    Continuous (fun z : s.p.ker × s.p.ker => (z.1.1, z.1.1 * z.2.1)) ∧ Continuous (fun z : s.p.ker × s.p.ker => z.1 * z.2⁻¹) ∧
    (∀ y : s.p.ker, Continuous fun b : s.p.ker => (y.1, y.1 * b.1)) ∧ (∀ y : s.p.ker, Continuous fun b => y * b) ∧
    (∀ y : A, Continuous fun a => s.j a * y) ∧ Continuous fun z : A₁ × s.p.ker × s.p.ker => s.j z.1 * (z.2.1 * z.2.2⁻¹).1 :=
  ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, fun _ => by fun_prop, fun _ => by fun_prop,
    fun _ => s.cj.mul continuous_const, (s.cj.comp continuous_fst).mul (by fun_prop)⟩
theorem centraliser_locallyCompactGroup [MeasurableSpace A] [LG A] {T : Subgroup A} {γ : A} (h : ∀ x, x ∈ T ↔ Commute x γ) : LG T := SimpleTraceFormula.LG.sub _ (by
  have : (T : Set A) = {x | x * γ = γ * x} := Set.ext h
  rw [this]; exact isClosed_eq (by fun_prop) (by fun_prop))
end abs
section gen
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cv_vecMul_vG_eq (v : Pl K) (x : AdelicRowVector K (Fin n)) (g : G K n) : cv v (x ᵥ* adelicMatrixHom₂ g) = cv v x ᵥ* (cp v g.2).val := by
  funext i; simp only [cv, vecMul, dotProduct, Prod.snd_sum, map_sum, Prod.snd_mul, map_mul]; rfl
theorem localComponent_adelicMatrix_mulVec (v : Pl K) (x : AdelicRowVector K (Fin n)) (g : G K n) : cv v (adelicMatrixHom₂ g *ᵥ x) = (cp v g.2).val *ᵥ cv v x := by
  funext i; simp only [cv, mulVec, dotProduct, Prod.snd_sum, map_sum, Prod.snd_mul, map_mul]; rfl
theorem inf_r (x : AdelicRowVector K (Fin n)) (g g' : G K n) (h : g.1 = g'.1) : RankinSelbergTheory.inf (x ᵥ* adelicMatrixHom₂ g) = RankinSelbergTheory.inf (x ᵥ* adelicMatrixHom₂ g') := by
  funext i; simp only [RankinSelbergTheory.inf, vecMul, dotProduct, Prod.fst_sum, Prod.fst_mul]
  exact Finset.sum_congr rfl fun j _ => by simp only [adelicMatrixHom₂, MonoidHom.coe_mk, OneHom.coe_mk, of_apply, h]
theorem inf_c (x : AdelicRowVector K (Fin n)) (g g' : G K n) (h : g.1 = g'.1) : RankinSelbergTheory.inf (adelicMatrixHom₂ g *ᵥ x) = RankinSelbergTheory.inf (adelicMatrixHom₂ g' *ᵥ x) := by
  funext i; simp only [RankinSelbergTheory.inf, mulVec, dotProduct, Prod.fst_sum, Prod.fst_mul]
  exact Finset.sum_congr rfl fun j _ => by simp only [adelicMatrixHom₂, MonoidHom.coe_mk, OneHom.coe_mk, of_apply, h]
theorem pt_congr {S S' : Finset (Pl K)} (hS : S ⊆ S') (P Q B) {x x' y y' : AdelicRowVector K (Fin n)} (h1 : RankinSelbergTheory.inf x = RankinSelbergTheory.inf x')
    (h2 : RankinSelbergTheory.inf y = RankinSelbergTheory.inf y') (h3 : ∀ v ∉ S, cv v x = cv v x') (h4 : ∀ v ∉ S, cv v y = cv v y') :
    pt S S' P Q B x y = pt S S' P Q B x' y' := by
  unfold pt
  rw [h1, h2, Finset.prod_congr rfl fun v hv => by rw [h3 v (Finset.mem_sdiff.1 hv).2, h4 v (Finset.mem_sdiff.1 hv).2]]
  congr 2
  exact propext (forall_congr' fun v => forall_congr' fun hv => by rw [h3 v fun e => hv (hS e), h4 v fun e => hv (hS e)])
theorem tw_mul (t t' x x' : G K n) (Ψ : AdelicRowColumn K n → ℂ) : tw (t * x) (t' * x') Ψ = tw t t' (tw x x' Ψ) := by
  funext p
  simp only [tw, Sum.elim_comp_inl, Sum.elim_comp_inr, map_mul, _root_.mul_inv_rev, vecMul_vecMul, mulVec_mulVec]
theorem tw_one (Ψ : AdelicRowColumn K n → ℂ) : tw 1 1 Ψ = Ψ := by
  funext p; simp only [tw, inv_one, map_one, vecMul_one, one_mulVec, Sum.elim_comp_inl_inr]
theorem mu_mul (C : UnitaryIdeleCharacterPair K) (x y : G K n) : C.mu (x * y) = C.mu x * C.mu y := by
  simp only [UnitaryIdeleCharacterPair.mu, adelicDet_mul, map_mul, Units.val_mul]; exact mul_div_mul_comm ..
theorem mu_one (C : UnitaryIdeleCharacterPair K) : C.mu (1 : G K n) = 1 := by simp [UnitaryIdeleCharacterPair.mu, adelicDet_one]
theorem mu_cont (C : UnitaryIdeleCharacterPair K) : Continuous (C.mu : G K n → ℂ) :=
  (Units.continuous_val.comp (C.c₁.comp continuous_adelicDet)).div (Units.continuous_val.comp (C.c₂.comp continuous_adelicDet)) fun _ => Units.ne_zero _
def lam (C : UnitaryIdeleCharacterPair K) (B : G K n) : ℂ := (C.χ₂ (adelicDet B) * √(ad B) : ℂ)⁻¹
theorem lam_cont (C : UnitaryIdeleCharacterPair K) : Continuous (lam C : G K n → ℂ) :=
  ((Units.continuous_val.comp (C.c₂.comp continuous_adelicDet)).mul (Complex.continuous_ofReal.comp RankinSelbergTheory.ad_cont.sqrt)).inv₀ fun x =>
    mul_ne_zero (Units.ne_zero _) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (RankinSelbergTheory.ad_pos x)).ne')
theorem lam_one (C : UnitaryIdeleCharacterPair K) : lam C (1 : G K n) = 1 := by simp [lam, adelicDet_one, ad, ideleNorm_one₂]
theorem IsUniformlyRapidFamily.comp {Ω Ω' ι : Type} [TopologicalSpace Ω] [TopologicalSpace Ω'] [Fintype ι] [DecidableEq ι] {Ψ : Ω → AdelicRowVector K ι → ℂ}
    (h : IsUniformlyRapidFamily Ψ) {f : Ω' → Ω} (hf : Continuous f) : IsUniformlyRapidFamily fun ω => Ψ (f ω) :=
  ⟨h.1.comp (hf.prodMap continuous_id), fun Q hQ => by
    obtain ⟨N, hN, H⟩ := h.2 _ (hQ.image hf)
    exact ⟨N, hN, fun k => (H k).imp fun A hA ω hω => hA _ ⟨ω, hω, rfl⟩⟩⟩
variable {S : Finset (Pl K)} {s : Spl (G K n) (G1 n S)}
theorem mu_j (h : IsSplittingAt s) (C : UnitaryIdeleCharacterPair K) (a : G1 n S) : C.mu (s.j a) = mu1 C a := by
  simp only [UnitaryIdeleCharacterPair.mu, det_j h, map_prod, Units.coe_prod, mu1, Finset.prod_div_distrib]
theorem p_gam (h : IsSplittingAt s) (γ : SquareMatrix₅ K n) (hγ) (v : S) : (s.p (γG γ hγ) v).val = gL v.1 γ := by rw [h.1]; rfl
theorem cp_eq_one_of_mem_ker (h : IsSplittingAt s) (y : s.p.ker) (v : S) : cp v.1 y.1.2 = 1 := by rw [← h.1, show s.p y.1 = 1 from y.2]; rfl
theorem ph0_tw (h : IsSplittingAt s) (C : UnitaryIdeleCharacterPair K) (μ₁ β) (γ : SquareMatrix₅ K n) (g) (y z : s.p.ker) :
    tw y.1 z.1 (ph0 (S := S) C μ₁ β γ g) = ph0 (S := S) C μ₁ β γ g := by
  funext p
  simp only [tw, ph0, Sum.elim_comp_inl, Sum.elim_comp_inr, cv_vecMul_vG_eq, localComponent_adelicMatrix_mulVec, cp_eq_one_of_mem_ker h, ← Subgroup.coe_inv, Units.val_one, vecMul_one, one_mulVec]
theorem pt_j (h : IsSplittingAt s) {S' : Finset (Pl K)} (hS : S ⊆ S') (P Q B) (a : G1 n S) (y z : G K n) (u w : AdelicRowVector K (Fin n)) :
    pt S S' P Q B (u ᵥ* adelicMatrixHom₂ (s.j a * y)) (adelicMatrixHom₂ z⁻¹ *ᵥ (adelicMatrixHom₂ (s.j a * y)⁻¹ *ᵥ w)) = pt S S' P Q B (u ᵥ* adelicMatrixHom₂ y) (adelicMatrixHom₂ (y * z)⁻¹ *ᵥ w) := by
  rw [mulVec_mulVec, ← map_mul]
  refine pt_congr hS P Q B (inf_r _ _ _ ?_) (inf_c _ _ _ ?_) (fun v hv => ?_) fun v hv => ?_
  · simp [(h.2 a).1]
  · simp [(h.2 a).1]
  · rw [cv_vecMul_vG_eq, cv_vecMul_vG_eq, Prod.snd_mul, map_mul, (h.2 a).2 v hv, one_mul]
  · rw [localComponent_adelicMatrix_mulVec, localComponent_adelicMatrix_mulVec]; simp only [Prod.snd_mul, Prod.snd_inv, map_mul, map_inv, (h.2 a).2 v hv, one_mul, _root_.mul_inv_rev, inv_one, mul_one]
theorem g_j (h : IsSplittingAt s) (γ : SquareMatrix₅ K n) (hγ) (a : G1 n S) (y : s.p.ker) (u w : AdelicRowVector K (Fin n)) (v : S) :
    mk (s.p ((s.j a * y.1)⁻¹ * γG γ hγ * (s.j a * y.1)) v).val (cv v.1 (u ᵥ* adelicMatrixHom₂ (s.j a * y.1))) (cv v.1 (adelicMatrixHom₂ (s.j a * y.1)⁻¹ *ᵥ w)) =
      act (a v) (mk (gL v.1 γ) (cv v.1 u) (cv v.1 w)) := by
  rw [cv_vecMul_vG_eq, localComponent_adelicMatrix_mulVec, ← h.1, ← h.1, map_mul, map_mul, map_inv, s.projection_inclusion_mul_ker, ← p_gam h γ hγ]; rfl
theorem exists_finset_localCharacter_eq_one (t : K) (ht : t ≠ 0) : ∃ S₁ : Finset (Pl K), ∀ S' ⊇ S₁, thS S' t = 1 := by
  have h := (AutomorphicRepresentationsGL.ev_int (algebraMap K (FiniteAdeles₄ K) t)).and (AutomorphicRepresentationsGL.ev_int (algebraMap K (FiniteAdeles₄ K) t⁻¹))
  refine ⟨h.toFinset, fun S' hS => if_pos ⟨ht, fun v hv => ?_⟩⟩
  have h2 : ‖algebraMap K (Fv K v) t‖ ≤ 1 ∧ ‖algebraMap K (Fv K v) t⁻¹‖ ≤ 1 := by
    by_contra e; exact hv (hS (h.mem_toFinset.2 e))
  rw [map_inv₀, norm_inv] at h2
  exact le_antisymm h2.1 ((inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero _).2 ht))).1 h2.2)
end gen
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n} {S S₀ : Finset (AutomorphicTensorProduct.Pl k)}
  {s : Spl (G k n) (G1 n S)}
theorem voronoiDifference_zero (Fm : Fr h θ γ) (C' m) : VoronoiDifference Fm C' m 0 = 0 := by
  have : Fm.pull 0 = 0 := rfl
  have e : swappedFourierTransform (0 : V2 L → ℂ) = 0 := funext fun p => by simp [swappedFourierTransform]
  simp [VoronoiDifference, this, e, VoronoiWhittakerFunction]
theorem xdL (xd : VoronoiDefectExchange) (Fm : Fr h θ γ) {C C'} (hN : IsNormPullbackCharacters h C C') {m : Measure (IdeleGroup₃ L)} (hm : m.IsHaarMeasure)
    (Ω : Type) [Group Ω] [TopologicalSpace Ω] [MeasurableSpace Ω] [LG Ω] (Ψ : Ω → AdelicRowColumn k n → ℂ) (u : IsUniformlyRapidFamily Ψ) (u' : IsUniformlyRapidFamily fun ω => RowColumnPairFourier 1 (Ψ ω)) :
    Continuous (fun ω => VoronoiDifference Fm C' m (Ψ ω)) ∧ ∀ (μ : Measure Ω) [μ.IsHaarMeasure] (ρ : Ω → ℝ) (f : Ω → ℂ), IsNonnegCompactlySupported ρ → Continuous f →
      VoronoiDifference Fm C' m (fun p => ∫ ω, ρ ω * f ω * Ψ ω p ∂μ) = ∫ ω, ρ ω * f ω * VoronoiDifference Fm C' m (Ψ ω) ∂μ :=
  have H := (xd k L h n θ γ Fm C C' hN m hm).2 Ω Ψ u u'
  ⟨H.1, fun μ _ ρ f hρ hf => H.2 μ _ ((Complex.continuous_ofReal.comp hρ.1).mul hf) (hρ.2.1.comp_left (g := Complex.ofReal) rfl).mul_right⟩
theorem inner (xd : VoronoiDefectExchange) (Fm : Fr h θ γ) {C C'} (hN : IsNormPullbackCharacters h C C') {m : Measure (IdeleGroup₃ L)} (hm : m.IsHaarMeasure) (hs : IsSplittingAt s) (hS : S ⊆ S₀)
    (hγ : γ.det ≠ 0) {μ₁ : Measure (G1 n S)} [μ₁.IsHaarMeasure] {μ₂ : Measure s.p.ker} [μ₂.IsHaarMeasure] {β} (hβ : IsNonnegCompactlySupported β) {g P Q B} {Θ : AdelicRowColumn k n → ℂ}
    (hΘ : Θ = fun p => ph0 C μ₁ β γ g p * pt S S₀ P Q B (p ∘ .inl) (p ∘ .inr))
    (u1 : IsUniformlyRapidFamily fun z : G k n × G k n => tw z.1 z.2 Θ) (u2 : IsUniformlyRapidFamily fun z : G k n × G k n => RowColumnPairFourier 1 (tw z.1 z.2 Θ))
    {Ψ : G k n → AdelicRowColumn k n → ℂ} (u3 : IsUniformlyRapidFamily Ψ) (u4 : IsUniformlyRapidFamily fun x => RowColumnPairFourier 1 (Ψ x)) {c : ℂ} (y : s.p.ker) {ρ : s.p.ker → ℝ} (hρ : IsNonnegCompactlySupported ρ)
    (e : ∀ a p, Ψ (s.j a * y.1) p = c * (∏ v : S, g v.1 (act (a v) (mk (gL v.1 γ) (cv v.1 (p ∘ .inl)) (cv v.1 (p ∘ .inr))))) *
      ∫ b : s.p.ker, ρ b * pt S S₀ P Q B (p ∘ .inl ᵥ* adelicMatrixHom₂ y.1) (adelicMatrixHom₂ (y.1 * b.1)⁻¹ *ᵥ p ∘ .inr) * lam C b.1 ∂μ₂) :
    ∫ a, β a * (C.mu (s.j a * y.1) * VoronoiDifference Fm C' m (Ψ (s.j a * y.1))) ∂μ₁ =
      c * ∫ b : s.p.ker, ρ b * (C.mu y.1 * lam C b.1 * VoronoiDifference Fm C' m (tw y.1 (y.1 * b.1) Θ)) ∂μ₂ := by
  have : LG s.p.ker := s.lg
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := cont_d s
  have cj := c7 y.1
  have cb := c5 y
  have h1 := (xdL xd Fm hN hm (G1 n S) _ (u3.comp cj) (u4.comp cj)).2 μ₁ β (fun a => C.mu (s.j a * y.1)) hβ ((mu_cont C).comp cj)
  have h2 := (xdL xd Fm hN hm s.p.ker _ (u1.comp cb) (u2.comp cb)).2 μ₂ ρ (fun b => c * C.mu y.1 * lam C b.1) hρ
    (continuous_const.mul ((lam_cont C).comp continuous_subtype_val))
  simp only [← mul_assoc] at h1 h2 ⊢
  rw [← h1, ← integral_const_mul]
  refine Eq.trans ?_ (h2.trans (integral_congr_ae (.of_forall fun b => by ring)))
  congr 1
  funext p
  have e2 : ∀ b : s.p.ker, tw y.1 (y.1 * b.1) Θ p =
      ph0 C μ₁ β γ g p * pt S S₀ P Q B (p ∘ .inl ᵥ* adelicMatrixHom₂ y.1) (adelicMatrixHom₂ (y.1 * b.1)⁻¹ *ᵥ p ∘ .inr) := fun b => by
    rw [← ph0_tw hs C μ₁ β γ g y (y * b), hΘ]; rfl
  simp only [e, e2, mu_mul, mu_j hs]
  set I := ∫ b : s.p.ker, ρ b * pt S S₀ P Q B (p ∘ .inl ᵥ* adelicMatrixHom₂ y.1) (adelicMatrixHom₂ (y.1 * b.1)⁻¹ *ᵥ p ∘ .inr) * lam C b.1 ∂μ₂ with hI
  trans ph0 C μ₁ β γ g p * (c * C.mu y.1 * I)
  · rw [ph0, ← integral_mul_const]; exact integral_congr_ae (.of_forall fun a => by ring)
  · rw [hI, ← integral_const_mul, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun a => by ring)
theorem red_ne {C : UnitaryIdeleCharacterPair k} {μ : Measure (G k n)} {f a x y} (e : Red C μ f a x y ≠ 0) : ∃ B w, f (a * B, B, x, w) ≠ 0 := by
  by_contra! H; exact e (by simp [Red, H])
set_option maxHeartbeats 800000 in
theorem piece (ab : SplittingUnfolding) (li : ApproximateIdentityLimit) (di : IsolationOfCharpoly) (tp : TestDataExistence) (rf : ReductionFactorises) (tw' : UniformRapidBounds) (iv : TorusInvarianceOfDifference) (xd : VoronoiDefectExchange) (lo : CharpolyLocalisation) (sg : SchwartzClosure) (ss : SchwartzSliceFourier)
    (Fm : Fr h θ γ) {C C'} (hN : IsNormPullbackCharacters h C C') {m : Measure (IdeleGroup₃ L)} (hm : m.IsHaarMeasure) (hs : IsSplittingAt s) (hS : S ⊆ S₀)
    (hγ : γ.det ≠ 0) (hn : 0 < n) (hi : Irreducible γ.charpoly) {μ : Measure (G k n)} [μ.IsHaarMeasure] {μ₁ : Measure (G1 n S)}
    [μ₁.IsHaarMeasure] {μ₂ : Measure s.p.ker} [μ₂.IsHaarMeasure] (pm : IsSplitProductMeasure s μ μ₁ μ₂) {ν₁ : Measure (SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)))}
    (hν₁ : ν₁.IsHaarMeasure) {β g} (hβ : IsBruhatFunctionOnOrbit (s.p (γG γ hγ)) ν₁ g β) {F v₂ v₃ t₂ t₃} (hF : ∀ v ∈ S, IsLocalReduction C (F v) (g v))
    (ti : GlobalIdentityWithComponentsAt C S F v₂ v₃ t₂ t₃) {P Q B} (hB : ∀ v ∈ S₀ \ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (B v)) {Θ : AdelicRowColumn k n → ℂ}
    (hΘ : Θ = fun p => ph0 C μ₁ β γ g p * pt S S₀ P Q B (p ∘ .inl) (p ∘ .inr)) (r1 : Rap Θ) (r2 : Rap (RowColumnPairFourier 1 Θ)) :
    VoronoiDifference Fm C' m Θ = 0 := by
  have : LG s.p.ker := s.lg
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := cont_d s
  have : SimpleTraceFormula.IsTwoSidedHaarMeasure μ := SimpleTraceFormula.Soft.isTwoSidedHaarMeasure_adelicGL μ
  obtain ⟨z1, z2, z3⟩ := (sec k n).2.2 γ hγ hn hi
  obtain ⟨u1, u2⟩ := (tw' k n).2 Θ r1 r2
  have X := xdL xd Fm hN hm
  have I := iv k L h n θ γ Fm C C' hN m
  obtain ⟨c, hc, hrf⟩ := rf k n C S s F g μ μ₁ μ₂ hs hF ‹_› ‹_› pm
  have key := li _ _ s μ₂ (γG γ hγ) (AdelicCentraliser γ) (fun y b => C.mu y.1 * lam C b.1 * VoronoiDifference Fm C' m (tw y.1 (y.1 * b.1) Θ)) ‹_› z1 z3 ?_ ?_ ?_
  · simpa [mu_one, lam_one, tw_one] using key
  · have : LG (s.p.ker × s.p.ker) := SimpleTraceFormula.LG.prod
    have q := (X (s.p.ker × s.p.ker) _ (u1.comp c3) (u2.comp c3)).1
    exact (((mu_cont C).comp c1).mul ((lam_cont C).comp c2)).mul q
  · intro t ht y b
    simp only [Subgroup.coe_mul, mul_assoc t.1, tw_mul t.1 t.1, mu_mul]
    rw [← I (tw y.1 (y.1 * b.1) Θ) hm t.1 ht]; ring
  intro V₁ hV₁ V₂ hV₂
  set Q₁ : Set (G1 n S) := Set.pi Set.univ fun v => (fun z : YL v.1 n => z.1 * z.2.1⁻¹) '' tsupport (F v.1)
  have hQ₁ : IsCompact Q₁ := isCompact_univ_pi fun v => (hF v.1 v.2).1.2.isCompact.image (by fun_prop)
  obtain ⟨V, hV, hd⟩ := di k n S s γ hγ Q₁ hs hn hQ₁
  have cm : ContinuousAt (fun z : s.p.ker × s.p.ker => z.1 * z.2⁻¹) (s.r (γG γ hγ), 1) := c4.continuousAt
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.1 (cm.preimage_mem_nhds (by show V ∈ 𝓝 (s.r (γG γ hγ) * 1⁻¹); rwa [inv_one, mul_one]))
  obtain ⟨S₁, hS₁⟩ := exists_finset_localCharacter_eq_one γ.det hγ
  obtain ⟨T, A₁, A₂, e2, e3, sT, sT₁, eF, a1, a2, s1, s2, p1, p2, hf⟩ := tp k n S S₀ S₁ s F v₂ v₃ t₂ t₃ P Q B (s.r (γG γ hγ)) hs hn hS
    (fun v hv => (hF v hv).1) ti.1 ti.2.1 ti.2.2.1 ti.2.2.2.1 hB _ (inter_mem hV₁ hW₁) _ (inter_mem hV₂ hW₂)
  have sup : ∀ a b x y, T.f (a * b, b, x, y) ≠ 0 → s.p a ∈ Q₁ ∧ ∃ u w, A₁ u ≠ 0 ∧ A₂ w ≠ 0 ∧ s.r a = u * w⁻¹ := fun a b x y e => by
    rw [hf] at e
    obtain ⟨e1, e2⟩ := mul_ne_zero_iff.1 e
    have e3 := mul_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul e2))
    exact ⟨fun v _ => ⟨_, subset_tsupport _ (Finset.prod_ne_zero_iff.1 e1 v (Finset.mem_univ _)), by simp⟩,
      _, _, e3.1, e3.2, by simp [s.r_mul]⟩
  obtain ⟨Φ, sΦ, eΦ, z⟩ := lo k L h n θ γ Fm C C' hN hγ T μ m hn hi ‹_› hm (hS₁ _ sT₁) (fun δ x b v w e => by
    obtain ⟨q, u, w, hu, hw, e'⟩ := sup _ _ _ _ e
    exact hd δ x _ q _ (by rw [e']; exact hW (Set.mk_mem_prod (s1 hu).2 (s2 hw).2)) (s.j_r _).symm) (ti.2.2.2.2 T μ e2 e3 sT eF ‹_›)
  have rp := fun Φ hΦ => (tw' k n).1 Φ γ ((sg k (MatrixRowColumnIndex n) (MatrixRowColumnIndex n)).2.2.2.1 Φ hΦ).2.1
  have u3 := rp Φ sΦ
  have u4 : IsUniformlyRapidFamily fun x => RowColumnPairFourier 1 (slc Φ γ x) := by
    obtain ⟨b1, b2⟩ := ss k n Φ γ 1 sΦ one_ne_zero
    simpa only [← fun x => (b2 x).2.2] using rp _ b1
  have E : ∀ a (y : s.p.ker) p, slc Φ γ (s.j a * y.1) p = c * (∏ v : S, g v.1 (act (a v) (mk (gL v.1 γ) (cv v.1 (p ∘ .inl)) (cv v.1 (p ∘ .inr))))) *
      ∫ b : s.p.ker, (A₁ (y⁻¹ * s.r (γG γ hγ) * y * b) * A₂ b : ℝ) *
        pt S S₀ P Q B (p ∘ .inl ᵥ* adelicMatrixHom₂ y.1) (adelicMatrixHom₂ (y.1 * b.1)⁻¹ *ᵥ p ∘ .inr) * lam C b.1 ∂μ₂ := fun a y p => by
    rw [eΦ, hrf T.f (fun a b x y => (A₁ a * A₂ b : ℝ) * pt S S₀ P Q B x y) hf fun a b x y y' q1 q2 => by
      rw [pt_congr hS P Q B rfl q1 (fun _ _ => rfl) q2]]
    simp only [g_j hs, pt_j hs hS, s.r_mul, s.r_inv, s.r_j, s.r_k, one_mul, lam]
  have ne : ∀ x, C.mu x * VoronoiDifference Fm C' m (slc Φ γ x) ≠ 0 → ∃ p, slc Φ γ x p ≠ 0 := fun x e => by
    by_contra! H; exact e (by rw [show slc Φ γ x = 0 from funext H, voronoiDifference_zero, mul_zero])
  have hν : (m.map Fm.τ).IsHaarMeasure := by
    have : LG (AdelicCentraliser γ) := centraliser_locallyCompactGroup z1
    exact Fm.τ.isHaarMeasure_map m
  have K := ab _ _ s μ μ₁ μ₂ (γG γ hγ) (AdelicCentraliser γ) (m.map Fm.τ) ν₁ β (fun x => C.mu x * VoronoiDifference Fm C' m (slc Φ γ x)) ‹_› ‹_› pm z1 z2
    hν hν₁ hβ.1 ((mu_cont C).mul (X (G k n) _ u3 u4).1) ?_ ?_ ?_ z
  · obtain ⟨β₂, b1, b2, b3⟩ := K
    refine ⟨A₁, A₂, β₂, a1, a2, b1, fun _ e => (s1 e).1, fun _ e => (s2 e).1, p1, p2, b2, ?_⟩
    have cc : ∀ y : s.p.ker, IsNonnegCompactlySupported fun b => A₁ (y⁻¹ * s.r (γG γ hγ) * y * b) * A₂ b := fun y =>
      ⟨(a1.1.comp (c6 _)).mul a2.1, a2.2.1.mul_left, fun _ => mul_nonneg (a1.2.2 _) (a2.2.2 _)⟩
    simp only [fun y => inner xd Fm hN hm hs hS hγ hβ.1 hΘ u1 u2 u3 u4 y (cc y) (E · y), mul_left_comm _ c, integral_const_mul] at b3
    exact (mul_eq_zero.1 b3).resolve_left hc
  · intro t ht x
    have : slc Φ γ (t * x) = tw t t (slc Φ γ x) := funext fun p => by
      rw [tw, eΦ, eΦ, _root_.mul_inv_rev, mul_assoc x⁻¹ t⁻¹, ← ((z1 _).1 (inv_mem ht)).symm.eq]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, map_mul, vecMul_vecMul, mulVec_mulVec, mul_assoc, inv_mul_cancel_left]
    simp only [this, mu_mul]
    rw [← I (slc Φ γ x) hm t ht]; ring
  · obtain ⟨Q', hQ', H⟩ := z3 ((fun z : G1 n S × s.p.ker × s.p.ker => s.j z.1 * (z.2.1 * z.2.2⁻¹).1) '' (Q₁ ×ˢ tsupport A₁ ×ˢ tsupport A₂))
      ((hQ₁.prod (a1.2.1.isCompact.prod a2.2.1.isCompact)).image c8)
    refine ⟨Q', hQ', fun x hx => H x ?_⟩
    obtain ⟨p, hp⟩ := ne x hx
    rw [eΦ] at hp
    obtain ⟨b, w, e⟩ := red_ne hp
    obtain ⟨q, u, w, hu, hw, e'⟩ := sup _ _ _ _ e
    exact ⟨(_, u, w), ⟨q, subset_tsupport _ hu, subset_tsupport _ hw⟩, by simp only [← e', s.j_r]; rfl⟩
  · intro a y e
    obtain ⟨p, hp⟩ := ne _ e
    rw [E] at hp
    refine hβ.2 a fun v => ?_
    have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hp)) v (Finset.mem_univ _)
    rw [← p_gam hs γ hγ] at this
    exact ⟨_, _, this⟩
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem glob_of (sg : SchwartzClosure) (ss : SchwartzSliceFourier) (wf : TorusSumEqVoronoiSum) (sw' : SchwartzTwoVariableClosure) (sp : HaarMeasureSplitting₂) (ab : SplittingUnfolding) (li : ApproximateIdentityLimit) (be : CentralizerBruhatFunction) (di : IsolationOfCharpoly) (tp : TestDataExistence) (rf : ReductionFactorises)
    (tw' : UniformRapidBounds) (iv : TorusInvarianceOfDifference) (xd : VoronoiDefectExchange) (lo : CharpolyLocalisation) (p1 : AveragedFunctionIsLocal) (p2 : KirillovFunctionFormula) (de : PureTensorDecomposition₂) (sc : LocalProductSchwartzBruhat) : Glob := by
  intro k L _ _ _ h n θ γ Fm C C' S F g v₂ v₃ t₂ t₃ hn hi hγ hN hF ti
  obtain ⟨s, hs⟩ := exists_isSplittingAt (n := n) S
  have : LG (SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ))) := centraliser_locallyCompactGroup (γ := s.p (γG γ hγ)) fun x => by rw [Subgroup.mem_centralizer_singleton_iff]; rfl
  obtain ⟨μ, hμ⟩ : ∃ μ : Measure (G k n), μ.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  have ex : ∀ (A : Type) [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A], ∃ μ : Measure A, μ.IsHaarMeasure :=
    fun A _ _ _ _ => ⟨Measure.haar, inferInstance⟩
  obtain ⟨μ₁, hμ₁⟩ := ex (G1 n S)
  obtain ⟨ν₁, hν₁⟩ := ex (SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)))
  obtain ⟨μ₂, hμ₂, pm⟩ := sp _ _ s μ μ₁ hμ hμ₁
  have gk : IsInvertibleSupportedTestFamily S g := fun v hv => ⟨(hF v hv).2.1, (hF v hv).2.2.1⟩
  obtain ⟨β, hβ⟩ := be k n S s γ hγ g ν₁ hs hn hi gk hν₁
  obtain ⟨l1, l2⟩ := p1 k L h n θ γ Fm C C' hN S
  have lk := l1 μ₁ β g hμ₁ hβ.1 gk
  refine ⟨Fm.pull (ph0 C μ₁ β γ g), l2 _ lk, fun Φ hA hP m hm => ?_, p2 k L h n θ γ Fm C C' hN hγ S s μ₁ ν₁ β g hs hn hi hμ₁ hν₁ gk hβ⟩
  obtain ⟨r, S', P, Q, B, hB, e⟩ := de k L h n θ γ Fm C C' hN S Φ hA hP
  set Θ : Fin r → AdelicRowColumn k n → ℂ := fun i p => ph0 C μ₁ β γ g p * pt S (S' i) (P i) (Q i) (B i) (p ∘ .inl) (p ∘ .inr) with hΘ
  have pl : ∀ Ψ : AdelicRowColumn k n → ℂ, IsAdelicSchwartzBruhat (Fm.pull Ψ) ↔ IsAdelicSchwartzBruhat Ψ := fun Ψ => by
    rw [Fm.sch]; simp [Fr.pull, Sum.elim_comp_inl_inr]
  have rp : ∀ i, Rap (Θ i) ∧ Rap (RowColumnPairFourier 1 (Θ i)) := fun i => by
    have s1 : IsAdelicSchwartzBruhat (Θ i) := sc k n S (S' i) (P i) (Q i) (B i) _ (hB i).1 (hB i).2 lk
    have s2 : IsAdelicSchwartzBruhat (RowColumnPairFourier 1 (Θ i)) := by
      rw [← pl, (wf k L h n θ γ Fm C C' m _ hN).2]; exact (sw' L _ ((pl _).2 s1)).1
    exact ⟨((sg k _ Unit).2.2.2.1 _ s1).2.1, ((sg k _ Unit).2.2.2.1 _ s2).2.1⟩
  have z := (xd k L h n θ γ Fm C C' hN m hm).1 r Θ rp
  rw [Finset.sum_eq_zero fun i _ => piece ab li di tp rf tw' iv xd lo sg ss Fm hN hm hs (hB i).1 hγ hn hi pm hν₁ hβ hF ti (hB i).2 rfl
    (rp i).1 (rp i).2] at z
  have e2 : Fm.pull (ph0 C μ₁ β γ g) * Φ = Fm.pull fun p => ∑ i, Θ i p := funext fun p => by
    have := e (Fm.R.symm (p 0)) (Fm.Cc.symm (p 1))
    rw [Fm.R.apply_symm_apply, Fm.Cc.apply_symm_apply, show ![p 0, p 1] = p from funext fun i => by fin_cases i <;> rfl] at this
    simp only [Pi.mul_apply, this, Fr.pull, hΘ, Finset.mul_sum, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [e2]
  exact sub_eq_zero.1 z
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
namespace PositiveOrbitalIntegral
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open RankinSelbergTheory (G adI)
open SimpleTraceFormula (LG IsTwoSidedHaarMeasure)
open SimpleTraceFormula.JacquetLanglandsIdentity (Pos)
open CyclicBaseChange.E.S.SplitCentreIntegral (SplitCentreAverage Ih_cont archAbsDet_splitCentre_mul continuous_archAbsDet archAbsDet_pos a1_cont exists_abs_log_archAbsDet_le)
section gen
variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] {m : Measure H} [IsTwoSidedHaarMeasure m] {a b : H → ℂ}
theorem pos_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F : Ω → ℂ} (h : ∀ x, 0 ≤ (F x).re ∧ (F x).im = 0) :
    0 ≤ (∫ x, F x ∂μ).re ∧ (∫ x, F x ∂μ).im = 0 := by
  have e : (fun x => F x) = fun x => (((F x).re : ℝ) : ℂ) := funext fun x => Complex.ext rfl (by simp [(h x).2])
  rw [e, integral_complex_ofReal]
  exact ⟨by simpa using integral_nonneg fun x => (h x).1, Complex.ofReal_im _⟩
theorem convolution_ne_zero_of_pos (h : Pos a) (h' : Pos b) (ca : Continuous a) (sa : HasCompactSupport a) (cb : Continuous b) {x y : H}
    (a1 : a y ≠ 0) (b1 : b (y⁻¹ * x) ≠ 0) : SimpleTraceFormula.cv m a b x ≠ 0 := by
  rw [h.convolution_eq_integral_re_mul h', Complex.ofReal_ne_zero]
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (by fun_prop)
    (HasCompactSupport.comp_left sa Complex.zero_re).mul_right (fun y => mul_nonneg (h _).1 (h' _).1) (x := y) ?_).ne'
  simpa using ⟨h.re_ne a1, h'.re_ne b1⟩
theorem adj_cc (ca : Continuous a) (sa : HasCompactSupport a) : Continuous (SimpleTraceFormula.adj a) ∧ HasCompactSupport (SimpleTraceFormula.adj a) := by
  refine ⟨Complex.continuous_conj.comp (ca.comp continuous_inv), ?_⟩
  have := sa.comp_homeomorph (Homeomorph.inv H)
  exact HasCompactSupport.comp_left (g := fun z : ℂ => conj z) this (by simp)
end gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem alp_eq_Ih_mul (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n)) (h h' : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ) (κ : ℝ → ℂ) (g : RankinSelbergTheory.ArchimedeanGL₃ K n) :
    splitCentreAverage₂ ν h h' κ g = SplitCentreAverage (SimpleTraceFormula.cv ν h (SimpleTraceFormula.adj h')) g * κ (Real.log (adI g)) := rfl
theorem SmI_comp_mul_right (a : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ) (h : SimpleTraceFormula.SmI a) (g : RankinSelbergTheory.ArchimedeanGL₃ K n) : SimpleTraceFormula.SmI fun x => a (x * g) := by
  have s := (SimpleTraceFormula.soft K n).smoothInverse
  have h1 := (s a h).2.1
  have h2 := (s _ h1).2.2 g⁻¹
  have h3 := (s _ h2).2.1
  convert h3 using 2
  simp
section abs
variable {H : Type} [Group H] [TopologicalSpace H]
theorem nbhd [IsTopologicalGroup H] {c : ℝ → H} {l : H → ℝ} {D : ℝ} (hD : 0 < D) (cc : Continuous c) (c0 : c 0 = 1) (cl : Continuous l)
    (hl : ∀ r g, l (c r * g) = D * r + l g) (ci : ∀ r g, c (-r) * (c r * g) = g) (g₀ : H) {V : Set H} (hV : V ∈ 𝓝 g₀) :
    ∃ ε > 0, ∃ W ∈ 𝓝 (1 : H), ∀ (r : ℝ) (g w w' : H), w ∈ W → w' ∈ W → c r * g = w * g₀ * w'⁻¹ →
      |l g - l g₀| < ε → g ∈ V := by
  let f : ℝ × H × H → H := fun p => c (-p.1) * (p.2.1 * g₀ * p.2.2⁻¹)
  have fc : Continuous f := by fun_prop
  have f0 : f (0, 1, 1) = g₀ := by simp [f, c0]
  have m1 : f ⁻¹' V ∈ 𝓝 ((0 : ℝ), (1 : H), (1 : H)) := fc.continuousAt.preimage_mem_nhds (f0.symm ▸ hV)
  obtain ⟨R, hR, W₀, hW₀, s₀⟩ := mem_nhds_prod_iff.1 m1
  obtain ⟨W₁, hW₁, W₂, hW₂, s₁⟩ := mem_nhds_prod_iff.1 hW₀
  obtain ⟨δ, hδ, bR⟩ := Metric.mem_nhds_iff.1 hR
  have lc : Continuous fun p : H × H => l (p.1 * g₀ * p.2⁻¹) := by fun_prop
  set ε := D * δ / 2 with hε
  have ε0 : 0 < ε := by positivity
  have m2 : {p : H × H | |l (p.1 * g₀ * p.2⁻¹) - l g₀| < ε} ∈ 𝓝 ((1 : H), (1 : H)) :=
    (isOpen_lt (lc.sub continuous_const).abs continuous_const).mem_nhds (by simpa using ε0)
  obtain ⟨W₃, hW₃, W₄, hW₄, s₂⟩ := mem_nhds_prod_iff.1 m2
  refine ⟨ε, ε0, W₁ ∩ W₂ ∩ (W₃ ∩ W₄), inter_mem (inter_mem hW₁ hW₂) (inter_mem hW₃ hW₄), ?_⟩
  intro r g w w' hw hw' e hg
  have l1 : |l (w * g₀ * w'⁻¹) - l g₀| < ε := s₂ (Set.mk_mem_prod hw.2.1 hw'.2.2)
  have l2 : l (w * g₀ * w'⁻¹) = D * r + l g := by rw [← e, hl]
  have l3 : |D * r| < D * δ := by
    rw [l2] at l1
    have := abs_lt.1 l1
    have := abs_lt.1 hg
    rw [abs_lt]; constructor <;> linarith
  have l4 : |r| < δ := by
    rw [abs_mul, abs_of_pos hD] at l3
    exact lt_of_mul_lt_mul_left l3 hD.le
  have rR : r ∈ R := bR (by simpa using l4)
  have := s₀ (Set.mk_mem_prod rR (s₁ (Set.mk_mem_prod hw.1.1 hw'.1.2)))
  have e2 : f (r, w, w') = g := by
    show c (-r) * (w * g₀ * w'⁻¹) = g
    rw [← e, ci]
  rwa [Set.mem_preimage, e2] at this
variable [MeasurableSpace H] [LG H] (m : Measure H) [IsTwoSidedHaarMeasure m]
theorem core {c : ℝ → H} {l : H → ℝ} {D : ℝ} (hD : 0 < D) (cc : Continuous c) (c0 : c 0 = 1) (cl : Continuous l)
    (hl : ∀ r g, l (c r * g) = D * r + l g)
    (Ic : ∀ φ : H → ℂ, Continuous φ → HasCompactSupport φ → Continuous fun g => ∫ r : ℝ, φ (c r * g))
    {b : H → ℂ} (pb : Pos b) (cb : Continuous b) (sb : HasCompactSupport b) (b1 : b 1 ≠ 0) (g₀ : H) {V W : Set H} {ε : ℝ}
    {Q : Set H} (Qc : IsCompact Q) (VQ : V ⊆ Q) (sW : Function.support (SimpleTraceFormula.cv m b b) ⊆ W)
    (hW : ∀ (r : ℝ) (g w w' : H), w ∈ W → w' ∈ W → c r * g = w * g₀ * w'⁻¹ → |l g - l g₀| < ε → g ∈ V)
    {κ : ℝ → ℂ} (pκ : ∀ x, 0 ≤ (κ x).re ∧ (κ x).im = 0) (cκ : Continuous κ) (sκ : ∀ x, κ x ≠ 0 → |x - l g₀| < ε) (κ1 : κ (l g₀) ≠ 0) :
    ∃ a : H → ℝ, IsNonnegCompactlySupported a ∧ Function.support a ⊆ V ∧ 0 < a g₀ ∧ ∀ g, (∫ r : ℝ, SimpleTraceFormula.cv m (SimpleTraceFormula.cv m b b) (SimpleTraceFormula.adj (SimpleTraceFormula.cv m b fun x => b (x * g₀))) (c r * g)) * κ (l g) = a g := by
  set B := SimpleTraceFormula.cv m b b with hB
  set B' := SimpleTraceFormula.cv m b fun x => b (x * g₀) with hB'
  have eB : ∀ x, B' x = B (x * g₀) := fun x => by simp only [hB, hB', SimpleTraceFormula.cv, mul_assoc]
  have pb' : Pos fun x => b (x * g₀) := fun x => pb _
  have cb' : Continuous fun x => b (x * g₀) := cb.comp (continuous_id.mul continuous_const)
  have sb' : HasCompactSupport fun x => b (x * g₀) := sb.comp_homeomorph (Homeomorph.mulRight g₀)
  obtain ⟨cB, sB⟩ := SimpleTraceFormula.BruhatQuotientIntegral.continuous_hasCompactSupport_integral_mul (μ := m) ⟨cb, sb⟩ ⟨cb, sb⟩
  obtain ⟨cB', sB'⟩ := SimpleTraceFormula.BruhatQuotientIntegral.continuous_hasCompactSupport_integral_mul (μ := m) ⟨cb, sb⟩ ⟨cb', sb'⟩
  replace cB : Continuous B := cB
  replace sB : HasCompactSupport B := sB
  replace cB' : Continuous B' := cB'
  replace sB' : HasCompactSupport B' := sB'
  have pB : Pos B := pb.cv pb
  have pB' : Pos B' := pb.cv pb'
  have B1 : B 1 ≠ 0 := pb.convolution_one_ne_zero pb cb sb cb b1 b1
  set φ := SimpleTraceFormula.cv m B (SimpleTraceFormula.adj B') with hφ
  obtain ⟨cA, sA⟩ := adj_cc cB' sB'
  obtain ⟨cφ, sφ⟩ := SimpleTraceFormula.BruhatQuotientIntegral.continuous_hasCompactSupport_integral_mul (μ := m) ⟨cB, sB⟩ ⟨cA, sA⟩
  replace cφ : Continuous φ := cφ
  replace sφ : HasCompactSupport φ := sφ
  have pφ : Pos φ := pB.cv pB'.adj
  have φ1 : φ g₀ ≠ 0 := by
    refine convolution_ne_zero_of_pos pB pB'.adj cB sB cA (y := 1) B1 ?_
    simp only [SimpleTraceFormula.adj, inv_one, one_mul, eB, inv_mul_cancel, ne_eq, map_eq_zero]
    exact B1
  have sφ' : ∀ g, φ g ≠ 0 → ∃ w ∈ W, ∃ w' ∈ W, g = w * g₀ * w'⁻¹ := fun g h => by
    obtain ⟨y, h1, h2⟩ := SimpleTraceFormula.Glob.exists_ne_zero_of_convolution_ne_zero₂ h
    have h3 : B (g⁻¹ * y * g₀) ≠ 0 := by
      simpa only [SimpleTraceFormula.adj, _root_.mul_inv_rev, inv_inv, eB, ne_eq, map_eq_zero] using h2
    exact ⟨y, sW h1, _, sW h3, by group⟩
  let A : H → ℂ := fun g => (∫ r : ℝ, φ (c r * g)) * κ (l g)
  have cI := Ic φ cφ sφ
  have cAA : Continuous A := cI.mul (cκ.comp cl)
  have pI : ∀ g, 0 ≤ (∫ r : ℝ, φ (c r * g)).re ∧ (∫ r : ℝ, φ (c r * g)).im = 0 := fun g => pos_int fun r => pφ _
  have pA : Pos A := fun g => by
    have a := pI g
    have b := pκ (l g)
    simp only [A, Complex.mul_re, Complex.mul_im, a.2, b.2]
    exact ⟨by simpa using mul_nonneg a.1 b.1, by simp⟩
  have sA' : ∀ g, A g ≠ 0 → g ∈ V := fun g h => by
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
    obtain ⟨r, hr⟩ : ∃ r, φ (c r * g) ≠ 0 := by
      by_contra z
      push Not at z
      exact h1 (by simp [z])
    obtain ⟨w, hw, w', hw', e⟩ := sφ' _ hr
    exact hW r g w w' hw hw' e (sκ _ h2)
  have I0 : (∫ r : ℝ, φ (c r * g₀)) ≠ 0 := by
    obtain ⟨M, hM⟩ := sφ.isCompact.exists_bound_of_continuousOn (cl.continuousOn)
    have cr : Continuous fun r => (φ (c r * g₀)).re :=
      Complex.continuous_re.comp (cφ.comp (cc.mul continuous_const))
    have sr : HasCompactSupport fun r => (φ (c r * g₀)).re := by
      refine HasCompactSupport.intro (K := Set.Icc (-((M + |l g₀|) / D)) ((M + |l g₀|) / D)) isCompact_Icc fun r hr => ?_
      by_contra z
      have z' : φ (c r * g₀) ≠ 0 := fun e => z (by simp [e])
      have := hM _ (subset_tsupport _ z')
      rw [hl, Real.norm_eq_abs] at this
      apply hr
      have h3 : |D * r| ≤ M + |l g₀| := by
        have := abs_sub_abs_le_abs_sub (D * r) (-l g₀)
        rw [abs_neg, sub_neg_eq_add] at this
        linarith
      rw [abs_mul, abs_of_pos hD] at h3
      exact abs_le.1 ((le_div_iff₀ hD).2 (by linarith))
    have := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) cr sr (fun r => (pφ _).1) (x := 0)
      (by simpa [c0] using pφ.re_ne φ1)
    intro e
    have e2 : (∫ r : ℝ, φ (c r * g₀)) = ((∫ r : ℝ, (φ (c r * g₀)).re : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (.of_forall fun r => pφ.eq _)
    rw [e2, Complex.ofReal_eq_zero] at e
    exact this.ne' e
  refine ⟨fun g => (A g).re, ⟨Complex.continuous_re.comp cAA, HasCompactSupport.intro Qc fun x hx => ?_, fun x => (pA x).1⟩,
    fun x hx => sA' x fun e => hx (by simp [e]), ?_, fun g => pA.eq g⟩
  · by_contra z
    exact hx (VQ (sA' x fun e => z (by simp [e])))
  · exact lt_of_le_of_ne (pA g₀).1 (pA.re_ne (mul_ne_zero I0 κ1)).symm
end abs
theorem sc_inv' (r : ℝ) (g : RankinSelbergTheory.ArchimedeanGL₃ K n) : (scA (aI (-r)) : G K n).1 * ((scA (aI r) : G K n).1 * g) = g := by
  rw [← mul_assoc, ← Prod.fst_mul, ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add]; simp [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]
theorem sc_zero : (scA (aI 0) : G K n).1 = 1 := by rw [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]; rfl
set_option maxHeartbeats 1000000 in
theorem archimedeanBumpFunctions_holds : ArchimedeanBumpFunctions := fun K _ _ n ν g₀ hn hν V hV => by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hD : 0 < RankinSelbergTheory.nd K (Fin n) := RankinSelbergTheory.archimedeanDimension_pos
  have lg := (SimpleTraceFormula.soft K n).lgI
  have uh : IsTwoSidedHaarMeasure ν := (SimpleTraceFormula.soft K n).uhI ν hν
  have cl : Continuous fun x : RankinSelbergTheory.ArchimedeanGL₃ K n => Real.log (adI x) := continuous_archAbsDet.log fun x => (archAbsDet_pos x).ne'
  have hl : ∀ (r : ℝ) (g : RankinSelbergTheory.ArchimedeanGL₃ K n), Real.log (adI ((scA (aI r) : G K n).1 * g)) = RankinSelbergTheory.nd K (Fin n) * r + Real.log (adI g) := fun r g => by
    rw [archAbsDet_splitCentre_mul, Real.log_mul (Real.exp_pos _).ne' (archAbsDet_pos g).ne', Real.log_exp]
  obtain ⟨Q, Qc, Qn⟩ := exists_compact_mem_nhds g₀
  obtain ⟨ε, ε0, W, hW, sW⟩ := nbhd hD (a1_cont (K := K) (n := n)) sc_zero cl hl sc_inv' g₀ (inter_mem hV Qn)
  obtain ⟨U, hU, UW⟩ := exists_nhds_one_split hW
  obtain ⟨b, hb, sb, pb, b1⟩ := (SimpleTraceFormula.soft K n).bump U hU
  have cb := ((SimpleTraceFormula.soft K n).smoothInverse b hb).1
  let f : ContDiffBump (Real.log (adI g₀)) := ⟨ε / 2, ε, by positivity, by linarith⟩
  have sκ : ∀ x, ((f x : ℝ) : ℂ) ≠ 0 → |x - Real.log (adI g₀)| < ε := fun x h => by
    have : x ∈ Function.support f := fun e => h (by simp [e])
    rw [f.support_eq] at this
    simpa [Real.dist_eq] using this
  obtain ⟨a, ca, sa, pa, ha⟩ := core ν hD (a1_cont (K := K) (n := n)) sc_zero cl hl (fun φ c s => Ih_cont hn c s) (b := b) pb cb hb.1
    (by simp [b1]) g₀ (V := V ∩ Q) (W := W) (ε := ε) Qc Set.inter_subset_right (SimpleTraceFormula.JacquetLanglandsIdentity.support_convolution_subset_of_mul_mem sb sb UW) sW
    (κ := fun x => ((f x : ℝ) : ℂ)) (fun x => ⟨by simpa using f.nonneg, by simp⟩)
    (Complex.continuous_ofReal.comp f.continuous) sκ
    (Complex.ofReal_ne_zero.2 (f.pos_of_mem_ball (Metric.mem_ball_self f.rOut_pos)).ne')
  exact ⟨b, fun x => b (x * g₀), b, fun x => ((f x : ℝ) : ℂ), a, hb, SmI_comp_mul_right b hb g₀, hb, Complex.ofRealCLM.contDiff.comp f.contDiff,
    f.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero, ca, fun x hx => (sa hx).1, pa, ha⟩
end PositiveOrbitalIntegral
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
namespace PositiveOrbitalIntegral
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open RankinSelbergTheory (G AdelicRowVector)
open CyclicBaseChange.E.GeneralProductFunction (locallyConstantCompact_ite_of_isClopen ball_clopen)
def I (p : Prop) : ℂ := if p then 1 else 0
theorem I_and (p q : Prop) : I (p ∧ q) = I p * I q := by
  by_cases a : p <;> by_cases b : q <;> simp [I, a, b]
theorem I_prod {ι : Type} (T : Finset ι) (p : ι → Prop) : ∏ v ∈ T, I (p v) = I (∀ v ∈ T, p v) := by
  unfold I
  rw [Finset.prod_ite_zero]
  simp
theorem I_congr {p q : Prop} (h : p ↔ q) : I p = I q := by rw [propext h]
theorem alg {ι : Type} [DecidableEq ι] {S S₀ S' : Finset ι} (h1 : S ⊆ S₀) (h2 : S₀ ⊆ S') (f bv : ι → ℂ) (pa pb ka kb oo : ι → Prop) :
    (∏ v ∈ S', (if v ∈ S then f v else I (pa v) * I (pb v) * (if v ∈ S₀ then bv v else I (oo v)))) * I (∀ v, v ∉ S' → ka v ∧ kb v ∧ oo v) =
      (∏ v ∈ S, f v) * ((I ((∀ v ∈ S' \ S, pa v) ∧ ∀ v, v ∉ S' → ka v) * I ((∀ v ∈ S' \ S, pb v) ∧ ∀ v, v ∉ S' → kb v)) *
        ((∏ v ∈ S₀ \ S, bv v) * I (∀ v, v ∉ S₀ → oo v))) := by
  rw [← Finset.prod_sdiff (h1.trans h2)]
  have e1 : ∏ v ∈ S, (if v ∈ S then f v else I (pa v) * I (pb v) * (if v ∈ S₀ then bv v else I (oo v))) = ∏ v ∈ S, f v :=
    Finset.prod_congr rfl fun v hv => if_pos hv
  have e2 : ∏ v ∈ S' \ S, (if v ∈ S then f v else I (pa v) * I (pb v) * (if v ∈ S₀ then bv v else I (oo v))) =
      ∏ v ∈ S' \ S, (I (pa v) * I (pb v) * (if v ∈ S₀ then bv v else I (oo v))) :=
    Finset.prod_congr rfl fun v hv => if_neg (Finset.mem_sdiff.1 hv).2
  have e3 : ∏ v ∈ S' \ S, (if v ∈ S₀ then bv v else I (oo v)) = (∏ v ∈ S₀ \ S, bv v) * ∏ v ∈ S' \ S₀, I (oo v) := by
    have sub : S₀ \ S ⊆ S' \ S := Finset.sdiff_subset_sdiff h2 le_rfl
    have ee : (S' \ S) \ (S₀ \ S) = S' \ S₀ := by
      ext v
      simp only [Finset.mem_sdiff, not_and, not_not]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, fun d => b (c d)⟩
      · rintro ⟨a, b⟩; exact ⟨⟨a, fun d => b (h1 d)⟩, fun d => absurd d b⟩
    rw [← Finset.prod_sdiff sub, ee, mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun v hv => if_pos (Finset.mem_sdiff.1 hv).1
    · exact Finset.prod_congr rfl fun v hv => if_neg (Finset.mem_sdiff.1 hv).2
  have e4 : I (∀ v, v ∉ S₀ → oo v) = I (∀ v ∈ S' \ S₀, oo v) * I (∀ v, v ∉ S' → oo v) := by
    rw [← I_and]
    refine I_congr ⟨fun h => ⟨fun v hv => h v (Finset.mem_sdiff.1 hv).2, fun v hv => h v fun d => hv (h2 d)⟩, fun h v hv => ?_⟩
    by_cases m : v ∈ S'
    · exact h.1 v (Finset.mem_sdiff.2 ⟨m, hv⟩)
    · exact h.2 v m
  have e5 : I (∀ v, v ∉ S' → ka v ∧ kb v ∧ oo v) = I (∀ v, v ∉ S' → ka v) * I (∀ v, v ∉ S' → kb v) * I (∀ v, v ∉ S' → oo v) := by
    rw [← I_and, ← I_and]
    exact I_congr ⟨fun h => ⟨⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2.1⟩, fun v hv => (h v hv).2.2⟩,
      fun h v hv => ⟨h.1.1 v hv, h.1.2 v hv, h.2 v hv⟩⟩
  rw [e1, e2, Finset.prod_mul_distrib, Finset.prod_mul_distrib, e3, I_prod, I_prod, I_prod, e4, e5, I_and, I_and]
  ring
theorem lc_if {A B : Type} [TopologicalSpace A] {C : Set A} (h : IsClopen C) (a b : B) :
    IsLocallyConstant fun x => if x ∈ C then a else b := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  by_cases m : x ∈ C
  · filter_upwards [h.isOpen.mem_nhds m] with y hy
    simp [m, hy]
  · filter_upwards [h.compl.isOpen.mem_nhds m] with y hy
    simp [m, show y ∉ C from hy]
theorem locallyConstantCompactSupport_mul_three {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [T2Space A] [T2Space B] [T2Space C]
    {f : A → ℂ} {g : B → ℂ} {d : C → ℂ} (hf : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (hd : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ d) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun p : A × B × C => f p.1 * g p.2.1 * d p.2.2 := by
  refine ⟨((hf.1.comp_continuous continuous_fst).mul (hg.1.comp_continuous (continuous_fst.comp continuous_snd))).mul
    (hd.1.comp_continuous (continuous_snd.comp continuous_snd)), HasCompactSupport.intro (IsCompact.prod hf.2 (IsCompact.prod hg.2 hd.2)) fun p hp => ?_⟩
  by_cases a : p.1 ∈ tsupport f
  · by_cases b : p.2.1 ∈ tsupport g
    · by_cases c : p.2.2 ∈ tsupport d
      · exact absurd ⟨a, b, c⟩ hp
      · simp [image_eq_zero_of_notMem_tsupport c]
    · simp [image_eq_zero_of_notMem_tsupport b]
  · simp [image_eq_zero_of_notMem_tsupport a]
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem E_clopen (S' : Finset (Pl K)) : IsClopen {g : SimpleTraceFormula.GF K n | ∀ v, v ∉ S' → cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)} := by
  obtain ⟨e, he⟩ := (SimpleTraceFormula.soft K n).spl S'
  have h1 := (SimpleTraceFormula.soft K n).one_locConstCompact S'
  have c : Continuous fun g => (e g).1 := continuous_fst.comp e.continuous
  have := (h1.1.isClopen_fiber 1).preimage c
  convert this using 1
  ext g
  simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff, SimpleTraceFormula.one]
  constructor
  · intro h
    rw [if_pos]
    intro w
    by_cases m : w ∈ S'
    · have : (e g).1.1 ∈ SimpleTraceFormula.FiniteAdelicGLAwayFrom₂ n S' := (e g).1.2
      have : SimpleTraceFormula.cp w (e g).1.1 = 1 := by
        have h3 := Subgroup.mem_iInf.1 this w
        exact Subgroup.mem_iInf.1 h3 m
      rw [this]; exact one_mem _
    · rw [(he g).2 w m]; exact h w m
  · intro h w hw
    have : ∀ w, SimpleTraceFormula.cp w (e g).1.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
      by_contra z
      rw [if_neg z] at h
      exact zero_ne_one h
    have h2 := this w
    rwa [(he g).2 w hw] at h2
end PositiveOrbitalIntegral
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
namespace PositiveOrbitalIntegral
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open RankinSelbergTheory (G AdelicRowVector)
open CyclicBaseChange.E.GeneralProductFunction (locallyConstantCompact_ite_of_isClopen ball_clopen)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def CosetIntegralSet (S S' : Finset (Pl K)) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)) (z : SimpleTraceFormula.GF K n) : Set (SimpleTraceFormula.GF K n) :=
  {g | (∀ v ∈ S' \ S, (cp v z)⁻¹ * cp v g ∈ J v) ∧ ∀ v, v ∉ S' → cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)}
section
variable {S S' : Finset (Pl K)} {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)}
theorem J_clopen (Jo : ∀ v, IsOpen (J v : Set (GLv (Fin n) v))) (v) : IsClopen (J v : Set (GLv (Fin n) v)) :=
  ⟨Subgroup.isClosed_of_isOpen _ (Jo v), Jo v⟩
theorem W_clopen (Jo : ∀ v, IsOpen (J v : Set (GLv (Fin n) v))) (z : SimpleTraceFormula.GF K n) : IsClopen (CosetIntegralSet S S' J z) := by
  have e : CosetIntegralSet S S' J z = (⋂ v ∈ S' \ S, {g | (cp v z)⁻¹ * cp v g ∈ J v}) ∩ {g | ∀ v, v ∉ S' → cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)} := by
    ext g; simp [CosetIntegralSet]
  rw [e]
  refine (isClopen_biInter_finset fun v _ => ?_).inter (E_clopen S')
  exact (J_clopen Jo v).preimage (continuous_const.mul ((SimpleTraceFormula.soft K n).continuousLocalComponent v))
theorem W_cpt (Jc : ∀ v, IsCompact (J v : Set (GLv (Fin n) v))) (hS : S ⊆ S') (z : SimpleTraceFormula.GF K n) :
    ∃ C : Set (SimpleTraceFormula.GF K n), IsCompact C ∧ ∀ g ∈ CosetIntegralSet S S' J z, (∀ v ∈ S, cp v g = 1) → g ∈ C := by
  let Q : ∀ v : Pl K, Set (GLv (Fin n) v) := fun v => if v ∈ S then {1} else if v ∈ S' then (fun x => cp v z * x) '' (J v : Set _) else SymplecticTransfer.IntegralGLSubgroup v (Fin n)
  refine ⟨_, (SimpleTraceFormula.soft K n).cptS S' Q (fun v => ?_) (fun v hv => ?_), fun g hg h1 v => ?_⟩
  · by_cases a : v ∈ S
    · simp only [Q, if_pos a]; exact isCompact_singleton
    · by_cases b : v ∈ S'
      · simp only [Q, if_neg a, if_pos b]; exact (Jc v).image (continuous_const.mul continuous_id)
      · simp only [Q, if_neg a, if_neg b]; exact SymplecticTransfer.integralGLSubgroup_compact
  · simp only [Q, if_neg fun a => hv (hS a), if_neg hv]; exact subset_rfl
  · by_cases a : v ∈ S
    · simp only [Q, if_pos a]; exact h1 v a
    · by_cases b : v ∈ S'
      · simp only [Q, if_neg a, if_pos b]
        exact ⟨_, hg.1 v (Finset.mem_sdiff.2 ⟨b, a⟩), mul_inv_cancel_left _ _⟩
      · simp only [Q, if_neg a, if_neg b]; exact hg.2 v b
end
section
variable {S S' : Finset (Pl K)} {s : Spl (G K n) (G1 n S)}
theorem localComponent_ker_eq_one (hs : IsSplittingAt s) (y : s.p.ker) {v : Pl K} (hv : v ∈ S) : cp v y.1.2 = 1 := by
  have h := hs.1 y.1 ⟨v, hv⟩
  rw [MonoidHom.mem_ker.1 y.2] at h
  exact h.symm
theorem r_fst (hs : IsSplittingAt s) (a : G K n) : (s.r a).1.1 = a.1 := by
  show ((s.j (s.p a))⁻¹ * a).1 = a.1
  rw [Prod.fst_mul, Prod.fst_inv, (hs.2 _).1, inv_one, one_mul]
theorem localComponent_retraction_of_notMem (hs : IsSplittingAt s) (a : G K n) {w : Pl K} (hw : w ∉ S) : cp w (s.r a).1.2 = cp w a.2 := by
  show cp w ((s.j (s.p a))⁻¹ * a).2 = cp w a.2
  rw [Prod.snd_mul, Prod.snd_inv, map_mul, map_inv, (hs.2 _).2 w hw, inv_one, one_mul]
def ArchimedeanTimesIndicator (S' : Finset (Pl K)) (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)) (s : Spl (G K n) (G1 n S)) (z : SimpleTraceFormula.GF K n) (α : RankinSelbergTheory.ArchimedeanGL₃ K n → ℝ)
    (y : s.p.ker) : ℝ := α y.1.1 * if y.1.2 ∈ CosetIntegralSet S S' J z then 1 else 0
theorem nb (s : Spl (G K n) (G1 n S)) (z : s.p.ker) {V' : Set s.p.ker} (h : V' ∈ 𝓝 z) : ∃ UI ∈ 𝓝 (1 : RankinSelbergTheory.ArchimedeanGL₃ K n), ∃ (SU : Finset (Pl K))
    (Vv : ∀ v : Pl K, Set (GLv (Fin n) v)), (∀ v, Vv v ∈ 𝓝 1) ∧ ∀ y : s.p.ker, z.1.1⁻¹ * y.1.1 ∈ UI →
      (∀ v ∈ SU, (cp v z.1.2)⁻¹ * cp v y.1.2 ∈ Vv v) → (∀ v, v ∉ SU → (cp v z.1.2)⁻¹ * cp v y.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → y ∈ V' := by
  have := (SimpleTraceFormula.soft K n).lgA.toIsTopologicalGroup
  rw [nhds_subtype_eq_comap, mem_comap] at h
  obtain ⟨u, hu, su⟩ := h
  have hL : (fun w : G K n => z.1 * w) ⁻¹' u ∈ 𝓝 (1 : G K n) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by show u ∈ 𝓝 (z.1 * 1); rw [mul_one]; exact hu)
  obtain ⟨UI, hUI, UF, hUF, sub⟩ := mem_nhds_prod_iff.1 (show _ ∈ 𝓝 ((1 : RankinSelbergTheory.ArchimedeanGL₃ K n), (1 : SimpleTraceFormula.GF K n)) from hL)
  obtain ⟨SU, Vv, hV, hh⟩ := (SimpleTraceFormula.soft K n).nhd UF hUF
  refine ⟨UI, hUI, SU, Vv, hV, fun y h1 h2 h3 => su ?_⟩
  have m : (z.1⁻¹ * y.1) ∈ UI ×ˢ UF := ⟨h1, hh _ (fun v hv => by
    have := h2 v hv
    rwa [← map_inv, ← map_mul] at this) (fun v hv => by
    have := h3 v hv
    rwa [← map_inv, ← map_mul] at this)⟩
  have := sub m
  simpa using this
theorem half (hSS : S ⊆ S') (hs : IsSplittingAt s) {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)} (Jo : ∀ v, IsOpen (J v : Set (GLv (Fin n) v)))
    (Jc : ∀ v, IsCompact (J v : Set (GLv (Fin n) v))) (JK : ∀ v, (J v : Set (GLv (Fin n) v)) ⊆ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (z : s.p.ker)
    (hz : ∀ v, v ∉ S' → cp v z.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) {α : RankinSelbergTheory.ArchimedeanGL₃ K n → ℝ} (hα : IsNonnegCompactlySupported α) {UI : Set (RankinSelbergTheory.ArchimedeanGL₃ K n)} {SU : Finset (Pl K)}
    {Vv : ∀ v : Pl K, Set (GLv (Fin n) v)} (hSU : SU ⊆ S') (hVv : ∀ v, (J v : Set (GLv (Fin n) v)) ⊆ Vv v)
    (sα : Function.support α ⊆ {g | z.1.1⁻¹ * g ∈ UI}) (pα : 0 < α z.1.1) {V' : Set s.p.ker}
    (hV' : ∀ y : s.p.ker, z.1.1⁻¹ * y.1.1 ∈ UI → (∀ v ∈ SU, (cp v z.1.2)⁻¹ * cp v y.1.2 ∈ Vv v) →
      (∀ v, v ∉ SU → (cp v z.1.2)⁻¹ * cp v y.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) → y ∈ V') :
    IsNonnegCompactlySupported (ArchimedeanTimesIndicator S' J s z.1.2 α) ∧ Function.support (ArchimedeanTimesIndicator S' J s z.1.2 α) ⊆ V' ∧ 0 < ArchimedeanTimesIndicator S' J s z.1.2 α z := by
  have t1 : T2Space (G K n) := (SimpleTraceFormula.soft K n).lgA.toT2Space
  have t2 : T2Space s.p.ker := Topology.IsEmbedding.subtypeVal.t2Space
  have t3 : R1Space s.p.ker := T2Space.r1Space
  have l1 : SimpleTraceFormula.LG (G1 n S) := inferInstance
  have t4 : T2Space (G1 n S) := l1.toT2Space
  have t5 : T1Space (G1 n S) := T2Space.t1Space
  have cl := W_clopen (S := S) (S' := S') Jo z.1.2
  obtain ⟨C, Cc, hC⟩ := W_cpt Jc hSS z.1.2
  have c1 : Continuous fun y : s.p.ker => y.1.2 := continuous_snd.comp continuous_subtype_val
  have c2 : Continuous fun y : s.p.ker => y.1.1 := continuous_fst.comp continuous_subtype_val
  have hk : IsClosed (s.p.ker : Set (G K n)) := isClosed_singleton.preimage s.cp
  have cp1 : IsCompact (Subtype.val ⁻¹' (tsupport α ×ˢ C) : Set s.p.ker) :=
    hk.isClosedEmbedding_subtypeVal.isCompact_preimage (IsCompact.prod hα.2.1 Cc)
  have ne : ∀ y, ArchimedeanTimesIndicator S' J s z.1.2 α y ≠ 0 → α y.1.1 ≠ 0 ∧ y.1.2 ∈ CosetIntegralSet S S' J z.1.2 := fun y h => by
    unfold ArchimedeanTimesIndicator at h
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h
    refine ⟨a, ?_⟩
    by_contra c
    exact b (if_neg c)
  refine ⟨⟨(hα.1.comp c2).mul ((lc_if cl (1 : ℝ) 0).continuous.comp c1), HasCompactSupport.intro cp1 fun y hy => ?_,
    fun y => mul_nonneg (hα.2.2 _) (by split_ifs <;> norm_num)⟩, fun y hy => ?_, ?_⟩
  · by_contra h
    obtain ⟨a, b⟩ := ne y h
    exact hy ⟨subset_tsupport _ a, hC _ b fun v hv => localComponent_ker_eq_one hs y hv⟩
  · obtain ⟨a, b⟩ := ne y hy
    refine hV' y (sα a) (fun v hv => ?_) (fun v hv => ?_)
    · by_cases m : v ∈ S
      · rw [localComponent_ker_eq_one hs y m, localComponent_ker_eq_one hs z m, inv_one, one_mul]; exact hVv v (one_mem _)
      · exact hVv v (b.1 v (Finset.mem_sdiff.2 ⟨hSU hv, m⟩))
    · by_cases m : v ∈ S
      · rw [localComponent_ker_eq_one hs y m, localComponent_ker_eq_one hs z m, inv_one, one_mul]; exact one_mem _
      · by_cases m' : v ∈ S'
        · exact JK v (b.1 v (Finset.mem_sdiff.2 ⟨m', m⟩))
        · exact mul_mem (inv_mem (hz v m')) (b.2 v m')
  · have : z.1.2 ∈ CosetIntegralSet S S' J z.1.2 := ⟨fun v _ => by rw [inv_mul_cancel]; exact one_mem _, hz⟩
    simpa [ArchimedeanTimesIndicator, this] using pα
end
end PositiveOrbitalIntegral
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
namespace PositiveOrbitalIntegral
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open RankinSelbergTheory (G AdelicRowVector)
open CyclicBaseChange.E.GeneralProductFunction (locallyConstantCompact_ite_of_isClopen ball_clopen)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def LocalTestData₂ (S S₀ : Finset (Pl K)) (F : ∀ v : Pl K, YL v n → ℂ) (B : ∀ v : Pl K, (Fin n → Fv K v) × (Fin n → Fv K v) → ℂ)
    (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)) (z₁ z₂ : SimpleTraceFormula.GF K n) (v : Pl K) (p : YL v n) : ℂ :=
  if v ∈ S then F v p else I ((cp v z₁)⁻¹ * p.1 ∈ J v) * I ((cp v z₂)⁻¹ * p.2.1 ∈ J v) *
    (if v ∈ S₀ then B v p.2.2 else I (‖p.2.2.1‖ ≤ 1 ∧ ‖p.2.2.2‖ ≤ 1))
theorem locallyConstantCompactSupport_coset_indicator {v : Pl K} {J : Subgroup (GLv (Fin n) v)} (Jo : IsOpen (J : Set (GLv (Fin n) v))) (Jc : IsCompact (J : Set (GLv (Fin n) v)))
    (c : GLv (Fin n) v) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun a : GLv (Fin n) v => I (c⁻¹ * a ∈ J) := by
  have c0 : IsClopen (J : Set (GLv (Fin n) v)) := ⟨Subgroup.isClosed_of_isOpen _ Jo, Jo⟩
  have cl : IsClopen {a | c⁻¹ * a ∈ J} := c0.preimage (continuous_const.mul continuous_id)
  have cpt : IsCompact {a | c⁻¹ * a ∈ J} := by
    have := Jc.image (continuous_const.mul continuous_id : Continuous fun x : GLv (Fin n) v => c * x)
    convert this using 1
    ext a
    exact ⟨fun h => ⟨_, h, mul_inv_cancel_left _ _⟩, by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
  exact locallyConstantCompact_ite_of_isClopen cl cpt
theorem locallyConstantCompactSupport_ball_indicator (v : Pl K) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun p : (Fin n → Fv K v) × (Fin n → Fv K v) => I (‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1) :=
  locallyConstantCompact_ite_of_isClopen (C := {x : Fin n → Fv K v | ‖x‖ ≤ 1} ×ˢ {x : Fin n → Fv K v | ‖x‖ ≤ 1}) (ball_clopen.1.prod ball_clopen.1) (ball_clopen.2.prod ball_clopen.2)
theorem LCC_TFn {S S₀ : Finset (Pl K)} {F : ∀ v : Pl K, YL v n → ℂ} {B : ∀ v : Pl K, (Fin n → Fv K v) × (Fin n → Fv K v) → ℂ}
    {J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)} (Jo : ∀ v, IsOpen (J v : Set (GLv (Fin n) v))) (Jc : ∀ v, IsCompact (J v : Set (GLv (Fin n) v)))
    (z₁ z₂ : SimpleTraceFormula.GF K n) (v : Pl K) (hv : v ∈ S → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (F v)) (hb : v ∉ S → v ∈ S₀ → SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (B v)) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (LocalTestData₂ S S₀ F B J z₁ z₂ v) := by
  by_cases a : v ∈ S
  · have : LocalTestData₂ S S₀ F B J z₁ z₂ v = F v := funext fun p => if_pos a
    rw [this]; exact hv a
  · have d : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ fun p : (Fin n → Fv K v) × (Fin n → Fv K v) => if v ∈ S₀ then B v p else I (‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1) := by
      by_cases b : v ∈ S₀
      · simp only [if_pos b]; exact hb a b
      · simp only [if_neg b]; exact locallyConstantCompactSupport_ball_indicator v
    have := locallyConstantCompactSupport_mul_three (locallyConstantCompactSupport_coset_indicator (Jo v) (Jc v) (cp v z₁)) (locallyConstantCompactSupport_coset_indicator (Jo v) (Jc v) (cp v z₂)) d
    have e : LocalTestData₂ S S₀ F B J z₁ z₂ v = _ := funext fun p => if_neg a
    rw [e]; exact this
section
variable {S S₀ S' : Finset (Pl K)} {s : Spl (G K n) (G1 n S)}
theorem id1 (hs : IsSplittingAt s) (h1 : S ⊆ S₀) (h2 : S₀ ⊆ S') (F : ∀ v : Pl K, YL v n → ℂ) (B : ∀ v : Pl K, (Fin n → Fv K v) × (Fin n → Fv K v) → ℂ)
    (J : ∀ v : Pl K, Subgroup (GLv (Fin n) v)) (z₁ z₂ : SimpleTraceFormula.GF K n) (α β : RankinSelbergTheory.ArchimedeanGL₃ K n → ℝ) (P Q : SchwartzMap (RankinSelbergTheory.ArchimedeanRowVector K (Fin n)) ℂ)
    (a b : G K n) (x y : AdelicRowVector K (Fin n)) :
    (α a.1 : ℂ) * (β b.1 : ℂ) * P (RankinSelbergTheory.inf x) * Q (RankinSelbergTheory.inf y) * (∏ v ∈ S', LocalTestData₂ S S₀ F B J z₁ z₂ v (cp v a.2, cp v b.2, cv v x, cv v y)) *
      (if ∀ v ∉ S', cp v a.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ cp v b.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ‖cv v x‖ ≤ 1 ∧ ‖cv v y‖ ≤ 1 then 1 else 0) =
    (∏ v : S, F v.1 (s.p a v, s.p b v, cv v.1 x, cv v.1 y)) * (((ArchimedeanTimesIndicator S' J s z₁ α (s.r a) * ArchimedeanTimesIndicator S' J s z₂ β (s.r b) : ℝ) : ℂ) * pt S S₀ P Q B x y) := by
  have r1 : ∀ (z : SimpleTraceFormula.GF K n) (γ : RankinSelbergTheory.ArchimedeanGL₃ K n → ℝ) (c : G K n), ((ArchimedeanTimesIndicator S' J s z γ (s.r c) : ℝ) : ℂ) =
      (γ c.1 : ℂ) * I ((∀ v ∈ S' \ S, (cp v z)⁻¹ * cp v c.2 ∈ J v) ∧ ∀ v, v ∉ S' → cp v c.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) := fun z γ c => by
    have e : (s.r c).1.2 ∈ CosetIntegralSet S S' J z ↔ ((∀ v ∈ S' \ S, (cp v z)⁻¹ * cp v c.2 ∈ J v) ∧ ∀ v, v ∉ S' → cp v c.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) := by
      refine and_congr (forall₂_congr fun v hv => ?_) (forall₂_congr fun v hv => ?_)
      · rw [localComponent_retraction_of_notMem hs c (Finset.mem_sdiff.1 hv).2]
      · rw [localComponent_retraction_of_notMem hs c fun m => hv ((h1.trans h2) m)]
    simp only [ArchimedeanTimesIndicator, r_fst hs, I, e]
    split_ifs <;> simp
  have A := alg h1 h2 (fun v => F v (cp v a.2, cp v b.2, cv v x, cv v y)) (fun v => B v (cv v x, cv v y))
    (fun v => (cp v z₁)⁻¹ * cp v a.2 ∈ J v) (fun v => (cp v z₂)⁻¹ * cp v b.2 ∈ J v) (fun v => cp v a.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n))
    (fun v => cp v b.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (fun v => ‖cv v x‖ ≤ 1 ∧ ‖cv v y‖ ≤ 1)
  have e1 : ∏ v : S, F v.1 (s.p a v, s.p b v, cv v.1 x, cv v.1 y) = ∏ v ∈ S, F v (cp v a.2, cp v b.2, cv v x, cv v y) := by
    rw [← Finset.prod_coe_sort S (fun v => F v (cp v a.2, cp v b.2, cv v x, cv v y))]
    exact Finset.prod_congr rfl fun v _ => by rw [hs.1 a v, hs.1 b v]
  have A' : (∏ v ∈ S', LocalTestData₂ S S₀ F B J z₁ z₂ v (cp v a.2, cp v b.2, cv v x, cv v y)) *
      (if ∀ v ∉ S', cp v a.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ cp v b.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ‖cv v x‖ ≤ 1 ∧ ‖cv v y‖ ≤ 1 then 1 else 0) = _ := A
  rw [e1, Complex.ofReal_mul, r1, r1]
  refine (mul_assoc _ _ _).trans ?_
  rw [A']
  simp only [pt]
  change _ = _ * (_ * (_ * _ * _ * I _))
  ring
end
theorem ex_haar : ∃ ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n), ν.IsHaarMeasure := by
  have lg := (SimpleTraceFormula.soft K n).lgI
  exact ⟨Measure.haar, inferInstance⟩
theorem nb2 {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (g : H) {U : Set H} (h : U ∈ 𝓝 (1 : H)) : {x | g⁻¹ * x ∈ U} ∈ 𝓝 g :=
  (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by show U ∈ 𝓝 (g⁻¹ * g); rw [inv_mul_cancel]; exact h)
set_option maxHeartbeats 1000000 in
theorem top' (ha : ArchimedeanBumpFunctions) : TestDataExistence := fun K _ _ n S S₀ S₁ s F v₂ v₃ t₂ t₃ P Q B y₀ hs hn hS hF m₂ m₃ e₂ e₃ hB V₁ hV₁ V₂ hV₂ => by
  have sf := SimpleTraceFormula.soft K n
  have lg := sf.lgI
  obtain ⟨ν, hν⟩ := ex_haar (K := K) (n := n)
  obtain ⟨UI₁, hUI₁, SU₁, Vv₁, hVv₁, N₁⟩ := nb s y₀ hV₁
  obtain ⟨UI₂, hUI₂, SU₂, Vv₂, hVv₂, N₂⟩ := nb s 1 hV₂
  have hJ : ∀ v : Pl K, ∃ J : Subgroup (GLv (Fin n) v), IsOpen (J : Set (GLv (Fin n) v)) ∧ IsCompact (J : Set (GLv (Fin n) v)) ∧
      (J : Set (GLv (Fin n) v)) ⊆ Vv₁ v ∩ Vv₂ v ∩ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := fun v =>
    SimpleTraceFormula.Iw.localGL_locallyProfinite _ (inter_mem (inter_mem (hVv₁ v) (hVv₂ v)) (SymplecticTransfer.integralGLSubgroup_open.mem_nhds (one_mem _)))
  choose J Jo Jc Js using hJ
  obtain ⟨h₀, h₁, h₄, κ₀, α₁, sh₀, sh₁, sh₄, cκ₀, kκ₀, cα₁, sα₁, pα₁, eα₁⟩ := ha K n ν y₀.1.1 hn hν _ (nb2 _ hUI₁)
  obtain ⟨h₂, h₃, h₅, κ₁, α₂, sh₂, sh₃, sh₅, cκ₁, kκ₁, cα₂, sα₂, pα₂, eα₂⟩ := ha K n ν (1 : s.p.ker).1.1 hn hν _ (nb2 _ hUI₂)
  have fin := eventually_cofinite.1 (sf.ae y₀.1.2)
  let S' : Finset (Pl K) := S₀ ∪ S₁ ∪ SU₁ ∪ SU₂ ∪ fin.toFinset
  have b0 : S₀ ⊆ S' := fun v h => by simp [S', h]
  have b1 : S₁ ⊆ S' := fun v h => by simp [S', h]
  have b2 : SU₁ ⊆ S' := fun v h => by simp [S', h]
  have b3 : SU₂ ⊆ S' := fun v h => by simp [S', h]
  have b4 : ∀ v, v ∉ S' → cp v y₀.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := fun v h => by
    by_contra c
    exact h (by simp only [S', Finset.mem_union, Set.Finite.mem_toFinset]; exact Or.inr c)
  have b5 : ∀ v, v ∉ S' → cp v (1 : s.p.ker).1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := fun v h => by
    show cp v 1 ∈ _
    rw [map_one]; exact one_mem _
  have A₁ := half (hS.trans b0) hs Jo Jc (fun v => fun x hx => (Js v hx).2) y₀ b4 cα₁ b2 (fun v x hx => (Js v hx).1.1) sα₁ pα₁ N₁
  have A₂ := half (hS.trans b0) hs Jo Jc (fun v => fun x hx => (Js v hx).2) 1 b5 cα₂ b3 (fun v x hx => (Js v hx).1.2) sα₂ pα₂ N₂
  have hTF : ∀ v ∈ S, LocalTestData₂ S S₀ F B J y₀.1.2 (1 : s.p.ker).1.2 v = F v := fun v hv => funext fun p => if_pos hv
  refine ⟨{ S' := S', F := LocalTestData₂ S S₀ F B J y₀.1.2 (1 : s.p.ker).1.2,
            lcc := fun v _ => LCC_TFn Jo Jc _ _ v (hF v) fun a b => hB v (Finset.mem_sdiff.2 ⟨b, a⟩),
            ν := ν, haar := hν, h := ![h₀, h₁, h₂, h₃, h₄, h₅], sm := ?_, κ := ![κ₀, κ₁], κs := ?_, P := ![P, Q],
            v₂ := v₂, v₃ := v₃, m₂ := b0 (hS m₂), m₃ := b0 (hS m₃), t₂ := t₂, t₃ := t₃, e₂ := ?_, e₃ := ?_ },
    ArchimedeanTimesIndicator S' J s y₀.1.2 α₁, ArchimedeanTimesIndicator S' J s (1 : s.p.ker).1.2 α₂, rfl, rfl, hS.trans b0, b1, hTF, A₁.1, A₂.1, A₁.2.1, A₂.2.1, A₁.2.2, A₂.2.2, ?_⟩
  · intro i; fin_cases i
    exacts [sh₀, sh₁, sh₂, sh₃, sh₄, sh₅]
  · intro i; fin_cases i
    exacts [⟨cκ₀, kκ₀⟩, ⟨cκ₁, kκ₁⟩]
  · rw [hTF v₂ m₂]; exact e₂
  · rw [hTF v₃ m₃]; exact e₃
  · intro a b x y
    have := id1 hs hS b0 F B J y₀.1.2 (1 : s.p.ker).1.2 α₁ α₂ P Q a b x y
    rw [← this, ← eα₁ a.1, ← eα₂ b.1]
    rfl
end PositiveOrbitalIntegral
theorem archimedeanBumpFunctions_holds₂ : ArchimedeanBumpFunctions := PositiveOrbitalIntegral.archimedeanBumpFunctions_holds
theorem top (a : ArchimedeanBumpFunctions) : TestDataExistence := PositiveOrbitalIntegral.top' a
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd iT Lev)
section gen
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {ι κ Ω : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [TopologicalSpace Ω]
theorem bd_comp {Φ : AdelicRowVector K ι → ℂ} {T : AdelicRowVector K' κ → AdelicRowVector K ι} {N N' : ℕ} {c k A : ℝ} (c1 : 1 ≤ c) (k0 : 0 ≤ k)
    (h1 : ∀ p, ‖RankinSelbergTheory.inf p‖ ≤ c * ‖RankinSelbergTheory.inf (T p)‖) (h2 : ∀ p, Lev N (T p) → Lev N' p) (h : Bd N k A Φ) :
    Bd N' k (A * c ^ k) fun p => Φ (T p) := fun p => by
  refine ⟨(h (T p)).1.trans ?_, fun e => h2 p ((h (T p)).2 e)⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ h.nonneg
  have c0 : 0 < c := by linarith
  have : 1 + ‖RankinSelbergTheory.inf p‖ ≤ c * (1 + ‖RankinSelbergTheory.inf (T p)‖) := by
    have := h1 p
    linarith
  have h := Real.rpow_le_rpow_of_nonpos (by positivity) this (neg_nonpos.2 k0)
  rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity)] at h
  exact h
theorem isUniformlyRapidFamily_const {Θ : AdelicRowVector K ι → ℂ} (h : Rap Θ) : IsUniformlyRapidFamily fun _ : Ω => Θ :=
  ⟨h.1.comp continuous_snd, fun Q _ => let ⟨_, N, hN, h⟩ := h; ⟨N, hN, fun k => let ⟨C, e⟩ := h k; ⟨C, fun _ _ => e⟩⟩⟩
theorem isUniformlyRapidFamily_comp {Ψ : Ω → AdelicRowVector K ι → ℂ} {T : Ω → AdelicRowVector K' κ → AdelicRowVector K ι} (hΨ : IsUniformlyRapidFamily Ψ) (hT : Continuous (Function.uncurry T))
    (h : ∀ Q, IsCompact Q → ∃ (c : ℝ) (f : ℕ → ℕ), 1 ≤ c ∧ (∀ N, 0 < N → 0 < f N) ∧ ∀ ω ∈ Q, ∀ p,
      ‖RankinSelbergTheory.inf p‖ ≤ c * ‖RankinSelbergTheory.inf (T ω p)‖ ∧ ∀ N, 0 < N → Lev N (T ω p) → Lev (f N) p) : IsUniformlyRapidFamily fun ω p => Ψ ω (T ω p) := by
  refine ⟨hΨ.1.comp (continuous_fst.prodMk hT), fun Q hQ => ?_⟩
  obtain ⟨c, f, c1, f0, e⟩ := h Q hQ
  obtain ⟨N, hN, hb⟩ := hΨ.2 Q hQ
  refine ⟨f N, f0 N hN, fun k => ?_⟩
  obtain ⟨A, hA⟩ := hb (max k 0)
  exact ⟨A * c ^ max k 0, fun ω hω => (bd_comp c1 (le_max_right _ _) (fun p => (e ω hω p).1) (fun p => (e ω hω p).2 N hN) (hA ω hω)).mono' (le_max_left _ _)⟩
theorem isUniformlyRapidFamily_mul_continuous {Ψ : Ω → AdelicRowVector K ι → ℂ} {c : Ω → ℂ} (hc : Continuous c) (h : IsUniformlyRapidFamily Ψ) : IsUniformlyRapidFamily fun ω p => c ω * Ψ ω p := by
  refine ⟨(hc.comp continuous_fst).mul h.1, fun Q hQ => ?_⟩
  obtain ⟨N, hN, hb⟩ := h.2 Q hQ
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨N, hN, fun k => ?_⟩
  obtain ⟨A, hA⟩ := hb k
  refine ⟨|B| * A, fun ω hω => (hA ω hω).of_le (abs_nonneg _) fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hB ω hω).trans (le_abs_self _)) (norm_nonneg _)
end gen
section tw
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def sl (g g' : G K n) (p : AdelicRowColumn K n) : AdelicRowColumn K n := Sum.elim (p ∘ .inl ᵥ* adelicMatrixHom₂ g) (adelicMatrixHom₂ g'⁻¹ *ᵥ p ∘ .inr)
theorem sl_l (g g' : G K n) (p : AdelicRowColumn K n) : sl g g' p ∘ .inl = RankinSelbergTheory.act (p ∘ .inl) g := rfl
theorem sl_r (g g' : G K n) (p : AdelicRowColumn K n) : sl g g' p ∘ .inr = RankinSelbergTheory.act (p ∘ .inr) (iT g') := by
  rw [← inv_inv g', ← RankinSelbergTheory.MirabolicNormOneGroup.cv_eq_act_iT_inv, inv_inv]; rfl
theorem inf_comp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (e : a → b) (p : AdelicRowVector K b) : ‖RankinSelbergTheory.inf (p ∘ e)‖ ≤ ‖RankinSelbergTheory.inf p‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm (RankinSelbergTheory.inf p) (e i)
theorem sl_bd {Q₁ Q₂ : Set (G K n)} (h₁ : IsCompact Q₁) (h₂ : IsCompact Q₂) : ∃ (c : ℝ) (M : ℕ), 1 ≤ c ∧ 0 < M ∧ ∀ g ∈ Q₁, ∀ g' ∈ Q₂, ∀ p : AdelicRowColumn K n,
    ‖RankinSelbergTheory.inf p‖ ≤ c * ‖RankinSelbergTheory.inf (sl g g' p)‖ ∧ ∀ N, Lev N (sl g g' p) → Lev (N * M) p := by
  obtain ⟨c₁, M₁, a₁, m₁, b₁⟩ := RankinSelbergTheory.act_bd h₁.inv
  obtain ⟨c₂, M₂, a₂, m₂, b₂⟩ := RankinSelbergTheory.act_bd (h₂.image RankinSelbergTheory.continuous_adelicInvTranspose).inv
  refine ⟨max c₁ c₂, M₁ * M₂, le_max_of_le_left a₁, by positivity, fun g hg g' hg' p => ?_⟩
  have l := b₁ g⁻¹ (Set.inv_mem_inv.2 hg) (sl g g' p ∘ .inl)
  have r := b₂ (iT g')⁻¹ (Set.inv_mem_inv.2 ⟨g', hg', rfl⟩) (sl g g' p ∘ .inr)
  rw [sl_l, RankinSelbergTheory.act_inv] at l
  rw [sl_r, RankinSelbergTheory.act_inv] at r
  rw [← sl_l g g' p] at l
  rw [← sl_r g g' p] at r
  refine ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_, fun N h i => ?_⟩
  · rcases i with i | i
    · exact (norm_le_pi_norm (RankinSelbergTheory.inf (p ∘ .inl)) i).trans (l.1.trans (mul_le_mul (le_max_left _ _) (inf_comp _ _) (norm_nonneg _) (by linarith [le_max_left c₁ c₂])))
    · exact (norm_le_pi_norm (RankinSelbergTheory.inf (p ∘ .inr)) i).trans (r.1.trans (mul_le_mul (le_max_right _ _) (inf_comp _ _) (norm_nonneg _) (by linarith [le_max_left c₁ c₂])))
  · rcases i with i | i
    · have := (l.2 N fun j => h (.inl j)).mul M₂ i
      rwa [mul_assoc] at this
    · have := (r.2 N fun j => h (.inr j)).mul M₁ i
      rwa [mul_assoc, mul_comm M₂ M₁] at this
end tw
end CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd iT Lev)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem elim_c {Y : Type} [TopologicalSpace Y] {f g : Y → AdelicRowVector K (Fin n)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun a => (Sum.elim (f a) (g a) : AdelicRowColumn K n) := continuous_pi fun s => by
  rcases s with i | i
  · exact (continuous_apply i).comp hf
  · exact (continuous_apply i).comp hg
theorem sl_cont {Y : Type} [TopologicalSpace Y] {a b : Y → G K n} {p : Y → AdelicRowColumn K n} (ha : Continuous a) (hb : Continuous b) (hp : Continuous p) :
    Continuous fun y => sl (a y) (b y) (p y) :=
  elim_c ((continuous_pi fun i => (continuous_apply _).comp hp : Continuous fun y => p y ∘ Sum.inl).matrix_vecMul (LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp ha))
    ((LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp hb.inv).matrix_mulVec (continuous_pi fun i => (continuous_apply _).comp hp : Continuous fun y => p y ∘ Sum.inr))
def sT (γ : SquareMatrix₅ K n) (x : G K n) (p : AdelicRowColumn K n) : X (AdeleRingProduct K) n := act (jG x) (mk (γ.map (φK K)) (p ∘ .inl) (p ∘ .inr))
theorem hi (x : G K n) : ((jG x)⁻¹).val = adelicMatrixHom₂ x⁻¹ := by rw [← map_inv]; rfl
theorem sT_r (γ : SquareMatrix₅ K n) (x : G K n) (p : AdelicRowColumn K n) (s : Fin n ⊕ Fin n) : sT γ x p (.inr s) = sl x x p s := by
  rcases s with i | i
  · rfl
  · show (((jG x)⁻¹).val *ᵥ _) i = _
    rw [hi]; rfl
theorem sT_cont (γ : SquareMatrix₅ K n) : Continuous (Function.uncurry (sT γ)) := by
  refine continuous_pi fun s => ?_
  rcases s with ⟨a, b⟩ | s
  · have : Continuous fun z : G K n × AdelicRowColumn K n => adelicMatrixHom₂ z.1⁻¹ * γ.map (φK K) * adelicMatrixHom₂ z.1 :=
      ((LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_fst.inv).matrix_mul continuous_const).matrix_mul (LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp continuous_fst)
    refine (this.matrix_elem a b).congr fun z => ?_
    show _ = (((jG z.1)⁻¹).val * γ.map (φK K) * (jG z.1).val) a b
    rw [hi]; rfl
  · refine ((continuous_apply s).comp (sl_cont continuous_fst continuous_fst continuous_snd)).congr fun z => ?_
    exact (sT_r γ z.1 z.2 s).symm
theorem tw1 (Φ : X (AdeleRingProduct K) n → ℂ) (γ : SquareMatrix₅ K n) (h : Rap Φ) : IsUniformlyRapidFamily (slc Φ γ) := by
  refine isUniformlyRapidFamily_comp (Ψ := fun _ => Φ) (T := sT γ) (isUniformlyRapidFamily_const h) (sT_cont γ) fun Q hQ => ?_
  obtain ⟨c, M, c1, M0, e⟩ := sl_bd hQ hQ
  refine ⟨c, (· * M), c1, fun N hN => by positivity, fun x hx p => ?_⟩
  have r : ∀ s, sl x x p s = sT γ x p (.inr s) := fun s => (sT_r γ x p s).symm
  obtain ⟨e1, e2⟩ := e x hx x hx p
  refine ⟨e1.trans (mul_le_mul_of_nonneg_left ?_ (by linarith)), fun N _ h => e2 N fun s => ?_⟩
  · have : sl x x p = sT γ x p ∘ Sum.inr := funext r
    rw [this]; exact inf_comp _ _
  · rw [r]; exact h _
theorem sl_cmp {Q : Set (G K n × G K n)} (hQ : IsCompact Q) (f₁ f₂ : G K n × G K n → G K n) (c₁ : Continuous f₁) (c₂ : Continuous f₂) :
    ∃ (c : ℝ) (f : ℕ → ℕ), 1 ≤ c ∧ (∀ N, 0 < N → 0 < f N) ∧ ∀ ω ∈ Q, ∀ p : AdelicRowColumn K n,
      ‖RankinSelbergTheory.inf p‖ ≤ c * ‖RankinSelbergTheory.inf (sl (f₁ ω) (f₂ ω) p)‖ ∧ ∀ N, 0 < N → Lev N (sl (f₁ ω) (f₂ ω) p) → Lev (f N) p := by
  obtain ⟨c, M, c1, M0, e⟩ := sl_bd (hQ.image c₁) (hQ.image c₂)
  exact ⟨c, (· * M), c1, fun N hN => by positivity, fun ω hω p => let ⟨a, b⟩ := e _ ⟨ω, hω, rfl⟩ _ ⟨ω, hω, rfl⟩ p; ⟨a, fun N _ => b N⟩⟩
theorem sl_int (g g' : G K n) (f : AdelicRowColumn K n → ℂ) : ∫ q, f (sl g g' q) ∂μV K _ = ((ad g' / ad g : ℝ) : ℂ) * ∫ q, f q ∂μV K _ := by
  let E := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n => AdeleRingProduct K)
  have mE : MeasurePreserving E (μV K (Fin n ⊕ Fin n)) ((μV K (Fin n)).prod (μV K (Fin n))) :=
    measurePreserving_sumPiEquivProdPi (X := fun _ : Fin n ⊕ Fin n => AdeleRingProduct K) fun _ => (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)
  let a := RankinSelbergTheory.actContinuousAddEquiv g
  let b := RankinSelbergTheory.actContinuousAddEquiv (iT g')
  have h1 := addEquivAddHaarChar_smul_map (μV K (Fin n)) a
  have h2 := addEquivAddHaarChar_smul_map (μV K (Fin n)) b
  have ca : (addEquivAddHaarChar a : ℝ) = ad g := RankinSelbergTheory.Δ_eq g
  have cb : (addEquivAddHaarChar b : ℝ) = (ad g')⁻¹ := (RankinSelbergTheory.Δ_eq _).trans (RankinSelbergTheory.absDet_adelicInvTranspose g')
  have c1 : Continuous (a : AdelicRowVector K (Fin n) → AdelicRowVector K (Fin n)) := a.continuous
  have c2 : Continuous (b : AdelicRowVector K (Fin n) → AdelicRowVector K (Fin n)) := b.continuous
  have e : (μV K (Fin n)).prod (μV K (Fin n)) = ((addEquivAddHaarChar a : ℝ≥0∞) * addEquivAddHaarChar b) •
      ((μV K (Fin n)).prod (μV K (Fin n))).map (Prod.map a b) := by
    rw [← Measure.map_prod_map _ _ c1.measurable c2.measurable]
    have e : (μV K (Fin n)).prod (μV K (Fin n)) = (addEquivAddHaarChar a • Measure.map a (μV K (Fin n))).prod
        (addEquivAddHaarChar b • Measure.map b (μV K (Fin n))) := by rw [h1, h2]
    rw [ENNReal.smul_def, ENNReal.smul_def, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at e
    exact e
  have hemb : MeasurableEmbedding (Prod.map a b) := (Homeomorph.prodCongr a.toHomeomorph b.toHomeomorph).measurableEmbedding
  have key : ∀ q, E.symm (Prod.map a b (E q)) = sl g g' q := fun q => by
    funext s
    rcases s with i | i
    · rfl
    · exact (congrFun (sl_r g g' q) i).symm
  have t : ∫ q, f q ∂μV K _ = (addEquivAddHaarChar a * addEquivAddHaarChar b : ℝ) * ∫ q, f (sl g g' q) ∂μV K _ := by
    calc _ = ∫ u, f (E.symm u) ∂(μV K (Fin n)).prod (μV K (Fin n)) := ((mE.symm E).integral_comp' f).symm
      _ = ∫ u, f (E.symm u) ∂(((addEquivAddHaarChar a : ℝ≥0∞) * addEquivAddHaarChar b) • ((μV K (Fin n)).prod (μV K (Fin n))).map (Prod.map a b)) :=
        congrArg (fun ν => ∫ u, f (E.symm u) ∂ν) e
      _ = _ := by
        rw [integral_smul_measure, hemb.integral_map, ← mE.integral_comp' (g := fun u => f (E.symm (Prod.map a b u)))]
        simp only [key, ENNReal.toReal_mul, ENNReal.coe_toReal, Complex.real_smul, Complex.ofReal_mul]
  have p := (RankinSelbergTheory.ad_pos g).ne'
  have p' := (RankinSelbergTheory.ad_pos g').ne'
  rw [t, ca, cb, ← mul_assoc, ← Complex.ofReal_mul]
  have : ad g' / ad g * (ad g * (ad g')⁻¹) = 1 := by field_simp
  rw [this]; simp
theorem vecMul_dotProduct_mulVec_of_mul_eq_one {M M' : Matrix (Fin n) (Fin n) (AdeleRingProduct K)} (h : M * M' = 1) (a b : AdelicRowVector K (Fin n)) : (a ᵥ* M) ⬝ᵥ (M' *ᵥ b) = a ⬝ᵥ b := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
theorem rowColumnPairFourier_twist (g g' : G K n) (Θ : AdelicRowColumn K n → ℂ) (p : AdelicRowColumn K n) :
    RowColumnPairFourier 1 (tw g g' Θ) p = ((ad g' / ad g : ℝ) : ℂ) * RowColumnPairFourier 1 Θ (sl g' g p) := by
  have e1 : adelicMatrixHom₂ g * adelicMatrixHom₂ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have e2 : adelicMatrixHom₂ g' * adelicMatrixHom₂ g'⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [RowColumnPairFourier, RowColumnPairFourier, ← sl_int]
  refine integral_congr_ae (.of_forall fun q => ?_)
  show Θ (sl g g' q) * _ = Θ (sl g g' q) * _
  simp only [sl, Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_dotProduct_mulVec_of_mul_eq_one e1, vecMul_dotProduct_mulVec_of_mul_eq_one e2]
theorem tw2 (Θ : AdelicRowColumn K n → ℂ) (h : Rap Θ) (h' : Rap (RowColumnPairFourier 1 Θ)) : IsUniformlyRapidFamily (fun z : G K n × G K n => tw z.1 z.2 Θ) ∧
    IsUniformlyRapidFamily fun z : G K n × G K n => RowColumnPairFourier 1 (tw z.1 z.2 Θ) := by
  have c₁ : Continuous (Function.uncurry fun z : G K n × G K n => sl z.1 z.2) :=
    sl_cont (a := fun y : (G K n × G K n) × AdelicRowColumn K n => y.1.1) (b := fun y => y.1.2) (p := fun y => y.2) continuous_fst.fst continuous_fst.snd continuous_snd
  have c₂ : Continuous (Function.uncurry fun z : G K n × G K n => sl z.2 z.1) :=
    sl_cont (a := fun y : (G K n × G K n) × AdelicRowColumn K n => y.1.2) (b := fun y => y.1.1) (p := fun y => y.2) continuous_fst.snd continuous_fst.fst continuous_snd
  have b₁ := fun Q (hQ : IsCompact Q) => sl_cmp (K := K) (n := n) hQ Prod.fst Prod.snd continuous_fst continuous_snd
  have b₂ := fun Q (hQ : IsCompact Q) => sl_cmp (K := K) (n := n) hQ Prod.snd Prod.fst continuous_snd continuous_fst
  have k₁ : IsUniformlyRapidFamily (fun _ : G K n × G K n => Θ) := isUniformlyRapidFamily_const h
  have k₂ : IsUniformlyRapidFamily (fun _ : G K n × G K n => RowColumnPairFourier 1 Θ) := isUniformlyRapidFamily_const h'
  have u₁ := isUniformlyRapidFamily_comp k₁ c₁ b₁
  have u := isUniformlyRapidFamily_comp k₂ c₂ b₂
  refine ⟨u₁, ?_⟩
  have c : Continuous fun z : G K n × G K n => ((ad z.2 / ad z.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((RankinSelbergTheory.ad_cont.comp continuous_snd).div (RankinSelbergTheory.ad_cont.comp continuous_fst) fun z => (RankinSelbergTheory.ad_pos _).ne')
  have := isUniformlyRapidFamily_mul_continuous c u
  convert this using 2 with z
  funext p
  exact rowColumnPairFourier_twist z.1 z.2 Θ p
theorem tw_th : UniformRapidBounds := fun K _ _ n => ⟨tw1, tw2⟩
end CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd iT Lev)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
theorem lev_R (R : AdelicRowVector k (Fin n) ≃ₜ+ AdeleRingProduct L) (hl : ∀ v x y, cv v x = cv v y ↔ ∀ w ∈ ov h v, ev w (R x).2 = ev w (R y).2) {N : ℕ} (hN : 0 < N) :
    ∃ M : ℕ, 0 < M ∧ ∀ x : AdelicRowVector k (Fin n), Lev N x → (M : FiniteAdeles₄ L) * (R x).2 ∈ IntegralFiniteAdeles₃ L := by
  have c : Continuous fun x : AdelicRowVector k (Fin n) => (R x).2 := continuous_snd.comp R.continuous
  obtain ⟨M, M0, hM⟩ := RankinSelbergTheory.den_cpt ((RankinSelbergTheory.box_cpt (K := k) (ι := Fin n) hN 0).image c)
  refine ⟨M, M0, fun x hx => ?_⟩
  let x' : AdelicRowVector k (Fin n) := fun i => (0, (x i).2)
  have b : x' ∈ RankinSelbergTheory.box N 0 := ⟨by
    have : RankinSelbergTheory.inf x' = 0 := rfl
    simp [this], hx⟩
  have e : (R x').2 = (R x).2 := by
    refine Subtype.ext (funext fun w => ?_)
    exact (hl (und h w) x' x).1 rfl w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
  rw [← e]
  exact hM _ ⟨x', b, rfl⟩
variable (F : Fr h θ γ)
def pT (p : V2 L) : AdelicRowColumn k n := Sum.elim (F.R.symm (p 0)) (F.Cc.symm (p 1))
theorem pT_cont : Continuous (pT F) := continuous_pi fun s => by
  rcases s with i | i
  · exact (continuous_apply i).comp (F.R.symm.continuous.comp (continuous_apply 0))
  · exact (continuous_apply i).comp (F.Cc.symm.continuous.comp (continuous_apply 1))
theorem pT_l (p : V2 L) : pT F p ∘ Sum.inl = F.R.symm (p 0) := rfl
theorem pT_r (p : V2 L) : pT F p ∘ Sum.inr = F.Cc.symm (p 1) := rfl
theorem inf_cmp {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (e : a → b) (p : AdelicRowVector k b) : ‖RankinSelbergTheory.inf (p ∘ e)‖ ≤ ‖RankinSelbergTheory.inf p‖ :=
  inf_comp e p
theorem pull_bd : ∃ (c : ℝ) (f : ℕ → ℕ), 1 ≤ c ∧ (∀ N, 0 < N → 0 < f N) ∧ ∀ p : V2 L,
    ‖RankinSelbergTheory.inf p‖ ≤ c * ‖RankinSelbergTheory.inf (pT F p)‖ ∧ ∀ N, 0 < N → Lev N (pT F p) → Lev (f N) p := by
  have a := fun N (hN : 0 < N) => lev_R F.R F.loc hN
  have b := fun N (hN : 0 < N) => lev_R F.Cc F.locC hN
  choose! f f0 f1 using a
  choose! g g0 g1 using b
  set c : ℝ := max 1 (max ‖(F.RI : ArchimedeanRowVector k (Fin n) →L[ℝ] ArchimedeanCompletionProduct L)‖ ‖(F.CI : ArchimedeanRowVector k (Fin n) →L[ℝ] ArchimedeanCompletionProduct L)‖) with hc
  have c1 : 1 ≤ c := le_max_left _ _
  refine ⟨c, fun N => f N * g N, c1, fun N hN => mul_pos (f0 N hN) (g0 N hN), fun p => ⟨?_, fun N hN hl i => ?_⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    fin_cases i
    · have e : RankinSelbergTheory.inf p 0 = F.RI (RankinSelbergTheory.inf (F.R.symm (p 0))) := by
        have := (F.inf (F.R.symm (p 0))).1
        rw [F.R.apply_symm_apply] at this
        exact this
      show ‖RankinSelbergTheory.inf p 0‖ ≤ _
      rw [e]
      refine ((F.RI : ArchimedeanRowVector k (Fin n) →L[ℝ] ArchimedeanCompletionProduct L).le_opNorm _).trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _ _)) (inf_cmp Sum.inl (pT F p)) (norm_nonneg _) (by positivity))
    · have e : RankinSelbergTheory.inf p 1 = F.CI (RankinSelbergTheory.inf (F.Cc.symm (p 1))) := by
        have := (F.inf (F.Cc.symm (p 1))).2
        rw [F.Cc.apply_symm_apply] at this
        exact this
      show ‖RankinSelbergTheory.inf p 1‖ ≤ _
      rw [e]
      refine ((F.CI : ArchimedeanRowVector k (Fin n) →L[ℝ] ArchimedeanCompletionProduct L).le_opNorm _).trans (mul_le_mul ((le_max_right _ _).trans (le_max_right _ _)) (inf_cmp Sum.inr (pT F p)) (norm_nonneg _) (by positivity))
  · have l0 : Lev N (F.R.symm (p 0)) := fun i => hl (.inl i)
    have l1 : Lev N (F.Cc.symm (p 1)) := fun i => hl (.inr i)
    have m0 := f1 N hN _ l0
    have m1 := g1 N hN _ l1
    rw [F.R.apply_symm_apply] at m0
    rw [F.Cc.apply_symm_apply] at m1
    fin_cases i
    · show ((f N * g N : ℕ) : FiniteAdeles₄ L) * (p 0).2 ∈ IntegralFiniteAdeles₃ L
      rw [Nat.cast_mul, mul_right_comm]
      exact mul_mem m0 (natCast_mem _ _)
    · show ((f N * g N : ℕ) : FiniteAdeles₄ L) * (p 1).2 ∈ IntegralFiniteAdeles₃ L
      rw [Nat.cast_mul, mul_comm (f N : FiniteAdeles₄ L), mul_right_comm]
      exact mul_mem m1 (natCast_mem _ _)
theorem isUniformlyRapidFamily_pull {Ω : Type} [TopologicalSpace Ω] {Ψ : Ω → AdelicRowColumn k n → ℂ} (hΨ : IsUniformlyRapidFamily Ψ) : IsUniformlyRapidFamily fun ω => F.pull (Ψ ω) := by
  obtain ⟨c, f, c1, f0, e⟩ := pull_bd F
  have cT : Continuous (Function.uncurry fun _ : Ω => pT F) := (pT_cont F).comp continuous_snd
  exact isUniformlyRapidFamily_comp (T := fun _ => pT F) hΨ cT fun Q _ => ⟨c, f, c1, f0, fun _ _ p => e p⟩
theorem rapidDecayFunction_pull {Ψ : AdelicRowColumn k n → ℂ} (h : Rap Ψ) : Rap (F.pull Ψ) := by
  have u := isUniformlyRapidFamily_pull F (isUniformlyRapidFamily_const (Ω := Unit) h)
  obtain ⟨N, hN, b⟩ := u.2 _ (isCompact_singleton (x := ()))
  exact ⟨u.1.comp (Continuous.prodMk_right ()), N, hN, fun k => let ⟨A, e⟩ := b k; ⟨A, e () rfl⟩⟩
end fr
end CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd iT Lev wt)
section fw
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def ec (p q : AdelicRowColumn K n) : ℂ := χK K (φK K 1 * (p ∘ .inl ⬝ᵥ q ∘ .inr + q ∘ .inl ⬝ᵥ p ∘ .inr))
theorem norm_ec₂ (p q : AdelicRowColumn K n) : ‖ec p q‖ = 1 := psK.nrm _
theorem continuous_ec₂ (p : AdelicRowColumn K n) : Continuous (ec p) := by
  have l : Continuous fun q : AdelicRowColumn K n => q ∘ Sum.inl := continuous_pi fun i => continuous_apply _
  have r : Continuous fun q : AdelicRowColumn K n => q ∘ Sum.inr := continuous_pi fun i => continuous_apply _
  exact psK.cont.comp (continuous_const.mul ((continuous_const.dotProduct r).add (l.dotProduct continuous_const)))
theorem FW_finset_sum {r : ℕ} {Ψ : Fin r → AdelicRowColumn K n → ℂ} (h : ∀ i, Rap (Ψ i)) : RowColumnPairFourier 1 (fun p => ∑ i, Ψ i p) = fun p => ∑ i, RowColumnPairFourier 1 (Ψ i) p := funext fun p => by
  have : ∀ i, Integrable (fun q => Ψ i q * ec p q) (μV K _) := fun i =>
    (h i).int.mul_bdd (c := 1) (continuous_ec₂ p).aestronglyMeasurable (.of_forall fun q => (norm_ec₂ p q).le)
  simp only [RowColumnPairFourier, Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => this i
variable {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [LocallyCompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
theorem FW_integral_comm {Ψ : Ω → AdelicRowColumn K n → ℂ} (hΨ : IsUniformlyRapidFamily Ψ) (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] {ρ : Ω → ℂ} (hρ : Continuous ρ) (hs : HasCompactSupport ρ) :
    RowColumnPairFourier 1 (fun p => ∫ ω, ρ ω * Ψ ω p ∂μ) = fun p => ∫ ω, ρ ω * RowColumnPairFourier 1 (Ψ ω) p ∂μ := funext fun p => by
  have ir : Integrable ρ μ := hρ.integrable_of_hasCompactSupport hs
  obtain ⟨N, hN, hb⟩ := hΨ.2 _ hs.isCompact
  obtain ⟨A, hA⟩ := hb (RankinSelbergTheory.nd K (Fin n ⊕ Fin n) + 1)
  have iw := RankinSelbergTheory.wt_int (K := K) (ι := Fin n ⊕ Fin n) hN (lt_add_one _)
  have cf : Continuous fun z : AdelicRowColumn K n × Ω => ρ z.2 * Ψ z.2 z.1 * ec p z.1 :=
    ((hρ.comp continuous_snd).mul (hΨ.1.comp (continuous_snd.prodMk continuous_fst))).mul ((continuous_ec₂ p).comp continuous_fst)
  have hf : Integrable (fun z : AdelicRowColumn K n × Ω => ρ z.2 * Ψ z.2 z.1 * ec p z.1) ((μV K _).prod μ) := by
    refine Integrable.mono' ((iw.const_mul A).mul_prod ir.norm) cf.aestronglyMeasurable (.of_forall fun z => ?_)
    by_cases e : ρ z.2 = 0
    · simp only [e, zero_mul, norm_zero, mul_zero, le_refl]
    · rw [norm_mul, norm_ec₂, mul_one, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hA _ (subset_tsupport _ e)).le _) (norm_nonneg _)
  have sw := integral_integral_swap (f := fun q ω => ρ ω * Ψ ω q * ec p q) hf
  calc _ = ∫ q, ∫ ω, ρ ω * Ψ ω q * ec p q ∂μ ∂μV K _ := by simp only [RowColumnPairFourier, ec, integral_mul_const]
    _ = ∫ ω, ∫ q, ρ ω * Ψ ω q * ec p q ∂μV K _ ∂μ := sw
    _ = _ := by
      refine integral_congr_ae (.of_forall fun ω => ?_)
      simp only [RowColumnPairFourier, ec, mul_assoc, integral_const_mul]
end fw
section hs
variable {L : Type} [Field L] [NumberField L]
theorem integrable_and_summable_of_rapidDecay (hW : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (hm : m.IsHaarMeasure) {Φ : V2 L → ℂ} (h : Rap Φ) :
    (∀ a, Integrable (fun t => Φ ![ideleToAdele (a * t), ideleToAdele t⁻¹] * (C.χ₁ t / C.χ₂ t : ℂ)) m) ∧ Summable fun a : Lˣ => VoronoiWhittakerFunction C m Φ (principalIdele₂ L a) := by
  obtain ⟨hc, N, hN, hb⟩ := h
  obtain ⟨k, i1, i2⟩ := maj hW m hm hN
  obtain ⟨A, hA⟩ := hb k
  refine ⟨fun a => ?_, Summable.of_norm_bounded (i2.mul_left A) fun a => wf_le C m hA _ (i1 _)⟩
  refine Integrable.mono' ((i1 a).const_mul A) ((hc.comp (continuous_ideleVectorPair a)).mul (chi_c C)).aestronglyMeasurable (.of_forall fun t => ?_)
  rw [norm_mul, chi_n, mul_one]
  exact hA.le _
theorem voronoiSum_finset_sum (hW : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (hm : m.IsHaarMeasure) {r : ℕ} {Φ : Fin r → V2 L → ℂ} (h : ∀ i, Rap (Φ i)) :
    RationalVoronoiSum C m (fun p => ∑ i, Φ i p) = ∑ i, RationalVoronoiSum C m (Φ i) := by
  have e : ∀ a, VoronoiWhittakerFunction C m (fun p => ∑ i, Φ i p) a = ∑ i, VoronoiWhittakerFunction C m (Φ i) a := fun a => by
    simp only [VoronoiWhittakerFunction, Finset.sum_mul, ← Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => (integrable_and_summable_of_rapidDecay hW C m hm (h i)).1 a]
  simp only [RationalVoronoiSum, e]
  exact Summable.tsum_finsetSum fun i _ => (integrable_and_summable_of_rapidDecay hW C m hm (h i)).2
end hs
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
theorem voronoiDifference_eq_sub (hF : TorusSumEqVoronoiSum) (F : Fr h θ γ) {C C'} (hN : IsNormPullbackCharacters h C C') (m : Measure (IdeleGroup₃ L)) (Ψ : AdelicRowColumn k n → ℂ) :
    VoronoiDifference F C' m Ψ = RationalVoronoiSum C' m (F.pull Ψ) - RationalVoronoiSum C' m (F.pull (RowColumnPairFourier 1 Ψ)) := by
  rw [(hF k L h n θ γ F C C' m Ψ hN).2]; rfl
end fr
theorem voronoiDefectExchange_of_properties (hW : VoronoiSumProperties) (hF : TorusSumEqVoronoiSum) : VoronoiDefectExchange := by
  intro k L _ _ h n θ γ F C C' hN m hm
  refine ⟨fun r Ψ hΨ => ?_, fun Ω _ _ _ _ _ _ Ψ u u' => ?_⟩
  · simp only [voronoiDifference_eq_sub hF F hN]
    have e1 : F.pull (fun p => ∑ i, Ψ i p) = fun p => ∑ i, F.pull (Ψ i) p := rfl
    have e2 : F.pull (RowColumnPairFourier 1 fun p => ∑ i, Ψ i p) = fun p => ∑ i, F.pull (RowColumnPairFourier 1 (Ψ i)) p := by
      rw [FW_finset_sum fun i => (hΨ i).1]; rfl
    rw [e1, e2, voronoiSum_finset_sum hW C' m hm fun i => rapidDecayFunction_pull F (hΨ i).1, voronoiSum_finset_sum hW C' m hm fun i => rapidDecayFunction_pull F (hΨ i).2, Finset.sum_sub_distrib]
  · have p₁ := isUniformlyRapidFamily_pull F u
    have p₂ := isUniformlyRapidFamily_pull F u'
    have c₁ := hh_cont hW C' m hm p₁
    have c₂ := hh_cont hW C' m hm p₂
    simp only [voronoiDifference_eq_sub hF F hN]
    refine ⟨c₁.sub c₂, fun μ _ ρ hρ hs => ?_⟩
    have e1 : F.pull (fun p => ∫ ω, ρ ω * Ψ ω p ∂μ) = fun p => ∫ ω, ρ ω * F.pull (Ψ ω) p ∂μ := rfl
    have e2 : F.pull (RowColumnPairFourier 1 fun p => ∫ ω, ρ ω * Ψ ω p ∂μ) = fun p => ∫ ω, ρ ω * F.pull (RowColumnPairFourier 1 (Ψ ω)) p ∂μ := by
      rw [FW_integral_comm u μ hρ hs]; rfl
    have i₁ : Integrable (fun ω => ρ ω * RationalVoronoiSum C' m (F.pull (Ψ ω))) μ := (hρ.mul c₁).integrable_of_hasCompactSupport hs.mul_right
    have i₂ : Integrable (fun ω => ρ ω * RationalVoronoiSum C' m (F.pull (RowColumnPairFourier 1 (Ψ ω)))) μ := (hρ.mul c₂).integrable_of_hasCompactSupport hs.mul_right
    rw [e1, e2, doubleIntegral_integral_comm hW C' m hm p₁ μ hρ hs, doubleIntegral_integral_comm hW C' m hm p₂ μ hρ hs, ← integral_sub i₁ i₂]
    simp only [mul_sub]
end CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
end
end
section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
theorem voronoiDefectExchange_of_torusSum (hW : VoronoiSumProperties) (hF : TorusSumEqVoronoiSum) : VoronoiDefectExchange := UniformlyRapidFamilies.voronoiDefectExchange_of_properties hW hF
theorem tW : UniformRapidBounds := UniformlyRapidFamilies.tw_th
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzAwayFromS
theorem locallyConstantCompactSupport_indicator {X : Type} [TopologicalSpace X] [T2Space X] {s : Set X} (h : IsClopen s) (hc : IsCompact s) :
    SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (fun x => if x ∈ s then (1 : ℂ) else 0) := by
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .intro hc fun y hy => if_neg hy⟩
  by_cases m : y ∈ s
  · filter_upwards [h.2.mem_nhds m] with z hz
    rw [if_pos hz, if_pos m]
  · filter_upwards [h.1.isOpen_compl.mem_nhds m] with z hz
    rw [if_neg hz, if_neg m]
section um
variable {E : Type} [NormedAddCommGroup E] [IsUltrametricDist E]
theorem ball_cl (c : E) (r : ℝ) : IsClopen (Metric.ball c r) := IsUltrametricDist.isClopen_ball c r
theorem ball_cpt [ProperSpace E] (c : E) (r : ℝ) : IsCompact (Metric.ball c r) :=
  Metric.isCompact_of_isClosed_isBounded (ball_cl c r).1 Metric.isBounded_ball
theorem unif {f : E → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : ∃ δ > 0, ∀ z z', ‖z - z'‖ < δ → f z = f z' := by
  obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (s := tsupport f) (c := fun c : ℂ => f ⁻¹' {c}) h.2
    (fun c => h.1.isOpen_fiber c) (fun x _ => Set.mem_iUnion.2 ⟨f x, rfl⟩)
  have key : ∀ z ∈ tsupport f, ∀ z', ‖z' - z‖ < δ → f z' = f z := fun z hz z' e => by
    obtain ⟨c, hc⟩ := hδ z hz
    have a : f z = c := hc (Metric.mem_ball_self δ0)
    have b : f z' = c := hc (by rw [Metric.mem_ball, dist_eq_norm]; exact e)
    rw [a, b]
  refine ⟨δ, δ0, fun z z' e => ?_⟩
  by_cases a : z ∈ tsupport f
  · exact (key z a z' (by rwa [norm_sub_rev])).symm
  by_cases b : z' ∈ tsupport f
  · exact key z' b z e
  rw [image_eq_zero_of_notMem_tsupport a, image_eq_zero_of_notMem_tsupport b]
theorem dec_ball {f : E → ℂ} (h : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f) : ∃ r > 0, ∃ (Q : Type) (J : Finset Q) (c : Q → E),
    ∀ z, f z = ∑ q ∈ J, f (c q) * if ‖z - c q‖ < r then 1 else 0 := by
  obtain ⟨δ, δ0, hδ⟩ := unif h
  let W : AddSubgroup E :=
    { carrier := {z | ‖z‖ < δ}
      zero_mem' := by simpa using δ0
      add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)
      neg_mem' := fun {a} ha => by simpa using ha }
  have Wo : IsOpen (W : Set E) := by
    have : (W : Set E) = Metric.ball 0 δ := by ext z; simp [W]
    rw [this]; exact Metric.isOpen_ball
  have : DiscreteTopology (E ⧸ W) := QuotientAddGroup.discreteTopology Wo
  let mk : E → E ⧸ W := QuotientAddGroup.mk
  have mkc : Continuous mk := continuous_quotient_mk'
  have fin' : (mk '' tsupport f).Finite := (IsCompact.image h.2 mkc).finite_of_discrete
  have hq : ∀ a b, mk a = mk b ↔ ‖a - b‖ < δ := fun a b => by
    show (a : E ⧸ W) = b ↔ _
    rw [QuotientAddGroup.eq]
    show ‖-a + b‖ < δ ↔ _
    rw [neg_add_eq_sub, norm_sub_rev]
  have ho : ∀ q : E ⧸ W, mk q.out = q := fun q => QuotientAddGroup.out_eq' q
  refine ⟨δ, δ0, E ⧸ W, fin'.toFinset, Quotient.out, fun z => ?_⟩
  by_cases m : mk z ∈ fin'.toFinset
  · rw [Finset.sum_eq_single_of_mem _ m fun q _ n => ?_]
    · have e : ‖z - (mk z).out‖ < δ := (hq _ _).1 (ho _).symm
      rw [if_pos e, mul_one]
      exact hδ _ _ e
    · rw [if_neg fun e => n (by rw [← ho q]; exact ((hq _ _).2 e).symm), mul_zero]
  · have z0 : f z = 0 := image_eq_zero_of_notMem_tsupport fun c => m (fin'.mem_toFinset.2 ⟨_, c, rfl⟩)
    rw [z0, Finset.sum_eq_zero fun q hq' => ?_]
    rw [if_neg fun e => m (by rw [show mk z = q by rw [← ho q]; exact (hq _ _).2 e]; exact hq'), mul_zero]
end um
section sw
variable {E E₁ E₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
theorem der_comp (π : E →L[ℝ] E₁) (P : SchwartzMap E₁ ℂ) (i : ℕ) (a : E) :
    ‖iteratedFDeriv ℝ i (fun a => P (π a)) a‖ ≤ ‖iteratedFDeriv ℝ i P (π a)‖ * ‖π‖ ^ i := by
  have e := π.iteratedFDeriv_comp_right (f := (P : E₁ → ℂ)) (n := ∞) P.smooth' a (i := i) (by exact_mod_cast le_top)
  have e' : iteratedFDeriv ℝ i (fun a => P (π a)) a = _ := e
  rw [e']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp
theorem dec_bd (π : E →L[ℝ] E₁) (P : SchwartzMap E₁ ℂ) (k i : ℕ) : ∃ A, ∀ a,
    (1 + ‖π a‖) ^ k * ‖iteratedFDeriv ℝ i (fun a => P (π a)) a‖ ≤ A := by
  let f : Finset (ℕ × ℕ) := Finset.Iic (k, i)
  refine ⟨2 ^ k * (f.sup fun q => SchwartzMap.seminorm ℝ q.1 q.2) P * ‖π‖ ^ i, fun a => ?_⟩
  have b := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, i)) (k := k) (n := i) le_rfl le_rfl P (π a)
  calc _ ≤ (1 + ‖π a‖) ^ k * (‖iteratedFDeriv ℝ i P (π a)‖ * ‖π‖ ^ i) :=
        mul_le_mul_of_nonneg_left (der_comp π P i a) (by positivity)
    _ = ((1 + ‖π a‖) ^ k * ‖iteratedFDeriv ℝ i P (π a)‖) * ‖π‖ ^ i := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)
theorem tensor (π₁ : E →L[ℝ] E₁) (π₂ : E →L[ℝ] E₂) (hn : ∀ a, ‖a‖ ≤ ‖π₁ a‖ + ‖π₂ a‖) (P : SchwartzMap E₁ ℂ)
    (Q : SchwartzMap E₂ ℂ) : ∃ T : SchwartzMap E ℂ, ∀ a, T a = P (π₁ a) * Q (π₂ a) := by
  have hf : ContDiff ℝ ∞ fun a => P (π₁ a) := P.smooth'.comp π₁.contDiff
  have hg : ContDiff ℝ ∞ fun a => Q (π₂ a) := Q.smooth'.comp π₂.contDiff
  refine ⟨⟨fun a => P (π₁ a) * Q (π₂ a), hf.mul hg, fun k m => ?_⟩, fun a => rfl⟩
  choose A hA using dec_bd π₁ P k
  choose B hB using dec_bd π₂ Q k
  refine ⟨∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (A i * B (m - i)), fun a => ?_⟩
  have b := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := ∞) hf hg a (n := m) (by exact_mod_cast le_top)
  have h1 : ‖a‖ ^ k ≤ (1 + ‖π₁ a‖) ^ k * (1 + ‖π₂ a‖) ^ k := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ((hn a).trans ?_) k
    nlinarith [norm_nonneg (π₁ a), norm_nonneg (π₂ a), mul_nonneg (norm_nonneg (π₁ a)) (norm_nonneg (π₂ a))]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  set u := ‖iteratedFDeriv ℝ i (fun a => P (π₁ a)) a‖
  set v := ‖iteratedFDeriv ℝ (m - i) (fun a => Q (π₂ a)) a‖
  set X := (1 + ‖π₁ a‖) ^ k
  set Y := (1 + ‖π₂ a‖) ^ k
  have X0 : 0 ≤ X := by positivity
  have Y0 : 0 ≤ Y := by positivity
  have u0 : 0 ≤ u := norm_nonneg _
  have v0 : 0 ≤ v := norm_nonneg _
  have c0 : (0 : ℝ) ≤ m.choose i := by positivity
  calc _ ≤ X * Y * ((m.choose i : ℝ) * u * v) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (m.choose i : ℝ) * ((X * u) * (Y * v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (hA i a) (hB (m - i) a) (by positivity) ((mul_nonneg X0 u0).trans (hA i a))) c0
end sw
end CyclicBaseChange.E.SchwartzAwayFromS
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzAwayFromS
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open CyclicBaseChange.E.GlobalOrbitalSplitting
open AdelicSymplecticBasics (Fv Pl toV)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector inf fin pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)
open TateIntegralConvergence (ScaledIntegralAdelicLattice isOpen_Wl inv_mulN lev_coset unit_cof)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem lev_dec {N : ℕ} (N0 : 0 < N) (β : (ι → FiniteAdeles₄ K) → ℂ) (s : ∀ y, β y ≠ 0 → HasFiniteAdelicLevel N y)
    (pr : ∀ b (c : ι → FiniteAdeles₄ K), (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → β (fun i => b i + N * c i) = β b) :
    ∃ (r : ℕ) (c : Fin r → ι → FiniteAdeles₄ K), ∀ y, β y = ∑ i, β (c i) * if y - c i ∈ ScaledIntegralAdelicLattice K ι N then 1 else 0 := by
  let W := ScaledIntegralAdelicLattice K ι N
  have : DiscreteTopology ((ι → FiniteAdeles₄ K) ⧸ W) := QuotientAddGroup.discreteTopology (isOpen_Wl N)
  let mk : (ι → FiniteAdeles₄ K) → (ι → FiniteAdeles₄ K) ⧸ W := QuotientAddGroup.mk
  have mkc : Continuous mk := continuous_quotient_mk'
  have fin' : (mk '' {y | HasFiniteAdelicLevel N y}).Finite := ((RankinSelbergTheory.D.isCompact_hasFiniteAdelicLevel N0).image mkc).finite_of_discrete
  have hq : ∀ a b, mk a = mk b ↔ a - b ∈ W := fun a b => by
    show (a : (ι → FiniteAdeles₄ K) ⧸ W) = b ↔ _
    rw [QuotientAddGroup.eq, ← neg_mem_iff, neg_add, neg_neg, sub_eq_add_neg]
  have ho : ∀ q : (ι → FiniteAdeles₄ K) ⧸ W, mk q.out = q := fun q => QuotientAddGroup.out_eq' q
  have inv : ∀ y y', y - y' ∈ W → β y = β y' := fun y y' e => by
    have := pr y' (fun i => algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹ * (y - y') i) e
    rw [← this]
    congr 1
    funext i
    rw [← mul_assoc, mul_comm (N : FiniteAdeles₄ K), inv_mulN N0, one_mul, Pi.sub_apply]; ring
  set J := fin'.toFinset
  have main : ∀ y, β y = ∑ q ∈ J, β q.out * if y - q.out ∈ W then 1 else 0 := fun y => by
    by_cases m : mk y ∈ J
    · rw [Finset.sum_eq_single_of_mem _ m fun q _ n => ?_]
      · have e : y - (mk y).out ∈ W := (hq _ _).1 (ho _).symm
        rw [if_pos e, mul_one]
        exact inv _ _ e
      · rw [if_neg fun e => n (by rw [← ho q]; exact ((hq _ _).2 e).symm), mul_zero]
    · have z0 : β y = 0 := by
        by_contra c
        exact m (fin'.mem_toFinset.2 ⟨_, s y c, rfl⟩)
      rw [z0, Finset.sum_eq_zero fun q hq' => ?_]
      rw [if_neg fun e => m (by rw [show mk y = q by rw [← ho q]; exact (hq _ _).2 e]; exact hq'), mul_zero]
  refine ⟨J.card, fun i => (J.equivFin.symm i).1.out, fun y => ?_⟩
  rw [main y, ← Finset.sum_coe_sort J, ← Equiv.sum_comp J.equivFin.symm]
def eS (S : Finset (Pl K)) : FiniteAdeles₄ K := FiniteAdeles₄.mk' (fun v => if v ∈ S then 0 else 1) (.of_forall fun v => by split_ifs <;> simp)
theorem component_idempotent_eq_ite (S : Finset (Pl K)) (v : Pl K) : ev v (eS S) = if v ∈ S then 0 else 1 := rfl
def zeroComponentsAt (S : Finset (Pl K)) (p : AdelicRowVector K ι) : AdelicRowVector K ι := fun i => ((p i).1, eS S * (p i).2)
theorem cv_zS_eq_ite (S : Finset (Pl K)) (p : AdelicRowVector K ι) (v : Pl K) : cv v (zeroComponentsAt S p) = if v ∈ S then 0 else cv v p := by
  funext i
  show ev v (eS S * (p i).2) = _
  rw [map_mul, component_idempotent_eq_ite]
  split_ifs <;> simp [cv]
theorem mem_levelLattice_iff_norm_le {N : ℕ} (N0 : 0 < N) (z : ι → FiniteAdeles₄ K) : z ∈ ScaledIntegralAdelicLattice K ι N ↔ ∀ v i, ‖ev v (z i)‖ ≤ ‖toV (F := K) v (N : K)‖ := by
  have ρ0 : ∀ v : Pl K, 0 < ‖toV (F := K) v (N : K)‖ := fun v =>
    norm_pos_iff.2 ((map_ne_zero _).2 (by exact_mod_cast N0.ne'))
  have e : ∀ (v : Pl K) i, ‖ev v (algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹ * z i)‖ ≤ 1 ↔ ‖ev v (z i)‖ ≤ ‖toV (F := K) v (N : K)‖ := fun v i => by
    rw [map_mul, ev_alg, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ (ρ0 v), mul_one]
  show (∀ i, algebraMap K (FiniteAdeles₄ K) (N : K)⁻¹ * z i ∈ IntegralFiniteAdeles₃ K) ↔ _
  simp only [mem_integralFiniteAdeles, e]
  exact forall_comm
theorem norm_sub_le_one_iff_of_norm_le_one {F : Type} [NormedAddCommGroup F] [IsUltrametricDist F] {a c : F} (h : ‖c‖ ≤ 1) : ‖a - c‖ ≤ 1 ↔ ‖a‖ ≤ 1 := by
  constructor
  · intro e
    have := IsUltrametricDist.norm_add_le_max (a - c) c
    rw [sub_add_cancel] at this
    exact this.trans (max_le e h)
  · intro e
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max a (-c)).trans (max_le e (by rwa [norm_neg]))
theorem ite_and_and_eq_mul_ite (a b d : Prop) [Decidable a] [Decidable b] [Decidable d] [Decidable (a ∧ b ∧ d)] : (if a ∧ b ∧ d then (1 : ℂ) else 0) =
    (if a then 1 else 0) * (if b then 1 else 0) * (if d then 1 else 0) := by
  by_cases a <;> by_cases b <;> by_cases d <;> simp [*]
theorem term (S : Finset (Pl K)) {N : ℕ} (N0 : 0 < N) (c : Fin n ⊕ Fin n → FiniteAdeles₄ K) :
    ∃ (S' : Finset (Pl K)) (B : ∀ v : Pl K, (Fin n → Fv K v) × (Fin n → Fv K v) → ℂ) (κ : ℂ), S ⊆ S' ∧
      (∀ v ∈ S' \ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (B v)) ∧ ∀ x y : AdelicRowVector K (Fin n),
      (if fin (zeroComponentsAt S (Sum.elim x y)) - c ∈ ScaledIntegralAdelicLattice K _ N then (1 : ℂ) else 0) =
        κ * (∏ v ∈ S' \ S, B v (cv v x, cv v y)) * if ∀ v ∉ S', ‖cv v x‖ ≤ 1 ∧ ‖cv v y‖ ≤ 1 then 1 else 0 := by
  let ρ : ∀ v : Pl K, ℝ := fun v => ‖toV (F := K) v (N : K)‖
  have ρ0 : ∀ v : Pl K, 0 < ρ v := fun v => norm_pos_iff.2 ((map_ne_zero _).2 (by exact_mod_cast N0.ne'))
  have E : ∀ᶠ v : Pl K in cofinite, ρ v = 1 ∧ ∀ i, ‖ev v (c i)‖ ≤ 1 :=
    (unit_cof (by exact_mod_cast N0.ne')).and (eventually_all.2 fun i => ev_int (c i))
  let T : Finset (Pl K) := (eventually_cofinite.1 E).toFinset
  have hout : ∀ v ∉ T, ρ v = 1 ∧ ∀ i, ‖ev v (c i)‖ ≤ 1 := fun v hv => by
    by_contra e
    exact hv ((eventually_cofinite.1 E).mem_toFinset.2 e)
  let bl : ∀ v : Pl K, Set ((Fin n → Fv K v) × (Fin n → Fv K v)) := fun v =>
    Metric.closedBall (fun j => ev v (c (.inl j))) (ρ v) ×ˢ Metric.closedBall (fun j => ev v (c (.inr j))) (ρ v)
  let A0 : Prop := ∀ v ∈ S, ∀ i, ‖ev v (c i)‖ ≤ ρ v
  refine ⟨S ∪ T, fun v u => if u ∈ bl v then 1 else 0, if A0 then 1 else 0, Finset.subset_union_left, fun v _ => by
    convert locallyConstantCompactSupport_indicator (s := bl v) ((IsUltrametricDist.isClopen_closedBall _ (ρ0 v).ne').prod (IsUltrametricDist.isClopen_closedBall _ (ρ0 v).ne'))
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)), fun x y => ?_⟩
  set p : AdelicRowVector K (Fin n ⊕ Fin n) := Sum.elim x y
  have i1 : ∀ v, (cv v x, cv v y) ∈ bl v ↔ ∀ i, ‖ev v (p i).2 - ev v (c i)‖ ≤ ρ v := fun v => by
    simp only [bl, Set.mem_prod, Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (ρ0 v).le, Sum.forall]
    rfl
  have i2 : ∀ v, (‖cv v x‖ ≤ 1 ∧ ‖cv v y‖ ≤ 1) ↔ ∀ i, ‖ev v (p i).2‖ ≤ 1 := fun v => by
    simp only [pi_norm_le_iff_of_nonneg zero_le_one, Sum.forall]
    rfl
  have ez : ∀ v i, ev v ((fin (zeroComponentsAt S p) - c) i) = (if v ∈ S then 0 else ev v (p i).2) - ev v (c i) := fun v i => by
    show ev v (eS S * (p i).2 - c i) = _
    rw [map_sub, map_mul, component_idempotent_eq_ite]
    split_ifs <;> simp
  have main : fin (zeroComponentsAt S p) - c ∈ ScaledIntegralAdelicLattice K _ N ↔ A0 ∧ (∀ v ∈ (S ∪ T) \ S, (cv v x, cv v y) ∈ bl v) ∧
      ∀ v ∉ S ∪ T, ‖cv v x‖ ≤ 1 ∧ ‖cv v y‖ ≤ 1 := by
    rw [mem_levelLattice_iff_norm_le N0]
    constructor
    · intro H
      refine ⟨fun v hv i => ?_, fun v hv => (i1 v).2 fun i => ?_, fun v hv => (i2 v).2 fun i => ?_⟩
      · have := H v i
        rwa [ez, if_pos hv, zero_sub, norm_neg] at this
      · have := H v i
        rwa [ez, if_neg (Finset.mem_sdiff.1 hv).2] at this
      · have hv' := Finset.notMem_union.1 hv
        have := H v i
        rw [ez, if_neg hv'.1] at this
        have e1 : ‖toV (F := K) v (N : K)‖ = 1 := (hout v hv'.2).1
        rw [e1] at this
        exact (norm_sub_le_one_iff_of_norm_le_one ((hout v hv'.2).2 i)).1 this
    · rintro ⟨a, b, d⟩ v i
      rw [ez]
      by_cases vS : v ∈ S
      · rw [if_pos vS, zero_sub, norm_neg]; exact a v vS i
      rw [if_neg vS]
      by_cases vT : v ∈ T
      · exact (i1 v).1 (b v (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ vT, vS⟩)) i
      · have e1 : ‖toV (F := K) v (N : K)‖ = 1 := (hout v vT).1
        rw [e1]
        exact (norm_sub_le_one_iff_of_norm_le_one ((hout v vT).2 i)).2 ((i2 v).1 (d v (Finset.notMem_union.2 ⟨vS, vT⟩)) i)
  have P1 : ∏ v ∈ (S ∪ T) \ S, (if (cv v x, cv v y) ∈ bl v then (1 : ℂ) else 0) =
      if ∀ v ∈ (S ∪ T) \ S, (cv v x, cv v y) ∈ bl v then 1 else 0 := by
    by_cases b : ∀ v ∈ (S ∪ T) \ S, (cv v x, cv v y) ∈ bl v
    · rw [if_pos b]; exact Finset.prod_eq_one fun v hv => if_pos (b v hv)
    · rw [if_neg b]
      simp only [not_forall] at b
      obtain ⟨v, hv, hn⟩ := b
      exact Finset.prod_eq_zero hv (if_neg hn)
  show _ = (if A0 then (1 : ℂ) else 0) * (∏ v ∈ (S ∪ T) \ S, (if (cv v x, cv v y) ∈ bl v then (1 : ℂ) else 0)) * _
  rw [P1, if_congr main rfl rfl]
  exact ite_and_and_eq_mul_ite _ _ _
end CyclicBaseChange.E.SchwartzAwayFromS
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzAwayFromS
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open CyclicBaseChange.E.GlobalOrbitalSplitting
open AdelicSymplecticBasics (Fv toV)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector inf fin pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
def pv (F : Fr h θ γ) (p : AdelicRowColumn k n) : V2 L := ![F.R (p ∘ .inl), F.Cc (p ∘ .inr)]
theorem cv_pv_congr (F : Fr h θ γ) {p q : AdelicRowColumn k n} (w : AutomorphicTensorProduct.Pl L) (e : cv (und h w) p = cv (und h w) q) :
    cv w (pv F p) = cv w (pv F q) := by
  funext i
  fin_cases i
  · exact (F.loc (und h w) (p ∘ .inl) (q ∘ .inl)).1 (funext fun i => congrFun e (.inl i)) w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
  · exact (F.locC (und h w) (p ∘ .inr) (q ∘ .inr)).1 (funext fun i => congrFun e (.inr i)) w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
theorem finitePart_frame_pullback_congr (F : Fr h θ γ) {p q : AdelicRowColumn k n} (e : fin p = fin q) : fin (pv F p) = fin (pv F q) :=
  funext fun i => ext_ev fun w => congrFun (cv_pv_congr F w (funext fun j => congrArg (ev _) (congrFun e j))) i
theorem cv_pv_zero_eq_zero (F : Fr h θ γ) (w : AutomorphicTensorProduct.Pl L) : cv w (pv F 0) = 0 := by
  funext i
  have e1 : F.R ((0 : AdelicRowColumn k n) ∘ .inl) = 0 := map_zero F.R
  have e2 : F.Cc ((0 : AdelicRowColumn k n) ∘ .inr) = 0 := map_zero F.Cc
  fin_cases i
  · show ev w (F.R ((0 : AdelicRowColumn k n) ∘ .inl)).2 = 0
    rw [e1]; exact map_zero _
  · show ev w (F.Cc ((0 : AdelicRowColumn k n) ∘ .inr)).2 = 0
    rw [e2]; exact map_zero _
theorem two (F : Fr h θ γ) {S : Finset (AutomorphicTensorProduct.Pl k)} {Φ : V2 L → ℂ} (hA : Away (ovS h S) Φ) (p : AdelicRowColumn k n) :
    Φ (pv F p) = tn (ovS h S) unitBallIndicator Φ (pv F (zeroComponentsAt S p)) := by
  have hw : ∀ w ∉ ovS h S, und h w ∉ S := fun w hw c => hw (Finset.mem_biUnion.2 ⟨_, c, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩)
  have e1 : Φ (pv F p) = Φ (pv F (zeroComponentsAt S p)) := hA.1 _ _ (funext fun i => by
    fin_cases i
    · show (F.R _).1 = (F.R _).1
      rw [(F.inf _).1, (F.inf _).1]; rfl
    · show (F.Cc _).1 = (F.Cc _).1
      rw [(F.inf _).2, (F.inf _).2]; rfl) fun w m => cv_pv_congr F w (by rw [cv_zS_eq_ite, if_neg (hw w m)])
  have e2 : ∀ w ∈ ovS h S, cv w (pv F (zeroComponentsAt S p)) = 0 := fun w m => by
    obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 m
    have e3 : und h w = v := BaseChangeAndInduction.mem_placesOver₆.1 hwv
    rw [← cv_pv_zero_eq_zero F w]
    refine cv_pv_congr F w ?_
    rw [cv_zS_eq_ite, if_pos (e3 ▸ hv)]
    funext i
    exact (map_zero _).symm
  have e3 : ∏ w ∈ ovS h S, unitBallIndicator w (cv w (pv F (zeroComponentsAt S p))) = 1 :=
    Finset.prod_eq_one fun w m => if_pos (by rw [e2 w m]; simp)
  rw [tn, e3, one_mul, e1]
theorem exists_eq_sum_pure_tensors {K : Type} [Field K] [NumberField K] (S : Finset (AdelicSymplecticBasics.Pl K)) (P' Q' : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (Ψ' U : AdelicRowColumn K n → ℂ)
    (hS : IsAdelicSchwartzBruhat Ψ') (τ : (Fin n ⊕ Fin n → FiniteAdeles₄ K) → ℂ) (form : ∀ p, Ψ' p = P' (inf (p ∘ .inl)) * Q' (inf (p ∘ .inr)) * τ (fin p))
    (two : ∀ p, U p = Ψ' (zeroComponentsAt S p)) :
    ∃ (r : ℕ) (S' : Fin r → Finset (AdelicSymplecticBasics.Pl K)) (P Q : Fin r → SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ)
      (B : Fin r → ∀ v : AdelicSymplecticBasics.Pl K, (Fin n → Fv K v) × (Fin n → Fv K v) → ℂ), (∀ i, S ⊆ S' i ∧ ∀ v ∈ S' i \ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (B i v)) ∧
      ∀ x y, U (Sum.elim x y) = ∑ i, pt S (S' i) (P i) (Q i) (B i) x y := by
  have e1 : ∀ x y : AdelicRowVector K (Fin n), inf ((zeroComponentsAt S (Sum.elim x y) : AdelicRowColumn K n) ∘ .inl) = inf x := fun _ _ => rfl
  have e2 : ∀ x y : AdelicRowVector K (Fin n), inf ((zeroComponentsAt S (Sum.elim x y) : AdelicRowColumn K n) ∘ .inr) = inf y := fun _ _ => rfl
  by_cases h0 : ∃ a b, P' a * Q' b ≠ 0
  swap
  · refine ⟨0, fun _ => S, fun _ => 0, fun _ => 0, fun _ _ _ => 0, fun i => i.elim0, fun x y => ?_⟩
    have h0' : ∀ a b, P' a * Q' b = 0 := fun a b => by
      by_contra c
      exact h0 ⟨a, b, c⟩
    rw [two, form, h0', zero_mul, Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨a₀, b₀, c0⟩ := h0
  obtain ⟨N, N0, s, pr, -, -⟩ := hS
  have ft : ∀ z, Ψ' (jn (Sum.elim a₀ b₀) z) = P' a₀ * Q' b₀ * τ z := fun z => form _
  have s' : ∀ y, τ y ≠ 0 → HasFiniteAdelicLevel N y := fun y e => s (jn (Sum.elim a₀ b₀) y) (by rw [ft]; exact mul_ne_zero c0 e)
  have pr' : ∀ b (c : Fin n ⊕ Fin n → FiniteAdeles₄ K), (∀ i, c i ∈ IntegralFiniteAdeles₃ K) → τ (fun i => b i + N * c i) = τ b := fun b c hc => by
    have := pr (Sum.elim a₀ b₀) b c hc
    rw [ft, ft] at this
    exact mul_left_cancel₀ c0 this
  obtain ⟨r, c, hβ⟩ := lev_dec N0 τ s' pr'
  choose Si Bi κ h1 h2 h3 using fun i => term (K := K) (n := n) S N0 (c i)
  refine ⟨r, Si, fun i => (τ (c i) * κ i) • P', fun _ => Q', Bi, fun i => ⟨h1 i, h2 i⟩, fun x y => ?_⟩
  rw [two, form, e1, e2, hβ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h3 i x y]
  simp only [GlobalOrbitalSplitting.pt]
  rw [_root_.smul_apply, smul_eq_mul]
  ring
theorem exists_frame_eq_sum_pure_tensors (F : Fr h θ γ) (S : Finset (AutomorphicTensorProduct.Pl k)) (Φ : V2 L → ℂ) (hA : Away (ovS h S) Φ) (P₀ Q₀ : SchwartzMap (LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct L) ℂ)
    (B₀ : (Fin 2 → FiniteAdeles₄ L) → ℂ) (hP : ∀ p, Φ p = P₀ (p 0).1 * Q₀ (p 1).1 * B₀ (fin p)) :
    ∃ (r : ℕ) (S' : Fin r → Finset (AutomorphicTensorProduct.Pl k)) (P Q : Fin r → SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ)
      (B : Fin r → ∀ v : AutomorphicTensorProduct.Pl k, (Fin n → Fv k v) × (Fin n → Fv k v) → ℂ), (∀ i, S ⊆ S' i ∧ ∀ v ∈ S' i \ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (B i v)) ∧
      ∀ x y, Φ ![F.R x, F.Cc y] = ∑ i, pt S (S' i) (P i) (Q i) (B i) x y := by
  obtain ⟨P', eP⟩ : ∃ P' : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ, ∀ a, P' a = P₀ (F.RI a) :=
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ F.RI P₀, fun _ => rfl⟩
  obtain ⟨Q', eQ⟩ : ∃ Q' : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ, ∀ a, Q' a = Q₀ (F.CI a) :=
    ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ F.CI Q₀, fun _ => rfl⟩
  have hΦ : ∀ p, Φ (pv F p) = P' (inf (p ∘ .inl)) * Q' (inf (p ∘ .inr)) * B₀ (fin (pv F p)) := fun p => by
    rw [hP]
    have e1 : (pv F p 0).1 = F.RI (inf (p ∘ .inl)) := (F.inf _).1
    have e2 : (pv F p 1).1 = F.CI (inf (p ∘ .inr)) := (F.inf _).2
    rw [e1, e2, eP, eQ]
  have hS : IsAdelicSchwartzBruhat fun p : AdelicRowColumn k n => tn (ovS h S) unitBallIndicator Φ (pv F p) := (F.sch _).1 hA.2
  refine exists_eq_sum_pure_tensors S P' Q' _ (fun p => Φ (pv F p)) hS
    (fun z => (∏ w ∈ ovS h S, unitBallIndicator w (cv w (pv F (jn 0 z)))) * B₀ (fin (pv F (jn 0 z)))) (fun p => ?_) (two F hA)
  have e : fin (pv F p) = fin (pv F (jn 0 (fin p))) := finitePart_frame_pullback_congr F rfl
  have e' : ∀ w : AutomorphicTensorProduct.Pl L, cv w (pv F p) = cv w (pv F (jn 0 (fin p))) := fun w =>
    cv_pv_congr F w rfl
  show (∏ w ∈ ovS h S, unitBallIndicator w (cv w (pv F p))) * Φ (pv F p) = _
  rw [hΦ, e]
  simp only [e']
  ring
theorem dec : PureTensorDecomposition₂ := by
  intro k L _ _ h n θ γ F C C' hN S Φ hA ⟨P₀, Q₀, B₀, hP⟩
  exact exists_frame_eq_sum_pure_tensors F S Φ hA P₀ Q₀ B₀ hP
end CyclicBaseChange.E.SchwartzAwayFromS
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ContDiff
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.SchwartzAwayFromS
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open CyclicBaseChange.E.GlobalOrbitalSplitting
open AdelicSymplecticBasics (Fv Pl)
open RankinSelbergTheory (AdelicRowVector ArchimedeanRowVector inf fin pureTensor₃)
open RankinSelbergTheory.D (FiniteSchwartzBruhat HasFiniteAdelicLevel)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def ph (S' : Finset (Pl K)) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (p : AdelicRowColumn K n) : ℂ :=
  P (inf (p ∘ .inl)) * Q (inf (p ∘ .inr)) * if ∀ v ∉ S', ‖cv v (p ∘ .inl)‖ ≤ 1 ∧ ‖cv v (p ∘ .inr)‖ ≤ 1 then 1 else 0
theorem nrm_split (v : Pl K) (p : AdelicRowColumn K n) : ‖cv v (p ∘ .inl)‖ ≤ 1 ∧ ‖cv v (p ∘ .inr)‖ ≤ 1 ↔ ‖cv v p‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one]
  exact ⟨fun h i => by rcases i with i | i; exacts [h.1 i, h.2 i], fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩⟩
theorem lev_one (p : AdelicRowColumn K n) : HasFiniteAdelicLevel 1 (fin p) ↔ ∀ v, ‖cv v p‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one, HasFiniteAdelicLevel, Nat.cast_one, one_mul, mem_integralFiniteAdeles]
  exact ⟨fun h v i => h i v, fun h i v => h v i⟩
def p₁ (n : ℕ) : ArchimedeanRowVector K (Fin n ⊕ Fin n) →L[ℝ] ArchimedeanRowVector K (Fin n) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ := fun _ : Fin n ⊕ Fin n => LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (.inl i)
def p₂ (n : ℕ) : ArchimedeanRowVector K (Fin n ⊕ Fin n) →L[ℝ] ArchimedeanRowVector K (Fin n) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (φ := fun _ : Fin n ⊕ Fin n => LocalHarmonicAnalysis.FlathNumberField.ArchimedeanCompletionProduct K) (.inr i)
theorem p_norm (a : ArchimedeanRowVector K (Fin n ⊕ Fin n)) : ‖a‖ ≤ ‖p₁ n a‖ + ‖p₂ n a‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with i | i
  · exact (norm_le_pi_norm (p₁ n a) i).trans (le_add_of_nonneg_right (norm_nonneg _))
  · exact (norm_le_pi_norm (p₂ n a) i).trans (le_add_of_nonneg_left (norm_nonneg _))
theorem away_ph_schwartz_pair (S' : Finset (Pl K)) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) : Away S' (ph S' P Q) := by
  refine ⟨fun p q h h' => ?_, ?_⟩
  · have e1 : inf (p ∘ .inl) = inf (q ∘ .inl) := funext fun i => congrFun h (.inl i)
    have e2 : inf (p ∘ .inr) = inf (q ∘ .inr) := funext fun i => congrFun h (.inr i)
    have e3 : ∀ v ∉ S', cv v (p ∘ .inl) = cv v (q ∘ .inl) := fun v hv => funext fun i => congrFun (h' v hv) (.inl i)
    have e4 : ∀ v ∉ S', cv v (p ∘ .inr) = cv v (q ∘ .inr) := fun v hv => funext fun i => congrFun (h' v hv) (.inr i)
    have e5 : (∀ v ∉ S', ‖cv v (p ∘ .inl)‖ ≤ 1 ∧ ‖cv v (p ∘ .inr)‖ ≤ 1) ↔ ∀ v ∉ S', ‖cv v (q ∘ .inl)‖ ≤ 1 ∧ ‖cv v (q ∘ .inr)‖ ≤ 1 :=
      forall₂_congr fun v hv => by rw [e3 v hv, e4 v hv]
    simp only [ph, e1, e2, e5]
  · obtain ⟨T, hT⟩ := tensor (p₁ n) (p₂ n) p_norm P Q
    have := TateIntegralConvergence.isAdelicSchwartzBruhat_tensor₂ T (RankinSelbergTheory.D.oneF (K := K) (ι := Fin n ⊕ Fin n))
    convert this using 1
    funext p
    have e : T (inf p) = P (inf (p ∘ .inl)) * Q (inf (p ∘ .inr)) := hT _
    show (∏ v ∈ S', unitBallIndicator v (cv v p)) * ph S' P Q p = T (inf p) * (if HasFiniteAdelicLevel 1 (fin p) then (1 : ℂ) else 0)
    rw [e, ph]
    simp only [nrm_split]
    by_cases L : ∀ v, ‖cv v p‖ ≤ 1
    · have e9 : ∏ v ∈ S', unitBallIndicator v (cv v p) = 1 := Finset.prod_eq_one fun v _ => if_pos (L v)
      rw [if_pos ((lev_one p).2 L), if_pos fun v _ => L v, e9]
      ring
    · rw [if_neg fun c => L ((lev_one p).1 c)]
      obtain ⟨v, hv⟩ := not_forall.1 L
      by_cases m : v ∈ S'
      · have e9 : ∏ v ∈ S', unitBallIndicator v (cv v p) = 0 := Finset.prod_eq_zero m (if_neg hv)
        rw [e9]; ring
      · rw [if_neg fun c => hv (c v m)]; ring
theorem localProductSchwartzBruhat_of_closure (hS : SchwartzClosure) : LocalProductSchwartzBruhat := by
  intro K _ _ n S S' P Q B Ψ hSS hB ⟨f, hf, hΨ⟩
  obtain ⟨r, r0, Qt, J, c, hc⟩ := dec_ball hf
  let g : Qt → ∀ v : Pl K, (Fin n ⊕ Fin n → Fv K v) → ℂ := fun q v t =>
    if hv : v ∈ S then (if t ∈ Metric.ball (c q ⟨v, hv⟩) r then 1 else 0) else B v (t ∘ .inl, t ∘ .inr)
  have hg : ∀ q, ∀ v ∈ S', SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g q v) := fun q v hv' => by
    by_cases hv : v ∈ S
    · have : g q v = fun t => if t ∈ Metric.ball (c q ⟨v, hv⟩) r then (1 : ℂ) else 0 := funext fun t => dif_pos hv
      rw [this]; exact locallyConstantCompactSupport_indicator (ball_cl _ _) (ball_cpt _ _)
    · have : g q v = B v ∘ Homeomorph.sumArrowHomeomorphProdArrow := funext fun t => dif_neg hv
      rw [this]
      have b := hB v (Finset.mem_sdiff.2 ⟨hv', hv⟩)
      exact ⟨b.1.comp_continuous (Homeomorph.continuous _), b.2.comp_homeomorph _⟩
  have key : (fun p => Ψ p * pt S S' P Q B (p ∘ .inl) (p ∘ .inr)) = ∑ q ∈ J, tn S' (g q) (ph S' (f (c q) • P) Q) := by
    funext p
    rw [Finset.sum_apply, hΨ, hc (fun v => cv v.1 p), Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e1 : ∏ v ∈ S' \ S, g q v (cv v p) = ∏ v ∈ S' \ S, B v (cv v (p ∘ .inl), cv v (p ∘ .inr)) :=
      Finset.prod_congr rfl fun v hv => dif_neg (Finset.mem_sdiff.1 hv).2
    have e2 : ∏ v ∈ S, g q v (cv v p) = if ‖(fun v : S => cv v.1 p) - c q‖ < r then 1 else 0 := by
      rw [← Finset.prod_coe_sort S fun v => g q v (cv v p)]
      have e3 : ∀ v : S, g q v.1 (cv v.1 p) = if ‖cv v.1 p - c q v‖ < r then 1 else 0 := fun v => by
        show dite _ _ _ = _
        rw [dif_pos v.2]
        simp only [Metric.mem_ball, dist_eq_norm]
      simp only [e3]
      by_cases m : ‖(fun v : S => cv v.1 p) - c q‖ < r
      · rw [if_pos m]
        exact Finset.prod_eq_one fun v _ => if_pos ((pi_norm_lt_iff r0).1 m v)
      · rw [if_neg m]
        obtain ⟨v, hv⟩ := not_forall.1 fun c' => m ((pi_norm_lt_iff r0).2 c')
        exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)
    simp only [tn, pt, ph]
    rw [← Finset.prod_sdiff hSS, e1, e2, _root_.smul_apply, smul_eq_mul]
    ring
  rw [key]
  exact Finset.sum_induction _ IsAdelicSchwartzBruhat (fun _ _ => TateIntegralConvergence.isAdelicSchwartzBruhat_add) TateIntegralConvergence.isAdelicSchwartzBruhat_zero fun q _ =>
    (hS K (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)).2.2.2.2 S' (g q) _ (hg q) (away_ph_schwartz_pair S' _ Q)
end CyclicBaseChange.E.SchwartzAwayFromS
end
end
section
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
theorem dec : PureTensorDecomposition₂ := SchwartzAwayFromS.dec
theorem localProductSchwartzBruhat_of_schwartzClosure (hS : SchwartzClosure) : LocalProductSchwartzBruhat := SchwartzAwayFromS.localProductSchwartzBruhat_of_closure hS
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
set_option linter.unusedVariables false
namespace CyclicBaseChange.E
theorem glob (sg : SchwartzClosure) (ss : SchwartzSliceFourier) (sa : GeometricSumAbsolutelyConvergent) (rs : GeometricReductionExtension) (un : OrbitUnfolding) (wf : TorusSumEqVoronoiSum) (sw : SchwartzTwoVariableClosure) (ws : VoronoiSumProperties) : Glob :=
  GlobalOrbitalSplitting.glob_of sg ss wf sw GlobalOrbitalSplitting.spl GlobalOrbitalSplitting.abs GlobalOrbitalSplitting.lim (GlobalOrbitalSplitting.centralizerBruhatFunction_of_exists GlobalOrbitalSplitting.bruhatFunctionExists_holds) GlobalOrbitalSplitting.dis (GlobalOrbitalSplitting.top GlobalOrbitalSplitting.archimedeanBumpFunctions_holds₂)
    (GlobalOrbitalSplitting.rf GlobalOrbitalSplitting.sec) GlobalOrbitalSplitting.tW (GlobalOrbitalSplitting.inv wf GlobalOrbitalSplitting.sec) (GlobalOrbitalSplitting.voronoiDefectExchange_of_torusSum ws wf) (GlobalOrbitalSplitting.loc sg ss rs un wf) GlobalOrbitalSplitting.ph1
    (GlobalOrbitalSplitting.ph2 GlobalOrbitalSplitting.sec) GlobalOrbitalSplitting.dec (GlobalOrbitalSplitting.localProductSchwartzBruhat_of_schwartzClosure sg)
end CyclicBaseChange.E
end
