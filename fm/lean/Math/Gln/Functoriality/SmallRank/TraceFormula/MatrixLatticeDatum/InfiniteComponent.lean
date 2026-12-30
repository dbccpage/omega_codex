import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.Statements
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.CuspidalClosure
import Gln.Functoriality.SmallRank.TraceFormula.DivisionAlgebraLattices.ComponentAtInfinity
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AutomorphicRepresentationsGL (GA Cusp coE jC)
open SimpleTraceFormula LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CuspidalSubspaceClosure
open UnitaryBaseChange.MatrixLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : Arc (E := E) 𝔅 (2 * n + 1)} {Z : Fr E n 𝔅} (d : LatticeDatumChoices₂ A Z)
theorem archIndex_ne {j : A.I} {w : AutomorphicRepresentationsGL.CP E} (e : w ≠ wI A j) : ix A w ≠ j := fun h => e (by rw [← h, archPlace_archIndex])
theorem archInclusion_single (j : A.I) (h : GL (Fin (2 * n + 1)) ℂ) :
    d.g.j1 (singleTerm₂ j h) = jC (wI A j) (sw A j ((d.q.gi j)⁻¹ * h * d.q.gi j)) := by
  refine Prod.ext (Prod.ext (funext fun w => absurd (IsTotallyComplex.isComplex w.1)
    (InfinitePlace.not_isComplex_iff_isReal.2 w.2)) (funext fun w => ?_)) (map_one d.q.e)
  show sw A (ix A w) ((d.q.gi (ix A w))⁻¹ * (singleTerm₂ j h) (ix A w) * d.q.gi (ix A w)) =
    (Pi.mulSingle (wI A j) (sw A j ((d.q.gi j)⁻¹ * h * d.q.gi j)) : AutomorphicRepresentationsGL.CP E → _) w
  by_cases e : w = wI A j
  · subst e
    rw [archIndex_archPlace, Pi.mulSingle_eq_same]
    simp [singleTerm₂]
  · rw [Pi.mulSingle_eq_of_ne e]
    simp [singleTerm₂, Pi.mulSingle_eq_of_ne (archIndex_ne e)]
theorem dec_j1 (h : GA E (Fin (2 * n + 1))) : ∃ g c, (∀ a, c * d.g.j1 a = d.g.j1 a * c) ∧ h = c * d.g.j1 g := by
  refine ⟨eI A d.q.gi h.1, (1, h.2), fun a => ?_, ?_⟩
  · have e : ∀ a, d.g.j1 a = ((eI A d.q.gi).symm a, 1) := fun a => Prod.ext rfl (map_one d.q.e)
    rw [e]; simp
  · have e : d.g.j1 (eI A d.q.gi h.1) = (h.1, 1) := Prod.ext ((eI A d.q.gi).symm_apply_apply h.1) (map_one d.q.e)
    rw [e]; simp
section tw
variable {π : UnitaryContinuousRep (GA E (Fin (2 * n + 1)))} {Y : SymplecticTransfer.URep (GL (Fin (2 * n + 1)) ℂ)} (j : A.I)
theorem tw1 {T} (hT : T ∈ BoundedIntertwiners Y π ((show _ →* GA E (Fin (2 * n + 1)) from d.g.j1).comp (singleTerm₂ j))) :
    T ∘L (ur Y).L (d.q.gi j) ∈ BoundedIntertwiners Y π ((jC (wI A j)).comp (sw A j)) := fun g u => by
  have := hT (d.q.gi j * g * (d.q.gi j)⁻¹) (Y.ρ (d.q.gi j) u)
  show T (Y.ρ (d.q.gi j) (Y.ρ g u)) = π.ρ (jC (wI A j) (sw A j g)) (T (Y.ρ (d.q.gi j) u))
  have e1 : Y.ρ (d.q.gi j * g * (d.q.gi j)⁻¹) (Y.ρ (d.q.gi j) u) = Y.ρ (d.q.gi j) (Y.ρ g u) := by
    rw [← (ur Y).mul, ← (ur Y).mul]
    simp
  have e2 : (show _ →* GA E (Fin (2 * n + 1)) from d.g.j1).comp (singleTerm₂ j) (d.q.gi j * g * (d.q.gi j)⁻¹) = jC (wI A j) (sw A j g) := by
    show d.g.j1 (singleTerm₂ j _) = _
    rw [archInclusion_single]
    congr 2
    group
  rwa [e1, e2] at this
theorem tw2 {T} (hT : T ∈ BoundedIntertwiners Y π ((jC (wI A j)).comp (sw A j))) :
    T ∘L (ur Y).L (d.q.gi j)⁻¹ ∈ BoundedIntertwiners Y π ((show _ →* GA E (Fin (2 * n + 1)) from d.g.j1).comp (singleTerm₂ j)) := fun g u => by
  have := hT ((d.q.gi j)⁻¹ * g * d.q.gi j) (Y.ρ (d.q.gi j)⁻¹ u)
  show T (Y.ρ (d.q.gi j)⁻¹ (Y.ρ g u)) = π.ρ (d.g.j1 (singleTerm₂ j g)) (T (Y.ρ (d.q.gi j)⁻¹ u))
  have e1 : Y.ρ ((d.q.gi j)⁻¹ * g * d.q.gi j) (Y.ρ (d.q.gi j)⁻¹ u) = Y.ρ (d.q.gi j)⁻¹ (Y.ρ g u) := by
    rw [← (ur Y).mul, ← (ur Y).mul]
    simp [mul_assoc]
  rw [archInclusion_single]
  rwa [e1] at this
end tw
theorem exists_flathDatum_exponent_zero (hB : SimpleTraceFormula.CuspidalModelComparison) (Pi : Cusp E (Fin (2 * n + 1))) (t : Triv (Real.log 2) Pi) (X : SymplecticTransfer.URep A.ArchimedeanGLProduct)
    (o : IsArchComponent d.g X (d.Zs Pi)) : ∃ D : LocalHarmonicAnalysis.NumberFieldFlath.Dat Pi, D.s = 0 ∧ BoundedIntertwiners X (ur D.E) d.g.j1 ≠ ⊥ := by
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have B := hB E (2 * n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) LatticeDatumChoices₂.two_pos
  have h : SymplecticTransfer.CuspRep (Gam E (2 * n + 1) (Real.log 2)) (AdelicUnipotentRadicals E (2 * n + 1)) d.μ d.D Pi.1 := (B.1 Pi.1).2 ⟨Pi, rfl, t⟩
  have hΓ := d.hS.disc (Nat.succ_pos _) _ LatticeDatumChoices₂.two_pos
  have hf := (d.hS.fd (Nat.succ_pos _) _ LatticeDatumChoices₂.two_pos d.μ d.haar).2 _ (d.hD d.μ)
  have hs := CuspidalSpectrum.smoother d.hS (d.secondHypothesis E _ _ d.μ d.D (d.hD _) (Nat.succ_pos _) LatticeDatumChoices₂.two_pos)
  obtain ⟨T, hT, T0, hz⟩ := o
  exact ⟨cuspClosureDatum h (d.hD d.μ) hΓ hf hs, rfl, hom_back h (d.hD d.μ) hΓ X d.g.j1 hT T0 hz⟩
end UnitaryBaseChange.CuspidalSubspaceClosure
end
end
section
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.CuspidalSubspaceClosure
open UnitaryTraceComparison UnitaryTraceComparison.Arc SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap LocalHarmonicAnalysis.Lr UnitaryBaseChange.ConjugateCoefficientVector SimpleTraceFormula UnitaryBaseChange.MatrixLatticeDatum
section inf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
def swp (τ : E →+* ℂ) (w : CP E) (φ : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) :=
  if τ = coE w then φ else φ.map fun a => (-a.1, a.2)
theorem infinityType_eq_of_mk_eq (Pi : Cusp E (Fin N)) (τ : E →+* ℂ) (w : CP E) (sp : InfinitePlace.mk τ = w.1) :
    Pi.inf τ = pz (swp τ w (Pi.parC w)) ∧
      Pi.inf (ComplexEmbedding.conjugate τ) = antiholomorphicExponents (swp τ w (Pi.parC w)) := by
  obtain ⟨w, hw⟩ := w
  replace sp : InfinitePlace.mk τ = w := sp
  have nr := InfinitePlace.not_isReal_iff_isComplex.2 hw
  have a : ∀ τ, InfinitePlace.mk τ = w → Pi.inf τ = if τ = w.embedding then pz (Pi.parC ⟨w, hw⟩) else antiholomorphicExponents (Pi.parC ⟨w, hw⟩) := by
    rintro τ rfl; rw [Cusp.inf, dif_neg nr]
  have sc := (InfinitePlace.mk_conjugate_eq _).trans sp
  rw [a _ sp, a _ sc, swp]
  by_cases c : τ = w.embedding
  · have c' : ¬ ComplexEmbedding.conjugate τ = w.embedding := fun e => nr
      (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (by rwa [c] at e)))
    rw [if_pos c, if_neg c', if_pos (show _ = coE _ from c)]
    exact ⟨rfl, rfl⟩
  · have c' : ComplexEmbedding.conjugate τ = w.embedding := by
      rcases InfinitePlace.embedding_mk_eq τ with h | h
      · exact absurd (by rw [← h, sp]) c
      · rw [← h, sp]
    rw [if_neg c, if_pos c', if_neg (show ¬ _ = coE _ from c), pz_map_neg_fst, qz_map_neg_fst]
    exact ⟨rfl, rfl⟩
theorem forall_mem_swp_snd {P : ℂ → Prop} {τ : E →+* ℂ} {w : CP E} {φ : Multiset (ℤ × ℂ)} (h : ∀ p ∈ φ, P p.2) :
    ∀ p ∈ swp τ w φ, P p.2 := by
  intro p hp
  rw [swp] at hp
  split_ifs at hp
  · exact h p hp
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    exact h q hq
end inf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : UnitaryBaseChange.Arc (E := E) 𝔅 (2 * n + 1)} {Z : UnitaryBaseChange.Fr E n 𝔅} (d : UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂ A Z)
theorem z_of (I : T.LocInf) {Pi : Cusp E (Fin (2 * n + 1))} {π : UnitaryContinuousRep (GA E (Fin (2 * n + 1)))} (j : A.I)
    {Y : URep (GL (Fin (2 * n + 1)) ℂ)} {a : Y.E} (a0 : a ≠ 0) (y : BoundedIntertwiners Y π (jC (wI A j)) ≠ ⊥)
    (m : Maps (jC (wI A j)) (MatrixCoefficientModule Y a) Pi.1) :
    ∃ (Q : URep (GL (Fin (2 * n + 1)) ℂ)) (z : Q.E), z ≠ 0 ∧ BoundedIntertwiners Q π ((jC (wI A j)).comp (UnitaryBaseChange.MatrixLatticeDatum.sw A j)) ≠ ⊥ ∧
      HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Q z) (swp (A.φ j) (wI A j) (Pi.parC (wI A j))) ∧
      ∀ φ, HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Q z) φ → φ = swp (A.φ j) (wI A j) (Pi.parC (wI A j)) := by
  have c1 : Ch (1 : GL (Fin (2 * n + 1)) ℂ → ℂ) := ⟨Loc.smoothG_const 1, by simp, by simp⟩
  have P := fun φ => parC_iff_eq_of_irrGK_maps I (π := Pi) (w := wI A j) ⟨irrGK_range_coefficient Y c1 a0, m⟩ φ
  have cs : Function.Surjective (Loc.cjG : GL (Fin (2 * n + 1)) ℂ → GL (Fin (2 * n + 1)) ℂ) := fun g => ⟨_, Loc.conjGL_conjGL₃ g⟩
  by_cases c : A.φ j = coE (wI A j)
  · rw [swp, if_pos c]
    have e : UnitaryBaseChange.MatrixLatticeDatum.sw A j (N := 2 * n + 1) = MonoidHom.id _ := by rw [UnitaryBaseChange.MatrixLatticeDatum.sw, if_pos c]
    refine ⟨Y, a, a0, ?_, (P _).2 rfl, fun φ h => (P φ).1 h⟩
    rwa [e, MonoidHom.comp_id]
  · rw [swp, if_neg c]
    have e : UnitaryBaseChange.MatrixLatticeDatum.sw A j (N := 2 * n + 1) = UnitaryBaseChange.MatrixLatticeDatum.cj := by rw [UnitaryBaseChange.MatrixLatticeDatum.sw, if_neg c]
    obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 y
    refine ⟨complexConjugateRep Y, a, a0, (Submodule.ne_bot_iff _).2 ⟨T, fun g u => ?_, T0⟩, ?_, fun φ h => ?_⟩
    · rw [e]; exact hT (Loc.cjG g) u
    · exact Loc.complexParameter_conj (j := MonoidHom.id _) (j' := MonoidHom.id _) Loc.cjG cs (fun _ => rfl)
        (fun f hf => comp_cjG_mem_UM_twc Y a hf) ((P _).2 rfl)
    · have := (P _).1 (Loc.complexParameter_conj (j := MonoidHom.id _) (j' := MonoidHom.id _) Loc.cjG cs (fun _ => rfl)
        (fun f hf => comp_cjG_mem_UM_of_twc Y a hf) h)
      rw [← this, Multiset.map_map]
      simp
theorem fam (hB : SimpleTraceFormula.CuspidalModelComparison) (I : T.LocInf) (Pi : Cusp E (Fin (2 * n + 1))) (t : Triv (Real.log 2) Pi) (X : URep A.ArchimedeanGLProduct)
    (o : IsArchComponent d.g X (d.Zs Pi)) (j : A.I) :
    ∃ (Q : URep (GL (Fin (2 * n + 1)) ℂ)) (z : Q.E), z ≠ 0 ∧ BoundedIntertwiners Q (ur X) (singleTerm₂ j) ≠ ⊥ ∧
      HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Q z) (swp (A.φ j) (wI A j) (Pi.parC (wI A j))) ∧
      ∀ φ, HasComplexParameter (MonoidHom.id _) (MatrixCoefficientModule Q z) φ → φ = swp (A.φ j) (wI A j) (Pi.parC (wI A j)) := by
  obtain ⟨D, s0, hX⟩ := exists_flathDatum_exponent_zero d hB Pi t X o
  obtain ⟨Y, a, a0, y, m⟩ := loc_maps D s0 (wI A j)
  obtain ⟨Q, z, z0, q, P, U⟩ := z_of I j a0 y m
  refine ⟨Q, z, z0, ?_, P, U⟩
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 q
  refine UnitaryTraceComparison.Arc.down hX (dec_j1 d) (ι := singleTerm₂ j) ((Submodule.ne_bot_iff _).2 ⟨_, tw2 d j hT, fun e => T0 ?_⟩)
  refine ContinuousLinearMap.ext fun u => ?_
  have h0 : T (Q.ρ (d.q.gi j)⁻¹ (Q.ρ (d.q.gi j) u)) = 0 := DFunLike.congr_fun e (Q.ρ (d.q.gi j) u)
  have e2 : Q.ρ (d.q.gi j)⁻¹ (Q.ρ (d.q.gi j) u) = u := by
    rw [← (ur Q).mul]; simp
  rw [e2] at h0
  exact h0
end UnitaryBaseChange.CuspidalSubspaceClosure
namespace UnitaryBaseChange.MatrixLatticeDatum
open UnitaryTraceComparison UnitaryTraceComparison.Arc SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap LocalHarmonicAnalysis.Lr UnitaryBaseChange.ConjugateCoefficientVector SimpleTraceFormula UnitaryBaseChange.CuspidalSubspaceClosure
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {A : UnitaryBaseChange.Arc (E := E) 𝔅 (2 * n + 1)} {Z : UnitaryBaseChange.Fr E n 𝔅} (d : UnitaryBaseChange.MatrixLatticeDatum.LatticeDatumChoices₂ A Z)
theorem clOcc : ArchFactorHasLanglandsParameters d := fun hB _ Pi t X o j => by
  obtain ⟨Q, z, z0, q, P, -⟩ := fam d hB LocalHarmonicAnalysis.locAll.2.1 Pi t X o j
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 q
  exact ⟨Q, ⟨T, hT, T0⟩, z, z0, _, by rw [UnitaryBaseChange.ConjugateCoefficientVector.kFiniteCoefficientSpan_eq]; exact P⟩
theorem exists_eq_commuting_mul_single (i : A.I) (h : A.I → GL (Fin (2 * n + 1)) ℂ) :
    ∃ g c, (∀ a, c * UnitaryBaseChange.singleTerm₂ i a = UnitaryBaseChange.singleTerm₂ i a * c) ∧ h = c * UnitaryBaseChange.singleTerm₂ i g := by
  refine ⟨h i, Function.update h i 1, fun a => funext fun k => ?_, funext fun k => ?_⟩
  · by_cases e : k = i
    · subst e; simp
    · simp [e]
  · by_cases e : k = i
    · subst e; simp
    · simp [e]
theorem clInf : ClInf d := fun hB _ MS Pi t X o j Y' hO u₀ u0 φ P => by
  have I : T.LocInf := LocalHarmonicAnalysis.locAll.2.1
  have := d.hS.lgA
  have := d.cnt
  have := d.uh
  have un : Pi.Unitary := (hB E (2 * n + 1) (Real.log 2) d.μ d.D (d.hD d.μ) (Nat.succ_pos _) LatticeDatumChoices₂.two_pos).2.1 Pi t
  obtain ⟨Q, z, z0, q, Pq, U⟩ := fam d hB I Pi t X o j
  have c1 : Ch (1 : GL (Fin (2 * n + 1)) ℂ → ℂ) := ⟨Loc.smoothG_const 1, by simp, by simp⟩
  obtain ⟨T, hT, T0⟩ := hO
  have hY : BoundedIntertwiners Y' (ur X) (UnitaryBaseChange.singleTerm₂ j) ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨T, hT, T0⟩
  have h1 : BoundedIntertwiners Q (ur Y') (MonoidHom.id _) ≠ ⊥ := UnitaryTraceComparison.Arc.down hY (exists_eq_commuting_mul_single j) (ι := MonoidHom.id _)
    (by rw [MonoidHom.comp_id]; exact q)
  rw [UnitaryBaseChange.ConjugateCoefficientVector.kFiniteCoefficientSpan_eq] at P
  have i1 := irrGK_range_coefficient Y' c1 u0
  have h2 := BadulescuRenardClassification.maps_symm (irrGK_range_coefficient Q c1 z0) i1 (maps_coefficientModule_of_equiv h1 z0 u0)
  obtain ⟨b, b1, b2, b3⟩ := P
  obtain rfl := U φ ⟨b, b1, b2, AutomorphicRepresentationsGL.Loc.maps_comp i1 b3 h2⟩
  obtain ⟨e1, e2⟩ := infinityType_eq_of_mk_eq Pi (A.φ j) (wI A j) rfl
  exact ⟨e1, e2, forall_mem_swp_snd (P := fun c => |c.re| < 1 / 2)
    ((MS E (2 * n + 1) Pi (Nat.succ_pos _) un).2 (wI A j) _ ((((I E (2 * n + 1) Pi).2 (wI A j)).1 _).2 rfl))⟩
end UnitaryBaseChange.MatrixLatticeDatum
end
end
