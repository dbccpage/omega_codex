import Gln.ArtinConjecture.SolubleLayers.Main.Layers.GaloisTheory
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.LocalFactorBounds
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.ArchimedeanPlaces
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedTrace.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Determinants.LocalEquality
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.MackeyFormula.AllPlaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.HomSpaces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.TwistsAndBoundedness
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.Main
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.GammaQuotient
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.RanksAndTraces.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Ramanujan.TotallyRealFields
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.GaloisBaseChange.NiceTwists
open NumberField
namespace ArtinSoluble.Main.Wide
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

namespace LayerTemperedness

theorem funGam (I : In) : FunGam := ArtinGalois.LocalConstantReductions.nFunGam_holds I.loc I.main.llc
theorem funSum (I : In) : FunSum := ArtinGalois.LocalConstantReductions.nFunSum_holds I.loc I.main I.base I.ops
theorem e22 (I : In) : ParameterEqOfGammaFactorEq := ArtinGalois.LocalConstantReductions.local_comparison_reduction_holds I.loc I.main.llc I.main.st smallParameterNoCommonPole_holds polesDetermineSmallParameter_holds (ArtinGalois.EN.nDetEq_holds I.main I.base)
  (ArtinGalois.ConditionalReductions.localFactorComparison_holds ArtinGalois.HeckeCharacterApproximation.heckeApproximationReduction_holds I.loc I.main I.base I.ops.1)
theorem l1c (I : In) : L1c := ArtinGalois.LocalConstantReductions.bounded_parameters_reduction_holds I.loc I.main I.base I.ops (ArtinGalois.ConditionalReductions.nMackeyF_holds (ArtinGalois.InducedFamilyCharacter.nIndTr_holds I.main.llc) I.main.llc)
  (funGam I) (funSum I) (e22 I)

theorem of_eq {φ ψ : Fam F} (h : InfEq φ ψ) : IsTemperedAtInfinity φ ↔ IsTemperedAtInfinity ψ := by rw [IsTemperedAtInfinity, h.1, h.2]; rfl

theorem forall_sum {ι α : Type} [Fintype ι] {s : ι → Multiset α} {P : α → Prop} : (∀ c ∈ ∑ i, s i, P c) ↔ ∀ i, ∀ c ∈ s i, P c := by
  simpa [Multiset.mem_sum] using forall_comm

theorem orient_iff {v : InfinitePlace F} {w : InfinitePlace K} {P : ComplexParameter₅} : (∀ c ∈ orient v w P, c.2.re = 0) ↔ ∀ c ∈ P, c.2.re = 0 := by
  unfold orient; split_ifs; exacts [.rfl, Multiset.forall_mem_map_iff]

theorem weilInductionComplexReal_iff {P : ComplexParameter₅} : (∀ c ∈ AutomorphicRepresentationsGL.weilInductionComplexReal P, c.2 = 0) ↔ ∀ c ∈ P, c.2.re = 0 := by
  simp only [AutomorphicRepresentationsGL.weilInductionComplexReal, Multiset.mem_bind, Multiset.mem_map]
  refine ⟨fun h c m => ?_, by rintro h _ ⟨c, m, _, _, rfl⟩; exact h c m⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ SymmetricPowerDeduction.RI.D c.1.natAbs c.2.im := Multiset.exists_mem_of_ne_zero (by unfold SymmetricPowerDeduction.RI.D; split_ifs <;> simp)
  exact h _ ⟨c, m, x, hx, rfl⟩

theorem of_ind {ψ : Fam K} {θ : Fam F} (h : Ind ψ θ) : IsTemperedAtInfinity θ ↔ IsTemperedAtInfinity ψ := by
  simp only [IsTemperedAtInfinity, h.2.1, h.2.2, forall_sum]
  refine ⟨fun H => ⟨fun w hw => ?_, fun w hw => ?_⟩, fun H => ⟨fun v _ w => ?_, fun v _ w => ?_⟩⟩
  · simpa only [dif_pos hw] using H.1 _ (hw.comap _) ⟨w, rfl⟩
  · rcases (w.comap (algebraMap F K)).isReal_or_isComplex with hv | hv
    · simpa only [dif_neg (InfinitePlace.not_isReal_iff_isComplex.2 hw), weilInductionComplexReal_iff] using H.1 _ hv ⟨w, rfl⟩
    · simpa only [dif_pos hw, orient_iff] using H.2 _ hv ⟨w, rfl⟩
  · split_ifs; exacts [H.1 _ _, weilInductionComplexReal_iff.2 (H.2 _ _)]
  · split_ifs; exacts [orient_iff.2 (H.2 _ _), by simp]

theorem infEq (I : In) {a ε r} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {σ : RamanujanSelberg.Form K} {A : RamanujanSelberg.RealIsobaricSum F} {ψ X θ} (w : WeakInd σ A) (hψ : OfForm r σ ψ)
    (hX : OfSum r A X) (hθ : Ind ψ θ) : InfEq X θ := by
  have sp := ArtinGaloisProofs.BaseChangeGaloisConductor.sph_of_ofForm hψ
  have u := ArtinGaloisProofs.BaseChangeGaloisConductor.isSum_single sp
  have u' := (I.base.dict F K).2.2.1 σ A w
  have s := (ArtinGaloisProofs.BaseChangeGaloisConductor.ofSum_single_iff I.ops hL σ ψ).2 hψ
  obtain ⟨Xn, Xd, Xdet, -⟩ := (I.main.comp a ε r hL F A u'.2).2 X hX
  have k := (I.ops.2.1 a ε r hL F K).1 ψ θ hθ
  have k' := (I.ops.2.1 a ε r hL F F).2.2.2.2
  have sθ := k.1 (I.main.small a ε r hL K _ ψ u s)
  have sX := I.main.small a ε r hL F A X u' hX
  have near := (k'.2 X θ _ _ Xd (k.2.2.2 _ (ArtinGaloisProofs.BaseChangeGaloisConductor.hasDat_of_ofForm I.main I.ops hL hψ))).2
    ⟨by rw [Xn, w.2.2.1, (ArtinGalois.FamilyRanksAndTraces.nRanks_holds I.main.llc).1 F K ψ θ hθ, ← hψ.1, mul_comm], ((I.base.dict F K).1 σ A sp u').1 w⟩
  have e := e22 I a ε r hL F X θ near Xdet (k.2.1 ((I.main.comp a ε r hL K _ u.2).2 ψ s).2.2.1) (funGam I a ε r hL F X θ near
    (funSum I a ε r hL F F A A X X X u' u' hX hX).1 ((funSum I a ε r hL F K _ _ ψ ψ ψ u u s s).2.2 θ hθ) ((k'.1 X X).2.2 sX))
  exact ⟨funext₂ fun w h => e.2.1 w h (sX.2.1 w h) (sθ.2.1 w h), funext₂ fun w h => e.2.2 w h (sX.2.2 w h) (sθ.2.2 w h)⟩

theorem bdd_res (h : LocalCorrespondence.LLC) {x y n} {e : LocalCorrespondence.Ext x y} {V : LocalCorrespondence.WD x n} {U : LocalCorrespondence.WD y n} : LocalCorrespondence.WD.IsRes e V U → Bdd V → Bdd U := by
  rintro ⟨X, -, H⟩ ⟨C, b⟩
  obtain ⟨B, hB⟩ := Finite.exists_le fun i : Fin n × Fin n => ∑ k, (∑ l, ‖X.val i.1 l‖ * C) * ‖X⁻¹.val k i.2‖
  refine ⟨B, fun w i j => le_trans ?_ (hB (i, j))⟩
  obtain ⟨v, m, -⟩ := h.2.1.2.1 _ _ e w
  rw [← X.mul_inv_cancel_right (U.ρ w), H w v m]
  simp only [Matrix.mul_apply]
  exact norm_sum_le_of_le _ fun k _ => norm_mul_le_of_le (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le le_rfl (b _ _ _)) le_rfl

theorem under_eq (w : RamanujanSelberg.Pl K) : w.under (𝓞 ℚ) = (w.under (𝓞 F)).under (𝓞 ℚ) :=
  IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under (B := 𝓞 F) w.asIdeal).symm

end LayerTemperedness

theorem temperedAt_of_isTotallyReal (I : In) [IsTotallyReal F] (p) : TemperedOfBoundedAbovePrime F p := by
  rintro a ε r hL f ⟨n, fin, re, co, _, _, _⟩ ⟨h, π, ψ, hπ, hrec, hX⟩ hb
  obtain rfl : f.n = n := h
  obtain ⟨P, _, l⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 F) p.asIdeal
  let v : RamanujanSelberg.Pl F := ⟨P, inferInstance, Ideal.ne_bot_of_liesOver_of_ne_bot p.ne_bot P⟩
  obtain ⟨-, -, -, R⟩ := I.lent.fn.1.2.2 a ε r hL
  obtain ⟨-, T, -⟩ := (R F).2.2.1 _ π ψ hπ.1 hπ.2.1 hrec (.inr <| .inr <| .inr <| .inr <| .inl
    ⟨v, ArtinGaloisProofs.RamanujanTotallyReal.bdd_of_iso (hX.1 v) (hb v (IsDedekindDomain.HeightOneSpectrum.ext l.1.symm))⟩)
  refine ⟨fun w hw => ?_, fun w hw => (InfinitePlace.not_isReal_iff_isComplex.2 hw (IsTotallyReal.isReal w)).elim⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, InfinitePlace.mk τ = w := ⟨_, w.mk_embedding⟩
  obtain ⟨b, l, u, e, j, -, W, -, hP⟩ := hX.2.1 τ hw
  obtain ⟨b', l', u', W', h0⟩ := T.2 τ
  rw [hP, LayerTemperedness.forall_sum]
  intro i
  split_ifs <;> simp [ArtinGaloisProofs.RamanujanTotallyReal.re_zero (ψ.inf τ) W W' h0 i]

theorem temperedAtInfinity_isobaricSum_iff {r} {A : RamanujanSelberg.RealIsobaricSum F} {X : Fam F} (u : IsSum A) (I : In) {a ε} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (h : OfSum r A X) :
    IsTemperedAtInfinity X ↔ ∀ i θ, OfForm r (A.f i) θ → IsTemperedAtInfinity θ := by
  obtain ⟨θ, hθ, -, re, co⟩ := h
  have e : IsTemperedAtInfinity X ↔ ∀ i, IsTemperedAtInfinity (θ i) := by
    simp only [IsTemperedAtInfinity, re, co, LayerTemperedness.forall_sum, Multiset.forall_mem_map_iff, u.1 _, Complex.ofReal_zero, add_zero]
    exact ⟨fun h i => ⟨(h.1 · · i), (h.2 · · i)⟩, fun h => ⟨fun w k i => (h i).1 w k, fun w k i => (h i).2 w k⟩⟩
  exact e.trans (forall_congr' fun i => ⟨fun t η h => (LayerTemperedness.of_eq (((I.main.comp a ε r hL F (single (A.f i)) fun _ => u.2 i).2 η
    ((ArtinGaloisProofs.BaseChangeGaloisConductor.ofSum_single_iff I.ops hL _ _).2 h)).2.2.2 _ ((ArtinGaloisProofs.BaseChangeGaloisConductor.ofSum_single_iff I.ops hL _ _).2 (hθ i))).1).2 t, (· _ (hθ i))⟩)

theorem temperedAtInfinity_weakInduction_iff (I : In) {a ε r} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {σ : RamanujanSelberg.Form K} {A : RamanujanSelberg.RealIsobaricSum F} {ψ X} (w : WeakInd σ A) (hψ : OfForm r σ ψ)
    (hX : OfSum r A X) : IsTemperedAtInfinity X ↔ IsTemperedAtInfinity ψ :=
  let ⟨_, h⟩ := (I.ops.1 a ε r hL F K).2.1 ψ
  (LayerTemperedness.of_eq (LayerTemperedness.infEq I hL w hψ hX h)).trans (LayerTemperedness.of_ind h)

theorem TemperedOfBoundedAbovePrime.up (I : In) [IsGalois F K] {p} (h : TemperedOfBoundedAbovePrime F p) (ind : ∀ σ : RamanujanSelberg.Form K, Sph σ.φ → ∃ A : RamanujanSelberg.RealIsobaricSum F, WeakInd σ A) :
    TemperedOfBoundedAbovePrime K p := by
  intro a ε r hL σ ψ hψ b
  obtain ⟨A, w⟩ := ind σ (ArtinGaloisProofs.BaseChangeGaloisConductor.sph_of_ofForm hψ)
  have u := (I.base.dict F K).2.2.1 σ A w
  obtain ⟨X, hX⟩ := (I.main.comp a ε r hL F A u.2).1
  replace b (v : RamanujanSelberg.Pl F) (e : v.under (𝓞 ℚ) = p) := LayerTemperedness.l1c I a ε r hL F K inferInstance σ A ψ X v w hψ hX fun x e' => b x (by
    subst e e'; exact IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under (B := 𝓞 F) x.asIdeal).symm)
  rw [← temperedAtInfinity_weakInduction_iff I hL w hψ hX]
  obtain ⟨θ, hθ, fin, re, co⟩ := hX
  simp only [IsTemperedAtInfinity, re, co, LayerTemperedness.forall_sum, Multiset.forall_mem_map_iff, u.1 _, Complex.ofReal_zero, add_zero] at fin ⊢
  have t (i) := h a ε r hL _ _ (hθ i) fun v e =>
    ((ArtinGalois.EL.weilRepSecondReduction_holds I.main.llc (ArtinGalois.EL.weilRepFirstReduction_holds I.main.llc) _).2.2.2.2.2.2 _ _ _ _ _ (fin v)).1 (b v e) i
  exact ⟨fun w k i => (t i).1 w k, fun w k i => (t i).2 w k⟩

theorem TemperedOfBoundedAbovePrime.congr (I : In) {F' : Type} [Field F'] [NumberField F'] {p} (h : TemperedOfBoundedAbovePrime F p) (e : F ≃+* F') : TemperedOfBoundedAbovePrime F' p := by
  intro a ε r hL σ φ hφ b
  let := e.symm.toRingHom.toAlgebra
  have sp := ArtinGaloisProofs.BaseChangeGaloisConductor.sph_of_ofForm hφ
  obtain ⟨g, -, H⟩ := I.main.one F' F (Module.finrank_of_bijective_algebraMap e.symm.bijective) σ sp
  obtain ⟨ψ, ⟨n, fin, re, co, _, _, _⟩, hψ, ⟨hn, r1, r2, -, r3⟩, hθ⟩ := H a ε r hL
  obtain rfl : ψ.n = n := hn
  obtain ⟨inf, iso⟩ := ((I.main.comp a ε r hL F' (single σ) fun _ => sp).2 φ
    ((ArtinGaloisProofs.BaseChangeGaloisConductor.ofSum_single_iff I.ops hL _ _).2 hφ)).2.2.2 _ ((ArtinGaloisProofs.BaseChangeGaloisConductor.ofSum_single_iff I.ops hL _ _).2 hψ)
  have b' (v : RamanujanSelberg.Pl F') (hv : v.under (𝓞 ℚ) = p) : Bdd (ψ.fin v) := by
    obtain ⟨hn, iso⟩ := iso
    obtain ⟨m, _, _, _, _, _, _⟩ := φ
    obtain rfl : m = ψ.n := hn
    exact ArtinGaloisProofs.RamanujanTotallyReal.bdd_of_iso (iso v) (b v hv)
  have t := h a ε r hL g _ ((ArtinGaloisProofs.BaseChangeGaloisConductor.ofSum_single_iff I.ops hL _ _).1 hθ) fun w hw => by
    obtain ⟨x, o⟩ := I.main.llc.2.1.2.2 F' F w
    exact LayerTemperedness.bdd_res I.main.llc (r1 w x o) (b' (w.under (𝓞 F')) ((LayerTemperedness.under_eq (F := F') w).symm.trans hw))
  rw [LayerTemperedness.of_eq inf]
  constructor <;> intro v hv <;> obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := F) v
  · have hw := (InfinitePlace.isReal_comap_iff e.symm).1 hv
    exact r2 w hw hv ▸ t.1 w hw
  · exact LayerTemperedness.orient_iff.1 (r3 w hv.of_comap hv ▸ t.2 w hv.of_comap)

end ArtinSoluble.Main.Wide
