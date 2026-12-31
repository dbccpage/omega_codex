import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.FlathHypothesis
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.SphericalVectors
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open AutomorphicComparison (Rp GLv)

noncomputable section
namespace ArtinGaloisProofs.FlathLocalFixedLines

variable {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} {n : ℕ}

abbrev repOfIrreducible (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) : Rp (GLv (Fin n) w) := ⟨σ.V, σ.π⟩

theorem irred (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) : SymplecticTransfer.Irred σ.π := RegularReciprocity.WeilDeligneComparison₂.irred_of σ

theorem mem_fix (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (U : Subgroup (GL (Fin n) (w.adicCompletion K))) (y : σ.V) :
    y ∈ ArtinGalois.CohomologicalHeckeSystems.Fix σ U ↔ ∀ g ∈ U, σ.π g y = y := by
  unfold ArtinGalois.CohomologicalHeckeSystems.Fix
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  exact forall₂_congr fun g _ => sub_eq_zero

theorem fd_fix (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (U : Subgroup (GL (Fin n) (w.adicCompletion K)))
    (hU : IsOpen (U : Set (GL (Fin n) (w.adicCompletion K)))) : FiniteDimensional ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ U) := by
  obtain ⟨W, hW, h⟩ := (LocalHarmonicAnalysis.admissible_of_smooth_irreducible_GL w σ.π σ.smooth (irred σ)).2 U hU
  exact Submodule.finiteDimensional_of_le (S₂ := W) fun y hy => h y ((mem_fix σ U y).1 hy)

theorem sph_line (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (y y' : σ.V) (h0 : y ≠ 0) (h : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), σ.π u y = y)
    (h' : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), σ.π u y' = y') : ∃ c : ℂ, y' = c • y := by
  obtain ⟨𝒱, i, T, sj, e⟩ := LocalHarmonicAnalysis.Ja.exists_fn (n := n) (v := w) (τ := σ.π) σ.smooth (irred σ)
  have T0 : T ≠ 0 := fun z => i.2.1 ((Submodule.eq_bot_iff _).2 fun f hf => by
    obtain ⟨x, hx⟩ := sj ⟨f, hf⟩
    rw [z] at hx
    exact (congrArg Subtype.val hx).symm)
  have inj := e.inj (irred σ) T0
  have fx : ∀ y, (∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), σ.π u y = y) →
      ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), SymplecticTransfer.rt u (T y).1 = (T y).1 :=
    fun y h u hu => (congrArg Subtype.val (e u y trivial)).symm.trans (by rw [h u hu])
  obtain ⟨c, hc⟩ := LocalHarmonicAnalysis.GelfandKazhdan.sph_line' SymplecticTransfer.integralGLSubgroup_open LocalHarmonicAnalysis.GelfandKazhdan.isContinuousAntiInvolution_transpose LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset i (T y).2 (T y').2
    (fun z => h0 (inj ((Subtype.ext z).trans (map_zero T).symm))) (fx y h) (fx y' h')
  exact ⟨c, inj (by rw [map_smul]; exact Subtype.ext hc)⟩

theorem loc_link {φ : RamanujanSelberg.G K n → ℂ} (hn : 0 < n) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (h : ArtinGalois.Aut.Loc w φ σ)
    {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} (hL : RamanujanSelberg.Link φ π) : AutomorphicRepresentationsGL.IsIsomorphicRep (repOfIrreducible σ) (π.loc w) := by
  obtain ⟨hsph, T, hT0, hTe, hTc⟩ := h
  obtain ⟨y0, hy0⟩ : ∃ y0, T y0 ≠ 0 := by
    by_contra c; push Not at c; exact hT0 (LinearMap.ext c)
  obtain ⟨hc, hs⟩ := hTc y0 hy0
  obtain ⟨π', -, hL'⟩ := RamanujanSelberg.down K ⟨n, hn, T y0, hc⟩
  let S : Subgroup (GL (Fin n) (w.adicCompletion K)) :=
    { carrier := {k | ∀ g, T y0 (g * RamanujanSelberg.finitePlaceEmbedding w k) = T y0 g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        have := ha (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
        rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
        exact this.symm }
  let Sb : Subgroup (GL (Fin n) (w.adicCompletion K)) :=
    { carrier := {k | σ.π k y0 = y0}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq] at ha hb ⊢
        rw [map_mul, Module.End.mul_apply, hb, ha]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq] at ha ⊢
        calc σ.π a⁻¹ y0 = σ.π a⁻¹ (σ.π a y0) := by rw [ha]
          _ = y0 := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have hle : Sb ≤ S := fun k hk g => by
    have e1 : σ.π k y0 = y0 := hk
    show T y0 (g * RamanujanSelberg.finitePlaceEmbedding w k) = T y0 g
    rw [← hTe, e1]
  obtain ⟨y, hy, hA⟩ := hL'.1 w (Subgroup.isOpen_mono hle (σ.smooth y0))
  obtain ⟨E, hE⟩ := RegularReciprocity.WeilDeligneComparison₂.schur σ.π (π'.loc w).π (irred σ) (RamanujanSelberg.satakeLocalComponentProperties_holds K n π' w).1.2 y0 y hy fun ι _ c g hz =>
    hA ι c g fun x => by
      have := congrArg (fun z => T z x) hz
      simpa [map_sum, Finset.sum_apply, hTe] using this
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π' u = RamanujanSelberg.satR π u := by
    filter_upwards [hsph, hs] with u ha h1
    obtain ⟨a, ha⟩ := ha
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n _ π' u hL').1 a (h1 a ha)).2, ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n φ π u hL).1 a ha).2]
  obtain ⟨E', hE'⟩ := (RamanujanSelberg.strongMultiplicityOneSatake_holds K n π' π hn hsat w).1
  refine ⟨E.trans E', fun g a => ?_⟩
  show E' (E (σ.π g a)) = _
  rw [hE, hE']
  rfl

theorem line_of (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) {y : σ.V} (h0 : y ≠ 0)
    (h : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), σ.π u y = y) : Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ (RamanujanSelberg.KO w n)) = 1 := by
  rw [(RamanujanSelberg.hkL K n w).1]
  refine finrank_eq_one (⟨y, (mem_fix σ _ y).2 h⟩ : ArtinGalois.CohomologicalHeckeSystems.Fix σ (SymplecticTransfer.IntegralGLSubgroup w (Fin n))) (fun e => h0 (congrArg Subtype.val e)) ?_
  intro x
  obtain ⟨c, hc⟩ := sph_line σ y x.1 h0 h ((mem_fix σ _ x.1).1 x.2)
  exact ⟨c, Subtype.ext hc.symm⟩

theorem line_link {φ : RamanujanSelberg.G K n → ℂ} (hn : 0 < n) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hl : ArtinGalois.Aut.Loc w φ σ)
    {π : AutomorphicRepresentationsGL.Cusp K (Fin n)} (hL : RamanujanSelberg.Link φ π) {a : Multiset ℂ} (ha : RamanujanSelberg.Sat w φ a) :
    Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ (RamanujanSelberg.KO w n)) = 1 := by
  obtain ⟨E, hE⟩ := loc_link hn hl hL
  obtain ⟨z, hz, hfix⟩ := ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds K n φ π w hL).1 a ha).1
  refine line_of σ (y := E.symm z) (fun e => hz (E.symm.injective (e.trans (map_zero E.symm).symm))) fun u hu => ?_
  apply E.injective
  exact (hE u (E.symm z)).trans (by rw [E.apply_symm_apply]; exact hfix u hu)

theorem line_zero (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) 0) (U : Subgroup (GL (Fin 0) (w.adicCompletion K))) :
    Module.finrank ℂ (ArtinGalois.CohomologicalHeckeSystems.Fix σ U) = 1 := by
  have hg : ∀ (g : GL (Fin 0) (w.adicCompletion K)) (v : σ.V), σ.π g v = v := fun g v => by
    rw [show g = 1 from Units.ext (Subsingleton.elim _ _)]
    simp
  have := (irred σ).1
  obtain ⟨y, hy⟩ := exists_ne (0 : σ.V)
  have hs : Submodule.span ℂ {y} = ⊤ :=
    ((irred σ).2 _ fun g ξ hξ => by rw [hg g ξ]; exact hξ).resolve_left fun e =>
      hy (by simpa using e)
  refine finrank_eq_one (⟨y, (mem_fix σ U y).2 fun g _ => hg g y⟩ : ArtinGalois.CohomologicalHeckeSystems.Fix σ U) (fun e => hy (congrArg Subtype.val e)) ?_
  intro x
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hs ▸ Submodule.mem_top : x.1 ∈ Submodule.span ℂ {y})
  exact ⟨c, Subtype.ext hc⟩

end ArtinGaloisProofs.FlathLocalFixedLines

theorem ArtinGalois.CuspidalCohomologyInputs.flathOpenLevel_holds : ArtinGalois.CuspidalCohomologyInputs.FlathOpenLevel := by
  unfold ArtinGalois.CuspidalCohomologyInputs.FlathOpenLevel ArtinGalois.CuspidalCohomologyInputs.FlathFactorisationOpenLevel
  intro K _ _ n φ Uw σw hc hsph hloc hopen hKO
  refine ⟨?_, fun w => ArtinGaloisProofs.FlathLocalFixedLines.fd_fix (σw w) (Uw w) (hopen w)⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact Eventually.of_forall fun w => ArtinGaloisProofs.FlathLocalFixedLines.line_zero (σw w) (Uw w)
  · obtain ⟨π, -, hL⟩ := RamanujanSelberg.down K ⟨n, hn, φ, hc⟩
    filter_upwards [hsph, hKO] with w ha hw
    obtain ⟨a, ha⟩ := ha
    rw [hw]
    exact ArtinGaloisProofs.FlathLocalFixedLines.line_link hn (hloc w) hL ha
