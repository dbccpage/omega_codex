import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.SpectralStatements
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.InfinitePlaces
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.Places
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.FundamentalLemmaUnits
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.TotallyRealCorrespondence
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL RP CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.CMPlaceCorrespondence
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.Loct SimpleTraceFormula.Loct
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {σ : L ≃ₐ[F] L} {m n : ℕ}
  {T N : Finset (Pl F)} {wI : RP F ≃ CP L} (b : CMBaseChangeDatum σ m n T N wI)
theorem exists_isExt_split_place (u : T) (k) : ∃ ι : Fv F u.1 →+* Fv L (b.wT u k), IsExt ι := ⟨_, (b.ιT_ext u k).1⟩
theorem extN (u : N) : ∃ ι : Fv F u.1 →+* Fv L (b.w u), IsExt ι := ⟨_, b.le_ext u⟩
theorem mem_SL (l1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι) (x : Pl L) :
    x ∈ Set.range (cmPlacesAbove b) ↔ x ∈ b.SL := by
  constructor
  · rintro ⟨⟨k, u⟩ | u, rfl⟩
    · exact (b.SL_iff u.1 _ _ (b.ιT_ext u k).1).2 (Finset.mem_union_left _ u.2)
    · exact (b.SL_iff u.1 _ _ (b.le_ext u)).2 (Finset.mem_union_right _ u.2)
  · intro h
    obtain ⟨u, ι, hι⟩ := l1 x
    rcases Finset.mem_union.1 ((b.SL_iff u x ι hι).1 h) with hT | hN
    · obtain ⟨k, hk, -⟩ := b.wT_all ⟨u, hT⟩ x ι hι
      exact ⟨.inl (k, ⟨u, hT⟩), hk.symm⟩
    · exact ⟨.inr ⟨u, hN⟩, (b.w_uniq ⟨u, hN⟩ x ι hι).symm⟩
theorem localTwist_eq_component_galoisConj (u : N) (g : GLv (Fin n) (b.w u)) :
    (b.le u).θ n g = cp (b.w u) (AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL (b.w u) g)).2 := by
  have h := congrArg (fun z => z.1.2 u) (b.cj (finitePlaceEmbeddingGL (b.w u) g))
  simp only at h
  rw [b.L_N, b.L_N, Glob.cp_jF_self₂] at h
  exact h.symm
variable (l2 : ∀ (x : Pl L) (u u' : Pl F) (ι : Fv F u →+* Fv L x) (ι' : Fv F u' →+* Fv L x), IsExt ι → IsExt ι' → u = u')
  (dj : ∀ u, u ∈ T → u ∉ N)
include l2 dj
theorem extPlaces_injective : Function.Injective (cmPlacesAbove b) := by
  rintro (⟨k, u⟩ | u) (⟨k', u'⟩ | u') e
  · have e' : b.wT u k = b.wT u' k' := e
    have h1 : ∃ ι : Fv F u.1 →+* Fv L (b.wT u' k'), IsExt ι := e' ▸ exists_isExt_split_place b u k
    obtain ⟨ι, hι⟩ := h1
    obtain ⟨ι', hι'⟩ := exists_isExt_split_place b u' k'
    have hu : u = u' := Subtype.ext (l2 _ _ _ ι ι' hι hι')
    subst hu
    have hk : k = k' := (b.wT_all u (b.wT u k) _ (b.ιT_ext u k).1).unique rfl e'
    rw [hk]
  · have e' : b.wT u k = b.w u' := e
    have h1 : ∃ ι : Fv F u.1 →+* Fv L (b.w u'), IsExt ι := e' ▸ exists_isExt_split_place b u k
    obtain ⟨ι, hι⟩ := h1
    obtain ⟨ι', hι'⟩ := extN b u'
    exact absurd ((l2 _ _ _ ι ι' hι hι') ▸ u'.2) (dj _ u.2)
  · have e' : b.w u = b.wT u' k' := e
    have h1 : ∃ ι : Fv F u.1 →+* Fv L (b.wT u' k'), IsExt ι := e' ▸ extN b u
    obtain ⟨ι, hι⟩ := h1
    obtain ⟨ι', hι'⟩ := exists_isExt_split_place b u' k'
    exact absurd ((l2 _ _ _ ι ι' hι hι').symm ▸ u.2) (dj _ u'.2)
  · have e' : b.w u = b.w u' := e
    have h1 : ∃ ι : Fv F u.1 →+* Fv L (b.w u'), IsExt ι := e' ▸ extN b u
    obtain ⟨ι, hι⟩ := h1
    obtain ⟨ι', hι'⟩ := extN b u'
    have hu : u = u' := Subtype.ext (l2 _ _ _ ι ι' hι hι')
    rw [hu]
variable (l1 : ∀ x : Pl L, ∃ (u : Pl F) (ι : Fv F u →+* Fv L x), IsExt ι)
include l1
theorem extSplitting_localEmbedding (u : N) (g : GLv (Fin n) (b.w u)) : b.eL (finitePlaceEmbeddingGL (b.w u) g) = ((1, Pi.mulSingle u g), (1, 1)) := by
  have hy : b.eL (b.eL.symm ((1, Pi.mulSingle u g), (1, 1))) = ((1, Pi.mulSingle u g), (1, 1)) := b.eL.apply_symm_apply _
  set y := b.eL.symm ((1, Pi.mulSingle u g), (1, 1))
  suffices h : finitePlaceEmbeddingGL (b.w u) g = y by rw [h, hy]
  have hw := extPlaces_injective b l2 dj
  refine Prod.ext ?_ ((soft L n).ext _ _ fun z => ?_)
  · rw [← b.L_inf y, hy]
    exact AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst _ _
  · by_cases hz : z ∈ b.SL
    · obtain ⟨i, rfl⟩ := (mem_SL b l1 z).2 hz
      rcases i with ⟨k, u'⟩ | u'
      · change cp (b.wT u' k) _ = cp (b.wT u' k) _
        have ne : b.wT u' k ≠ b.w u := fun e => by
          have := hw (a₁ := .inl (k, u')) (a₂ := .inr u) e
          cases this
        rw [b.L_T y, hy, Glob.cp_jF_of_ne ne]
        simp
      · change cp (b.w u') _ = cp (b.w u') _
        rw [← b.L_N y, hy]
        by_cases h : u' = u
        · subst h
          rw [Glob.cp_jF_self₂]
          simp
        · have ne : b.w u' ≠ b.w u := fun e => h (by
            have := hw (a₁ := .inr u') (a₂ := .inr u) e
            cases this; rfl)
          rw [Glob.cp_jF_of_ne ne]
          simp [Pi.mulSingle_eq_of_ne h]
    · have ne : z ≠ b.w u := fun e => hz ((mem_SL b l1 z).1 ⟨.inr u, e.symm⟩)
      rw [← b.L_S y z hz, hy, Glob.cp_jF_of_ne ne]
      simp
theorem galoisConj_localEmbedding (u : N) (g : GLv (Fin n) (b.w u)) :
    AutomorphicRepresentationsGL.cjE σ.toRingEquiv (finitePlaceEmbeddingGL (b.w u) g) = finitePlaceEmbeddingGL (b.w u) ((b.le u).θ n g) := by
  apply b.eL.injective
  rw [b.cj, extSplitting_localEmbedding b l2 dj l1, extSplitting_localEmbedding b l2 dj l1]
  refine Prod.ext (Prod.ext rfl (funext fun u' => ?_)) (Prod.ext (map_one _) ?_)
  · by_cases h : u' = u
    · subst h
      simp
    · simp [Pi.mulSingle_eq_of_ne h]
  · change θR L n (finitePlaceEmbeddingGL (b.w u) g).1 = 1
    rw [show (finitePlaceEmbeddingGL (b.w u) g).1 = 1 from AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst _ _, map_one]
end
end UnitaryWhittaker.R.CMPlaceCorrespondence
namespace UnitaryWhittaker.R
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.Loct SimpleTraceFormula.Loct UnitaryWhittaker.R.CMPlaceCorrespondence
theorem dict : CMPlaceDictionary := by
  intro F L _ _ _ _ _ _ _ _ σ m n wI hm hf ho hn hW c sF s I hc hI T N b ok
  obtain ⟨l1, l2, -, -, l5, -⟩ := UnitaryWhittaker.R.lf F L σ m n wI hm hf ho hn hW
  have dj : ∀ u, u ∈ T → u ∉ N := fun u a c => ok.2.1 u c (ok.1 u a)
  refine ⟨extPlaces_injective b l2 dj, mem_SL b l1, localTwist_eq_component_galoisConj b, fun u hU h hl hb => ?_⟩
  have hq : SymplecticTransfer.qv (b.w u) = SymplecticTransfer.qv u.1 ^ (m + 1) := by
    have := l5 (b.w u) u.1 (b.le u).ι (b.le_ext u) hU
    rwa [if_neg (ok.2.1 u.1 u.2)] at this
  have e1 := (Elem_holds F L u.1 (b.w u) (m + 1) (b.le u) n (mv n _) (mv n _) hn (Nat.succ_pos _) inferInstance inferInstance hq).1
  let Θ := Th n (b.le u).s (b.le u).ns
  have hh : ∀ x, h (Θ x) = h x := fun x => by
    have := e1 x
    by_cases hc : ∃ a ∈ AutomorphicRepresentationsGL.Iw (b.w u) n, ∃ c ∈ AutomorphicRepresentationsGL.Iw (b.w u) n, (b.le u).θ n x = a * x * c
    · obtain ⟨a, ha, c, hc', e⟩ := hc
      change h ((b.le u).θ n x) = h x
      rw [e, (hb c hc' _).2, (hb a ha _).1]
    · simp [doubleCosetIndicator₄, hc] at this
  have hμ : (mv n (b.w u)).map Θ = mv n (b.w u) := by
    refine map_eq Θ _ (K := (SymplecticTransfer.IntegralGLSubgroup (b.w u) (Fin n) : Set _)) SymplecticTransfer.integralGLSubgroup_compact SymplecticTransfer.integralGLSubgroup_open ⟨1, Subgroup.one_mem _⟩ ?_
    have e := map_integralGLSubgroup_of_isometry (n := n) (b.le u).s (b.le u).ns
    ext x
    change Θ x ∈ SymplecticTransfer.IntegralGLSubgroup (b.w u) (Fin n) ↔ x ∈ SymplecticTransfer.IntegralGLSubgroup (b.w u) (Fin n)
    conv_lhs => rw [← e]
    exact ⟨fun ⟨y, h, e⟩ => Θ.injective e ▸ h, fun h => ⟨x, h, rfl⟩⟩
  exact op_comm s.π (finitePlaceEmbeddingGL (b.w u)) (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding _) _ Θ hμ h hh I fun g v => by
    have := hI.int (finitePlaceEmbeddingGL (b.w u) g) v
    rw [galoisConj_localEmbedding b l2 dj l1] at this
    exact this
end UnitaryWhittaker.R
end
end
section
namespace UnitaryWhittaker.R
theorem baseChange_places_dictionary_cm : ExistsInfinitePlaceMatching ∧ LF ∧ CMUnitFundamentalLemma ∧ CMPlaceDictionary ∧ QuadraticCharacterProperties := ⟨existsInfinitePlaceMatching_holds, lf, unit, dict, eta⟩
end UnitaryWhittaker.R
end
