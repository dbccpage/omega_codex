import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryTransfer.Stabiliser
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.GaloisActionOnPlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.Assembly.TensorProduct.FromCohomology
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.CuspidalIsomorphismTransfer

theorem satake_conj_place_eq_map_inv {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} (hn : 0 < n) {Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)}
    (hu : Pi.Unitary) (hc : UnitaryBaseChange.IsConjugateSelfDual₂ Pi) (v : AutomorphicTensorProduct.Pl k) (hs : (Pi.loc v).Sph) (hs' : (Pi.loc (AutomorphicTensorProduct.cv v)).Sph) :
    AutomorphicTensorProduct.sat (Pi.loc (AutomorphicTensorProduct.cv v)) = (AutomorphicTensorProduct.sat (Pi.loc v)).map (·⁻¹) := by
  have h1 := (BaseChangeAndInduction.UnitarityOfLifts.spherical_and_satake_conj_below AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds Pi hn hu (IsCMField.complexConj k).toRingEquiv v hs).2
  have h2 := (BaseChangeAndInduction.UnitarityOfLifts.sat_dual AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds AutomorphicTensorProduct.TensorProductFromCohomology.exponent_finite_place_holds Pi hn hu (AutomorphicTensorProduct.cv v) hs').2
  have hc' : Pi.cj (IsCMField.complexConj k).toRingEquiv = Pi.dual := hc
  rw [hc'] at h1
  have h3 : AutomorphicTensorProduct.sat (Pi.dual.loc (AutomorphicTensorProduct.cv v)) = AutomorphicTensorProduct.sat (Pi.loc v) := h1
  rw [h3] at h2
  rw [h2, Multiset.map_map]
  simp

theorem eventually_satake_conj_place_inv {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} (hn : 0 < n) {Pi : AutomorphicRepresentationsGL.Cusp k (Fin n)}
    (hu : Pi.Unitary) (hc : UnitaryBaseChange.IsConjugateSelfDual₂ Pi) {φ : RamanujanSelberg.G k n → ℂ}
    (hsat : ∀ v : RamanujanSelberg.Pl k, (Pi.loc v).Sph → RamanujanSelberg.Sat v φ (AutomorphicTensorProduct.sat (Pi.loc v))) (Bad : Finset (RamanujanSelberg.Pl k))
    (hgood : ∀ v ∉ Bad, (Pi.loc v).Sph) :
    ∀ᶠ v in Filter.cofinite, ∃ a, RamanujanSelberg.Sat v φ a ∧ ∀ v', UnitaryTraceFormula.IsConjugatePlace v v' → RamanujanSelberg.Sat v' φ (a.map (·⁻¹)) := by
  have hfin : {v : RamanujanSelberg.Pl k | ¬ (v ∉ Bad ∧ AutomorphyLiftingStatement.conjPlace k v ∉ Bad)}.Finite := by
    refine (Bad ∪ Bad.image (AutomorphyLiftingStatement.conjPlace k)).finite_toSet.subset fun v hv => ?_
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hv
    rcases hv with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, AutomorphyLiftingStatement.cPl_cPl v⟩)
  filter_upwards [Filter.eventually_cofinite.2 hfin] with v hv
  refine ⟨AutomorphicTensorProduct.sat (Pi.loc v), hsat v (hgood v hv.1), fun v' hv' => ?_⟩
  have e : v' = AutomorphicTensorProduct.cv v := ArtinGaloisProofs.g1true.conjPl_eq hv'
  have hs' : (Pi.loc (AutomorphicTensorProduct.cv v)).Sph := by rw [← UnitarySimilitudeShimura.HeckePolynomialTransfer.cPl_eq]; exact hgood _ hv.2
  rw [e, ← satake_conj_place_eq_map_inv hn hu hc v (hgood v hv.1) hs']
  exact hsat _ hs'
theorem ball_open {k : Type} [Field k] [NumberField k] {w : RamanujanSelberg.Pl k} (c u : w.adicCompletion k) (hu : u ≠ 0) :
    IsOpen {x : w.adicCompletion k | ‖x - c‖ ≤ ‖u‖} := by
  have e : {x : w.adicCompletion k | ‖x - c‖ ≤ ‖u‖} = (fun x => (x - c) * u⁻¹) ⁻¹' (w.adicCompletionIntegers k) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, HeightOneSpectrum.mem_adicCompletionIntegers]
    rw [← Valued.toNormedField.norm_le_one_iff, norm_mul, norm_inv, ← div_eq_mul_inv,
      div_le_one (norm_pos_iff.2 hu)]
  rw [e]
  exact (AutomorphicRepresentationsGL.int_open w).preimage ((continuous_id.sub continuous_const).mul continuous_const)

theorem condLe_of (hSp : ArtinGalois.GL.SmoothEigenvectorAmongTranslates) {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] (f : RamanujanSelberg.Form k) {w : RamanujanSelberg.Pl k}
    (hs : ArtinGalois.Aut.Sph f.φ) (ho : IsOpen {x | ∀ g, f.φ (g * RamanujanSelberg.finitePlaceEmbedding w x) = f.φ g}) {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) f.n}
    (hL : ArtinGalois.Aut.Loc w f.φ σ) {e₀ : ℕ} (hC : ArtinGalois.GL.ConductorExponentLe e₀ (ArtinGalois.GL.localGeneralLinearRep σ)) : ArtinGalois.FieldTowers.CondLe e₀ w f := by
  obtain ⟨y, hy0, hy⟩ := hC
  let a : σ.V := y
  have ha0 : a ≠ 0 := hy0
  obtain ⟨ψ, hψ, h0, hoψ, heig⟩ := loc_vec hL ha0
  obtain ⟨hK, hKo, -, -⟩ := RamanujanSelberg.hkL k f.n w
  have hu0 : ((SymplecticTransfer.unif w : (w.adicCompletion k)ˣ) : w.adicCompletion k) ^ e₀ ≠ 0 := pow_ne_zero _ (Units.ne_zero _)
  let S : Set (GL (Fin f.n) (w.adicCompletion k)) := {g | g ∈ RamanujanSelberg.KO w f.n ∧ ∀ i j : Fin f.n, i.val + 1 = f.n →
    ‖g.val i j - if j = i then 1 else 0‖ ≤ ‖((SymplecticTransfer.unif w : (w.adicCompletion k)ˣ) : w.adicCompletion k) ^ e₀‖}
  have hSo : IsOpen S := by
    have e : S = (RamanujanSelberg.KO w f.n : Set (GL (Fin f.n) (w.adicCompletion k))) ∩ ⋂ i : Fin f.n, ⋂ j : Fin f.n,
        {g | i.val + 1 = f.n → ‖g.val i j - if j = i then 1 else 0‖ ≤
          ‖((SymplecticTransfer.unif w : (w.adicCompletion k)ˣ) : w.adicCompletion k) ^ e₀‖} := by
      ext g; simp [S]
    rw [e]
    refine hKo.inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
    by_cases h : i.val + 1 = f.n
    · simp only [h, forall_const]
      have hc : Continuous fun g : GL (Fin f.n) (w.adicCompletion k) => g.val i j :=
        Continuous.matrix_elem Units.continuous_val i j
      exact (ball_open (w := w) (if j = i then 1 else 0) _ hu0).preimage hc
    · simp only [h, false_implies, Set.ofPred_true]; exact isOpen_univ
  have h1S : (1 : GL (Fin f.n) (w.adicCompletion k)) ∈ S := by
    refine ⟨one_mem _, fun i j _ => ?_⟩
    have e : ((1 : GL (Fin f.n) (w.adicCompletion k)).val i j - if j = i then 1 else 0) = 0 := by
      rw [Units.val_one, Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, if_neg (Ne.symm h), sub_zero]
    rw [e, norm_zero]; exact norm_nonneg _
  have hSK : S ⊆ SymplecticTransfer.IntegralGLSubgroup w (Fin f.n) := fun g hg => hK ▸ hg.1
  obtain ⟨φ', hin, h0', hφ'⟩ := span_eig hSp f.pos f.cusp hs ho hψ h0 hoψ S hSo h1S hSK (fun x hx =>
    ⟨1, heig x 1 (by
      rw [one_smul]
      exact hy x (hSK hx) (fun i j hij => by rw [← norm_pow]; exact hx.2 i j hij))⟩)
  refine ⟨SymplecticTransfer.unif w, φ', UnitarySimilitudeShimura.HeckePolynomialTransfer.val_unif, hin, h0', fun g hg hc h => ?_⟩
  have hgS : g ∈ S := ⟨hg, fun i j hij => (DefiniteUnitaryGroup.norm_le_norm_iff_valuation_le _ _).2 (hc i j hij)⟩
  have := hφ' g hgS 1 (heig g 1 (by
    rw [one_smul]
    exact hy g (hSK hgS) (fun i j hij => by rw [← norm_pow]; exact hgS.2 i j hij))) h
  rw [this, one_mul]
end ArtinGaloisProofs.CuspidalIsomorphismTransfer
