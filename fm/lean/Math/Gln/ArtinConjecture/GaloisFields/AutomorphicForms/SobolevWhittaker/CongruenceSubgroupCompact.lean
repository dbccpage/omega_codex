import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.VolumeReduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SobolevWhittaker.ComplexCoordinates
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField Matrix MeasureTheory IsDedekindDomain
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSobolevBound
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

abbrev eG : RamanujanSelberg.G k r ≃ₜ* RamanujanSelberg.GK k r := RamanujanSelberg.AdelicModelIsomorphism.e

theorem heG : RamanujanSelberg.IsAdelicModelComparison (eG (k := k) (r := r)) := RamanujanSelberg.AdelicModelIsomorphism.isAdelicModelComparison_productModelEquiv

theorem eG_snd_eq_map_snd (g : RamanujanSelberg.G k r) : (eG g).2 = GeneralLinearGroup.map (RingHom.snd _ _) g := (heG g).2.2

theorem eG_complexPlace_apply (g : RamanujanSelberg.G k r) (w : AutomorphicRepresentationsGL.CP k) (i j : Fin r) :
    ((eG g).1.2 w).val i j = ringEquivComplexOfIsComplex w.2 ((g.val i j).1 w.1) := by
  rw [(heG g).2.1 w]; rfl

theorem eG_fst_eq_one_of_infinitePart_eq_one (u : RamanujanSelberg.G k r) (h1 : ∀ i j, (u.val i j).1 = if i = j then 1 else 0) : (eG u).1 = 1 := by
  refine Prod.ext (Subsingleton.elim _ _) (funext fun w => Units.ext (Matrix.ext fun i j => ?_))
  rw [eG_complexPlace_apply, h1]
  show _ = (1 : Matrix (Fin r) (Fin r) ℂ) i j
  rw [Matrix.one_apply]
  split_ifs
  · exact map_one _
  · exact map_zero _

theorem entry_fst_eq_one_of_infinitePart_eq_one (u : RamanujanSelberg.G k r) (h : (eG u).1 = 1) (i j : Fin r) : (u.val i j).1 = if i = j then 1 else 0 := by
  funext w
  have e2 : ∀ x : (AutomorphicRepresentationsGL.RP k → GL (Fin r) ℝ) × (AutomorphicRepresentationsGL.CP k → GL (Fin r) ℂ), x = 1 → ∀ w',
      (x.2 w').val i j = if i = j then 1 else 0 := by
    rintro _ rfl w'
    show (1 : Matrix (Fin r) (Fin r) ℂ) i j = _
    rw [Matrix.one_apply]
  have hw := e2 (eG u).1 h ⟨w, IsTotallyComplex.isComplex w⟩
  rw [eG_complexPlace_apply] at hw
  apply (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).injective
  refine hw.trans ?_
  split_ifs
  · exact (map_one _).symm
  · exact (map_zero _).symm

theorem cpt_eq (u : RamanujanSelberg.G k r) (v : RamanujanSelberg.Pl k) : cpt v u = AutomorphicRepresentationsGL.Loc.cp v (eG u).2 := by
  rw [eG_snd_eq_map_snd]; rfl

theorem cpt_cont (v : RamanujanSelberg.Pl k) : Continuous (cpt (k := k) (N := r) v) := by
  have : ((cpt (k := k) (N := r) v) : RamanujanSelberg.G k r → _) = fun u => AutomorphicRepresentationsGL.Loc.cp v (eG u).2 := funext fun u => cpt_eq u v
  rw [this]
  exact (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).comp (continuous_snd.comp eG.continuous)

theorem v_int_sub (v : RamanujanSelberg.Pl k) (u : RamanujanSelberg.G k r) (h : cpt v u ∈ RamanujanSelberg.KO v r) (i j : Fin r) :
    Valued.v (((cpt v u).val - 1) i j) ≤ 1 := by
  obtain ⟨g, hg⟩ := h
  rw [← hg]
  have e1 : ((GeneralLinearGroup.map (v.adicCompletionIntegers k).subtype g).val - 1) i j =
      ((g.val i j - (1 : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers k)) i j : v.adicCompletionIntegers k) :
        v.adicCompletion k) := by
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp <;> rfl
  rw [e1]
  exact (g.val i j - (1 : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers k)) i j).2

theorem mem_KL_one (u : RamanujanSelberg.G k r) : u ∈ LevelCongruenceSet (k := k) (r := r) 1 ↔ (eG u).1 = 1 ∧ (eG u).2 ∈ AutomorphicRepresentationsGL.Loc.Kf k (Fin r) := by
  constructor
  · intro h
    refine ⟨eG_fst_eq_one_of_infinitePart_eq_one u h.1, AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun v => ?_⟩
    rw [← cpt_eq, ← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
    exact (h.2 v).1
  · rintro ⟨h1, h2⟩
    refine ⟨entry_fst_eq_one_of_infinitePart_eq_one u h1, fun v => ?_⟩
    have hv : cpt v u ∈ RamanujanSelberg.KO v r := by
      rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL, cpt_eq]; exact AutomorphicRepresentationsGL.Loc.mem_Kf.1 h2 v
    refine ⟨hv, fun i j => (v_int_sub v u hv i j).trans ?_⟩
    simp

theorem congruenceSubgroup_one_compact_holds : LevelOneCongruenceCompact := by
  intro k _ _ _ r
  have hc : IsCompact ({p : RamanujanSelberg.GK k r | p.1 = 1 ∧ p.2 ∈ AutomorphicRepresentationsGL.Loc.Kf k (Fin r)}) := by
    have : {p : RamanujanSelberg.GK k r | p.1 = 1 ∧ p.2 ∈ AutomorphicRepresentationsGL.Loc.Kf k (Fin r)} = {1} ×ˢ (AutomorphicRepresentationsGL.Loc.Kf k (Fin r) : Set _) := by
      ext p; simp
    rw [this]
    exact isCompact_singleton.prod AutomorphicRepresentationsGL.Loc.Kf_compact
  have : LevelCongruenceSet (k := k) (r := r) 1 = eG ⁻¹' {p : RamanujanSelberg.GK k r | p.1 = 1 ∧ p.2 ∈ AutomorphicRepresentationsGL.Loc.Kf k (Fin r)} := by
    ext u; exact mem_KL_one u
  rw [this]
  exact eG.toHomeomorph.isCompact_preimage.2 hc

theorem closed_le (v : RamanujanSelberg.Pl k) (c : v.adicCompletion k) (hc : Valued.v c ≠ 0) :
    IsClosed {x : v.adicCompletion k | Valued.v x ≤ Valued.v c} := by
  have : {x : v.adicCompletion k | Valued.v x ≤ Valued.v c} =
      (fun x => x * c⁻¹) ⁻¹' ((Valued.v : Valuation (v.adicCompletion k) _).integer : Set _) := by
    ext x
    show Valued.v x ≤ Valued.v c ↔ Valued.v (x * c⁻¹) ≤ 1
    rw [map_mul, map_inv₀, mul_inv_le_iff₀ (zero_lt_iff.2 hc), one_mul]
  rw [this]
  exact (Valued.isClosed_integer (R := v.adicCompletion k)).preimage (continuous_id.mul continuous_const)

theorem KL_closed (L : ℕ) (hL : 0 < L) : IsClosed (LevelCongruenceSet (k := k) (r := r) L) := by
  haveI : T2Space (InfiniteAdeleRing k) := inferInstanceAs (T2Space ((v : InfinitePlace k) → v.Completion))
  have h1 : IsClosed {u : RamanujanSelberg.G k r | ∀ i j, (u.val i j).1 = if i = j then 1 else 0} := by
    rw [show {u : RamanujanSelberg.G k r | ∀ i j, (u.val i j).1 = if i = j then 1 else 0} =
        ⋂ i, ⋂ j, {u : RamanujanSelberg.G k r | (u.val i j).1 = if i = j then 1 else 0} by
      ext; simp only [Set.mem_setOf_eq, Set.mem_iInter]]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq (continuous_fst.comp (SymplecticTransfer.gl_entry_cont i j)) continuous_const
  have h2 : ∀ v : RamanujanSelberg.Pl k, IsClosed {u : RamanujanSelberg.G k r | cpt v u ∈ RamanujanSelberg.KO v r ∧
      ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)} := by
    intro v
    refine IsClosed.inter ?_ ?_
    · rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]
      exact SymplecticTransfer.integralGLSubgroup_compact.isClosed.preimage (cpt_cont v)
    · show IsClosed {u : RamanujanSelberg.G k r | ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)}
      rw [show {u : RamanujanSelberg.G k r | ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)} =
          ⋂ i, ⋂ j, {u : RamanujanSelberg.G k r | Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)} by
        ext; simp only [Set.mem_setOf_eq, Set.mem_iInter]]
      refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      have hne : Valued.v ((L : ℕ) : v.adicCompletion k) ≠ 0 := by
        rw [ne_eq, map_eq_zero]; exact_mod_cast hL.ne'
      exact (closed_le v _ hne).preimage
        (((SymplecticTransfer.gl_entry_cont i j).comp (cpt_cont v)).sub continuous_const)
  have : LevelCongruenceSet (k := k) (r := r) L = {u : RamanujanSelberg.G k r | ∀ i j, (u.val i j).1 = if i = j then 1 else 0} ∩
      ⋂ v : RamanujanSelberg.Pl k, {u : RamanujanSelberg.G k r | cpt v u ∈ RamanujanSelberg.KO v r ∧
        ∀ i j, Valued.v (((cpt v u).val - 1) i j) ≤ Valued.v ((L : ℕ) : v.adicCompletion k)} := by
    ext u
    exact ⟨fun h => ⟨h.1, Set.mem_iInter.2 h.2⟩, fun h => ⟨h.1, Set.mem_iInter.1 h.2⟩⟩
  rw [this]
  exact h1.inter (isClosed_iInter h2)

theorem KL_cpt (L : ℕ) (hL : 0 < L) : IsCompact (LevelCongruenceSet (k := k) (r := r) L) :=
  (congruenceSubgroup_one_compact_holds k r).of_isClosed_subset (KL_closed L hL) fun _ hu => KL_one hu

end ArtinGaloisProofs.WhittakerSobolevBound
