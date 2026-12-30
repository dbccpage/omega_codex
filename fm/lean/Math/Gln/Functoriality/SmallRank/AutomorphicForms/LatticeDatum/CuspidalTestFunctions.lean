import Gln.Functoriality.SmallRank.AutomorphicForms.LatticeDatum.Existence
import Gln.Functoriality.SmallRank.TraceFormula.MatrixLatticeDatum.CuspidalTestFunctions
import Gln.Functoriality.SmallRank.PadicGroups.Characters.ConvolutionOperators
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (GA Cusp)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.MatrixAlgebraLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (w : Pl E)
def finiteAdelicPlaceInclusion : AutomorphicComparison.GLv (Fin (n + 1)) w →* SimpleTraceFormula.GF E (n + 1) := (MonoidHom.snd _ _).comp (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w)
theorem cp_iw_self (g : AutomorphicComparison.GLv (Fin (n + 1)) w) : SimpleTraceFormula.cp w (finiteAdelicPlaceInclusion w g) = g := AutomorphicRepresentationsGL.Loc.cp_jF_snd w g
theorem cp_iw_eq_one_of_ne {u : Pl E} (h : u ≠ w) (g : AutomorphicComparison.GLv (Fin (n + 1)) w) : SimpleTraceFormula.cp u (finiteAdelicPlaceInclusion w g) = 1 := AutomorphicRepresentationsGL.Loc.localComponent_finiteEmbedding_of_ne₂ h g
theorem inc_eq (g : AutomorphicComparison.GLv (Fin (n + 1)) w) : UnitaryTraceFormula.inc w g = finiteAdelicPlaceInclusion w g := by
  have h : ∃ x : SimpleTraceFormula.GF E (n + 1), SimpleTraceFormula.cp w x = g ∧ ∀ u, u ≠ w → SimpleTraceFormula.cp u x = 1 := ⟨finiteAdelicPlaceInclusion w g, cp_iw_self w g, fun u h => cp_iw_eq_one_of_ne w h g⟩
  have s := Classical.epsilon_spec h
  refine AutomorphicRepresentationsGL.Loc.gl_ext fun u => ?_
  by_cases e : u = w
  · subst e; exact s.1.trans (cp_iw_self u g).symm
  · exact (s.2 u e).trans (cp_iw_eq_one_of_ne w e g).symm
def eraseComponent (x : SimpleTraceFormula.GF E (n + 1)) : SimpleTraceFormula.GF E (n + 1) := x * (finiteAdelicPlaceInclusion w (SimpleTraceFormula.cp w x))⁻¹
theorem cp_eraseComponent_self (x : SimpleTraceFormula.GF E (n + 1)) : SimpleTraceFormula.cp w (eraseComponent w x) = 1 := by
  rw [eraseComponent, map_mul, map_inv, cp_iw_self, mul_inv_cancel]
theorem cp_eraseComponent_of_ne (x : SimpleTraceFormula.GF E (n + 1)) {u : Pl E} (h : u ≠ w) : SimpleTraceFormula.cp u (eraseComponent w x) = SimpleTraceFormula.cp u x := by
  rw [eraseComponent, map_mul, map_inv, cp_iw_eq_one_of_ne w h, inv_one, mul_one]
theorem eraseComponent_congr {x y : SimpleTraceFormula.GF E (n + 1)} (h : ∀ u, u ≠ w → SimpleTraceFormula.cp u x = SimpleTraceFormula.cp u y) : eraseComponent w x = eraseComponent w y :=
  AutomorphicRepresentationsGL.Loc.gl_ext fun u => by
    by_cases e : u = w
    · subst e; exact (cp_eraseComponent_self u x).trans (cp_eraseComponent_self u y).symm
    · exact (cp_eraseComponent_of_ne w x e).trans ((h u e).trans (cp_eraseComponent_of_ne w y e).symm)
theorem eraseComponent_eraseComponent (x : SimpleTraceFormula.GF E (n + 1)) : eraseComponent w (eraseComponent w x) = eraseComponent w x := eraseComponent_congr w fun u e => cp_eraseComponent_of_ne w x e
theorem eraseComponent_mul_iw (x : SimpleTraceFormula.GF E (n + 1)) : eraseComponent w x * finiteAdelicPlaceInclusion w (SimpleTraceFormula.cp w x) = x := by
  rw [eraseComponent, inv_mul_cancel_right]
theorem continuous_placeInclusion : Continuous (finiteAdelicPlaceInclusion (n := n) w) := continuous_snd.comp (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding w)
theorem continuous_eraseComponent (hc : Continuous (SimpleTraceFormula.cp (n := n + 1) w)) : Continuous (eraseComponent (n := n) w) :=
  continuous_id.mul (((continuous_placeInclusion w).comp hc).inv)
def hw : SimpleTraceFormula.GF E (n + 1) →* SimpleTraceFormula.GF E (n + 1) := (finiteAdelicPlaceInclusion w).comp (SimpleTraceFormula.cp w)
theorem eraseComponent_mem {J : Subgroup (SimpleTraceFormula.GF E (n + 1))} {j : SimpleTraceFormula.GF E (n + 1)} (h : j ∈ J ⊓ J.comap (hw w)) : eraseComponent w j ∈ J :=
  mul_mem h.1 (inv_mem h.2)
variable (φ : SimpleTraceFormula.GF E (n + 1) → ℂ)
def fl (x : SimpleTraceFormula.GF E (n + 1)) (t : AutomorphicComparison.GLv (Fin (n + 1)) w) : ℂ := φ (eraseComponent w x * finiteAdelicPlaceInclusion w t)
theorem localSlice_eraseComponent (x : SimpleTraceFormula.GF E (n + 1)) : fl w φ (eraseComponent w x) = fl w φ x := by
  unfold fl; rw [eraseComponent_eraseComponent]
theorem eq_localSlice_component (x : SimpleTraceFormula.GF E (n + 1)) : φ x = fl w φ x (SimpleTraceFormula.cp w x) := by
  unfold fl; rw [eraseComponent_mul_iw]
theorem localSlice_mul_of_mem {J : Subgroup (SimpleTraceFormula.GF E (n + 1))} (hJ : ∀ k ∈ J, ∀ x, φ (x * k) = φ x) (x : SimpleTraceFormula.GF E (n + 1)) {j : SimpleTraceFormula.GF E (n + 1)}
    (hj : j ∈ J ⊓ J.comap (hw w)) : fl w φ (x * j) = fl w φ x := by
  funext t
  unfold fl
  have e : eraseComponent w (x * j) * finiteAdelicPlaceInclusion w t = eraseComponent w x * finiteAdelicPlaceInclusion w t * eraseComponent w j := AutomorphicRepresentationsGL.Loc.gl_ext fun u => by
    show SimpleTraceFormula.cp u _ = SimpleTraceFormula.cp u _
    by_cases h : u = w
    · subst h; simp only [map_mul, cp_eraseComponent_self, one_mul, mul_one]
    · simp only [map_mul, cp_eraseComponent_of_ne _ _ h, cp_iw_eq_one_of_ne _ h, mul_one]
  rw [e]
  exact hJ _ (eraseComponent_mem w hj) _
theorem localSlice_mul_placeInclusion (y : SimpleTraceFormula.GF E (n + 1)) (s : AutomorphicComparison.GLv (Fin (n + 1)) w) : fl w φ (y * finiteAdelicPlaceInclusion w s) = fl w φ y := by
  unfold fl
  rw [eraseComponent_congr w (y := y) fun u e => by rw [map_mul, cp_iw_eq_one_of_ne w e, mul_one]]
theorem finite_localSlice (hc : Continuous (SimpleTraceFormula.cp (n := n + 1) w)) (hφ : IsLocallyConstantCompactSupport₂ φ) {J : Subgroup (SimpleTraceFormula.GF E (n + 1))}
    (hJo : IsOpen (J ⊓ J.comap (hw w) : Set (SimpleTraceFormula.GF E (n + 1)))) (hJ : ∀ k ∈ J, ∀ x, φ (x * k) = φ x) :
    (Set.range (fl w φ)).Finite := by
  have R : IsCompact (eraseComponent w '' tsupport φ) := hφ.2.isCompact.image (continuous_eraseComponent w hc)
  obtain ⟨T, -, hT⟩ := R.elim_nhds_subcover (fun x => (fun y => x⁻¹ * y) ⁻¹' ((J ⊓ J.comap (hw w) : Subgroup _) : Set _))
    fun x _ => ((continuous_const.mul continuous_id).isOpen_preimage _ hJo).mem_nhds (by simp [one_mem])
  refine ((T.finite_toSet.image (fl w φ)).insert (fun _ => 0)).subset ?_
  rintro _ ⟨h, rfl⟩
  by_cases h0 : fl w φ h = fun _ => 0
  · exact Or.inl h0
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 h0
    have m : eraseComponent w h ∈ eraseComponent w '' tsupport φ := ⟨eraseComponent w h * finiteAdelicPlaceInclusion w t, subset_tsupport _ ht, by
      rw [← eraseComponent_eraseComponent w h]
      exact (eraseComponent_congr w fun u e => by rw [map_mul, cp_iw_eq_one_of_ne w e, mul_one]).trans (eraseComponent_eraseComponent w _)⟩
    obtain ⟨x, hx, hm⟩ := Set.mem_iUnion₂.1 (hT m)
    refine Or.inr ⟨x, hx, ?_⟩
    calc fl w φ x = fl w φ (x * (x⁻¹ * eraseComponent w h)) := (localSlice_mul_of_mem w φ hJ x hm).symm
      _ = fl w φ (eraseComponent w h) := by rw [mul_inv_cancel_left]
      _ = fl w φ h := localSlice_eraseComponent w φ h
end UnitaryTraceFormula.MatrixAlgebraLatticeDatum
end
end
section
open scoped NumberField Matrix Topology Classical
open NumberField MeasureTheory
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (GA Cusp)
open SimpleTraceFormula LocalHarmonicAnalysis UnitaryBaseChange UnitaryBaseChange.MatrixLatticeDatum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula
open MatrixAlgebraLatticeDatum
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem cuspFn_ten_of_cuspidal_at_place (d : LatticeDatumChoices E n) (a : (A0 E n).ArchimedeanGLProduct → ℂ) (ac : Continuous a) (as : HasCompactSupport a)
    (φ : SimpleTraceFormula.GF E (n + 1) → ℂ) (hφ : IsLocallyConstantCompactSupport₂ φ) (w : Pl E) (hcu : ∀ y z, SimpleTraceFormula.CuspLoc fun g => φ (y * UnitaryTraceFormula.inc w g * z)) :
    CuspFn d.g.𝒩 (d.g.tensorTestFunction₂ a (φ ∘ e0 E (n + 1))) := by
  have := d.lgF
  have := d.hS.lgA
  have := d.lgH
  have := d.hS.lgF
  have := d.hS.uhF Measure.haar inferInstance
  obtain ⟨J, hJo, -, hJ⟩ := (SimpleTraceFormula.operatorDatum (SimpleTraceFormula.GF E (n + 1)) Measure.haar d.hS.tdF).1 φ hφ
  have hc := d.hS.continuousLocalComponent w
  have hJo' : IsOpen ((J ⊓ J.comap (hw w) : Subgroup _) : Set (SimpleTraceFormula.GF E (n + 1))) :=
    hJo.inter (hJo.preimage ((continuous_placeInclusion w).comp hc))
  have hJr : ∀ k ∈ J, ∀ x, φ (x * k) = φ x := fun k hk x => (hJ k hk x).2
  have fin := finite_localSlice w φ hc hφ hJo' hJr
  let Iv : (AutomorphicComparison.GLv (Fin (n + 1)) w → ℂ) → SimpleTraceFormula.GF E (n + 1) → ℂ := fun f y => if fl w φ y = f then 1 else 0
  let S := fin.toFinset
  let T : (AutomorphicComparison.GLv (Fin (n + 1)) w → ℂ) → GA E (Fin (n + 1)) → ℂ := fun f x =>
    (a (eI (A0 E n) 1 x.1) * Iv f x.2) * f (SimpleTraceFormula.cp w x.2)
  have e : d.g.tensorTestFunction₂ a (φ ∘ e0 E (n + 1)) = fun x => ∑ f ∈ S, T f x := funext fun x => by
    show a (eI (A0 E n) 1 x.1) * φ (e0 E (n + 1) ((e0 E (n + 1)).symm x.2)) = _
    rw [ContinuousMulEquiv.apply_symm_apply, Finset.sum_eq_single (fl w φ x.2)]
    · rw [eq_localSlice_component w φ x.2]
      simp [T, Iv]
    · intro f _ hne
      simp [T, Iv, Ne.symm hne]
    · intro hn
      exact absurd (fin.mem_toFinset.2 ⟨_, rfl⟩) hn
  rw [e]
  refine UnitaryBaseChange.SmoothedCuspFormBound.cusp_sum d.hS.closed S T fun f hf => ?_
  let Bf : SimpleTraceFormula.GF E (n + 1) → ℂ := fun y => Iv f y * f (SimpleTraceFormula.cp w y)
  have Bf_eq : ∀ y, fl w φ y = f → Bf y = φ y := fun y h => by
    show Iv f y * f _ = _
    simp only [Iv, if_pos h, one_mul]
    rw [← h, ← eq_localSlice_component]
  have Bf_ne : ∀ y, ¬ fl w φ y = f → Bf y = 0 := fun y h => by
    show Iv f y * _ = 0
    simp [Iv, h]
  have Bf_r : ∀ k ∈ (J ⊓ J.comap (hw w) : Subgroup _), ∀ y, Bf (y * k) = Bf y := fun k hk y => by
    by_cases h : fl w φ y = f
    · rw [Bf_eq y h, Bf_eq _ ((localSlice_mul_of_mem w φ hJr y hk).trans h), hJr k hk.1 y]
    · rw [Bf_ne y h, Bf_ne _ (by rwa [localSlice_mul_of_mem w φ hJr y hk])]
  have lc : IsLocallyConstant Bf := UnitaryBaseChange.AdelicMatching.lc_of_right hJo' Bf_r
  have lcc : IsLocallyConstantCompactSupport₂ Bf := ⟨lc, UnitaryBaseChange.AdelicMatching.cpt_of_lc lc hφ.2.isCompact fun y hy => by
    by_cases h : fl w φ y = f
    · have hy' : Bf y ≠ 0 := hy
      rw [Bf_eq y h] at hy'
      exact subset_tsupport _ hy'
    · exact absurd (Bf_ne y h) hy⟩
  have eT : T f = (fun p : (A0 E n).ArchimedeanGLProduct × FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) => a p.1 * (Bf ∘ e0 E (n + 1)) p.2) ∘ eH E n :=
    funext fun x => by
      show (a (eI (A0 E n) 1 x.1) * Iv f x.2) * f (SimpleTraceFormula.cp w x.2) = a (eI (A0 E n) 1 x.1) *
        (Iv f (e0 E (n + 1) ((e0 E (n + 1)).symm x.2)) * f (SimpleTraceFormula.cp w (e0 E (n + 1) ((e0 E (n + 1)).symm x.2))))
      rw [ContinuousMulEquiv.apply_symm_apply, mul_assoc]
  have c1 : Continuous (T f) := by
    rw [eT]
    exact ((ac.comp continuous_fst).mul (lcc.1.continuous.comp ((e0 E (n + 1)).continuous.comp continuous_snd))).comp
      (eH E n).continuous
  have c2 : HasCompactSupport (T f) := by
    rw [eT]
    exact (UnitaryBaseChange.SmoothedCuspFormBound.tens_cpt as (lcc.2.comp_homeomorph (e0 E (n + 1)).toHomeomorph)).comp_homeomorph (eH E n).toHomeomorph
  refine ⟨c1, c2, ?_⟩
  obtain ⟨x0, rfl⟩ := fin.mem_toFinset.1 hf
  refine d.hS.cuspFn w (fun y => a (eI (A0 E n) 1 y.1) * Iv (fl w φ x0) y.2) _ (fun y s => ?_) ?_ c1 c2
  · have h1 : (y * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w s).1 = y.1 := by rw [Prod.fst_mul, AutomorphicRepresentationsGL.Loc.finiteEmbedding_fst, mul_one]
    rw [h1]
    congr 1
    show (if fl w φ (y.2 * finiteAdelicPlaceInclusion w s) = _ then (1 : ℂ) else 0) = if fl w φ y.2 = _ then 1 else 0
    rw [localSlice_mul_placeInclusion]
  · have := hcu (eraseComponent w x0) 1
    convert this using 1
    funext t
    simp only [fl, inc_eq, mul_one]
end UnitaryTraceFormula
end
end
