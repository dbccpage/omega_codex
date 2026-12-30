import Gln.Functoriality.SmallRank.TraceFormula.QuadraticBaseChange.ArchimedeanStatements
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.InfinitePlaces
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.M.QuadraticCompatibleDecompositions
open SimpleTraceFormula.SpectralComparison SimpleTraceFormula.CompletionExtension₄ UnitaryWhittaker.R.CMCompatibleDecompositions UnitaryWhittaker.R.CMCompatibleDecompositions.CMPlaceData
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
namespace QuadraticPlaceData
variable (D : Dat F L) {n : ℕ}
section cm
variable [IsTotallyComplex L]
theorem eL_cjE (hSL : Soft L n) (x : AutomorphicRepresentationsGL.GA L (Fin n)) :
    eL D hSL (AutomorphicRepresentationsGL.cjE D.σ.toRingEquiv x) = ((fun k => (eL D hSL x).1.1 (k + 1),
      fun u => (leR D u).θ n ((eL D hSL x).1.2 u)), (θSf n D.σ (D.T ∪ D.N) (eL D hSL x).2.1, θM D.σ n x.1)) := by
  refine Prod.ext (Prod.ext (funext fun k => funext fun u => ?_) (funext fun u => ?_)) (Prod.ext ?_ rfl)
  · exact Units.ext (Matrix.ext fun i j => splitCompletionEquiv_conj D.σ D.ho (D.hT u.1 u.2) k (x.2.val i j))
  · exact Units.ext (Matrix.ext fun i j => localEquiv_eval_nonsplitExtension D.σ D.hp D.hd D.ho (D.hN u.1 u.2) (dn_w0 u.1) (x.2.val i j))
  · refine Subtype.ext (hSL.ext _ _ fun y => ?_)
    change cp y ((hSL.spl D.SL).choose (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH D.σ.toRingEquiv) x.2)).1.1 =
      cp y (Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.afH D.σ.toRingEquiv) ((hSL.spl D.SL).choose x.2).1.1)
    by_cases hy : y ∈ D.SL
    · rw [mem_trivialAt_iff_component_eq_one.1 ((hSL.spl D.SL).choose _).1.2 y hy]
      exact (mem_trivialAt_iff_component_eq_one.1 (θSf n D.σ (D.T ∪ D.N) ((hSL.spl D.SL).choose x.2).1).2 y hy).symm
    · have hy' : AutomorphicRepresentationsGL.plE D.σ.toRingEquiv y ∉ D.SL := fun h => hy (mem_SL.2 ((placeBelow_placeEquivOfAlgEquiv D.σ y) ▸ mem_SL.1 h))
      rw [((hSL.spl D.SL).choose_spec _).2 y hy, cp_map_afH, cp_map_afH, ((hSL.spl D.SL).choose_spec _).2 _ hy']
variable {j : ArchimedeanGL₄ F n →* ArchimedeanGL₄ L n} {wE : AutomorphicRepresentationsGL.RP F ⊕ AutomorphicRepresentationsGL.CP F × Fin 2 ≃ AutomorphicRepresentationsGL.CP L} {κ : AutomorphicRepresentationsGL.CP F × Fin 2 → ℂ →+* ℂ}
theorem rat_inf (h : IsInclusionPlaceData j wE κ) (γ : Matrix.GeneralLinearGroup (Fin n) F) :
    (AutomorphicRepresentationsGL.rationalToAdelicGL₄ L _ (Matrix.GeneralLinearGroup.map (algebraMap F L) γ)).1 = j (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ).1 := by
  refine GI_ext_of_isTotallyComplex (wI := wE) fun i => ?_
  rcases i with p | p
  · rw [(h.1 p).2]
    exact Units.ext (Matrix.ext fun a b => (h.1 p).1 (γ.val a b))
  · rw [(h.2 p).2.2]
    exact Units.ext (Matrix.ext fun a b => (h.2 p).2.1 (γ.val a b))
theorem eL_ratG (h : IsInclusionPlaceData j wE κ) (hSF : Soft F n) (hSL : Soft L n)
    (γ : Matrix.GeneralLinearGroup (Fin n) F) :
    eL D hSL (AutomorphicRepresentationsGL.rationalToAdelicGL₄ L _ (Matrix.GeneralLinearGroup.map (algebraMap F L) γ)) =
      ((fun _ => (adelicPlaceSplittingEquiv hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ)).1.1,
        fun u => (leR D u).j n ((adelicPlaceSplittingEquiv hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ)).1.2 u)),
        (baseChangeHomAwayFrom hSF hSL (D.T ∪ D.N) (adelicPlaceSplittingEquiv hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ)).2.1, j (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ).1)) := by
  refine Prod.ext (Prod.ext (funext fun k => funext fun u => ?_) (funext fun u => ?_)) (Prod.ext ?_ (rat_inf h γ))
  · refine Units.ext (Matrix.ext fun i j => ?_)
    exact (RingEquiv.symm_apply_eq _).2 ((ιT'_ext D.σ D.m (D.hT u.1 u.2) k).2 (γ.val i j)).symm
  · refine Units.ext (Matrix.ext fun i j => ?_)
    exact ((isExt_nonsplitExtension D.σ D.hp D.hd D.ho (D.hN u.1 u.2) (dn_w0 u.1)).2 (γ.val i j)).symm
  · refine Subtype.ext (hSL.ext _ _ fun y => ?_)
    change cp y ((hSL.spl D.SL).choose (AutomorphicRepresentationsGL.rationalToAdelicGL₄ L _ (Matrix.GeneralLinearGroup.map (algebraMap F L) γ)).2).1.1 =
      cp y (baseChangeHomAwayFrom hSF hSL (D.T ∪ D.N) ((hSF.spl (D.T ∪ D.N)).choose (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ).2).1).1
    by_cases hy : y ∈ D.SL
    · rw [mem_trivialAt_iff_component_eq_one.1 ((hSL.spl D.SL).choose _).1.2 y hy]
      exact (mem_trivialAt_iff_component_eq_one.1 (baseChangeHomAwayFrom hSF hSL (D.T ∪ D.N) _).2 y hy).symm
    · rw [((hSL.spl D.SL).choose_spec _).2 y hy, jSf_spec hSF hSL _ _ (dn y) y (ιy y) (ιy_ext y), ((hSF.spl (D.T ∪ D.N)).choose_spec _).2 _
        (fun h => hy (mem_SL.2 h))]
      exact Units.ext (Matrix.ext fun i j => ((ιy_ext y).2 (γ.val i j)).symm)
theorem cen_inf (h : IsInclusionPlaceData j wE κ) (t : ℝ) :
    (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).1 = j (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA F (Fin n)).1 := by
  refine GI_ext_of_isTotallyComplex (wI := wE) fun i => ?_
  rcases i with p | p
  · rw [(h.1 p).2]
    refine Units.ext (Matrix.ext fun a b => ?_)
    change (Matrix.scalar (Fin n) (Complex.exp t)) a b = (((Matrix.scalar (Fin n) (Real.exp t)) a b : ℝ) : ℂ)
    by_cases e : a = b
    · subst e; simp
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ e]
  · rw [(h.2 p).2.2]
    refine Units.ext (Matrix.ext fun a b => ?_)
    change (Matrix.scalar (Fin n) (Complex.exp t)) a b = κ p ((Matrix.scalar (Fin n) (Complex.exp t)) a b)
    by_cases e : a = b
    · subst e
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      rw [← Complex.ofReal_exp, κ_real (h.2 p).1]
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ e]
theorem eL_central (h : IsInclusionPlaceData j wE κ) (hSL : Soft L n) (t : ℝ) :
    eL D hSL (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = (1, (1, j (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA F (Fin n)).1)) := by
  have h1L : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2 = 1 := map_one _
  refine Prod.ext (Prod.ext (funext fun k => funext fun u => ?_) (funext fun u => ?_)) (Prod.ext ?_ (cen_inf h t))
  · change (D.splitPlaceGLEquiv₂ n u k).symm (cp (D.wT u k) (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2) = 1
    rw [h1L, map_one, map_one]
  · change cp (D.w u) (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2 = 1
    rw [h1L, map_one]
  · change ((hSL.spl D.SL).choose (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2).1 = 1
    rw [h1L, map_one]; rfl
def bc (h : IsInclusionPlaceData j wE κ) (hSF : Soft F n) (hSL : Soft L n) :
    QuadraticBaseChangeDatum₂ D.σ D.m n D.T D.N j where
  SL := D.SL
  w := D.w
  le := leR D
  wT := D.wT
  ιT := D.ιT
  eF := adelicPlaceSplittingEquiv hSF D.T D.N D.hTN
  eL := eL D hSL
  jS := baseChangeHomAwayFrom hSF hSL (D.T ∪ D.N)
  θS := θSf n D.σ (D.T ∪ D.N)
  SL_iff u x ι h := by rw [mem_SL, IsExt.dn_eq h]
  le_ext u := isExt_nonsplitExtension D.σ D.hp D.hd D.ho (D.hN u.1 u.2) (dn_w0 u.1)
  w_uniq u x ι h := uniq_nonsplit (D.hN u.1 u.2) (IsExt.dn_eq h) (dn_w0 u.1)
  ιT_ext u k := ⟨ιT'_ext D.σ D.m (D.hT u.1 u.2) k, D.ιT_norm u k, qv_wT_of_NP_eq_finrank D.σ D.m D.hp' (D.hT u.1 u.2) k⟩
  wT_all u x ι h := wT_all D.σ D.hp D.hd D.ho (D.hT u.1 u.2) x (IsExt.dn_eq h)
  F_inf _ := rfl
  F_T _ _ := rfl
  F_N _ _ := rfl
  F_S g u hu := eFr_S hSF D.T D.N D.hTN g u hu
  L_inf _ := rfl
  L_T _ u k := (ContinuousMulEquiv.apply_symm_apply (D.splitPlaceGLEquiv₂ n u k) _).symm
  L_N _ _ := rfl
  L_S x y hy := ((hSL.spl D.SL).choose_spec x.2).2 y hy
  j_S g u y ι h := jSf_spec hSF hSL _ g u y ι h
  θ_S g := θSf_spec n D.σ _ g
  cj := eL_cjE D hSL
  rat := eL_ratG D h hSF hSL
  cen := eL_central D h hSL
end cm
end QuadraticPlaceData
end UnitaryWhittaker.M.QuadraticCompatibleDecompositions
namespace UnitaryWhittaker.M
open SimpleTraceFormula.CompletionExtension₄
theorem lf : LF := by
  intro F L _ _ _ _ _ _ _ σ m n wI hm hd ho _ ⟨wE, κ, hJ⟩
  have hp : (m + 1).Prime := by rw [hm]; exact Nat.prime_two
  refine ⟨fun x => ⟨dn x, exists_ext x⟩, fun x u u' ι ι' h h' => (IsExt.dn_eq h).symm.trans
    (IsExt.dn_eq h'), fun x u ι ι' h h' => WeilDeligneTheory.F.Ex.uniq h h', unram_cofinite,
    fun x u ι h hu => by rw [qv_eq_ite_of_unramified (hd ▸ hp) h hu, hd], fun T N hT hN => ?_⟩
  have hT' : ∀ u ∈ T, NP L u = Module.finrank F L := fun u hu => (split_iff (hd ▸ hp) u).1 (hT u hu)
  have hN' : ∀ u ∈ N, NP L u = 1 := fun u hu => by
    rcases NP_eq_finrank_or_eq_one (hd ▸ hp) u with ⟨h, -⟩ | ⟨h, -⟩
    · exact absurd ((split_iff (hd ▸ hp) u).2 h) (hN u hu)
    · exact h
  let D : Dat F L := ⟨σ, m, T, N, hp, hd, ho, hT', hN',
    Finset.disjoint_left.2 fun u h1 h2 => hN u h2 (hT u h1)⟩
  exact ⟨QuadraticCompatibleDecompositions.QuadraticPlaceData.bc D hJ (SimpleTraceFormula.soft F n) (SimpleTraceFormula.soft L n)⟩
end UnitaryWhittaker.M
