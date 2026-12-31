import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.ArchimedeanStatements
import Gln.Functoriality.SmallRank.LocalFields.Completions.Extensions
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
section
open scoped NumberField Topology Classical
open NumberField NumberField.InfinitePlace
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.R.CMCompatibleDecompositions
open SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
section
variable [IsTotallyReal F]
variable (F) in
def dnR (w : AutomorphicRepresentationsGL.CP L) : AutomorphicRepresentationsGL.RP F := ⟨w.1.comap (algebraMap F L), IsTotallyReal.isReal _⟩
theorem complexEmbedding_algebraMap (w : AutomorphicRepresentationsGL.CP L) (a : F) : AutomorphicRepresentationsGL.coE w (algebraMap F L a) = (AutomorphicRepresentationsGL.reE (dnR F w) a : ℂ) := by
  have h : mk ((AutomorphicRepresentationsGL.coE w).comp (algebraMap F L)) = mk (dnR F w).1.embedding := by
    rw [← comap_mk, AutomorphicRepresentationsGL.coE, mk_embedding, mk_embedding]; rfl
  have hr : ComplexEmbedding.conjugate (dnR F w).1.embedding = (dnR F w).1.embedding :=
    ComplexEmbedding.isReal_iff.1 (isReal_iff.1 (dnR F w).2)
  rw [AutomorphicRepresentationsGL.reE, embedding_of_isReal_apply]
  rcases mk_eq_iff.1 h with h | h
  · exact RingHom.congr_fun h a
  · have h2 := RingHom.congr_fun h a
    have h3 := RingHom.congr_fun hr a
    rw [ComplexEmbedding.conjugate_coe_eq] at h2 h3
    rw [← h3, ← h2, Complex.conj_conj]; rfl
variable [IsTotallyComplex L] [IsGalois F L]
theorem realPlaceBelow_injective (hd : Module.finrank F L = 2) : Function.Injective (dnR (L := L) F) := by
  intro w w' h
  obtain ⟨τ, hτ⟩ := exists_smul_eq_of_comap_eq (k := F) (w := w.1) (w' := w'.1) (congrArg Subtype.val h)
  have hu : ¬ IsUnramified F w.1 := fun hu => by
    rcases isUnramified_iff.1 hu with h1 | h1
    · exact not_isReal_iff_isComplex.2 w.2 h1
    · exact not_isReal_iff_isComplex.2 h1 (dnR F w).2
  have hc := not_isUnramified_iff_card_stabilizer_eq_two.1 hu
  have htop : MulAction.stabilizer (L ≃ₐ[F] L) w.1 = ⊤ := Subgroup.eq_top_of_card_eq _ (by
    have e := IsGalois.card_aut_eq_finrank F L
    rw [hc, ← hd, ← e]
    try exact Nat.card_eq_fintype_card.symm)
  have : τ ∈ MulAction.stabilizer (L ≃ₐ[F] L) w.1 := htop ▸ Subgroup.mem_top τ
  exact Subtype.ext ((MulAction.mem_stabilizer_iff.1 this).symm.trans hτ)
theorem realPlaceBelow_surjective : Function.Surjective (dnR (L := L) F) := by
  intro p
  obtain ⟨w, hw⟩ : ∃ w : InfinitePlace L, w.comap (algebraMap F L) = p.1 := comap_surjective p.1
  exact ⟨⟨w, IsTotallyComplex.isComplex w⟩, Subtype.ext hw⟩
theorem realPlaceBelow_galois (σ : L ≃ₐ[F] L) (w : AutomorphicRepresentationsGL.CP L) : dnR F (AutomorphicRepresentationsGL.cpE σ.toRingEquiv w) = dnR F w := by
  refine Subtype.ext ?_
  change (w.1.comap σ.toRingEquiv.toRingHom).comap _ = w.1.comap _
  rw [← comap_comp]
  congr 1; exact RingHom.ext fun a => σ.commutes a
theorem galois_complexPlace_eq (hd : Module.finrank F L = 2) (σ : L ≃ₐ[F] L) (w : AutomorphicRepresentationsGL.CP L) : AutomorphicRepresentationsGL.cpE σ.toRingEquiv w = w :=
  realPlaceBelow_injective hd (realPlaceBelow_galois σ w)
theorem tau_eq (hd : Module.finrank F L = 2) (σ : L ≃ₐ[F] L) (ho : orderOf σ = 2) (w : AutomorphicRepresentationsGL.CP L) :
    AutomorphicRepresentationsGL.tau σ.toRingEquiv w = starRingEnd ℂ := by
  rcases AutomorphicRepresentationsGL.tau_or σ.toRingEquiv w with h | h
  · exfalso
    have : σ = 1 := AlgEquiv.ext fun a => (AutomorphicRepresentationsGL.coE w).injective (by
      have := AutomorphicRepresentationsGL.complexEmbedding_transport σ.toRingEquiv w a
      rw [galois_complexPlace_eq hd, h] at this
      exact this.symm)
    rw [this, orderOf_one] at ho; omega
  · exact h
end
end UnitaryWhittaker.R.CMCompatibleDecompositions
namespace UnitaryWhittaker.R
open NumberField
theorem existsInfinitePlaceMatching_holds : ExistsInfinitePlaceMatching := by
  intro F L _ _ _ _ _ _ _ hd
  have : IsGalois F L := by
    have : Algebra.IsQuadraticExtension F L := ⟨hd⟩
    infer_instance
  refine ⟨(Equiv.ofBijective _ ⟨CMCompatibleDecompositions.realPlaceBelow_injective hd, CMCompatibleDecompositions.realPlaceBelow_surjective⟩).symm, fun p a => ?_⟩
  have h := CMCompatibleDecompositions.complexEmbedding_algebraMap (F := F) ((Equiv.ofBijective _ ⟨CMCompatibleDecompositions.realPlaceBelow_injective (L := L) hd, CMCompatibleDecompositions.realPlaceBelow_surjective⟩).symm p) a
  rw [show CMCompatibleDecompositions.dnR F ((Equiv.ofBijective _ ⟨CMCompatibleDecompositions.realPlaceBelow_injective (L := L) hd, CMCompatibleDecompositions.realPlaceBelow_surjective⟩).symm p) = p from
    (Equiv.ofBijective _ ⟨CMCompatibleDecompositions.realPlaceBelow_injective (L := L) hd, CMCompatibleDecompositions.realPlaceBelow_surjective⟩).apply_symm_apply p] at h
  exact h
end UnitaryWhittaker.R
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.R.CMCompatibleDecompositions
open SimpleTraceFormula.CompletionExtension₄
section
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def adelicPlaceSplittingEquiv (hS : Soft F n) (T N : Finset (Pl F)) (hTN : Disjoint T N) :
    AutomorphicRepresentationsGL.GA F (Fin n) ≃ₜ* (CMLocalGLProduct n T × ∀ u : N, GLv (Fin n) u.1) × (FiniteAdelicGLAwayFrom₂ n (T ∪ N) × ArchimedeanGL₄ F n) where
  toFun g := ((fun u : T => cp u.1 g.2, fun u : N => cp u.1 g.2), (((hS.spl (T ∪ N)).choose g.2).1, g.1))
  invFun y := (y.2.2, (hS.spl (T ∪ N)).choose.symm (y.2.1, fun v => if h : v.1 ∈ T then y.1.1 ⟨v.1, h⟩
    else y.1.2 ⟨v.1, (Finset.mem_union.1 v.2).resolve_left h⟩))
  left_inv g := by
    refine Prod.ext rfl ?_
    have hs := (hS.spl (T ∪ N)).choose_spec g.2
    change (hS.spl (T ∪ N)).choose.symm _ = g.2
    rw [(ContinuousMulEquiv.symm_apply_eq _).2]
    refine Prod.ext rfl (funext fun v => ?_)
    dsimp only
    split_ifs <;> exact (hs.1 v).symm
  right_inv y := by
    have hs := (hS.spl (T ∪ N)).choose_spec
    set z := (hS.spl (T ∪ N)).choose.symm (y.2.1, fun v => if h : v.1 ∈ T then y.1.1 ⟨v.1, h⟩
      else y.1.2 ⟨v.1, (Finset.mem_union.1 v.2).resolve_left h⟩) with hz
    have ez := (hS.spl (T ∪ N)).choose.apply_symm_apply (y.2.1, fun v => if h : v.1 ∈ T then y.1.1 ⟨v.1, h⟩
      else y.1.2 ⟨v.1, (Finset.mem_union.1 v.2).resolve_left h⟩)
    rw [← hz] at ez
    refine Prod.ext (Prod.ext (funext fun u => ?_) (funext fun u => ?_)) (Prod.ext ?_ rfl)
    · change cp u.1 z = _
      rw [← (hs z).1 ⟨u.1, Finset.mem_union_left _ u.2⟩, ez]; exact dif_pos u.2
    · change cp u.1 z = _
      rw [← (hs z).1 ⟨u.1, Finset.mem_union_right _ u.2⟩, ez]
      exact dif_neg (Finset.disjoint_right.1 hTN u.2)
    · change ((hS.spl (T ∪ N)).choose z).1 = _
      rw [ez]
  map_mul' g h := by
    refine Prod.ext (Prod.ext (funext fun u => ?_) (funext fun u => ?_)) (Prod.ext ?_ rfl)
    · exact map_mul (cp u.1) g.2 h.2
    · exact map_mul (cp u.1) g.2 h.2
    · have := congrArg Prod.fst (map_mul (hS.spl (T ∪ N)).choose g.2 h.2)
      exact this
  continuous_toFun := ((continuous_pi fun u => (hS.continuousLocalComponent u.1).comp continuous_snd).prodMk
    (continuous_pi fun u => (hS.continuousLocalComponent u.1).comp continuous_snd)).prodMk
    ((continuous_fst.comp ((hS.spl (T ∪ N)).choose.continuous.comp continuous_snd)).prodMk continuous_fst)
  continuous_invFun := continuous_snd.snd.prodMk ((hS.spl (T ∪ N)).choose.symm.continuous.comp
    (continuous_snd.fst.prodMk (continuous_pi fun v => by
      split_ifs
      · exact (continuous_apply _).comp continuous_fst.fst
      · exact (continuous_apply _).comp continuous_fst.snd)))
theorem eFr_S (hS : Soft F n) (T N : Finset (Pl F)) (hTN : Disjoint T N) (g : AutomorphicRepresentationsGL.GA F (Fin n)) (u : Pl F)
    (hu : u ∉ T ∪ N) : cp u (adelicPlaceSplittingEquiv hS T N hTN g).2.1.1 = cp u g.2 :=
  ((hS.spl (T ∪ N)).choose_spec g.2).2 u hu
end
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
namespace CMPlaceData
variable (D : Dat F L) {n : ℕ} (hS : Soft L n)
abbrev Tgt (n : ℕ) : Type := ((Fin (D.m + 1) → CMLocalGLProduct n D.T) × ∀ u : D.N, GLv (Fin n) (D.w u)) × (FiniteAdelicGLAwayFrom₂ n D.SL × ArchimedeanGL₄ L n)
def componentDecompositionMap (x : AutomorphicRepresentationsGL.GA L (Fin n)) : Tgt D n :=
  ((fun k u => (D.splitPlaceGLEquiv₂ n u k).symm (cp (D.wT u k) x.2), fun u => cp (D.w u) x.2), (((hS.spl D.SL).choose x.2).1, x.1))
def Φ (y : Tgt D n) : ∀ v : D.SL, GLv (Fin n) v.1 :=
  Homeomorph.piCongrLeft (Y := fun v : D.SL => GLv (Fin n) v.1) D.eS
    ((Homeomorph.sumPiEquivProdPi _ _ (fun i => GLv (Fin n) (D.eS i).1)).symm
      (fun tk => D.splitPlaceGLEquiv₂ n tk.1 tk.2 (y.1.1 tk.2 tk.1), fun u => y.1.2 u))
theorem Φ_inl (y : Tgt D n) (tk : D.T × Fin (D.m + 1)) :
    Φ D y (D.eS (.inl tk)) = D.splitPlaceGLEquiv₂ n tk.1 tk.2 (y.1.1 tk.2 tk.1) := by
  unfold Φ; rw [Homeomorph.piCongrLeft_apply_apply]; rfl
theorem Φ_inr (y : Tgt D n) (u : D.N) : Φ D y (D.eS (.inr u)) = y.1.2 u := by
  unfold Φ; rw [Homeomorph.piCongrLeft_apply_apply]; rfl
theorem Φ_cont : Continuous (Φ D (n := n)) :=
  (Homeomorph.piCongrLeft _).continuous.comp ((Homeomorph.sumPiEquivProdPi _ _ _).symm.continuous.comp
    ((continuous_pi fun tk => (D.splitPlaceGLEquiv₂ n tk.1 tk.2).continuous.comp ((continuous_apply tk.1).comp
      ((continuous_apply tk.2).comp continuous_fst.fst))).prodMk
      (continuous_pi fun u => (continuous_apply u).comp continuous_fst.snd)))
def eLinv (y : Tgt D n) : AutomorphicRepresentationsGL.GA L (Fin n) := (y.2.2, (hS.spl D.SL).choose.symm (y.2.1, Φ D y))
theorem inv_componentDecompositionMap (x : AutomorphicRepresentationsGL.GA L (Fin n)) : eLinv D hS (componentDecompositionMap D hS x) = x := by
  refine Prod.ext rfl ?_
  change (hS.spl D.SL).choose.symm (((hS.spl D.SL).choose x.2).1, Φ D (componentDecompositionMap D hS x)) = x.2
  rw [ContinuousMulEquiv.symm_apply_eq]
  refine Prod.ext rfl (funext fun v => ?_)
  have hs := ((hS.spl D.SL).choose_spec x.2).1
  obtain ⟨i, rfl⟩ := D.eS.surjective v
  rcases i with tk | u
  · change Φ D (componentDecompositionMap D hS x) (D.eS (.inl tk)) = _
    rw [Φ_inl]
    change D.splitPlaceGLEquiv₂ n _ _ ((D.splitPlaceGLEquiv₂ n _ _).symm _) = _
    rw [ContinuousMulEquiv.apply_symm_apply]; exact (hs (D.eS (.inl tk))).symm
  · change Φ D (componentDecompositionMap D hS x) (D.eS (.inr u)) = _
    rw [Φ_inr]; exact (hs (D.eS (.inr u))).symm
theorem componentDecompositionMap_inv (y : Tgt D n) : componentDecompositionMap D hS (eLinv D hS y) = y := by
  unfold eLinv
  have ez := ContinuousMulEquiv.apply_symm_apply (hS.spl D.SL).choose (y.2.1, Φ D y)
  have hs := ((hS.spl D.SL).choose_spec ((hS.spl D.SL).choose.symm (y.2.1, Φ D y))).1
  generalize (hS.spl D.SL).choose.symm (y.2.1, Φ D y) = z at ez hs ⊢
  refine Prod.ext (Prod.ext (funext fun k => funext fun u => ?_) (funext fun u => ?_)) (Prod.ext ?_ rfl)
  · change (D.splitPlaceGLEquiv₂ n u k).symm (cp (D.wT u k) z) = y.1.1 k u
    have h1 : cp (D.wT u k) z = Φ D y (D.eS (.inl (u, k))) := (hs (D.eS (.inl (u, k)))).symm.trans (by rw [ez])
    rw [h1, Φ_inl, ContinuousMulEquiv.symm_apply_apply]
  · change cp (D.w u) z = y.1.2 u
    have h1 : cp (D.w u) z = Φ D y (D.eS (.inr u)) := (hs (D.eS (.inr u))).symm.trans (by rw [ez])
    rw [h1, Φ_inr]
  · change ((hS.spl D.SL).choose z).1 = y.2.1
    rw [ez]
def eL : AutomorphicRepresentationsGL.GA L (Fin n) ≃ₜ* Tgt D n where
  toFun := componentDecompositionMap D hS
  invFun := eLinv D hS
  left_inv := inv_componentDecompositionMap D hS
  right_inv := componentDecompositionMap_inv D hS
  map_mul' a b := by
    refine Prod.ext (Prod.ext (funext fun k => funext fun u => ?_) (funext fun u => map_mul (cp (D.w u)) _ _))
      (Prod.ext (by have := congrArg Prod.fst (map_mul (hS.spl D.SL).choose a.2 b.2); exact this) rfl)
    change (D.splitPlaceGLEquiv₂ n u k).symm (cp (D.wT u k) (a.2 * b.2)) = _
    rw [map_mul, map_mul]; rfl
  continuous_toFun := ((continuous_pi fun k => continuous_pi fun u => (D.splitPlaceGLEquiv₂ n u k).symm.continuous.comp
    ((hS.continuousLocalComponent _).comp continuous_snd)).prodMk
    (continuous_pi fun u => (hS.continuousLocalComponent _).comp continuous_snd)).prodMk
    ((continuous_fst.comp ((hS.spl D.SL).choose.continuous.comp continuous_snd)).prodMk continuous_fst)
  continuous_invFun := continuous_snd.snd.prodMk
    ((hS.spl D.SL).choose.symm.continuous.comp (continuous_snd.fst.prodMk (Φ_cont D)))
theorem extSplitting_apply (x : AutomorphicRepresentationsGL.GA L (Fin n)) : eL D hS x = componentDecompositionMap D hS x := rfl
end CMPlaceData
end UnitaryWhittaker.R.CMCompatibleDecompositions
end
end
section
open scoped NumberField Topology Classical
open IsDedekindDomain NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryWhittaker.R.CMCompatibleDecompositions
open SimpleTraceFormula.CompletionExtension₄
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
namespace CMPlaceData
variable (D : Dat F L) {n : ℕ}
def leR (u : D.N) : LocalCyclicExtension u.1 (D.w u) (D.m + 1) := leN D.σ D.hp D.hd D.ho (D.hN u.1 u.2) (dn_w0 u.1)
section cm
variable [IsTotallyReal F] [IsTotallyComplex L]
theorem isEmpty_realPlaces_ext (_D : Dat F L) : IsEmpty (AutomorphicRepresentationsGL.RP L) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
theorem cjE_infinite_fst_eq (hm : D.m = 1) (x : ArchimedeanGL₄ L n) :
    (AutomorphicRepresentationsGL.cjE D.σ.toRingEquiv ((x, 1) : AutomorphicRepresentationsGL.GA L (Fin n))).1 = θR L n x := by
  have := isEmpty_realPlaces_ext D
  have hd : Module.finrank F L = 2 := by rw [D.hd, hm]
  have ho : orderOf D.σ = 2 := by rw [D.ho, hm]
  refine Prod.ext (funext fun r => (IsEmpty.false r).elim) (funext fun w => ?_)
  change Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.tau D.σ.toRingEquiv w) (x.2 (AutomorphicRepresentationsGL.cpE D.σ.toRingEquiv w)) =
    Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (x.2 w)
  rw [galois_complexPlace_eq hd, tau_eq hd D.σ ho]
theorem extSplitting_galoisConj (hm : D.m = 1) (hSL : Soft L n) (x : AutomorphicRepresentationsGL.GA L (Fin n)) :
    eL D hSL (AutomorphicRepresentationsGL.cjE D.σ.toRingEquiv x) = ((fun k => (eL D hSL x).1.1 (k + 1),
      fun u => (leR D u).θ n ((eL D hSL x).1.2 u)), (θSf n D.σ (D.T ∪ D.N) (eL D hSL x).2.1, θR L n x.1)) := by
  refine Prod.ext (Prod.ext (funext fun k => funext fun u => ?_) (funext fun u => ?_)) (Prod.ext ?_ ?_)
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
  · exact cjE_infinite_fst_eq D hm (n := n) x.1
theorem extSplitting_rational {wI : AutomorphicRepresentationsGL.RP F ≃ AutomorphicRepresentationsGL.CP L} (hW : IsInfinitePlaceMatching wI) (hSF : Soft F n) (hSL : Soft L n)
    (γ : Matrix.GeneralLinearGroup (Fin n) F) :
    eL D hSL (AutomorphicRepresentationsGL.rationalToAdelicGL₄ L _ (Matrix.GeneralLinearGroup.map (algebraMap F L) γ)) =
      ((fun _ => (adelicPlaceSplittingEquiv hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ)).1.1,
        fun u => (leR D u).j n ((adelicPlaceSplittingEquiv hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ)).1.2 u)),
        (baseChangeHomAwayFrom hSF hSL (D.T ∪ D.N) (adelicPlaceSplittingEquiv hSF D.T D.N D.hTN (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ)).2.1, jR n wI (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ γ).1)) := by
  have := isEmpty_realPlaces_ext D
  refine Prod.ext (Prod.ext (funext fun k => funext fun u => ?_) (funext fun u => ?_)) (Prod.ext ?_ ?_)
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
  · refine Prod.ext (funext fun r => (IsEmpty.false r).elim) (funext fun w => ?_)
    refine Units.ext (Matrix.ext fun i j => ?_)
    have h := hW (wI.symm w) (γ.val i j)
    rw [Equiv.apply_symm_apply] at h
    exact h
theorem extSplitting_central {wI : AutomorphicRepresentationsGL.RP F ≃ AutomorphicRepresentationsGL.CP L} (hSL : Soft L n) (t : ℝ) :
    eL D hSL (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t)) = (1, (1, jR n wI (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA F (Fin n)).1)) := by
  have := isEmpty_realPlaces_ext D
  have h1L : (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2 = 1 := map_one _
  refine Prod.ext (Prod.ext (funext fun k => funext fun u => ?_) (funext fun u => ?_)) (Prod.ext ?_ ?_)
  · change (D.splitPlaceGLEquiv₂ n u k).symm (cp (D.wT u k) (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2) = 1
    rw [h1L, map_one, map_one]
  · change cp (D.w u) (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2 = 1
    rw [h1L, map_one]
  · change ((hSL.spl D.SL).choose (AutomorphicRepresentationsGL.scA (AutomorphicRepresentationsGL.aI t) : AutomorphicRepresentationsGL.GA L (Fin n)).2).1 = 1
    rw [h1L, map_one]; rfl
  · refine Prod.ext (funext fun r => (IsEmpty.false r).elim) (funext fun w => ?_)
    refine Units.ext (Matrix.ext fun i j => ?_)
    change (Matrix.scalar (Fin n) (Complex.exp t)) i j = (((Matrix.scalar (Fin n) (Real.exp t)) i j : ℝ) : ℂ)
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ h]
def bc (hm : D.m = 1) {wI : AutomorphicRepresentationsGL.RP F ≃ AutomorphicRepresentationsGL.CP L} (hW : IsInfinitePlaceMatching wI) (hSF : Soft F n) (hSL : Soft L n) :
    CMBaseChangeDatum D.σ D.m n D.T D.N wI where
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
  cj := extSplitting_galoisConj D hm hSL
  rat := extSplitting_rational D hW hSF hSL
  cen := extSplitting_central D hSL
end cm
end CMPlaceData
end UnitaryWhittaker.R.CMCompatibleDecompositions
namespace UnitaryWhittaker.R
open SimpleTraceFormula.CompletionExtension₄
theorem lf : LF := by
  intro F L _ _ _ _ _ _ _ _ σ m n wI hm hd ho _ hW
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
  exact ⟨CMCompatibleDecompositions.CMPlaceData.bc D hm hW (SimpleTraceFormula.soft F n) (SimpleTraceFormula.soft L n)⟩
end UnitaryWhittaker.R
end
end
