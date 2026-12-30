import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeAutomorphy.InductionStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.SatakeParameters
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.Embeddings
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.GaloisGroups
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SeparatingCharacters
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.CharactersOverExtension
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar InfinitePlace
open ComplexEmbedding (conjugate)
variable {k L : Fld} [NumberField k] [NumberField L]

theorem ideleCharacter_norm_local (h : k ≤ L) (χ : IdeleGroup₃ k →* ℂˣ) (w : AutomorphicTensorProduct.Pl L) (b : (Fv L w)ˣ) :
    letI := (incl h).toAlgebra
    χ (nmI k (localIdeleEmbedding₂ w b)) = cN h w (lc1 χ (und h w)) b := by
  letI := (incl h).toAlgebra
  rw [relativeIdeleNorm_localInclusion (v := und h w) (BaseChangeAndInduction.mem_placesOver₆.2 rfl)]
  rfl

theorem unramified_localCharacter (χ : IdeleGroup₃ k →* ℂˣ) (v : AutomorphicTensorProduct.Pl k) (H : ∀ x : (Fv k v)ˣ, ‖x.val‖ = 1 → χ (localIdeleEmbedding₂ v x) = 1) :
    LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar (v := v) (lc1 χ v) := fun u hu => H u hu

def nC (h : k ≤ L) (C : UnitaryIdeleCharacterPair k) : UnitaryIdeleCharacterPair L :=
  letI := (incl h).toAlgebra
  { χ₁ := C.χ₁.comp (nmI k)
    χ₂ := C.χ₂.comp (nmI k)
    c₁ := C.c₁.comp continuous_relativeIdeleNorm
    c₂ := C.c₂.comp continuous_relativeIdeleNorm
    u₁ := fun a => C.u₁ _
    u₂ := fun a => C.u₂ _
    rat := fun a => by
      simp only [MonoidHom.comp_apply, relativeIdeleNorm_principal]
      exact C.rat _
    unr := fun w x hx => by
      simp only [MonoidHom.comp_apply]
      rw [ideleCharacter_norm_local h, ideleCharacter_norm_local h]
      exact ⟨characterCompNorm_of_unramified rfl (unramified_localCharacter _ _ fun y hy => (C.unr _ y hy).1) x hx,
        characterCompNorm_of_unramified rfl (unramified_localCharacter _ _ fun y hy => (C.unr _ y hy).2) x hx⟩ }

theorem isN_nC (h : k ≤ L) (C : UnitaryIdeleCharacterPair k) : IsNormPullbackCharacters h C (nC h C) := fun a => ⟨rfl, rfl⟩

theorem isN_dual_nC (h : k ≤ L) (C : UnitaryIdeleCharacterPair k) : IsNormPullbackCharacters h C.dual (nC h C).dual := fun a => ⟨rfl, rfl⟩

theorem nC_apply_uniformizer_eq_pow (h : k ≤ L) (C : UnitaryIdeleCharacterPair k) (w : AutomorphicTensorProduct.Pl L) :
    (nC h C).χ₁ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) = C.χ₁ (localIdeleEmbedding₂ (und h w) (SymplecticTransfer.unif _)) ^ fd h w ∧
    (nC h C).χ₂ (localIdeleEmbedding₂ w (SymplecticTransfer.unif w)) = C.χ₂ (localIdeleEmbedding₂ (und h w) (SymplecticTransfer.unif _)) ^ fd h w := by
  letI := (incl h).toAlgebra
  constructor
  · refine Units.ext ?_
    have e := char_norm_uniformizer (h := h) (w := w) rfl (lc1 C.χ₁ (und h w)) (unramified_localCharacter _ _ fun y hy => (C.unr _ y hy).1)
    rw [Units.val_pow_eq_pow_val]
    refine Eq.trans ?_ e
    exact congrArg Units.val (ideleCharacter_norm_local h C.χ₁ w _)
  · refine Units.ext ?_
    have e := char_norm_uniformizer (h := h) (w := w) rfl (lc1 C.χ₂ (und h w)) (unramified_localCharacter _ _ fun y hy => (C.unr _ y hy).2)
    rw [Units.val_pow_eq_pow_val]
    refine Eq.trans ?_ e
    exact congrArg Units.val (ideleCharacter_norm_local h C.χ₂ w _)

section arch
def cH (K : Type) [Field K] [NumberField K] : (CP K → ℂˣ) →* IdeleGroup₃ K :=
  (MonoidHom.inl _ _).comp (MonoidHom.inr _ _)

theorem complexIdeleHom_apply {K : Type} [Field K] [NumberField K] (x : CP K → ℂˣ) : cH K x = ((1, x), 1) := rfl

theorem cH_mulSingle {K : Type} [Field K] [NumberField K] (w : CP K) (y : ℂˣ) :
    cH K (Pi.mulSingle w y) = iC w y := rfl

theorem complexIdele_eq_prod {K : Type} [Field K] [NumberField K] (x : CP K → ℂˣ) :
    (((1, x), 1) : IdeleGroup₃ K) = ∏ w, iC w (x w) := by
  rw [← complexIdeleHom_apply]
  conv_lhs => rw [← Finset.univ_prod_mulSingle x]
  rw [map_prod]
  rfl

theorem ideleCharacter_complexPlace {K : Type} [Field K] [NumberField K] (χ : IdeleGroup₃ K →* ℂˣ) (l : CP K → ℤ) (t : CP K → ℝ)
    (H : ∀ x : CP K → ℂˣ, (χ ((1, x), 1) : ℂ) = ∏ w, chC (l w) (t w * Complex.I) (x w)) (v : CP K) (y : ℂˣ) :
    (χ (iC v y) : ℂ) = chC (l v) (t v * Complex.I) y := by
  have e := H (Pi.mulSingle v y)
  rw [← complexIdeleHom_apply, cH_mulSingle] at e
  rw [e, Finset.prod_eq_single v (fun b _ hb => by simp [Pi.mulSingle_eq_of_ne hb, chC]) (by simp)]
  simp

theorem iE_eq_ite_iC {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (ψ : K →+* ℂ) (y : ℂˣ) :
    iE ψ y = if ψ = (wOf ψ).1.embedding then iC (wOf ψ) y else iC (wOf ψ) (uC y) := by
  have c := conj_ne ψ
  rcases embedding_mk_eq ψ with e | e
  · have e' : (wOf ψ).1.embedding = ψ := e
    rw [if_pos e'.symm, iE]
    conv_lhs => rw [← e']
    exact embeddingCases_complex _ _ _ _
  · have e' : (wOf ψ).1.embedding = conjugate ψ := e
    rw [if_neg (by rw [e']; exact fun h => c h.symm), iE]
    have e2 : ψ = conjugation₂ (wOf ψ).1.embedding := by rw [e']; exact (star_star ψ).symm
    conv_lhs => rw [e2]
    exact embeddingCases_conj _ _ _ _

def wU (h : k ≤ L) [IsTotallyComplex k] (w : CP L) : CP k := wOf (w.1.embedding.comp (incl h))
def sg (h : k ≤ L) [IsTotallyComplex k] (w : CP L) : ℤ :=
  if w.1.embedding.comp (incl h) = (wU h w).1.embedding then 1 else -1

theorem ideleCharacter_norm_complexPlace (h : k ≤ L) [IsTotallyComplex k] (χ : IdeleGroup₃ k →* ℂˣ) (l : CP k → ℤ) (t : CP k → ℝ)
    (H : ∀ x : CP k → ℂˣ, (χ ((1, x), 1) : ℂ) = ∏ w, chC (l w) (t w * Complex.I) (x w)) (w : CP L) (y : ℂˣ) :
    letI := (incl h).toAlgebra
    (χ (nmI k (iC w y)) : ℂ) = chC (sg h w * l (wU h w)) (t (wU h w) * Complex.I) y := by
  letI := (incl h).toAlgebra
  have e1 : iC w y = iE w.1.embedding y :=
    (embeddingCases_complex (fun w => iR w (Units.map Complex.normSq.toMonoidHom y)) (fun w => iC w y) (fun w => iC w (uC y)) w).symm
  rw [e1, relativeIdeleNorm_embeddingInclusion]
  have e2 := iE_eq_ite_iC (w.1.embedding.comp (incl h)) y
  refine (congrArg (fun z => (χ z : ℂ)) e2).trans ?_
  unfold sg wU
  by_cases p : w.1.embedding.comp (incl h) = (wOf (w.1.embedding.comp (incl h))).1.embedding
  · rw [if_pos p, if_pos p, one_mul]
    exact ideleCharacter_complexPlace χ l t H _ y
  · rw [if_neg p, if_neg p]
    refine (ideleCharacter_complexPlace χ l t H _ _).trans ?_
    rw [unitsConj_val, Loc.chC_conj _ _ y.ne_zero]
    simp

theorem archCharacters_normPullback (h : k ≤ L) [IsTotallyComplex k] (C : UnitaryIdeleCharacterPair k) (l t) (a : ArC C l t) :
    ArC (nC h C) (fun i w => sg h w * l i (wU h w)) (fun i w => t i (wU h w)) := fun x => by
  letI := (incl h).toAlgebra
  constructor
  · rw [complexIdele_eq_prod, map_prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun w _ => ideleCharacter_norm_complexPlace h C.χ₁ (l 0) (t 0) (fun x => (a x).1) w (x w)
  · rw [complexIdele_eq_prod, map_prod, Units.coe_prod]
    exact Finset.prod_congr rfl fun w _ => ideleCharacter_norm_complexPlace h C.χ₂ (l 1) (t 1) (fun x => (a x).2) w (x w)

theorem parameter_normPullback (h : k ≤ L) [IsTotallyComplex k] (l : Fin 2 → CP k → ℤ) (t : Fin 2 → CP k → ℝ) (π : CF k)
    (H : ∀ w, π.f.parC w = {(l 0 w, (t 0 w * Complex.I : ℂ)), (l 1 w, (t 1 w * Complex.I : ℂ))}) (w : CP L) :
    π.f.parameterAtEmbedding (w.1.embedding.comp (incl h)) = {((sg h w * l 0 (wU h w) : ℤ), (t 0 (wU h w) * Complex.I : ℂ)),
      ((sg h w * l 1 (wU h w) : ℤ), (t 1 (wU h w) * Complex.I : ℂ))} := by
  rw [embeddingParam_eq_ite₂ π.f _ (wU h w) rfl]
  unfold sg
  by_cases p : w.1.embedding.comp (incl h) = (wU h w).1.embedding
  · rw [if_pos p, if_pos p, H]; simp
  · rw [if_neg p, if_neg p, H]; simp [negateWeights₃]

theorem infChar_normPullback (h : k ≤ L) [IsTotallyComplex k] (l : Fin 2 → CP k → ℤ) (t : Fin 2 → CP k → ℝ) (π : CF k) (A : Isob L)
    (H : ∀ w, π.f.parC w = {(l 0 w, (t 0 w * Complex.I : ℂ)), (l 1 w, (t 1 w * Complex.I : ℂ))})
    (H' : ∀ φ : L →+* ℂ, ∀ w : CP L, (φ = w.1.embedding → isobaricInfinitesimalCharacter A φ = pz {((sg h w * l 0 (wU h w) : ℤ), (t 0 (wU h w) * Complex.I : ℂ)),
      ((sg h w * l 1 (wU h w) : ℤ), (t 1 (wU h w) * Complex.I : ℂ))}) ∧
      (φ = ComplexEmbedding.conjugate w.1.embedding → isobaricInfinitesimalCharacter A φ = antiholomorphicExponents {((sg h w * l 0 (wU h w) : ℤ), (t 0 (wU h w) * Complex.I : ℂ)),
      ((sg h w * l 1 (wU h w) : ℤ), (t 1 (wU h w) * Complex.I : ℂ))})) (φ : L →+* ℂ) :
    isobaricInfinitesimalCharacter A φ = isobaricInfinitesimalCharacter {π} (φ.comp (incl h)) := by
  letI := (incl h).toAlgebra
  haveI : IsTotallyComplex L := CMBaseChange.isTotallyComplex_of_extension (K := k) (L := L) inferInstance
  rw [isobaricInfChar_eq_pPart {π}]
  have e0 : pE ({π} : Isob k) (φ.comp (incl h)) = π.f.parameterAtEmbedding (φ.comp (incl h)) := by simp [pE]
  rw [e0]
  rcases embedding_mk_eq φ with e | e
  · have e' : (wOf φ).1.embedding = φ := e
    rw [(H' φ (wOf φ)).1 e'.symm, ← parameter_normPullback h l t π H, e']
  · have e' : (wOf φ).1.embedding = conjugate φ := e
    have e2 : φ = conjugate (wOf φ).1.embedding := by rw [e']; exact (star_star φ).symm
    rw [(H' φ (wOf φ)).2 e2, ← parameter_normPullback h l t π H, e', conj_comp, embeddingParam_conjugate₂, qPart_negWeight]
end arch
theorem nEx : NEx := fun k L _ _ _ h C =>
  ⟨nC h C, isN_nC h C, nC_apply_uniformizer_eq_pow h C, isN_dual_nC h C, fun l t a =>
    ⟨_, _, archCharacters_normPullback h C l t a, fun π A H H' => infChar_normPullback h l t π A H H'⟩⟩
end CyclicBaseChange.E.CharactersOverExtension
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.CharactersOverExtension
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
variable {k L : Fld} [NumberField k] [NumberField L]

theorem mem_placesOver₂ {h : k ≤ L} {S : Finset (AutomorphicTensorProduct.Pl k)} {w : AutomorphicTensorProduct.Pl L} : w ∈ ovS h S ↔ und h w ∈ S := by
  simp [ovS, BaseChangeAndInduction.mem_placesOver₆]

theorem localNorm_refl {v : AutomorphicTensorProduct.Pl k} (b : Fv k v) :
    letI := (incl (le_refl k)).toAlgebra
    nmL v v b = b := by
  letI := (incl (le_refl k)).toAlgebra
  have hE : WeilDeligneTheory.F.Ex (K := k) (L := k) (algebraMap k k) (v := v) (w := v) (RingHom.id _) := ⟨continuous_id, fun a => rfl⟩
  have key := AutomorphicRepresentationsGL.localNorm_eq hE
  rw [key]
  exact congrFun (congrArg DFunLike.coe (Algebra.norm_self _)) _

theorem ideleNorm_refl (x : IdeleGroup₃ k) :
    letI := (incl (le_refl k)).toAlgebra
    nmI k x = x := by
  letI := (incl (le_refl k)).toAlgebra
  have ei : algebraMap k k = RingHom.id k := LocalBaseChange₃.incl_refl
  refine idele_ext_embeddingComponent (fun τ => ?_) ?_
  · rw [embeddingComponent_nmI, Finset.prod_eq_single τ]
    · simp [ei]
    · intro b _ hb
      rw [if_neg (by rw [ei, RingHom.comp_id]; exact hb)]
    · simp
  · rw [relativeIdeleNorm_finite]
    refine Units.ext (ext_ev fun v => ?_)
    rw [Units.coe_map]
    show ev v (finiteAdeleNorm₂ k x.2.val) = _
    rw [eval_finiteAdeleNorm, show placesOver₃ k v = {v} from LocalBaseChange₃.placesOver_refl₄ v, Finset.prod_singleton]
    exact localNorm_refl _

theorem isNormPullbackCharacters_refl {C C' : UnitaryIdeleCharacterPair k} (H : IsNormPullbackCharacters (le_refl k) C C') : C'.χ₁ = C.χ₁ ∧ C'.χ₂ = C.χ₂ :=
  ⟨MonoidHom.ext fun a => (H a).1.trans (congrArg C.χ₁ (ideleNorm_refl a)),
    MonoidHom.ext fun a => (H a).2.trans (congrArg C.χ₂ (ideleNorm_refl a))⟩

theorem archCharacters_of_isNormPullbackCharacters {h : k ≤ L} {C : UnitaryIdeleCharacterPair k} {C' : UnitaryIdeleCharacterPair L} (hN : IsNormPullbackCharacters h C C') {l t} (a : ArC (nC h C) l t) : ArC C' l t :=
  fun x => ⟨(congrArg Units.val (hN _).1).trans (a x).1, (congrArg Units.val (hN _).2).trans (a x).2⟩

theorem mat_mono {C' : UnitaryIdeleCharacterPair L} {S S' : Finset (AutomorphicTensorProduct.Pl L)} {A : Isob L} (e : S ⊆ S') (H : Mat C' S A) : Mat C' S' A :=
  ⟨H.1, H.2.1, fun w hw => H.2.2 w fun m => hw (e m)⟩

theorem ram_ex (v : AutomorphicTensorProduct.Pl k) : ∃ η : (Fv k v)ˣ →* ℂˣ, Ram η := by
  obtain ⟨η, c, e, u, o, n⟩ := AutomorphicTensorProduct.exists_ramified_quadratic_character (ptV k v)
  refine ⟨η, c, fun x => ?_, u, ?_, n⟩
  · have e1 : (η x) ^ 2 = 1 := by
      have t := DFunLike.congr_fun e x
      rw [pow_two] at t
      exact (pow_two _).trans t
    have e2 : ((η x : ℂˣ) : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, e1, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one e2 two_ne_zero
  · have e1 : ‖(u : (ptV k v).K)‖ = SymplecticTransfer.qv (ptV k v).v ^ (-WeilDeligneTheory.F.od u) := SymplecticTransfer.norm_of_val (ptV k v).v (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ u)
    exact e1.trans (by rw [o]; simp)

theorem eta_ex (k : Fld) [NumberField k] : ∃ η : ∀ v : AutomorphicTensorProduct.Pl k, (Fv k v)ˣ →* ℂˣ, ∀ v, Ram (η v) :=
  ⟨fun v => (ram_ex v).choose, fun v => (ram_ex v).choose_spec⟩

theorem split_ex (h : k ≤ L) (F : Finset (AutomorphicTensorProduct.Pl k)) : ∃ u, u ∉ F ∧ SplitIn h u := by
  obtain ⟨u, m, n⟩ := (BaseChangeAndInduction.splInf_le h).exists_notMem_finset F
  exact ⟨u, n, m⟩

theorem VF_of_NC_of_IsoZ (m2 : M2) (iz : TateIntegralCharacterIsolation) {h : k ≤ L} {C : UnitaryIdeleCharacterPair k} {S : Finset (AutomorphicTensorProduct.Pl k)} (H : TwistedFunctionalEquations h C S) : VoronoiFormulaOfType h C S := by
  intro C' η ξ Φ hN hR hC hS hI
  refine m2 L C' Φ hS fun ν hν => ?_
  by_cases o : Opp (ovS h S) ξ ν.χ
  · exact H C' η ξ ν hN hR hC hν o Φ hS
  · simp only [Opp, not_forall] at o
    obtain ⟨w, hw, u, hu, e⟩ := o
    refine iz L w (ξ w) _ _ Φ hS (hI w hw) (C'.c₁.mul ν.cont) (C'.c₂.mul ν.cont) ⟨u, hu, ?_, ?_⟩
    · simpa [(C'.unr w u hu).1] using e
    · simpa [(C'.unr w u hu).2] using e

theorem ent_of (m1 : M1) (sb : SchwartzTwoVariableClosure) (C' : UnitaryIdeleCharacterPair L) (ν : Hecke L) (hU : UH ν) (Ψ : V2 L → ℂ) (sΨ : IsAdelicSchwartzBruhat Ψ)
    (dΨ : ∀ t, D0 C' (tr1 t Ψ)) (m : Measure (IdeleGroup₃ L)) (hm : m.IsHaarMeasure) :
    ∃ F, IsDoubleTateContinuation m (C'.χ₁ * ν.χ) (C'.χ₂ * ν.χ) Ψ F := by
  obtain ⟨s2, -, ⟨⟨-, N₁, p₁, r₁⟩, -⟩, -⟩ := sb L Ψ sΨ
  obtain ⟨-, -, ⟨⟨-, N₂, p₂, r₂⟩, -⟩, -⟩ := sb L (swappedFourierTransform Ψ) s2
  obtain ⟨κ, c, H⟩ := m1 L C' m (N₁ * N₂) 0 1 hm (Nat.mul_pos p₁ p₂)
  obtain ⟨A₁, b₁⟩ := r₁ κ
  obtain ⟨A₂, b₂⟩ := r₂ κ
  have up : ∀ {A B : ℝ} {Φ : V2 L → ℂ} {N M : ℕ}, A ≤ B → RankinSelbergTheory.Bd N κ A Φ → RankinSelbergTheory.Bd (N * M) κ B Φ := fun e b x =>
    ⟨(b x).1.trans (mul_le_mul_of_nonneg_right e (Real.rpow_nonneg (by positivity) _)), fun n => ((b x).2 n).mul _⟩
  have b₂' : RankinSelbergTheory.Bd (N₁ * N₂) κ (max A₁ A₂) (swappedFourierTransform Ψ) := by
    rw [mul_comm N₁]; exact up (le_max_right _ _) b₂
  obtain ⟨E, e, -⟩ := H ν Ψ (max A₁ A₂) hU sΨ dΨ (up (le_max_left _ _) b₁) b₂'
  exact ⟨E, e⟩

theorem unC_mul {T : Finset (AutomorphicTensorProduct.Pl L)} {ν : Hecke L} (C' : UnitaryIdeleCharacterPair L) (u : UnC T ν.χ) :
    UnC T (C'.χ₁ * ν.χ) ∧ UnC T (C'.χ₂ * ν.χ) := by
  refine ⟨⟨C'.c₁.mul u.1, fun a => ?_, fun w hw x hx => ?_⟩, ⟨C'.c₂.mul u.1, fun a => ?_, fun w hw x hx => ?_⟩⟩
  · simp [C'.u₁ a, u.2.1 a]
  · simp [(C'.unr w x hx).1, u.2.2 w hw x hx]
  · simp [C'.u₂ a, u.2.1 a]
  · simp [(C'.unr w x hx).2, u.2.2 w hw x hx]
end CyclicBaseChange.E.CharactersOverExtension
end
end
