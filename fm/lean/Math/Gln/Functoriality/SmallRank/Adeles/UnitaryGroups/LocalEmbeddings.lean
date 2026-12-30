import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryWhittaker.FlathStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.UnitaryGroups.Basic
section
open NumberField Matrix Filter
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
namespace Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance rpEmpty : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))⟩
theorem mem_orb (w : Pl E) : w ∈ (orb w).1 := by classical simp [orb]
theorem orb_eq {v : V E} {w : Pl E} (h : w ∈ v.1) : orb w = v := by
  classical
  obtain ⟨u, hu⟩ := v.2
  apply Subtype.ext
  rw [hu] at h ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl
  · rfl
  · show ({cP u, cP (cP u)} : Finset (Pl E)) = {u, cP u}
    rw [show cP (cP u) = u from AutomorphyLiftingStatement.cPl_cPl u]; exact Finset.pair_comm _ _
theorem orb_eq' {v v' : V E} {w : Pl E} (h : w ∈ v.1) (h' : w ∈ v'.1) : v = v' := (orb_eq h).symm.trans (orb_eq h')
open Classical in
def finiteAdeleUpdateOn (O : Finset (Pl E)) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (x : ∀ w : {w // w ∈ O}, Fv E w.1) : AutomorphicRepresentationsGL.FiniteAdeles₄ E :=
  ⟨fun w => if h : w ∈ O then x ⟨w, h⟩ else a w, by
  filter_upwards [a.2, O.finite_toSet.eventually_cofinite_notMem] with w h h'
  rw [dif_neg (show w ∉ O from fun e => h' e)]; exact h⟩
def updateOver (v : V E) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (x : SemilocalCompletion v) : AutomorphicRepresentationsGL.FiniteAdeles₄ E := finiteAdeleUpdateOn v.1 a x
open Classical in
theorem ev_updateOver (v : V E) (a x) (w : Pl E) :
    AutomorphicRepresentationsGL.ev w (updateOver v a x) = if h : w ∈ v.1 then x ⟨w, h⟩ else AutomorphicRepresentationsGL.ev w a := by
  rfl
theorem adeleProjection_apply (v : V E) (x : AdeleRingProduct E) (w : Ov v) : prA v x w = AutomorphicRepresentationsGL.ev w.1 x.2 := rfl
theorem adele_ext_components₂ {x y : AdeleRingProduct E} (h1 : ∀ w, eC w x = eC w y) (h2 : ∀ v : V E, prA v x = prA v y) : x = y :=
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => isEmptyElim w) h1 (AutomorphicRepresentationsGL.ext_ev fun w => by
    have := congrFun (h2 (orb w)) ⟨w, mem_orb w⟩
    rwa [adeleProjection_apply, adeleProjection_apply] at this)
theorem mat_ext {X Y : Matrix ι ι (AdeleRingProduct E)} (h1 : ∀ w, X.map (eC w) = Y.map (eC w))
    (h2 : ∀ v : V E, X.map (prA v) = Y.map (prA v)) : X = Y :=
  Matrix.ext fun a b => adele_ext_components₂ (fun w => by simpa using congrArg (· a b) (h1 w))
    (fun v => by simpa using congrArg (· a b) (h2 v))
theorem mat_complexProjection (w : AutomorphicRepresentationsGL.CP E) (g : AdelicOddUnitary E n) : UnitaryLift.mat (archimedeanProjection w g) = (UnitaryLift.mat g).map (eC w) := rfl
theorem mat_localProjection (v : V E) (g : AdelicOddUnitary E n) : UnitaryLift.mat (pV v g) = (UnitaryLift.mat g).map (prA v) := rfl
theorem adelicGroup_ext_components {g g' : AdelicOddUnitary E n} (h1 : ∀ w, archimedeanProjection w g = archimedeanProjection w g') (h2 : ∀ v, pV v g = pV v g') : g = g' :=
  Subtype.ext (Units.ext (mat_ext (fun w => by rw [← mat_complexProjection, ← mat_complexProjection, h1 w])
    fun v => by rw [← mat_localProjection, ← mat_localProjection, h2 v]))
theorem map_one' {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) : (1 : Matrix ι ι R).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)
def localMatrixEmbedding (v : V E) (M : Matrix ι ι (SemilocalCompletion v)) : Matrix ι ι (AdeleRingProduct E) :=
  of fun a b => ((fun _ => (1 : Matrix ι ι ℝ) a b, fun _ => (1 : Matrix ι ι ℂ) a b),
    updateOver v ((1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) (M a b))
theorem localMatrixEmbedding_map_complexEval (v : V E) (M : Matrix ι ι (SemilocalCompletion v)) (w : AutomorphicRepresentationsGL.CP E) : (localMatrixEmbedding v M).map (eC w) = 1 := by
  ext a b; simp [localMatrixEmbedding, eC]
theorem jMv_self (v : V E) (M : Matrix ι ι (SemilocalCompletion v)) : (localMatrixEmbedding v M).map (prA v) = M := by
  classical
  ext a b : 2
  funext w
  show AutomorphicRepresentationsGL.ev w.1 (updateOver v _ (M a b)) = M a b w
  rw [ev_updateOver, dif_pos w.2]
theorem jMv_ne {v v' : V E} (h : v' ≠ v) (M : Matrix ι ι (SemilocalCompletion v)) : (localMatrixEmbedding v M).map (prA v') = 1 := by
  classical
  ext a b : 2
  funext w
  show AutomorphicRepresentationsGL.ev w.1 (updateOver v _ (M a b)) = (1 : Matrix ι ι (SemilocalCompletion v')) a b w
  rw [ev_updateOver, dif_neg (fun e => h (orb_eq' w.2 e))]
  by_cases e : a = b <;> simp [e, one_apply] <;> rfl
def localMatrixEmbeddingHom (v : V E) : Matrix ι ι (SemilocalCompletion v) →* Matrix ι ι (AdeleRingProduct E) where
  toFun := localMatrixEmbedding v
  map_one' := mat_ext (fun w => by rw [localMatrixEmbedding_map_complexEval, map_one']) fun v' => by
    by_cases h : v' = v
    · subst h; rw [jMv_self, map_one']
    · rw [jMv_ne h, map_one']
  map_mul' M N := mat_ext (fun w => by rw [Matrix.map_mul, localMatrixEmbedding_map_complexEval, localMatrixEmbedding_map_complexEval, localMatrixEmbedding_map_complexEval, one_mul]) fun v' => by
    by_cases h : v' = v
    · subst h; rw [Matrix.map_mul, jMv_self, jMv_self, jMv_self]
    · rw [Matrix.map_mul, jMv_ne h, jMv_ne h, jMv_ne h, one_mul]
def localGroupEmbeddingHom (v : V E) : LocalOddUnitary n v →* AdelicOddUnitary E n :=
  ((Units.map (localMatrixEmbeddingHom v)).comp (UG _).subtype).codRestrict _ fun g => by
    show localMatrixEmbedding v (UnitaryLift.mat g) * OddFormMatrix n (AdeleRingProduct E) * (localMatrixEmbedding v (UnitaryLift.mat g))ᴴ = OddFormMatrix n (AdeleRingProduct E)
    refine mat_ext (fun w => ?_) fun v' => ?_
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), localMatrixEmbedding_map_complexEval]; simp [oddFormMatrix_map]
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v'), oddFormMatrix_map]
      by_cases h : v' = v
      · subst h; rw [jMv_self]; exact g.2
      · rw [jMv_ne h]; simp
theorem mat_jVh (v : V E) (g : LocalOddUnitary n v) : UnitaryLift.mat (localGroupEmbeddingHom v g) = localMatrixEmbedding v (UnitaryLift.mat g) := rfl
theorem pV_localGroupEmbeddingHom (v : V E) (g : LocalOddUnitary n v) : pV v (localGroupEmbeddingHom v g) = g := Subtype.ext (Units.ext (jMv_self v (UnitaryLift.mat g)))
theorem pV_localGroupEmbeddingHom_of_ne {v v' : V E} (h : v' ≠ v) (g : LocalOddUnitary n v) : pV v' (localGroupEmbeddingHom v g) = 1 :=
  Subtype.ext (Units.ext (jMv_ne h (UnitaryLift.mat g)))
theorem pC_localGroupEmbeddingHom (v : V E) (w : AutomorphicRepresentationsGL.CP E) (g : LocalOddUnitary n v) : archimedeanProjection w (localGroupEmbeddingHom v g) = 1 := Subtype.ext (Units.ext (localMatrixEmbedding_map_complexEval v (UnitaryLift.mat g) w))
theorem jV_eq_localGroupEmbeddingHom (v : V E) (g : LocalOddUnitary n v) : finitePlaceInclusion v g = localGroupEmbeddingHom v g := by
  have h : ∃ y : AdelicOddUnitary E n, pV v y = g ∧ (∀ v' ≠ v, pV v' y = 1) ∧ ∀ w, archimedeanProjection w y = 1 :=
    ⟨localGroupEmbeddingHom v g, pV_localGroupEmbeddingHom v g, fun v' h => pV_localGroupEmbeddingHom_of_ne h g, fun w => pC_localGroupEmbeddingHom v w g⟩
  have s := Classical.epsilon_spec h
  refine adelicGroup_ext_components (fun w => (s.2.2 w).trans (pC_localGroupEmbeddingHom v w g).symm) fun v' => ?_
  by_cases e : v' = v
  · subst e; exact s.1.trans (pV_localGroupEmbeddingHom v' g).symm
  · exact (s.2.1 v' e).trans (pV_localGroupEmbeddingHom_of_ne e g).symm
end Pl
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
namespace Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def jMi (x : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) : Matrix ι ι (AdeleRingProduct E) :=
  of fun a b => ((fun _ => (1 : Matrix ι ι ℝ) a b, fun w => x w a b), (1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b)
theorem infiniteMatrixEmbedding_map_complexEval (x : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (w) : (jMi x).map (eC w) = x w := by ext a b; simp [jMi, eC]
theorem infiniteMatrixEmbedding_map_adeleProjection (x : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : V E) : (jMi x).map (prA v) = 1 := by
  ext a b : 2; funext u
  show AutomorphicRepresentationsGL.ev u.1 ((1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) = (1 : Matrix ι ι (SemilocalCompletion v)) a b u
  by_cases e : a = b <;> simp [e, one_apply] <;> rfl
def complexPlacesMatrixHom : (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) →* Matrix ι ι (AdeleRingProduct E) where
  toFun := jMi
  map_one' := mat_ext (fun w => by rw [infiniteMatrixEmbedding_map_complexEval, map_one']; rfl) fun v => by rw [infiniteMatrixEmbedding_map_adeleProjection, map_one']
  map_mul' x y := mat_ext (fun w => by rw [Matrix.map_mul, infiniteMatrixEmbedding_map_complexEval, infiniteMatrixEmbedding_map_complexEval, infiniteMatrixEmbedding_map_complexEval]; rfl) fun v => by
    rw [Matrix.map_mul, infiniteMatrixEmbedding_map_adeleProjection, infiniteMatrixEmbedding_map_adeleProjection, infiniteMatrixEmbedding_map_adeleProjection, one_mul]
def complexPlacesEmbedding₂ : (AutomorphicRepresentationsGL.CP E → RealOddUnitary n) →* AdelicOddUnitary E n :=
  ((Units.map complexPlacesMatrixHom).comp (MulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun w => (UC (OddFormMatrix n ℂ)).subtype.comp (Pi.evalMonoidHom _ w)))).codRestrict _ fun x => by
    show jMi (fun w => (x w).1.val) * OddFormMatrix n (AdeleRingProduct E) * (jMi fun w => (x w).1.val)ᴴ = OddFormMatrix n (AdeleRingProduct E)
    refine mat_ext (fun w => ?_) fun v => ?_
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), infiniteMatrixEmbedding_map_complexEval, oddFormMatrix_map]; exact (x w).2
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v), infiniteMatrixEmbedding_map_adeleProjection, oddFormMatrix_map]; simp
theorem mat_infiniteEmbedding (x : AutomorphicRepresentationsGL.CP E → RealOddUnitary n) : UnitaryLift.mat (complexPlacesEmbedding₂ x) = jMi fun w => (x w).1.val := rfl
theorem complexProjection_infiniteEmbedding (x : AutomorphicRepresentationsGL.CP E → RealOddUnitary n) (w) : archimedeanProjection w (complexPlacesEmbedding₂ x) = x w := Subtype.ext (Units.ext (infiniteMatrixEmbedding_map_complexEval _ w))
theorem localProjection_infiniteEmbedding (x : AutomorphicRepresentationsGL.CP E → RealOddUnitary n) (v : V E) : pV v (complexPlacesEmbedding₂ x) = 1 := Subtype.ext (Units.ext (infiniteMatrixEmbedding_map_adeleProjection _ v))
theorem continuous_complexEval (w : AutomorphicRepresentationsGL.CP E) : Continuous (eC (K := E) w) := (continuous_apply w).comp (continuous_snd.comp continuous_fst)
theorem continuous_adeleProjection (v : V E) : Continuous (prA v) := continuous_pi fun w => (AutomorphicRepresentationsGL.Loc.ev_cont w.1).comp continuous_snd
theorem continuous_complexProjection (w : AutomorphicRepresentationsGL.CP E) : Continuous (archimedeanProjection (E := E) (n := n) w) :=
  continuous_induced_rng.2 ((SymplecticTransfer.glMap_cont (continuous_complexEval w)).comp continuous_subtype_val)
theorem continuous_localProjection₃ (v : V E) : Continuous (pV (E := E) (n := n) v) :=
  continuous_induced_rng.2 ((SymplecticTransfer.glMap_cont (continuous_adeleProjection v)).comp continuous_subtype_val)
theorem continuous_infiniteEmbedding : Continuous (complexPlacesEmbedding₂ (E := E) (n := n)) := by
  refine continuous_unitaryGroup_of_continuous_mat SG_mul_self₂ ?_
  show Continuous fun x : AutomorphicRepresentationsGL.CP E → RealOddUnitary n => jMi fun w => (x w).1.val
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : AutomorphicRepresentationsGL.CP E → RealOddUnitary n => (((fun _ => (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) ℝ) a b, fun w => (x w).1.val a b),
    (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) : AdeleRingProduct E)
  exact (continuous_const.prodMk (continuous_pi fun w =>
    ((Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply w))).matrix_elem a b))).prodMk
      continuous_const
theorem mem_archimedeanSubgroup_iff₂ {g : AdelicOddUnitary E n} : g ∈ ArchimedeanUnitarySubgroup E n ↔ ∀ v, pV v g = 1 := by simp [ArchimedeanUnitarySubgroup, Subgroup.mem_iInf, MonoidHom.mem_ker]
theorem mem_finiteAdelicSubgroup {g : AdelicOddUnitary E n} : g ∈ FiniteAdelicSubgroup E n ↔ ∀ w, archimedeanProjection w g = 1 := by simp [FiniteAdelicSubgroup, Subgroup.mem_iInf, MonoidHom.mem_ker]
theorem complexPlacesEmbedding_mem (x : AutomorphicRepresentationsGL.CP E → RealOddUnitary n) : complexPlacesEmbedding₂ x ∈ ArchimedeanUnitarySubgroup E n := mem_archimedeanSubgroup_iff₂.2 fun v => localProjection_infiniteEmbedding x v
theorem infiniteEmbedding_complexProjection {g : AdelicOddUnitary E n} (h : g ∈ ArchimedeanUnitarySubgroup E n) : complexPlacesEmbedding₂ (fun w => archimedeanProjection w g) = g :=
  adelicGroup_ext_components (fun w => complexProjection_infiniteEmbedding _ w) fun v => (localProjection_infiniteEmbedding _ v).trans (mem_archimedeanSubgroup_iff₂.1 h v).symm
def eInf : (AutomorphicRepresentationsGL.CP E → RealOddUnitary n) ≃ₜ* ArchimedeanUnitarySubgroup E n where
  toFun x := ⟨complexPlacesEmbedding₂ x, complexPlacesEmbedding_mem x⟩
  invFun g w := archimedeanProjection w g.1
  left_inv x := funext fun w => complexProjection_infiniteEmbedding x w
  right_inv g := Subtype.ext (infiniteEmbedding_complexProjection g.2)
  map_mul' x y := Subtype.ext (map_mul complexPlacesEmbedding₂ x y)
  continuous_toFun := continuous_infiniteEmbedding.subtype_mk _
  continuous_invFun := continuous_pi fun w => (continuous_complexProjection w).comp continuous_subtype_val
theorem complexProjection_archimedeanEquiv (x : AutomorphicRepresentationsGL.CP E → RealOddUnitary n) (w) : archimedeanProjection w (eInf x).1 = x w := complexProjection_infiniteEmbedding x w
theorem archimedean_mul_comm_finiteAdelic {a b : AdelicOddUnitary E n} (ha : a ∈ ArchimedeanUnitarySubgroup E n) (hb : b ∈ FiniteAdelicSubgroup E n) : a * b = b * a :=
  adelicGroup_ext_components (fun w => by rw [map_mul, map_mul, mem_finiteAdelicSubgroup.1 hb w, one_mul, mul_one])
    fun v => by rw [map_mul, map_mul, mem_archimedeanSubgroup_iff₂.1 ha v, one_mul, mul_one]
def iP (g : AdelicOddUnitary E n) : AdelicOddUnitary E n := complexPlacesEmbedding₂ fun w => archimedeanProjection w g
theorem continuous_infinitePart : Continuous (iP (E := E) (n := n)) := continuous_infiniteEmbedding.comp (continuous_pi fun w => continuous_complexProjection w)
theorem fP_mem (g : AdelicOddUnitary E n) : (iP g)⁻¹ * g ∈ FiniteAdelicSubgroup E n :=
  mem_finiteAdelicSubgroup.2 fun w => by rw [map_mul, map_inv, iP, complexProjection_infiniteEmbedding, inv_mul_cancel]
def eProd : ArchimedeanUnitarySubgroup E n × FiniteAdelicSubgroup E n ≃ₜ* AdelicOddUnitary E n where
  toFun x := x.1.1 * x.2.1
  invFun g := (⟨iP g, complexPlacesEmbedding_mem _⟩, ⟨(iP g)⁻¹ * g, fP_mem g⟩)
  left_inv x := by
    have e : iP (x.1.1 * x.2.1) = x.1.1 := adelicGroup_ext_components (fun w => by rw [iP, complexProjection_infiniteEmbedding, map_mul, mem_finiteAdelicSubgroup.1 x.2.2 w, mul_one])
      fun v => by rw [iP, localProjection_infiniteEmbedding, mem_archimedeanSubgroup_iff₂.1 x.1.2 v]
    exact Prod.ext (Subtype.ext e) (Subtype.ext (by simp only [e, inv_mul_cancel_left]))
  right_inv g := mul_inv_cancel_left _ _
  map_mul' x y := by
    show x.1.1 * y.1.1 * (x.2.1 * y.2.1) = x.1.1 * x.2.1 * (y.1.1 * y.2.1)
    rw [mul_assoc, mul_assoc, ← mul_assoc y.1.1, archimedean_mul_comm_finiteAdelic y.1.2 x.2.2]; simp only [mul_assoc]
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (continuous_infinitePart.subtype_mk _).prodMk ((continuous_infinitePart.inv.mul continuous_id).subtype_mk _)
theorem eProd_apply (x : ArchimedeanUnitarySubgroup E n × FiniteAdelicSubgroup E n) : eProd x = x.1.1 * x.2.1 := rfl
open Classical in
def jCh (w : AutomorphicRepresentationsGL.CP E) : RealOddUnitary n →* AdelicOddUnitary E n := complexPlacesEmbedding₂.comp (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP E => RealOddUnitary n) w)
open Classical in
theorem complexProjection_complexEmbeddingHom (w : AutomorphicRepresentationsGL.CP E) (g : RealOddUnitary n) : archimedeanProjection w (jCh w g) = g := by
  rw [jCh, MonoidHom.comp_apply, complexProjection_infiniteEmbedding, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
open Classical in
theorem complexProjection_complexEmbeddingHom_of_ne {w w' : AutomorphicRepresentationsGL.CP E} (h : w' ≠ w) (g : RealOddUnitary n) : archimedeanProjection w' (jCh w g) = 1 := by
  rw [jCh, MonoidHom.comp_apply, complexProjection_infiniteEmbedding, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h]
theorem localProjection_complexEmbeddingHom (w : AutomorphicRepresentationsGL.CP E) (v : V E) (g : RealOddUnitary n) : pV v (jCh w g) = 1 := localProjection_infiniteEmbedding _ v
open Classical in
theorem jCh_cont (w : AutomorphicRepresentationsGL.CP E) : Continuous (jCh (E := E) (n := n) w) :=
  continuous_infiniteEmbedding.comp (continuous_mulSingle (A := fun _ : AutomorphicRepresentationsGL.CP E => RealOddUnitary n) w :)
theorem complexEmbedding_eq_hom (w : AutomorphicRepresentationsGL.CP E) (g : RealOddUnitary n) : archimedeanInclusion₂ w g = jCh w g := by
  have h : ∃ y : AdelicOddUnitary E n, archimedeanProjection w y = g ∧ (∀ w' ≠ w, archimedeanProjection w' y = 1) ∧ ∀ v, pV v y = 1 :=
    ⟨jCh w g, complexProjection_complexEmbeddingHom w g, fun w' h => complexProjection_complexEmbeddingHom_of_ne h g, fun v => localProjection_complexEmbeddingHom w v g⟩
  have s := Classical.epsilon_spec h
  refine adelicGroup_ext_components (fun w' => ?_) fun v => (s.2.2 v).trans (localProjection_complexEmbeddingHom w v g).symm
  by_cases e : w' = w
  · subst e; exact s.1.trans (complexProjection_complexEmbeddingHom w' g).symm
  · exact (s.2.1 w' e).trans (complexProjection_complexEmbeddingHom_of_ne e g).symm
end Pl
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
namespace Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
instance continuousStar_localAlgebra (v : V E) : ContinuousStar (SemilocalCompletion v) :=
  ⟨by
    show Continuous fun x : SemilocalCompletion v => cV v x
    refine continuous_pi fun w => ?_
    exact (DefiniteUnitaryGroup.continuous_localConj (cA E) (AutomorphyLiftingStatement.cPl_cPl w.1)).comp (continuous_apply (cO w))⟩
theorem isClosed_localUnitaryGroup (v : V E) (S : Matrix ι ι (SemilocalCompletion v)) : IsClosed (UnitaryLift.UG S : Set (GL ι (SemilocalCompletion v))) :=
  isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_val.matrix_conjTranspose)
    continuous_const
theorem continuous_glComponent {v : V E} (w : Ov v) : Continuous (gw (ι := ι) w) := SymplecticTransfer.glMap_cont (continuous_apply w)
def KAc (v : V E) (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : Subgroup (GL ι (SemilocalCompletion v)) :=
  ⨅ w : Ov v, (SymplecticTransfer.PrincipalCongruenceSubgroupGL w.1 ι m).comap (gw w)
theorem mem_semilocalCongruenceSubgroup {v : V E} {m : ℕ} {g : GL ι (SemilocalCompletion v)} : g ∈ KAc v ι m ↔ ∀ w, gw w g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w.1 ι m := by
  simp [KAc, Subgroup.mem_iInf, Subgroup.mem_comap]
theorem semilocalCongruenceSubgroup_zero (v : V E) : KAc v ι 0 = UnitaryLift.SemilocalIntegralGL ι v := by simp only [KAc, UnitaryLift.SemilocalIntegralGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero]
theorem semilocalCongruenceSubgroup_antitone (v : V E) : Antitone (KAc v ι) := fun a b h g hg =>
  mem_semilocalCongruenceSubgroup.2 fun w => SymplecticTransfer.principalCongruenceSubgroupGL_anti h (mem_semilocalCongruenceSubgroup.1 hg w)
theorem isOpen_semilocalCongruenceSubgroup (v : V E) (m : ℕ) : IsOpen (KAc v ι m : Set (GL ι (SemilocalCompletion v))) := by
  rw [KAc, Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun w => (SymplecticTransfer.principalCongruenceSubgroupGL_open m).preimage (continuous_glComponent w)
theorem isClosed_semilocalCongruenceSubgroup (v : V E) (m : ℕ) : IsClosed (KAc v ι m : Set (GL ι (SemilocalCompletion v))) := by
  rw [KAc, Subgroup.coe_iInf]; exact isClosed_iInter fun w => (SymplecticTransfer.principalCongruenceSubgroupGL_compact m).isClosed.preimage (continuous_glComponent w)
theorem isCompact_semilocalCongruenceSubgroup (v : V E) (m : ℕ) : IsCompact (KAc v ι m : Set (GL ι (SemilocalCompletion v))) := by
  have hQ : IsCompact (Set.univ.pi fun w : Ov v => {x : Fv E w.1 | ‖x‖ ≤ 1} : Set (SemilocalCompletion v)) :=
    isCompact_univ_pi fun w => SymplecticTransfer.isCompact_int w.1
  have hB : IsCompact (Set.univ.pi fun _ : ι => Set.univ.pi fun _ : ι =>
      (Set.univ.pi fun w : Ov v => {x : Fv E w.1 | ‖x‖ ≤ 1} : Set (SemilocalCompletion v)) : Set (Matrix ι ι (SemilocalCompletion v))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hQ
  refine ((SymplecticTransfer.gl_closedEmb (ι := ι)).isCompact_preimage (hB.prod hB)).of_isClosed_subset (isClosed_semilocalCongruenceSubgroup v m)
    fun g hg => ?_
  have h := mem_semilocalCongruenceSubgroup.1 hg
  exact ⟨fun i _ j _ w _ => (SymplecticTransfer.mem_integralGLSubgroup.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ (h w))).1 i j,
    fun i _ j _ w _ => (SymplecticTransfer.mem_integralGLSubgroup.1 (SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ (h w))).2 i j⟩
def Ψ (v : V E) (g : GL ι (SemilocalCompletion v)) : ∀ w : Ov v, GL ι (Fv E w.1) := fun w => gw w g
theorem Ψ_ind (v : V E) : IsInducing (Ψ (ι := ι) v) := by
  let T : (∀ w : Ov v, GL ι (Fv E w.1)) → Matrix ι ι (SemilocalCompletion v) × Matrix ι ι (SemilocalCompletion v) := fun h =>
    (of fun i j w => (h w).val i j, of fun i j w => (h w)⁻¹.val i j)
  have hT : Continuous T := by
    refine Continuous.prodMk (continuous_pi fun i => continuous_pi fun j => continuous_pi fun w => ?_)
      (continuous_pi fun i => continuous_pi fun j => continuous_pi fun w => ?_)
    · exact (Units.continuous_val.comp (continuous_apply w)).matrix_elem i j
    · exact ((Units.continuous_val.comp continuous_inv).comp (continuous_apply w)).matrix_elem i j
  have hΨ : Continuous (Ψ (ι := ι) v) := continuous_pi fun w => continuous_glComponent w
  have e : T ∘ Ψ v = fun g : GL ι (SemilocalCompletion v) => ((g.val, (g⁻¹).val) : Matrix ι ι (SemilocalCompletion v) × Matrix ι ι (SemilocalCompletion v)) := rfl
  exact IsInducing.of_comp hΨ hT (e ▸ (SymplecticTransfer.gl_closedEmb (ι := ι)).isInducing)
theorem exists_semilocalCongruenceSubgroup_subset (v : V E) {u : Set (GL ι (SemilocalCompletion v))} (hu : u ∈ 𝓝 1) : ∃ m, (KAc v ι m : Set _) ⊆ u := by
  rw [(Ψ_ind v).nhds_eq_comap, Filter.mem_comap] at hu
  obtain ⟨t, ht, hts⟩ := hu
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨I, -, s, hs, hst⟩ := ht
  have hs' : ∀ w : Ov v, s w ∈ 𝓝 (1 : GL ι (Fv E w.1)) := fun w => by
    have := hs w; rwa [show Ψ v 1 w = 1 from map_one _] at this
  choose m hm using fun w => SymplecticTransfer.exists_principalCongruenceSubgroupGL (hs' w)
  refine ⟨Finset.univ.sup m, fun g hg => hts (hst fun w _ => hm w _ ?_)⟩
  exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (Finset.le_sup (Finset.mem_univ w)) (mem_semilocalCongruenceSubgroup.1 hg w)
def LocalUnitaryCongruenceSubgroup (n : ℕ) (v : V E) (m : ℕ) : Subgroup (LocalOddUnitary n v) := (KAc v (OddUnitaryIndex n) m).subgroupOf _
theorem mem_localUnitaryCongruenceSubgroup {v : V E} {m : ℕ} {g : LocalOddUnitary n v} : g ∈ LocalUnitaryCongruenceSubgroup n v m ↔ ∀ w, gw w g.1 ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w.1 (OddUnitaryIndex n) m :=
  Subgroup.mem_subgroupOf.trans mem_semilocalCongruenceSubgroup
theorem Kc_zero_eq_KG (v : V E) : LocalUnitaryCongruenceSubgroup n v 0 = OddUnitaryIntegralPoints n v := by rw [LocalUnitaryCongruenceSubgroup, semilocalCongruenceSubgroup_zero]; rfl
theorem isOpen_localUnitaryCongruenceSubgroup (v : V E) (m : ℕ) : IsOpen (LocalUnitaryCongruenceSubgroup n v m : Set (LocalOddUnitary n v)) :=
  (isOpen_semilocalCongruenceSubgroup v m).preimage continuous_subtype_val
theorem isCompact_localUnitaryCongruenceSubgroup (v : V E) (m : ℕ) : IsCompact (LocalUnitaryCongruenceSubgroup n v m : Set (LocalOddUnitary n v)) :=
  (isClosed_localUnitaryGroup v (OddFormMatrix n (SemilocalCompletion v))).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_semilocalCongruenceSubgroup v m)
theorem exists_localUnitaryCongruenceSubgroup_subset (v : V E) (U : Set (LocalOddUnitary n v)) (hU : U ∈ 𝓝 (1 : LocalOddUnitary n v)) : ∃ m, ∀ k ∈ LocalUnitaryCongruenceSubgroup n v m, k ∈ U := by
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hU
  obtain ⟨u, hu, hsub⟩ := hU
  obtain ⟨m, hm⟩ := exists_semilocalCongruenceSubgroup_subset v hu
  exact ⟨m, fun k hk => hsub (hm (Subgroup.mem_subgroupOf.1 hk))⟩
end Pl
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
namespace Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem cof_orb {P : V E → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ w in cofinite, P (orb w) := by
  rw [Filter.eventually_cofinite] at h ⊢
  exact (h.biUnion fun v _ => v.1.finite_toSet).subset fun w hw => Set.mem_biUnion hw (mem_orb w)
theorem ae_V {Q : Pl E → Prop} (h : ∀ᶠ w in cofinite, Q w) : ∀ᶠ v : V E in cofinite, ∀ w : Ov v, Q w.1 := by
  rw [Filter.eventually_cofinite] at h ⊢
  refine (h.image orb).subset fun v hv => ?_
  simp only [Set.mem_ofPred_eq, not_forall] at hv
  obtain ⟨w, hw⟩ := hv
  exact ⟨w.1, hw, orb_eq w.2⟩
def FinitePartGL (h : FiniteAdelicSubgroup E n) : GL (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := GeneralLinearGroup.map (RingHom.snd (ArchimedeanCompletionProduct E) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) h.1.1
theorem Fp_cont : Continuous (FinitePartGL (E := E) (n := n)) :=
  (SymplecticTransfer.glMap_cont continuous_snd).comp (continuous_subtype_val.comp continuous_subtype_val)
theorem cp_Fp_eq_gw_pV (h : FiniteAdelicSubgroup E n) {v : V E} (w : Ov v) : AutomorphicRepresentationsGL.Loc.cp w.1 (FinitePartGL h) = gw w (pV v h.1).1 := rfl
def finiteAdelicMatrixEmbedding (M : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) : Matrix ι ι (AdeleRingProduct E) :=
  of fun a b => ((fun _ => (1 : Matrix ι ι ℝ) a b, fun _ => (1 : Matrix ι ι ℂ) a b), M a b)
theorem finiteAdelicMatrixEmbedding_map_complexEval (M : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (w : AutomorphicRepresentationsGL.CP E) : (finiteAdelicMatrixEmbedding M).map (eC w) = 1 := by ext a b; simp [finiteAdelicMatrixEmbedding, eC]
theorem finiteAdelicMatrixEmbedding_map_adeleProjection (M : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) (v : V E) : (finiteAdelicMatrixEmbedding M).map (prA v) = M.map (prf v) := rfl
def finiteAdelicMatrixEmbeddingHom : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* Matrix ι ι (AdeleRingProduct E) where
  toFun := finiteAdelicMatrixEmbedding
  map_one' := mat_ext (fun w => by rw [finiteAdelicMatrixEmbedding_map_complexEval, map_one']) fun v => by rw [finiteAdelicMatrixEmbedding_map_adeleProjection, map_one', map_one']
  map_mul' M N := mat_ext (fun w => by rw [Matrix.map_mul, finiteAdelicMatrixEmbedding_map_complexEval, finiteAdelicMatrixEmbedding_map_complexEval, finiteAdelicMatrixEmbedding_map_complexEval, one_mul])
    fun v => by rw [Matrix.map_mul, finiteAdelicMatrixEmbedding_map_adeleProjection, finiteAdelicMatrixEmbedding_map_adeleProjection, finiteAdelicMatrixEmbedding_map_adeleProjection, Matrix.map_mul]
def sG : GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E) →* GL ι (AdeleRingProduct E) := Units.map finiteAdelicMatrixEmbeddingHom
theorem continuous_sG : Continuous (sG (E := E) (ι := ι)) :=
  SymplecticTransfer.cont_gl (fun i j => continuous_const.prodMk (Units.continuous_val.matrix_elem i j))
    fun i j => continuous_const.prodMk ((Units.continuous_val.comp continuous_inv).matrix_elem i j)
theorem sG_Fp_eq_val (h : FiniteAdelicSubgroup E n) : sG (FinitePartGL h) = h.1.1 := Units.ext (mat_ext (fun w => by
    show (finiteAdelicMatrixEmbedding (FinitePartGL h).val).map (eC w) = (UnitaryLift.mat h.1).map (eC w)
    have := congrArg UnitaryLift.mat (mem_finiteAdelicSubgroup.1 h.2 w)
    rw [mat_complexProjection] at this; rw [this, finiteAdelicMatrixEmbedding_map_complexEval]; rfl) fun v => rfl)
theorem Fp_inj : Function.Injective (FinitePartGL (E := E) (n := n)) := fun a b e =>
  Subtype.ext (Subtype.ext (by rw [← sG_Fp_eq_val, ← sG_Fp_eq_val, e]))
theorem Fp_emb : IsClosedEmbedding (FinitePartGL (E := E) (n := n)) := by
  have hi : IsInducing (FinitePartGL (E := E) (n := n)) := by
    refine IsInducing.of_comp Fp_cont continuous_sG ?_
    have e : sG ∘ FinitePartGL (E := E) (n := n) = fun h => h.1.1 := funext sG_Fp_eq_val
    rw [e]; exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hr : Set.range (FinitePartGL (E := E) (n := n)) = sG ⁻¹' (UnitaryLift.UG (OddFormMatrix n (AdeleRingProduct E)) : Set (GL (OddUnitaryIndex n) (AdeleRingProduct E))) := by
    ext b
    refine ⟨?_, fun hb => ?_⟩
    · rintro ⟨h, rfl⟩
      show sG (FinitePartGL h) ∈ (UnitaryLift.UG (OddFormMatrix n (AdeleRingProduct E)) : Set (GL (OddUnitaryIndex n) (AdeleRingProduct E)))
      rw [sG_Fp_eq_val]; exact h.1.2
    · refine ⟨⟨⟨sG b, hb⟩, mem_finiteAdelicSubgroup.2 fun w => Subtype.ext (Units.ext (finiteAdelicMatrixEmbedding_map_complexEval b.val w))⟩, Units.ext ?_⟩
      ext i j; rfl
  exact ⟨⟨hi, Fp_inj⟩, hr ▸ (isClosed_unitaryGroup _).preimage continuous_sG⟩
def congruenceBoxGL (m : Pl E → ℕ) : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := {g | ∀ w, AutomorphicRepresentationsGL.Loc.cp w g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w ι (m w)}
theorem isCompact_congruenceBoxGL (m : Pl E → ℕ) : IsCompact (congruenceBoxGL (ι := ι) (E := E) m) :=
  AutomorphicRepresentationsGL.Loc.Kf_compact.of_isClosed_subset (by
    rw [congruenceBoxGL, Set.ofPred_forall]; exact isClosed_iInter fun w => (SymplecticTransfer.principalCongruenceSubgroupGL_compact _).isClosed.preimage (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ w))
    fun g h => AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ (h w)
theorem Kf_open : IsOpen (AutomorphicRepresentationsGL.Loc.Kf E ι : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) := by
  have : (AutomorphicRepresentationsGL.Loc.Kf E ι : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) =
      ⋂ a, ⋂ b, {g | g.val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E} ∩ {g | (g⁻¹).val a b ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E} := Set.ext fun g => by
    simp only [SetLike.mem_coe, AutomorphicRepresentationsGL.Loc.mem_Kf, mem_integralGLSubgroup, Set.mem_iInter]
    exact ⟨fun h a b => ⟨fun v => (h v).1 a b, fun v => (h v).2 a b⟩,
      fun h v => ⟨fun a b => (h a b).1 v, fun a b => (h a b).2 v⟩⟩
  rw [this]
  exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
    (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (gl_entry_cont a b)).inter (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (gl_inv_entry_cont a b))
theorem isOpen_congruenceBoxGL (m : Pl E → ℕ) (hm : ∀ᶠ w in cofinite, m w = 0) : IsOpen (congruenceBoxGL (ι := ι) (E := E) m) := by
  have e : congruenceBoxGL (ι := ι) m = (AutomorphicRepresentationsGL.Loc.Kf E ι : Set _) ∩ ⋂ w ∈ {w | ¬ m w = 0},
      AutomorphicRepresentationsGL.Loc.cp w ⁻¹' (SymplecticTransfer.PrincipalCongruenceSubgroupGL w ι (m w) : Set (GL ι (Fv E w))) := by
    ext g; simp only [Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨fun h => ⟨AutomorphicRepresentationsGL.Loc.mem_Kf.2 fun w => SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _ (h w), fun w _ => h w⟩, fun h w => ?_⟩
    by_cases hw : m w = 0
    · rw [hw, SymplecticTransfer.principalCongruenceSubgroupGL_zero]; exact AutomorphicRepresentationsGL.Loc.mem_Kf.1 h.1 w
    · exact h.2 w hw
  rw [e]
  exact Kf_open.inter (Set.Finite.isOpen_biInter hm fun w _ => (SymplecticTransfer.principalCongruenceSubgroupGL_open _).preimage (AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ w))
theorem exists_congruenceBoxGL_subset {t : Set (GL ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E))} (ht : t ∈ 𝓝 1) : ∃ m : Pl E →₀ ℕ, congruenceBoxGL (ι := ι) m ⊆ t := by
  obtain ⟨m, hm⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact (V := fun m : Pl E →₀ ℕ => congruenceBoxGL (ι := ι) (E := E) m)
    (directed_of_isDirected_le fun a b (h : a ≤ b) _ hg w => SymplecticTransfer.principalCongruenceSubgroupGL_anti (Finsupp.le_def.1 h w) (hg w))
    (fun m => isCompact_congruenceBoxGL m) (U := t) fun x hx => by
      obtain rfl : x = 1 := AutomorphicRepresentationsGL.Loc.gl_ext fun w => by
        rw [map_one]
        refine Specializes.eq ?_
        rw [specializes_iff_pure, SymplecticTransfer.principalCongruenceSubgroupGL_basis.ge_iff]
        intro k _
        simpa using Set.mem_iInter.1 hx (Finsupp.single w k) w
      exact ht
  exact ⟨m, hm⟩
theorem box_eq (m : V E → ℕ) : {h : FiniteAdelicSubgroup E n | ∀ v, pV v h.1 ∈ LocalUnitaryCongruenceSubgroup n v (m v)} = FinitePartGL ⁻¹' congruenceBoxGL fun w => m (orb w) := by
  ext h
  refine ⟨fun hh w => ?_, fun hh v => mem_localUnitaryCongruenceSubgroup.2 fun w => ?_⟩
  · rw [cp_Fp_eq_gw_pV h (v := orb w) ⟨w, mem_orb w⟩]; exact mem_localUnitaryCongruenceSubgroup.1 (hh (orb w)) _
  · have this : AutomorphicRepresentationsGL.Loc.cp w.1 (FinitePartGL h) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w.1 (OddUnitaryIndex n) (m (orb w.1)) := hh w.1
    rw [cp_Fp_eq_gw_pV h w] at this
    rwa [show m (orb w.1) = m v from congrArg m (orb_eq w.2)] at this
end Pl
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
namespace Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
theorem updateOver_cont (v : V E) (c : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (hc : ∀ w, ‖AutomorphicRepresentationsGL.ev w c‖ ≤ 1) : Continuous (updateOver v c) := by
  classical
  refine AutomorphicRepresentationsGL.continuous_finiteAdeles_of_components₃ v.1 (fun x w hw => by rw [ev_updateOver, dif_neg hw]; exact hc w) fun w => ?_
  by_cases h : w ∈ v.1
  · simp only [ev_updateOver, dif_pos h]; exact continuous_apply _
  · simp only [ev_updateOver, dif_neg h]; exact continuous_const
theorem jVh_cont (v : V E) : Continuous (localGroupEmbeddingHom (E := E) (n := n) v) := by
  refine continuous_unitaryGroup_of_continuous_mat SG_mul_self₂ ?_
  show Continuous fun g : LocalOddUnitary n v => localMatrixEmbedding v (UnitaryLift.mat g)
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun g : LocalOddUnitary n v => (((fun _ => (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) ℝ) a b, fun _ => (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) ℂ) a b),
    updateOver v ((1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) (UnitaryLift.mat g a b)) : AdeleRingProduct E)
  refine continuous_const.prodMk ((updateOver_cont v _ fun w => ?_).comp
    ((Units.continuous_val.comp continuous_subtype_val).matrix_elem a b))
  rw [one_apply]; split_ifs <;> simp
variable (E n) in
def rpG : LocalHarmonicAnalysis.RestrictedProductData (V E) (fun v => LocalOddUnitary n v) (FiniteAdelicSubgroup E n) where
  Kc v m := LocalUnitaryCongruenceSubgroup n v m
  CompactOpenSubgroupIsOpen v m := isOpen_localUnitaryCongruenceSubgroup v m
  CompactOpenSubgroupIsCompact v m := isCompact_localUnitaryCongruenceSubgroup v m
  CompactOpenSubgroupBasis v := exists_localUnitaryCongruenceSubgroup_subset v
  ev v := (pV v).comp (FiniteAdelicSubgroup E n).subtype
  ev_cont v := (continuous_localProjection₃ v).comp continuous_subtype_val
  emb v := (localGroupEmbeddingHom v).codRestrict (FiniteAdelicSubgroup E n) fun g => mem_finiteAdelicSubgroup.2 fun w => pC_localGroupEmbeddingHom v w g
  emb_cont v := (jVh_cont v).subtype_mk _
  ev_emb v g := pV_localGroupEmbeddingHom v g
  ev_ne v v' g h := pV_localGroupEmbeddingHom_of_ne h g
  ext h h' e := Subtype.ext (adelicGroup_ext_components (fun w => (mem_finiteAdelicSubgroup.1 h.2 w).trans (mem_finiteAdelicSubgroup.1 h'.2 w).symm) e)
  ae h := by
    filter_upwards [ae_V (AutomorphicRepresentationsGL.Loc.eventually_localComponent_mem_integral₂ (FinitePartGL h))] with v hv
    show pV v h.1 ∈ LocalUnitaryCongruenceSubgroup n v 0
    exact mem_localUnitaryCongruenceSubgroup.2 fun w => by rw [← cp_Fp_eq_gw_pV h w, SymplecticTransfer.principalCongruenceSubgroupGL_zero]; exact hv w
  box_cpt m := by
    show IsCompact {h : FiniteAdelicSubgroup E n | ∀ v, pV v h.1 ∈ LocalUnitaryCongruenceSubgroup n v (m v)}
    rw [box_eq]; exact Fp_emb.isCompact_preimage (isCompact_congruenceBoxGL _)
  box_open m hm := by
    show IsOpen {h : FiniteAdelicSubgroup E n | ∀ v, pV v h.1 ∈ LocalUnitaryCongruenceSubgroup n v (m v)}
    rw [box_eq]; exact (isOpen_congruenceBoxGL _ (cof_orb hm)).preimage Fp_cont
  basis U hU := by
    rw [Fp_emb.isInducing.nhds_eq_comap, Filter.mem_comap] at hU
    obtain ⟨t, ht, hts⟩ := hU
    rw [show FinitePartGL (1 : FiniteAdelicSubgroup E n) = 1 from map_one _] at ht
    obtain ⟨m', hm'⟩ := exists_congruenceBoxGL_subset ht
    refine ⟨fun v => Finset.univ.sup fun w : Ov v => m' w.1, ?_, fun h hh => hts (hm' fun w => ?_)⟩
    · rw [Filter.eventually_cofinite]
      refine ((m'.hasFiniteSupport).image orb).subset fun v hv => ?_
      have : ∃ w : Ov v, m' w.1 ≠ 0 := by
        by_contra hc; push Not at hc
        exact hv ((Finset.sup_eq_bot_iff _ _).2 fun w _ => hc w)
      obtain ⟨w, hw⟩ := this
      exact ⟨w.1, hw, orb_eq w.2⟩
    · have this : AutomorphicRepresentationsGL.Loc.cp w (FinitePartGL h) ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL w (OddUnitaryIndex n) (Finset.univ.sup fun w' : Ov (orb w) => m' w'.1) :=
        mem_localUnitaryCongruenceSubgroup.1 (hh (orb w)) ⟨w, mem_orb w⟩
      exact SymplecticTransfer.principalCongruenceSubgroupGL_anti (Finset.le_sup (f := fun w' : Ov (orb w) => m' w'.1) (Finset.mem_univ ⟨w, mem_orb w⟩)) this
theorem unitaryRestrictedProduct_ev (v : V E) (h : FiniteAdelicSubgroup E n) : (rpG E n).ev v h = pV v h.1 := rfl
theorem unitaryRestrictedProduct_congruenceSubgroup_zero (v : V E) : (rpG E n).Kc v 0 = OddUnitaryIntegralPoints n v := Kc_zero_eq_KG v
theorem unitaryRestrictedProduct_emb (v : V E) (g : LocalOddUnitary n v) : ((rpG E n).emb v g).1 = localGroupEmbeddingHom v g := rfl
end Pl
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
namespace Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (ψ : UnramifiedTraceCharacter E)
theorem star_upd_eq_upd_conj (w : Pl E) (x : Fv E w) : star (AutomorphicRepresentationsGL.upd w 0 x) = AutomorphicRepresentationsGL.upd (cP w) 0 (cL rfl x) := by
  refine AutomorphicRepresentationsGL.ext_ev fun u => ?_
  by_cases hu : u = cP w
  · subst hu
    rw [AutomorphicRepresentationsGL.ev_update_self]
    exact (DefiniteUnitaryGroup.c_apply (cA E) (rfl : AutomorphyLiftingStatement.conjPlace E w = cP w) _).trans (congrArg _ (AutomorphicRepresentationsGL.ev_update_self _ _ _))
  · rw [AutomorphicRepresentationsGL.ev_update_ne hu, map_zero]
    have h2 : cP u ≠ w := fun e => hu (by rw [← e]; exact (AutomorphyLiftingStatement.cPl_cPl u).symm)
    refine (DefiniteUnitaryGroup.c_apply (cA E) (AutomorphyLiftingStatement.cPl_cPl u) _).trans ?_
    rw [show (AutomorphicRepresentationsGL.upd w 0 x) (cP u) = 0 from (AutomorphicRepresentationsGL.ev_update_ne h2 _ _).trans (map_zero _)]
    exact map_zero _
theorem loc_eq' (w : Pl E) (x : Fv E w) : (ψ.loc w x : ℂ) = ψ.χ (0, AutomorphicRepresentationsGL.upd w 0 x) := (ψ.loc_eq w x).symm
theorem ev_alg (w : Pl E) (e : E) : AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) e) = toV w e := rfl
theorem norm_toCompletion_le_one (w : Pl E) (b : 𝓞 E) : ‖toV w (b : E)‖ ≤ 1 := by
  have hv : Valued.v (toV w (b : E)) = w.valuation E b := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _
  rw [Valued.toNormedField.norm_le_one_iff, hv]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
theorem norm_toCompletion_eq_one (w : Pl E) (e : E) (h : w.valuation E e = 1) : ‖toV w e‖ = 1 := by
  have h1 : Valued.v (toV w e) = 1 :=
    (IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w e).trans h
  refine le_antisymm (Valued.toNormedField.norm_le_one_iff.2 h1.le) (not_lt.1 fun hl => ?_)
  have := Valued.toNormedField.norm_lt_one_iff.1 hl
  rw [h1] at this; exact lt_irrefl _ this
theorem localCharacter_admissible_of_unramified (hU : Unr E) (v : V E) : IsUnramifiedAdditiveDatum (ψ.at v) where
  cont w := by
    have hc : Continuous fun x => ψ.χ (0, AutomorphicRepresentationsGL.upd w.1 0 x) :=
      ψ.ps.cont.comp (continuous_const.prodMk (AutomorphicRepresentationsGL.continuous_update_finiteAdele w.1 (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).zero_mem))
    refine continuous_induced_rng.2 ?_
    simp only [UnramifiedTraceCharacter.at]
    have e : (Subtype.val ∘ ⇑(ψ.loc w.1)) = fun x => ψ.χ (0, AutomorphicRepresentationsGL.upd w.1 0 x) := funext fun x => loc_eq' ψ w.1 x
    exact (congrArg Continuous e).mpr hc
  ne w h := by
    have key : ∀ y : AdeleRingProduct E, ψ.χ (y * ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd w.1 0 1)) = 1 := fun y => by
      have : y * ((0 : ArchimedeanCompletionProduct E), AutomorphicRepresentationsGL.upd w.1 0 1) = (0, AutomorphicRepresentationsGL.upd w.1 0 (AutomorphicRepresentationsGL.ev w.1 y.2)) := Prod.ext (mul_zero _)
        (AutomorphicRepresentationsGL.ext_ev fun u => by
          show AutomorphicRepresentationsGL.ev u (y.2 * AutomorphicRepresentationsGL.upd w.1 0 1) = AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd w.1 0 (AutomorphicRepresentationsGL.ev w.1 y.2))
          by_cases hu : u = w.1
          · subst hu; rw [map_mul, AutomorphicRepresentationsGL.ev_update_self, AutomorphicRepresentationsGL.ev_update_self, mul_one]
          · rw [map_mul, AutomorphicRepresentationsGL.ev_update_ne hu, AutomorphicRepresentationsGL.ev_update_ne hu, map_zero, mul_zero])
      rw [this, ← loc_eq', show ψ.loc w.1 = 1 from h]; simp
    have := congrArg (fun a : AdeleRingProduct E => AutomorphicRepresentationsGL.ev w.1 a.2) (ψ.ps.nd _ key)
    simp [AutomorphicRepresentationsGL.ev_update_self] at this
  cj w x := Circle.coe_injective (by
    show (ψ.loc (cP w.1) (cL rfl x) : ℂ) = ψ.loc w.1 x
    rw [loc_eq', loc_eq', ← star_upd_eq_upd_conj, ← ψ.cj (0, AutomorphicRepresentationsGL.upd w.1 0 x)]
    congr 1; exact Prod.ext (star_zero _).symm rfl)
  unr := by
    classical
    by_cases h : ∃ w : Ov v, cP w.1 = w.1
    · obtain ⟨w, hw⟩ := h
      obtain ⟨b, hb⟩ := hU w.1 hw
      refine ⟨prA v (φK E b), (pi_norm_le_iff_of_nonneg zero_le_one).2 fun w' => norm_toCompletion_le_one w'.1 b,
        fun w' hw' => ?_⟩
      have e : w' = w := by
        have h0 : orb w'.1 = orb w.1 := (orb_eq w'.2).trans (orb_eq w.2).symm
        have h1 : w'.1 ∈ (orb w.1).1 := h0 ▸ mem_orb w'.1
        simp only [orb, Finset.mem_insert, Finset.mem_singleton, hw, or_self] at h1
        exact Subtype.ext h1
      subst e
      rw [← adeleProjection_star, ← φK_star, ← map_sub, ← map_sub]
      exact norm_toCompletion_eq_one w'.1 _ hb
    · refine ⟨0, by simp, fun w' hw' => absurd ⟨w', hw'⟩ h⟩
theorem two_ae : ∀ᶠ w : Pl E in cofinite, ‖(2 : Fv E w)‖ = 1 := by
  filter_upwards [AutomorphicRepresentationsGL.Loc.ev_int (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) 2), AutomorphicRepresentationsGL.Loc.ev_int (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 / 2))]
    with w h1 h2
  have e : AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) 2) * AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 / 2)) = 1 := by
    rw [← map_mul, ← map_mul]; norm_num
  rw [map_ofNat, map_ofNat] at h1 e
  have := congrArg norm e
  rw [norm_mul, norm_one] at this
  nlinarith [norm_nonneg (AutomorphicRepresentationsGL.ev w (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (1 / 2))), norm_nonneg (2 : Fv E w)]
theorem eventually_odd : ∀ᶠ v in cofinite, UnitaryLift.Odd (ψ.at v) :=
  (ae_V (two_ae.and ψ.unram)).mono fun v h w => ⟨(h w).1, (h w).2⟩
end Pl
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
namespace Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (ψ : UnramifiedTraceCharacter E)
theorem chi_add (a b : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ψ.χ (0, a + b) = ψ.χ (0, a) * ψ.χ (0, b) := by
  rw [← AddChar.map_add_eq_mul, Prod.mk_add_mk, add_zero]
theorem chi_sum {κ : Type} (S : Finset κ) (g : κ → AutomorphicRepresentationsGL.FiniteAdeles₄ E) :
    ψ.χ (0, ∑ i ∈ S, g i) = ∏ i ∈ S, ψ.χ (0, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, Prod.mk_zero_zero, AddChar.map_zero_eq_one]
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, chi_add, ih]
theorem ev_sum_update_of_mem (S : Finset (Pl E)) (f : ∀ u : Pl E, Fv E u) {w : Pl E} (hw : w ∈ S) :
    AutomorphicRepresentationsGL.ev w (∑ u ∈ S, AutomorphicRepresentationsGL.upd u 0 (f u)) = f w := by
  rw [map_sum, Finset.sum_eq_single w (fun u _ h => by rw [AutomorphicRepresentationsGL.ev_update_ne (Ne.symm h), map_zero])
    (fun h => absurd hw h), AutomorphicRepresentationsGL.ev_update_self]
theorem ev_sum_update_of_notMem (S : Finset (Pl E)) (f : ∀ u : Pl E, Fv E u) {w : Pl E} (hw : w ∉ S) :
    AutomorphicRepresentationsGL.ev w (∑ u ∈ S, AutomorphicRepresentationsGL.upd u 0 (f u)) = 0 := by
  rw [map_sum]; exact Finset.sum_eq_zero fun u hu => by rw [AutomorphicRepresentationsGL.ev_update_ne (fun e => hw (by rw [e]; exact hu)), map_zero]
theorem update_mem_integralFiniteAdeles (w : Pl E) (x : Fv E w) (hx : ‖x‖ ≤ 1) : AutomorphicRepresentationsGL.upd w 0 x ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := fun u => by
  by_cases h : u = w
  · subst h; rw [AutomorphicRepresentationsGL.ev_update_self]; exact hx
  · rw [AutomorphicRepresentationsGL.ev_update_ne h, map_zero, norm_zero]; exact zero_le_one
theorem chi_eq_one_of_mem_Ohat (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (ha : a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E) : ψ.χ (0, a) = 1 := by
  classical
  let N : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := {y | ‖ψ.χ (0, y) - 1‖ < 1}
  have hN : N ∈ 𝓝 (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) := by
    have hc : Continuous fun y : AutomorphicRepresentationsGL.FiniteAdeles₄ E => ‖ψ.χ (0, y) - 1‖ :=
      ((ψ.ps.cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm
    refine hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
    show ‖ψ.χ 0 - 1‖ < 1
    rw [AddChar.map_zero_eq_one, sub_self, norm_zero]; exact zero_lt_one
  have hcl : ∀ S : Finset (Pl E), IsClosed {y : AutomorphicRepresentationsGL.FiniteAdeles₄ E | ∀ w ∈ S, AutomorphicRepresentationsGL.ev w y = 0} := fun S => by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun w => isClosed_iInter fun _ => isClosed_eq (AutomorphicRepresentationsGL.Loc.ev_cont w) continuous_const
  let VS : Finset (Pl E) → Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := fun S => {y | y ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E ∧ ∀ w ∈ S, AutomorphicRepresentationsGL.ev w y = 0}
  obtain ⟨S, hS⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact (V := VS)
    (directed_of_isDirected_le fun S S' h y hy => ⟨hy.1, fun w hw => hy.2 w ((show S ⊆ S' from h) hw)⟩)
    (fun S => AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.of_isClosed_subset (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.isClosed.inter (hcl S)) fun y hy => hy.1)
    (U := N) fun x hx => by
      obtain rfl : x = 0 := AutomorphicRepresentationsGL.ext_ev fun w => by
        rw [map_zero]; exact (Set.mem_iInter.1 hx {w}).2 w (Finset.mem_singleton_self w)
      exact hN
  have h1 : ∀ y ∈ VS S, ψ.χ (0, y) = 1 := fun y hy => AdelicSymplecticBasics.no_small (ψ.ps.nrm _) fun k => by
    have hk : k • y ∈ VS S := ⟨(AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E).nsmul_mem hy.1 k, fun w hw => by rw [map_nsmul, hy.2 w hw, smul_zero]⟩
    have e : ψ.χ (0, k • y) = ψ.χ (0, y) ^ k := by
      rw [← AddChar.map_nsmul_eq_pow, Prod.smul_mk, smul_zero]
    rw [← e]; exact hS hk
  have hb : a - ∑ u ∈ S, AutomorphicRepresentationsGL.upd u 0 (AutomorphicRepresentationsGL.ev u a) ∈ VS S :=
    ⟨sub_mem ha (sum_mem fun u _ => update_mem_integralFiniteAdeles u _ (ha u)), fun w hw => by rw [map_sub, ev_sum_update_of_mem S _ hw, sub_self]⟩
  have e : a = ∑ u ∈ S, AutomorphicRepresentationsGL.upd u 0 (AutomorphicRepresentationsGL.ev u a) + (a - ∑ u ∈ S, AutomorphicRepresentationsGL.upd u 0 (AutomorphicRepresentationsGL.ev u a)) := by abel
  rw [e, chi_add, h1 _ hb, mul_one, chi_sum]
  exact Finset.prod_eq_one fun u _ => by rw [← loc_eq', ψ.triv u _ (ha u), Circle.coe_one]
theorem chi_fin (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) : ψ.χ (0, a) = ∏ᶠ w, (ψ.loc w (AutomorphicRepresentationsGL.ev w a) : ℂ) := by
  classical
  have hT := Filter.eventually_cofinite.1 (AutomorphicRepresentationsGL.Loc.ev_int a)
  set T := hT.toFinset
  have hb : a - ∑ u ∈ T, AutomorphicRepresentationsGL.upd u 0 (AutomorphicRepresentationsGL.ev u a) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := fun w => by
    by_cases hw : w ∈ T
    · rw [map_sub, ev_sum_update_of_mem T _ hw, sub_self, norm_zero]; exact zero_le_one
    · rw [map_sub, ev_sum_update_of_notMem T _ hw, sub_zero]
      exact not_not.1 fun h => hw (hT.mem_toFinset.2 h)
  have e : a = ∑ u ∈ T, AutomorphicRepresentationsGL.upd u 0 (AutomorphicRepresentationsGL.ev u a) + (a - ∑ u ∈ T, AutomorphicRepresentationsGL.upd u 0 (AutomorphicRepresentationsGL.ev u a)) := by abel
  rw [e, chi_add, chi_eq_one_of_mem_Ohat ψ _ hb, mul_one, chi_sum, ← e]
  refine (finprod_eq_prod_of_mulSupport_subset _ fun w hw => ?_).trans
    (Finset.prod_congr rfl fun u _ => (loc_eq' ψ u _)) |>.symm
  refine hT.mem_toFinset.2 fun h => hw ?_
  show ((ψ.loc w (AutomorphicRepresentationsGL.ev w a) : Circle) : ℂ) = 1
  rw [ψ.triv w _ h, Circle.coe_one]
theorem finprod_V (g : Pl E → ℂ) (hg : (Function.mulSupport g).Finite) :
    ∏ᶠ w, g w = ∏ᶠ v : V E, ∏ w : Ov v, g w.1 := by
  classical
  set T := hg.toFinset
  have hV : (Function.mulSupport fun v : V E => ∏ w : Ov v, g w.1) ⊆ ↑(T.image orb) := fun v hv => by
    obtain ⟨w, -, hw⟩ := Finset.exists_ne_one_of_prod_ne_one hv
    exact Finset.mem_image.2 ⟨w.1, hg.mem_toFinset.2 hw, orb_eq w.2⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hV,
    finprod_eq_prod_of_mulSupport_subset (s := (T.image orb).biUnion fun v => v.1) _ fun w hw =>
      Finset.mem_biUnion.2 ⟨orb w, Finset.mem_image.2 ⟨w, hg.mem_toFinset.2 hw, rfl⟩, mem_orb w⟩]
  refine (Finset.prod_biUnion fun v _ v' _ h => Finset.disjoint_left.2 fun w a b => h (orb_eq' a b)).trans ?_
  exact Finset.prod_congr rfl fun v _ => (Finset.prod_coe_sort v.1 g).symm
end Pl
end UnitaryWhittaker
end
end
section
open NumberField Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
namespace Pl
theorem char_R (f : ℝ → ℂ) (hc : Continuous f) (hm : ∀ s t, f (s + t) = f s * f t) (hn : ∀ t, ‖f t‖ = 1) :
    ∃ c : ℝ, ∀ t, f t = Complex.exp (2 * Real.pi * Complex.I * (c * t : ℝ)) := by
  have f0 : f 0 = 1 := by
    have h := hm 0 0
    rw [add_zero] at h
    have hne : f 0 ≠ 0 := fun e => by simpa [e] using hn 0
    exact (mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm))
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 hc.continuousAt (1 / 2) (by norm_num)
  set d := δ / 2 with hd
  have d0 : 0 < d := by positivity
  have hle : ∀ s ∈ Set.uIoc 0 d, ‖f s - 1‖ ≤ 1 / 2 := fun s hs => by
    rw [Set.uIoc_of_le d0.le] at hs
    have := hδ (x := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; linarith [hs.2])
    rw [dist_eq_norm, f0] at this; exact this.le
  set A := ∫ s in (0 : ℝ)..d, f s with hA
  have hA0 : A ≠ 0 := by
    intro h0
    have e : ∫ s in (0 : ℝ)..d, (f s - 1) = A - d := by
      rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have b := intervalIntegral.norm_integral_le_of_norm_le_const hle
    rw [e, h0, zero_sub, norm_neg, sub_zero, abs_of_pos d0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos d0] at b
    linarith
  set F : ℝ → ℂ := fun x => ∫ s in (0 : ℝ)..x, f s with hF
  have hFd : ∀ x, HasDerivAt F (f x) x := fun x => (hc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have key : ∀ t, f t = (F (t + d) - F t) / A := fun t => by
    rw [eq_div_iff hA0, hA, ← intervalIntegral.integral_const_mul]
    have e1 : ∫ s in (0 : ℝ)..d, f t * f s = ∫ s in (0 : ℝ)..d, f (t + s) :=
      intervalIntegral.integral_congr fun s _ => (hm t s).symm
    rw [e1, intervalIntegral.integral_comp_add_left (fun s => f s) t, add_zero,
      hF, intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  set k := (f d - 1) / A with hk
  have hder : ∀ t, HasDerivAt f (f t * k) t := fun t => by
    have h1 : HasDerivAt (fun t => (F (t + d) - F t) / A) ((f (t + d) - f t) / A) t :=
      (((hFd (t + d)).comp_add_const t d).sub (hFd t)).div_const A
    have e : (fun t => (F (t + d) - F t) / A) = f := funext fun t => (key t).symm
    rw [e] at h1
    convert h1 using 1
    rw [hk, hm]; ring
  have hexp : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-k * t)) (Complex.exp (-k * t) * (-k * 1)) t :=
    fun t => ((hasDerivAt_id t).ofReal_comp.const_mul (-k)).cexp
  have hg : ∀ t : ℝ, f t * Complex.exp (-k * t) = 1 := by
    have hd : ∀ t, HasDerivAt (fun t : ℝ => f t * Complex.exp (-k * t)) 0 t := fun t => by
      refine ((hder t).mul (hexp t)).congr_deriv ?_; ring
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t 0
    rw [this, f0, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  have hf : ∀ t : ℝ, f t = Complex.exp (k * t) := fun t => by
    have e : Complex.exp (-k * t) * Complex.exp (k * t) = 1 := by
      rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
    calc f t = f t * (Complex.exp (-k * t) * Complex.exp (k * t)) := by rw [e, mul_one]
      _ = Complex.exp (k * t) := by rw [← mul_assoc, hg t, one_mul]
  have hre : k.re = 0 := by
    have := hn 1
    rw [hf, Complex.norm_exp, Complex.ofReal_one, mul_one, Real.exp_eq_one_iff] at this
    exact this
  obtain ⟨r, hr⟩ : ∃ r : ℝ, k = r * Complex.I := ⟨k.im, Complex.ext (by simp [hre]) (by simp)⟩
  refine ⟨r / (2 * Real.pi), fun t => ?_⟩
  rw [hf, hr]; congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast; field_simp
end Pl
end UnitaryWhittaker
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
namespace Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (ψ : UnramifiedTraceCharacter E)
theorem ac_sum {A M : Type} [AddCommMonoid A] [CommMonoid M] (χ : AddChar A M) {κ : Type} (s : Finset κ)
    (g : κ → A) : χ (∑ i ∈ s, g i) = ∏ i ∈ s, χ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]
theorem unipotentArg_map₂ {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B] (f : A →+* B)
    (hf : ∀ x, f (star x) = star (f x)) (g : GG n A) : UnitaryLift.whittakerArgument (oddUnitaryMap f hf g) = f (UnitaryLift.whittakerArgument g) := by
  rw [UnitaryLift.whittakerArgument, UnitaryLift.whittakerArgument, map_add, map_sum, ← superdiagonalSum_map₂]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]; congr 1
  simp only [eA]; split_ifs <;> simp
theorem unipotentArg_complexProjection (w : AutomorphicRepresentationsGL.CP E) (u : AdelicOddUnitary E n) : UnitaryLift.whittakerArgument (A := ℂ) (archimedeanProjection w u) = eC w (UnitaryLift.whittakerArgument u) := unipotentArg_map₂ _ _ u
theorem unipotentArg_localProjection (v : V E) (u : AdelicOddUnitary E n) : UnitaryLift.whittakerArgument (pV v u) = prA v (UnitaryLift.whittakerArgument u) := unipotentArg_map₂ _ _ u
open Classical in
theorem chi_prod (x : AdeleRingProduct E) : ψ.χ x = (∏ w, ψ.χ (((0 : AutomorphicRepresentationsGL.RP E → ℝ), Pi.single w (eC w x)), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E))) *
    ∏ᶠ v, semilocalAddChar₂ (ψ.at v) (prA v x) := by
  have e : x = (∑ w, (((0 : AutomorphicRepresentationsGL.RP E → ℝ), Pi.single w (eC w x)), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E))) + ((0 : ArchimedeanCompletionProduct E), x.2) := by
    refine adele_ext_components₂ (fun w' => ?_) (fun v => ?_)
    · show eC w' x = (∑ w, (((0 : AutomorphicRepresentationsGL.RP E → ℝ), Pi.single w (eC w x)), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E)) + ((0 : ArchimedeanCompletionProduct E), x.2)).1.2 w'
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · rw [map_add, map_sum, Finset.sum_eq_zero fun w _ =>
        (show prA v (((0 : AutomorphicRepresentationsGL.RP E → ℝ), Pi.single w (eC w x)), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E)) = 0 from map_zero (prf v)), zero_add]; rfl
  have hfin : (Function.mulSupport fun w => (ψ.loc w (AutomorphicRepresentationsGL.ev w x.2) : ℂ)).Finite :=
    (Filter.eventually_cofinite.1 (AutomorphicRepresentationsGL.Loc.ev_int x.2)).subset fun w hw h => hw (by
      show ((ψ.loc w (AutomorphicRepresentationsGL.ev w x.2) : Circle) : ℂ) = 1
      rw [ψ.triv w _ h, Circle.coe_one])
  conv_lhs => rw [e]
  rw [AddChar.map_add_eq_mul, ac_sum, chi_fin, finprod_V _ hfin]
  rfl
theorem character_unipotentArg_eq_prod (u : AdelicOddUnitary E n) :
    ψ.χ (UnitaryLift.whittakerArgument u) = (∏ w, ψ.re w (archimedeanProjection w u)) * ∏ᶠ v, semilocalAddChar₂ (ψ.at v) (UnitaryLift.whittakerArgument (pV v u)) := by
  classical
  rw [chi_prod ψ (UnitaryLift.whittakerArgument u)]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [UnramifiedTraceCharacter.re, unipotentArg_complexProjection]
  · congr 1; funext v; rw [unipotentArg_localProjection]
open Classical in
def χw (w : AutomorphicRepresentationsGL.CP E) (z : ℂ) : ℂ := ψ.χ (((0 : AutomorphicRepresentationsGL.RP E → ℝ), Pi.single w z), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E))
theorem χw_add (w : AutomorphicRepresentationsGL.CP E) (z z' : ℂ) : χw ψ w (z + z') = χw ψ w z * χw ψ w z' := by
  classical
  rw [χw, χw, χw, ← AddChar.map_add_eq_mul, Prod.mk_add_mk, Prod.mk_add_mk, add_zero, add_zero, Pi.single_add]
theorem χw_cont (w : AutomorphicRepresentationsGL.CP E) : Continuous (χw ψ w) := by
  classical
  have hs : Continuous fun z : ℂ => (Pi.single w z : AutomorphicRepresentationsGL.CP E → ℂ) := continuous_pi fun u => by
    by_cases h : u = w
    · subst h; simp only [Pi.single_eq_same]; exact continuous_id'
    · simpa [h] using continuous_const
  exact ψ.ps.cont.comp ((continuous_const.prodMk hs).prodMk continuous_const)
theorem χw_conj (w : AutomorphicRepresentationsGL.CP E) (z : ℂ) : χw ψ w (starRingEnd ℂ z) = χw ψ w z := by
  classical
  rw [χw, χw, ← ψ.cj (((0 : AutomorphicRepresentationsGL.RP E → ℝ), Pi.single w z), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E))]
  congr 1
  refine Prod.ext (Prod.ext (star_zero _).symm (funext fun u => ?_)) (star_zero _).symm
  by_cases h : u = w
  · subst h; simp
  · simp [h]
theorem re_form (w : AutomorphicRepresentationsGL.CP E) : ∃ c : ℝ, c ≠ 0 ∧ ∀ g : RealOddUnitary n,
    ψ.re w g = Complex.exp (2 * Real.pi * Complex.I * (c * (UnitaryLift.whittakerArgument (A := ℂ) g).re : ℝ)) := by
  classical
  obtain ⟨c, hc⟩ := char_R (fun t => χw ψ w t) ((χw_cont ψ w).comp Complex.continuous_ofReal)
    (fun s t => by rw [Complex.ofReal_add, χw_add]) fun t => ψ.ps.nrm _
  have g1 : ∀ t : ℝ, χw ψ w (t * Complex.I) = 1 := by
    have sq : ∀ s : ℝ, χw ψ w (s * Complex.I) * χw ψ w (s * Complex.I) = 1 := fun s => by
      have h1 : χw ψ w (s * Complex.I) = χw ψ w (-(s * Complex.I)) := by
        rw [← χw_conj]; congr 1; simp [Complex.conj_ofReal]
      conv_lhs => arg 2; rw [h1]
      rw [← χw_add, add_neg_cancel]
      show ψ.χ ((0, Pi.single w 0), 0) = 1
      rw [Pi.single_zero, Prod.mk_zero_zero, Prod.mk_zero_zero, AddChar.map_zero_eq_one]
    intro t
    have := sq (t / 2)
    rwa [← χw_add, ← add_mul, ← Complex.ofReal_add, add_halves] at this
  have hz : ∀ z : ℂ, χw ψ w z = Complex.exp (2 * Real.pi * Complex.I * (c * z.re : ℝ)) := fun z => by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [χw_add, g1, mul_one]; exact hc z.re
  refine ⟨c, fun c0 => ?_, fun g => hz _⟩
  have key : ∀ y : AdeleRingProduct E, ψ.χ (y * (((0 : AutomorphicRepresentationsGL.RP E → ℝ), Pi.single w (1 : ℂ)), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E))) = 1 := fun y => by
    have : y * (((0 : AutomorphicRepresentationsGL.RP E → ℝ), Pi.single w (1 : ℂ)), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E)) =
        (((0 : AutomorphicRepresentationsGL.RP E → ℝ), Pi.single w (y.1.2 w)), (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
      Prod.ext (Prod.ext (mul_zero _) (funext fun u => by by_cases h : u = w <;> simp [h])) (mul_zero _)
    rw [this]
    show χw ψ w _ = 1
    rw [hz, c0, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have := congrArg (fun x : AdeleRingProduct E => x.1.2 w) (ψ.ps.nd _ key)
  simp at this
end Pl
end UnitaryWhittaker
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
namespace Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem ΓG_eq : ΓG E n = ΓU (OddFormMatrix n (AdeleRingProduct E)) := by
  ext g
  rw [mem_ΓU]
  constructor
  · rintro ⟨γ, rfl⟩; exact ⟨γ.1, rfl⟩
  · rintro ⟨γ, hγ⟩
    have hu : γ ∈ UnitaryLift.UG (OddFormMatrix n E) := by
      show γ.val * OddFormMatrix n E * γ.valᴴ = OddFormMatrix n E
      have h : UnitaryLift.mat g * OddFormMatrix n (AdeleRingProduct E) * (UnitaryLift.mat g)ᴴ = OddFormMatrix n (AdeleRingProduct E) := g.2
      have e : γ.val.map (φK E) = UnitaryLift.mat g := congrArg Units.val hγ
      refine Matrix.map_injective (φK E).injective ?_
      show (γ.val * OddFormMatrix n E * γ.valᴴ).map (φK E) = (OddFormMatrix n E).map (φK E)
      rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ φK_star, oddFormMatrix_map, e]; exact h
    exact ⟨⟨γ, hu⟩, Subtype.ext hγ⟩
theorem 𝒩G_eq : 𝒩G E n = (unitaryDatumG E n).𝒩 := by
  ext U
  constructor
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, h1, h2, by rw [unitaryDatumG_wQ n j h2]⟩
  · rintro ⟨j, h1, h2, rfl⟩; exact ⟨j, h1, h2, by rw [unitaryDatumG_wQ n j h2]⟩
theorem gmeas (hB : Base) (hU : Unr E) : Nonempty (BorelRadicalQuotientMeasure E n) := by
  obtain ⟨-, -, -, h4, h5⟩ := hB.2.2.2.1 E (OddUnitaryIndex n) (OddFormMatrix n (AdeleRingProduct E)) (unitaryDatumG E n) hU
  have μh : (Measure.haar : Measure (AdelicOddUnitary E n)).IsHaarMeasure := inferInstance
  obtain ⟨-, ⟨D, hD⟩, -⟩ := h4 _ μh
  obtain ⟨⟨ν, F, hq⟩, -⟩ := h5 (unitaryDatumG E n).wt (unitaryDatumG E n).neg fun i j h => h
  refine ⟨{ μ := Measure.haar, haar := μh, D := D, fd := ?_, ν := ν, F := F, q := ?_ }⟩
  · rw [ΓG_eq]; exact hD
  · rw [ΓG_eq]; exact hq
end Pl
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
theorem localEmbedding_mul₂ (v : V E) (g h : LocalOddUnitary n v) : finitePlaceInclusion v (g * h) = finitePlaceInclusion v g * finitePlaceInclusion v h := by
  rw [Pl.jV_eq_localGroupEmbeddingHom, Pl.jV_eq_localGroupEmbeddingHom, Pl.jV_eq_localGroupEmbeddingHom, map_mul]
theorem complexEmbedding_mul (w : AutomorphicRepresentationsGL.CP E) (g h : RealOddUnitary n) : archimedeanInclusion₂ w (g * h) = (archimedeanInclusion₂ w g : UnitaryLift.AdelicOddUnitary E n) * archimedeanInclusion₂ w h := by
  rw [Pl.complexEmbedding_eq_hom, Pl.complexEmbedding_eq_hom, Pl.complexEmbedding_eq_hom, map_mul]
theorem continuous_localEmbedding₂ (v : V E) : Continuous (finitePlaceInclusion (n := n) v) := by
  rw [show finitePlaceInclusion (n := n) v = Pl.localGroupEmbeddingHom v from funext (Pl.jV_eq_localGroupEmbeddingHom v)]; exact Pl.jVh_cont v
theorem continuous_complexEmbedding (w : AutomorphicRepresentationsGL.CP E) : Continuous (archimedeanInclusion₂ (E := E) (n := n) w) := by
  rw [show archimedeanInclusion₂ (E := E) (n := n) w = Pl.jCh w from funext (Pl.complexEmbedding_eq_hom w)]; exact Pl.jCh_cont w
theorem tPl : TPl := by
  intro hB E _ _ _ n ψ hU
  refine ⟨fun v g => ?_, fun w g => ?_, fun g g' h1 h2 => Pl.adelicGroup_ext_components h1 h2, ⟨Pl.eInf, fun x w => Pl.complexProjection_archimedeanEquiv x w⟩,
    ⟨Pl.eProd, fun x => rfl⟩, ⟨Pl.rpG E n, fun v h => rfl, fun v => Pl.unitaryRestrictedProduct_congruenceSubgroup_zero v⟩, fun v => Pl.localCharacter_admissible_of_unramified ψ hU v,
    Pl.eventually_odd ψ, fun u _ => Pl.character_unipotentArg_eq_prod ψ u, fun w => Pl.re_form ψ w, Pl.ΓG_eq, Pl.𝒩G_eq, Pl.gmeas hB hU⟩
  · rw [Pl.jV_eq_localGroupEmbeddingHom]; exact ⟨Pl.pV_localGroupEmbeddingHom v g, fun v' h => Pl.pV_localGroupEmbeddingHom_of_ne h g, fun w => Pl.pC_localGroupEmbeddingHom v w g⟩
  · rw [Pl.complexEmbedding_eq_hom]; exact ⟨Pl.complexProjection_complexEmbeddingHom w g, fun w' h => Pl.complexProjection_complexEmbeddingHom_of_ne h g, fun v => Pl.localProjection_complexEmbeddingHom w v g⟩
end UnitaryWhittaker
end
end
