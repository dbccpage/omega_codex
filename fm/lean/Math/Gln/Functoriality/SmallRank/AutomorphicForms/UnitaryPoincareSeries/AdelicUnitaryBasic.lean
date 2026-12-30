import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.MinkowskiPairingBruhat
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics
open SymplecticTransfer
open UnitaryLift
open UnitaryWhittaker (ΓU)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
section
variable {S : Matrix ι ι (AdeleRingProduct E)}
instance : ContinuousStar (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := ⟨DefiniteUnitaryGroup.cont_c (cA E)⟩
instance : ContinuousStar (ArchimedeanCompletionProduct E) := inferInstance
instance : ContinuousStar (AdeleRingProduct E) := inferInstance
theorem isClosed_adelicUnitaryGroup (S : Matrix ι ι (AdeleRingProduct E)) : IsClosed (UnitaryLift.UG S : Set (GL ι (AdeleRingProduct E))) :=
  isClosed_eq ((Units.continuous_val.matrix_mul continuous_const).matrix_mul Units.continuous_val.matrix_conjTranspose)
    continuous_const
instance : LocallyCompactSpace (UnitaryLift.UG S) := locallyCompactSpace_closed_subgroup (isClosed_adelicUnitaryGroup S)
instance : IsTopologicalGroup (UnitaryLift.UG S) := inferInstance
instance : SecondCountableTopology (UnitaryLift.UG S) := inferInstance
instance : T2Space (UnitaryLift.UG S) := inferInstance
instance : BorelSpace (UnitaryLift.UG S) := inferInstance
theorem mem_radU_iff_rad {wt : ι → ℤ} {g : UnitaryLift.UG S} : g ∈ unitaryUnipotentRadical S wt ↔ Rad wt (UnitaryLift.mat g) :=
  Subgroup.mem_subgroupOf.trans mem_unipotentRadicalGL
theorem isClosed_radU (wt : ι → ℤ) : IsClosed (unitaryUnipotentRadical S wt : Set (UnitaryLift.UG S)) :=
  (isClosed_unipotentRadicalGL wt).preimage continuous_subtype_val
instance (wt : ι → ℤ) : LocallyCompactSpace (unitaryUnipotentRadical S wt) := locallyCompactSpace_closed_subgroup (isClosed_radU wt)
instance (wt : ι → ℤ) : IsTopologicalGroup (unitaryUnipotentRadical S wt) := inferInstance
instance (wt : ι → ℤ) : SecondCountableTopology (unitaryUnipotentRadical S wt) := inferInstance
instance (wt : ι → ℤ) : T2Space (unitaryUnipotentRadical S wt) := inferInstance
instance (wt : ι → ℤ) : BorelSpace (unitaryUnipotentRadical S wt) := inferInstance
theorem inv_eq (hS : S * S = 1) (g : UnitaryLift.UG S) : UnitaryLift.mat g⁻¹ = S * (UnitaryLift.mat g)ᴴ * S := by
  have h : UnitaryLift.mat g * S * (UnitaryLift.mat g)ᴴ = S := g.2
  have e : UnitaryLift.mat g * (S * (UnitaryLift.mat g)ᴴ * S) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hS]
  exact (Matrix.inv_eq_right_inv e ▸ (by
    show ((g.1⁻¹ : GL ι (AdeleRingProduct E))).val = (g.1.val)⁻¹
    rw [Matrix.coe_units_inv]))
theorem SG_mul_self_eq_one : (OddFormMatrix n (AdeleRingProduct E)) * OddFormMatrix n (AdeleRingProduct E) = 1 := oddFormMatrix_mul_self
theorem continuous_unitary_of_continuous_mat {X : Type} [TopologicalSpace X] {f : X → UnitaryLift.UG S} (hS : S * S = 1)
    (h : Continuous fun x => UnitaryLift.mat (f x)) : Continuous f := by
  refine continuous_induced_rng.2 (Units.continuous_iff.2 ⟨h, ?_⟩)
  have : (fun x => ((f x).1⁻¹ : GL ι (AdeleRingProduct E)).val) = fun x => S * (UnitaryLift.mat (f x))ᴴ * S := funext fun x => inv_eq hS (f x)
  show Continuous fun x => ((f x).1⁻¹ : GL ι (AdeleRingProduct E)).val
  rw [this]
  exact (continuous_const.matrix_mul h.matrix_conjTranspose).matrix_mul continuous_const
end
instance rpEmpty : IsEmpty (AutomorphicRepresentationsGL.RP E) :=
  ⟨fun w => absurd w.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))⟩
theorem mem_orb (w : Pl E) : w ∈ (orb w).1 := by classical simp [orb]
theorem prA_apply (v : V E) (x : AdeleRingProduct E) (w : Ov v) : prA v x w = AutomorphicRepresentationsGL.ev w.1 x.2 := rfl
theorem adele_ext_components {x y : AdeleRingProduct E} (h1 : ∀ w, eC w x = eC w y) (h2 : ∀ v : V E, prA v x = prA v y) : x = y :=
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => isEmptyElim w) h1 (AutomorphicRepresentationsGL.ext_ev fun w => by
    have := congrFun (h2 (orb w)) ⟨w, mem_orb w⟩
    rwa [prA_apply, prA_apply] at this)
theorem mat_ext {X Y : Matrix ι ι (AdeleRingProduct E)} (h1 : ∀ w, X.map (eC w) = Y.map (eC w))
    (h2 : ∀ v : V E, X.map (prA v) = Y.map (prA v)) : X = Y :=
  Matrix.ext fun a b => adele_ext_components (fun w => by simpa using congrArg (· a b) (h1 w))
    (fun v => by simpa using congrArg (· a b) (h2 v))
theorem mat_complexComponent (w : AutomorphicRepresentationsGL.CP E) (g : UnitaryLift.AdelicOddUnitary E n) : UnitaryLift.mat (archimedeanProjection w g) = (UnitaryLift.mat g).map (eC w) := rfl
theorem mat_finiteComponent (v : V E) (g : UnitaryLift.AdelicOddUnitary E n) : UnitaryLift.mat (pV v g) = (UnitaryLift.mat g).map (prA v) := rfl
theorem glAdeles_ext_components {g g' : UnitaryLift.AdelicOddUnitary E n} (h1 : ∀ w, archimedeanProjection w g = archimedeanProjection w g') (h2 : ∀ v, pV v g = pV v g') : g = g' :=
  Subtype.ext (Units.ext (mat_ext (fun w => by rw [← mat_complexComponent, ← mat_complexComponent, h1 w])
    fun v => by rw [← mat_finiteComponent, ← mat_finiteComponent, h2 v]))
theorem map_one' {R S : Type} [Semiring R] [Semiring S] (f : R →+* S) : (1 : Matrix ι ι R).map f = 1 :=
  Matrix.map_one _ (map_zero f) (map_one f)
def jMi (x : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) : Matrix ι ι (AdeleRingProduct E) :=
  of fun a b => ((fun _ => (1 : Matrix ι ι ℝ) a b, fun w => x w a b), (1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b)
theorem jMi_map_eC (x : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (w) : (jMi x).map (eC w) = x w := by ext a b; simp [jMi, eC]
theorem jMi_map_prA_eq_one (x : AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) (v : V E) : (jMi x).map (prA v) = 1 := by
  ext a b : 2; funext u
  show AutomorphicRepresentationsGL.ev u.1 ((1 : Matrix ι ι (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) = (1 : Matrix ι ι (SemilocalCompletion v)) a b u
  by_cases e : a = b <;> simp [e, one_apply] <;> rfl
def complexPlacesMatrixHom : (AutomorphicRepresentationsGL.CP E → Matrix ι ι ℂ) →* Matrix ι ι (AdeleRingProduct E) where
  toFun := jMi
  map_one' := mat_ext (fun w => by rw [jMi_map_eC, map_one']; rfl) fun v => by rw [jMi_map_prA_eq_one, map_one']
  map_mul' x y := mat_ext (fun w => by rw [Matrix.map_mul, jMi_map_eC, jMi_map_eC, jMi_map_eC]; rfl) fun v => by
    rw [Matrix.map_mul, jMi_map_prA_eq_one, jMi_map_prA_eq_one, jMi_map_prA_eq_one, one_mul]
def archimedeanComponentsHom : (AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) →* UnitaryLift.AdelicOddUnitary E n :=
  ((Units.map complexPlacesMatrixHom).comp (MulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun w => (UnitaryWhittaker.UC (OddFormMatrix n ℂ)).subtype.comp (Pi.evalMonoidHom _ w)))).codRestrict _ fun x => by
    show jMi (fun w => (x w).1.val) * OddFormMatrix n (AdeleRingProduct E) * (jMi fun w => (x w).1.val)ᴴ = OddFormMatrix n (AdeleRingProduct E)
    refine mat_ext (fun w => ?_) fun v => ?_
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (eC_map_star w), jMi_map_eC, oddFormMatrix_map]; exact (x w).2
    · rw [Matrix.map_mul, Matrix.map_mul, conjTranspose_map _ (adeleProjection_star v), jMi_map_prA_eq_one, oddFormMatrix_map]; simp
theorem mat_archimedeanEmbedding (x : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) : UnitaryLift.mat (archimedeanComponentsHom x) = jMi fun w => (x w).1.val := rfl
theorem complexComponent_archimedeanEmbedding (x : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) (w) : archimedeanProjection w (archimedeanComponentsHom x) = x w := Subtype.ext (Units.ext (jMi_map_eC _ w))
theorem finiteComponent_archimedeanEmbedding (x : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) (v : V E) : pV v (archimedeanComponentsHom x) = 1 := Subtype.ext (Units.ext (jMi_map_prA_eq_one _ v))
theorem continuous_eC (w : AutomorphicRepresentationsGL.CP E) : Continuous (eC (K := E) w) := (continuous_apply w).comp (continuous_snd.comp continuous_fst)
theorem continuous_prA (v : V E) : Continuous (prA v) := continuous_pi fun w => (AutomorphicRepresentationsGL.Loc.ev_cont w.1).comp continuous_snd
theorem continuous_complexComponent₂ (w : AutomorphicRepresentationsGL.CP E) : Continuous (archimedeanProjection (E := E) (n := n) w) :=
  continuous_induced_rng.2 ((SymplecticTransfer.glMap_cont (continuous_eC w)).comp continuous_subtype_val)
theorem continuous_finiteComponent₂ (v : V E) : Continuous (pV (E := E) (n := n) v) :=
  continuous_induced_rng.2 ((SymplecticTransfer.glMap_cont (continuous_prA v)).comp continuous_subtype_val)
theorem continuous_archimedeanEmbedding₅ : Continuous (archimedeanComponentsHom (E := E) (n := n)) := by
  refine continuous_unitary_of_continuous_mat SG_mul_self_eq_one ?_
  show Continuous fun x : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n => jMi fun w => (x w).1.val
  refine continuous_pi fun a => continuous_pi fun b => ?_
  show Continuous fun x : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n => (((fun _ => (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) ℝ) a b, fun w => (x w).1.val a b),
    (1 : Matrix (OddUnitaryIndex n) (OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) a b) : AdeleRingProduct E)
  exact (continuous_const.prodMk (continuous_pi fun w =>
    ((Units.continuous_val.comp (continuous_subtype_val.comp (continuous_apply w))).matrix_elem a b))).prodMk
      continuous_const
theorem mem_Ginf_iff_finiteComponent_eq_one {g : UnitaryLift.AdelicOddUnitary E n} : g ∈ ArchimedeanUnitarySubgroup E n ↔ ∀ v, pV v g = 1 := by simp [ArchimedeanUnitarySubgroup, Subgroup.mem_iInf, MonoidHom.mem_ker]
theorem mem_finiteAdelicSubgroup {g : UnitaryLift.AdelicOddUnitary E n} : g ∈ FiniteAdelicSubgroup E n ↔ ∀ w, archimedeanProjection w g = 1 := by simp [FiniteAdelicSubgroup, Subgroup.mem_iInf, MonoidHom.mem_ker]
theorem archimedeanComponentsHom_mem (x : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) : archimedeanComponentsHom x ∈ ArchimedeanUnitarySubgroup E n := mem_Ginf_iff_finiteComponent_eq_one.2 fun v => finiteComponent_archimedeanEmbedding x v
theorem archimedeanEmbedding_complexComponent {g : UnitaryLift.AdelicOddUnitary E n} (h : g ∈ ArchimedeanUnitarySubgroup E n) : archimedeanComponentsHom (fun w => archimedeanProjection w g) = g :=
  glAdeles_ext_components (fun w => complexComponent_archimedeanEmbedding _ w) fun v => (finiteComponent_archimedeanEmbedding _ v).trans (mem_Ginf_iff_finiteComponent_eq_one.1 h v).symm
def eInf : (AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) ≃ₜ* ArchimedeanUnitarySubgroup E n where
  toFun x := ⟨archimedeanComponentsHom x, archimedeanComponentsHom_mem x⟩
  invFun g w := archimedeanProjection w g.1
  left_inv x := funext fun w => complexComponent_archimedeanEmbedding x w
  right_inv g := Subtype.ext (archimedeanEmbedding_complexComponent g.2)
  map_mul' x y := Subtype.ext (map_mul archimedeanComponentsHom x y)
  continuous_toFun := continuous_archimedeanEmbedding₅.subtype_mk _
  continuous_invFun := continuous_pi fun w => (continuous_complexComponent₂ w).comp continuous_subtype_val
theorem complexComponent_eInf (x : AutomorphicRepresentationsGL.CP E → UnitaryLift.RealOddUnitary n) (w) : archimedeanProjection w (eInf x).1 = x w := complexComponent_archimedeanEmbedding x w
theorem mul_comm_of_mem_Ginf_of_mem_finite {a b : UnitaryLift.AdelicOddUnitary E n} (ha : a ∈ ArchimedeanUnitarySubgroup E n) (hb : b ∈ FiniteAdelicSubgroup E n) : a * b = b * a :=
  glAdeles_ext_components (fun w => by rw [map_mul, map_mul, mem_finiteAdelicSubgroup.1 hb w, one_mul, mul_one])
    fun v => by rw [map_mul, map_mul, mem_Ginf_iff_finiteComponent_eq_one.1 ha v, one_mul, mul_one]
def iP (g : UnitaryLift.AdelicOddUnitary E n) : UnitaryLift.AdelicOddUnitary E n := archimedeanComponentsHom fun w => archimedeanProjection w g
theorem continuous_archimedeanPart : Continuous (iP (E := E) (n := n)) := continuous_archimedeanEmbedding₅.comp (continuous_pi fun w => continuous_complexComponent₂ w)
theorem fP_mem (g : UnitaryLift.AdelicOddUnitary E n) : (iP g)⁻¹ * g ∈ FiniteAdelicSubgroup E n :=
  mem_finiteAdelicSubgroup.2 fun w => by rw [map_mul, map_inv, iP, complexComponent_archimedeanEmbedding, inv_mul_cancel]
def eProd : ArchimedeanUnitarySubgroup E n × FiniteAdelicSubgroup E n ≃ₜ* UnitaryLift.AdelicOddUnitary E n where
  toFun x := x.1.1 * x.2.1
  invFun g := (⟨iP g, archimedeanComponentsHom_mem _⟩, ⟨(iP g)⁻¹ * g, fP_mem g⟩)
  left_inv x := by
    have e : iP (x.1.1 * x.2.1) = x.1.1 := glAdeles_ext_components (fun w => by rw [iP, complexComponent_archimedeanEmbedding, map_mul, mem_finiteAdelicSubgroup.1 x.2.2 w, mul_one])
      fun v => by rw [iP, finiteComponent_archimedeanEmbedding, mem_Ginf_iff_finiteComponent_eq_one.1 x.1.2 v]
    exact Prod.ext (Subtype.ext e) (Subtype.ext (by simp only [e, inv_mul_cancel_left]))
  right_inv g := mul_inv_cancel_left _ _
  map_mul' x y := by
    show x.1.1 * y.1.1 * (x.2.1 * y.2.1) = x.1.1 * x.2.1 * (y.1.1 * y.2.1)
    rw [mul_assoc, mul_assoc, ← mul_assoc y.1.1, mul_comm_of_mem_Ginf_of_mem_finite y.1.2 x.2.2]; simp only [mul_assoc]
  continuous_toFun := (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := (continuous_archimedeanPart.subtype_mk _).prodMk ((continuous_archimedeanPart.inv.mul continuous_id).subtype_mk _)
theorem eProd_apply (x : ArchimedeanUnitarySubgroup E n × FiniteAdelicSubgroup E n) : eProd x = x.1.1 * x.2.1 := rfl
open Classical in
def jCh (w : AutomorphicRepresentationsGL.CP E) : UnitaryLift.RealOddUnitary n →* UnitaryLift.AdelicOddUnitary E n := archimedeanComponentsHom.comp (MonoidHom.mulSingle (fun _ : AutomorphicRepresentationsGL.CP E => UnitaryLift.RealOddUnitary n) w)
open Classical in
theorem complexComponent_placeEmbedding_self (w : AutomorphicRepresentationsGL.CP E) (g : UnitaryLift.RealOddUnitary n) : archimedeanProjection w (jCh w g) = g := by
  rw [jCh, MonoidHom.comp_apply, complexComponent_archimedeanEmbedding, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
open Classical in
theorem complexComponent_placeEmbedding_ne {w w' : AutomorphicRepresentationsGL.CP E} (h : w' ≠ w) (g : UnitaryLift.RealOddUnitary n) : archimedeanProjection w' (jCh w g) = 1 := by
  rw [jCh, MonoidHom.comp_apply, complexComponent_archimedeanEmbedding, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h]
theorem finiteComponent_complexPlaceEmbedding (w : AutomorphicRepresentationsGL.CP E) (v : V E) (g : UnitaryLift.RealOddUnitary n) : pV v (jCh w g) = 1 := finiteComponent_archimedeanEmbedding _ v
open Classical in
theorem jCh_cont (w : AutomorphicRepresentationsGL.CP E) : Continuous (jCh (E := E) (n := n) w) :=
  continuous_archimedeanEmbedding₅.comp (continuous_mulSingle (A := fun _ : AutomorphicRepresentationsGL.CP E => UnitaryLift.RealOddUnitary n) w :)
theorem jC_eq_jCh (w : AutomorphicRepresentationsGL.CP E) (g : UnitaryLift.RealOddUnitary n) : archimedeanInclusion₂ w g = jCh w g := by
  have h : ∃ y : UnitaryLift.AdelicOddUnitary E n, archimedeanProjection w y = g ∧ (∀ w' ≠ w, archimedeanProjection w' y = 1) ∧ ∀ v, pV v y = 1 :=
    ⟨jCh w g, complexComponent_placeEmbedding_self w g, fun w' h => complexComponent_placeEmbedding_ne h g, fun v => finiteComponent_complexPlaceEmbedding w v g⟩
  have s := Classical.epsilon_spec h
  refine glAdeles_ext_components (fun w' => ?_) fun v => (s.2.2 v).trans (finiteComponent_complexPlaceEmbedding w v g).symm
  by_cases e : w' = w
  · subst e; exact s.1.trans (complexComponent_placeEmbedding_self w' g).symm
  · exact (s.2.1 w' e).trans (complexComponent_placeEmbedding_ne e g).symm
end UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics
open SymplecticTransfer
open UnitaryLift
open UnitaryWhittaker (ΓU)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ψ : UnramifiedTraceCharacter E} {m : UnitaryLift.BorelRadicalQuotientMeasure E n}
section gen
variable {A B : Type} [CommRing A] [StarRing A] [CommRing B] [StarRing B]
def rI {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) :
    GL ι A ≃* GL κ A := Units.mapEquiv (Matrix.reindexAlgEquiv A A e).toMulEquiv
def rG : GG n A →* GL (Fin (2 * n + 1)) A := (rI (ixE n)).toMonoidHom.comp (Subgroup.subtype _)
theorem reindexGL_apply₂ (g : GG n A) (a b) : (rG g).val a b = UnitaryLift.mat g ((ixE n).symm a) ((ixE n).symm b) := rfl
theorem reindexGL_apply_index (g : GG n A) (a b) : (rG g).val (ixE n a) (ixE n b) = UnitaryLift.mat g a b := by
  rw [reindexGL_apply₂, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
theorem weight_eq_sub_index (a : OddUnitaryIndex n) : UnitaryLift.wG (SymplecticTransfer.wtB n) a = (n : ℤ) - (ixE n a).1 := by
  rcases a with (i | i) | i
  · rfl
  · have := i.2
    show (i : ℤ) - n = n - ((2 * n - i : ℕ) : ℤ); omega
  · show (0 : ℤ) = (n : ℤ) - ((n : ℕ) : ℤ); simp
theorem mem_NG_iff_unitriangular {g : GG n A} : g ∈ OddUnitaryBorelRadical n A ↔ SymplecticTransfer.UniT (rG g) := by
  rw [OddUnitaryBorelRadical, UnitaryLift.unitaryUnipotentRadical, Subgroup.mem_subgroupOf, SymplecticTransfer.mem_unipotentRadicalGL]
  simp only [SymplecticTransfer.Rad, SymplecticTransfer.UniT, (ixE n).surjective.forall, reindexGL_apply_index, weight_eq_sub_index, one_apply, EmbeddingLike.apply_eq_iff_eq,
    Fin.le_def]
  exact forall₂_congr fun a b => imp_congr (by omega) Iff.rfl
theorem superdiagSum_eq_sum_reindexGL (g : GG n A) : UnitaryLift.whittakerArgument g = ∑ i : Fin n, (rG g).val ⟨i, by omega⟩ ⟨i + 1, by omega⟩ := by
  rw [UnitaryLift.whittakerArgument, SymplecticTransfer.supA, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.covBy_iff, Nat.covBy_iff_add_one_eq, SymplecticTransfer.eA]
  by_cases h : (i : ℕ) + 1 = n
  · rw [if_pos h, one_mul, Finset.sum_eq_zero fun j _ => if_neg (by omega), zero_add, ← reindexGL_apply_index]
    exact congrArg _ (Fin.ext h.symm)
  · rw [if_neg h, zero_mul, add_zero, Finset.sum_eq_single ⟨i + 1, by omega⟩ (fun j _ hj => if_neg fun e => hj (Fin.ext e.symm))
      (by simp), if_pos rfl]
    exact (reindexGL_apply_index g (.inl (.inl i)) (.inl (.inl ⟨i + 1, by omega⟩))).symm
theorem ent_mul {ι : Type} [Fintype ι] [LinearOrder ι] {u u' : GL ι A} (h : SymplecticTransfer.UniT u) (h' : SymplecticTransfer.UniT u') {i j : ι}
    (hij : i ⋖ j) : (u * u').val i j = u.val i j + u'.val i j := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_add i j hij.ne]
  · rw [h i i le_rfl, h' j j le_rfl]; simp [add_comm]
  · intro c _ hc
    by_cases hci : c ≤ i
    · rw [h i c hci, Matrix.one_apply_ne hc.1.symm, zero_mul]
    · have : j ≤ c := not_lt.1 (hij.2 (not_le.1 hci))
      rw [h' c j this, Matrix.one_apply_ne hc.2, mul_zero]
  · simp
  · simp
theorem superdiagSum_mul₂ {x y : GG n A} (hx : x ∈ OddUnitaryBorelRadical n A) (hy : y ∈ OddUnitaryBorelRadical n A) : UnitaryLift.whittakerArgument (x * y) = UnitaryLift.whittakerArgument x + UnitaryLift.whittakerArgument y := by
  rw [superdiagSum_eq_sum_reindexGL, superdiagSum_eq_sum_reindexGL, superdiagSum_eq_sum_reindexGL, ← Finset.sum_add_distrib, map_mul]
  exact Finset.sum_congr rfl fun i _ => ent_mul (mem_NG_iff_unitriangular.1 hx) (mem_NG_iff_unitriangular.1 hy)
    (by rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq])
theorem superdiagSum_one₃ : UnitaryLift.whittakerArgument (1 : GG n A) = 0 := by
  have := superdiagSum_mul₂ (one_mem (OddUnitaryBorelRadical n A)) (one_mem (OddUnitaryBorelRadical n A)); rw [mul_one] at this
  have h2 : UnitaryLift.whittakerArgument (1 : GG n A) + UnitaryLift.whittakerArgument (1 : GG n A) = UnitaryLift.whittakerArgument (1 : GG n A) + 0 := by rw [add_zero]; exact this.symm
  exact add_left_cancel h2
theorem superdiagSum_map₂ (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) (g : GG n A) :
    UnitaryLift.whittakerArgument (oddUnitaryMap f hf g) = f (UnitaryLift.whittakerArgument g) := by
  rw [superdiagSum_eq_sum_reindexGL, superdiagSum_eq_sum_reindexGL, map_sum]; rfl
end gen
theorem mem_NG_iff_rad {A : Type} [CommRing A] [StarRing A] {g : GG n A} : g ∈ OddUnitaryBorelRadical n A ↔ Rad (wG (wtB n)) (UnitaryLift.mat g) :=
  Subgroup.mem_subgroupOf.trans SymplecticTransfer.mem_unipotentRadicalGL
theorem one_ap {ι A B : Type} [DecidableEq ι] [CommRing A] [CommRing B] (f : A →+* B) (a b : ι) :
    f ((1 : Matrix ι ι A) a b) = (1 : Matrix ι ι B) a b := by
  rw [one_apply, one_apply]; split_ifs <;> simp
theorem localAddChar_zero {v : V E} (χ : Psi v) : semilocalAddChar₂ χ 0 = 1 := by simp [semilocalAddChar₂]
theorem re_one (w : AutomorphicRepresentationsGL.CP E) : ψ.re w (1 : UnitaryLift.RealOddUnitary n) = 1 := by
  have : UnitaryLift.whittakerArgument (A := ℂ) (1 : UnitaryLift.RealOddUnitary n) = 0 := superdiagSum_one₃
  simp only [UnramifiedTraceCharacter.re, this, Pi.single_zero, Prod.mk_zero_zero, AddChar.map_zero_eq_one]
instance : Countable (GG n E) := by
  have : Countable (GL (OddUnitaryIndex n) E) := AutomorphicRepresentationsGL.glCount
  infer_instance
instance : Countable (ΓG E n) := by
  have : Countable (Set.range (rationalPointsToAdelic₂ : GG n E →* UnitaryLift.AdelicOddUnitary E n)) := (Set.countable_range _).to_subtype
  exact this
instance : Countable ((ΓG E n).subgroupOf (OddUnitaryBorelRadical n (AdeleRingProduct E))) :=
  Function.Injective.countable (f := fun x : (ΓG E n).subgroupOf (OddUnitaryBorelRadical n (AdeleRingProduct E)) => (⟨x.1.1, x.2⟩ : ΓG E n))
    fun a b e => Subtype.ext (Subtype.ext (by simpa using congrArg (fun z : ΓG E n => (z : UnitaryLift.AdelicOddUnitary E n)) e))
theorem chi_rat {γ : UnitaryLift.AdelicOddUnitary E n} (h : γ ∈ ΓG E n) : ψ.χ (UnitaryLift.whittakerArgument γ) = 1 := by
  obtain ⟨q, rfl⟩ := h
  show ψ.χ (UnitaryLift.whittakerArgument (oddUnitaryMap (φK E) φK_star q)) = 1
  rw [superdiagSum_map₂]; exact ψ.ps.rat _
theorem chi_mul {x y : UnitaryLift.AdelicOddUnitary E n} (hx : x ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (hy : y ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) :
    ψ.χ (UnitaryLift.whittakerArgument (x * y)) = ψ.χ (UnitaryLift.whittakerArgument x) * ψ.χ (UnitaryLift.whittakerArgument y) := by
  rw [superdiagSum_mul₂ hx hy, AddChar.map_add_eq_mul]
theorem continuous_adelic_superdiagSum : Continuous fun g : UnitaryLift.AdelicOddUnitary E n => UnitaryLift.whittakerArgument g := by
  have hm : Continuous fun g : UnitaryLift.AdelicOddUnitary E n => UnitaryLift.mat g := Units.continuous_val.comp continuous_subtype_val
  simp_rw [superdiagSum_eq_sum_reindexGL, reindexGL_apply₂]
  exact continuous_finsetSum _ fun i _ => (continuous_apply _).comp ((continuous_apply _).comp hm)
theorem chi_cont : Continuous fun g : UnitaryLift.AdelicOddUnitary E n => ψ.χ (UnitaryLift.whittakerArgument g) := ψ.ps.cont.comp continuous_adelic_superdiagSum
theorem F_fin : IsFiniteMeasure (m.ν.restrict m.F) := ⟨by simp [m.q.2.2.1]⟩
variable {φ φ' : UnitaryLift.AdelicOddUnitary E n → ℂ}
theorem W_int (hc : Continuous φ) (g : UnitaryLift.AdelicOddUnitary E n) :
    Integrable (fun u : OddUnitaryBorelRadical n (AdeleRingProduct E) => φ (u.1 * g) * ψ.χ (UnitaryLift.whittakerArgument u.1)) (m.ν.restrict m.F) := by
  obtain ⟨K, hK, hE⟩ := m.q.2.2.2
  have := m.q.1
  exact (ContinuousOn.integrableOn_compact hK ((hc.comp (continuous_subtype_val.mul
    continuous_const)).mul (chi_cont.comp continuous_subtype_val)).continuousOn).mono_set hE
theorem W_add (hc : Continuous φ) (hc' : Continuous φ') (g : UnitaryLift.AdelicOddUnitary E n) :
    UnitaryLift.Wφ ψ m (φ + φ') g = UnitaryLift.Wφ ψ m φ g + UnitaryLift.Wφ ψ m φ' g := by
  simp only [UnitaryLift.Wφ, Pi.add_apply, add_mul]
  exact integral_add (W_int hc g) (W_int hc' g)
theorem W_smul (c : ℂ) (g : UnitaryLift.AdelicOddUnitary E n) : UnitaryLift.Wφ ψ m (c • φ) g = c * UnitaryLift.Wφ ψ m φ g := by
  simp only [UnitaryLift.Wφ, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
theorem W_le {g : UnitaryLift.AdelicOddUnitary E n} {C : ℝ} (h : ∀ x, ‖φ x‖ ≤ C) : ‖UnitaryLift.Wφ ψ m φ g‖ ≤ C := by
  have := F_fin (m := m)
  refine (norm_integral_le_of_norm_le_const (C := C) ?_).trans (by simp [Measure.real, m.q.2.2.1])
  exact Eventually.of_forall fun u => by rw [norm_mul, ψ.ps.nrm, mul_one]; exact h _
theorem W_left [m.ν.IsMulRightInvariant] (hf : ∀ γ ∈ ΓG E n, ∀ g, φ (γ * g) = φ g) {a : UnitaryLift.AdelicOddUnitary E n}
    (ha : a ∈ OddUnitaryBorelRadical n (AdeleRingProduct E)) (g : UnitaryLift.AdelicOddUnitary E n) : UnitaryLift.Wφ ψ m φ (a * g) = (ψ.χ (UnitaryLift.whittakerArgument a))⁻¹ * UnitaryLift.Wφ ψ m φ g := by
  have := m.q.1
  have := WhittakerL2Bounds.setIntegral_fundamentalDomain_mul_right m.q.2.1 (f := fun u : OddUnitaryBorelRadical n (AdeleRingProduct E) => φ (u.1 * g) * ψ.χ (UnitaryLift.whittakerArgument u.1)) (fun γ h u => by
    have h' : γ.1 ∈ ΓG E n := h
    simp only [Subgroup.coe_mul, mul_assoc, hf _ h', chi_mul γ.2 u.2, chi_rat h', one_mul]) ⟨a, ha⟩
  rw [UnitaryLift.Wφ, UnitaryLift.Wφ, ← this, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Subgroup.coe_mul, mul_assoc, chi_mul u.2 ha]
  have : ψ.χ (UnitaryLift.whittakerArgument a) ≠ 0 := ψ.ps.ne _
  field_simp
theorem W_cont (hc : Continuous φ) {C : ℝ} (h : ∀ x, ‖φ x‖ ≤ C) : Continuous (UnitaryLift.Wφ ψ m φ) := by
  have := F_fin (m := m)
  have : FirstCountableTopology (UnitaryLift.AdelicOddUnitary E n) := TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  exact continuous_of_dominated (bound := fun _ => C) (fun g => (W_int hc g).1)
    (fun g => .of_forall fun u => by rw [norm_mul, ψ.ps.nrm, mul_one]; exact h _) (integrable_const C)
    (.of_forall fun u => (hc.comp (continuous_const_mul _)).mul continuous_const)
end UnitaryConverseTheorem.UnipotentIntegralDecay.AdelicUnitaryBasics
end
end
