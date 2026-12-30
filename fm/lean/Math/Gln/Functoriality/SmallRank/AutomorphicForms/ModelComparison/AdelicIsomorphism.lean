import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CuspForms
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.StrongApproximation
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
noncomputable section
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace AutomorphicRepresentationsGL.CM
open AdelicSymplecticBasics (Pl Fv)
section gl
variable {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
def matProd : Matrix ι ι (A × B) ≃ₜ* Matrix ι ι A × Matrix ι ι B where
  toFun m := (m.map Prod.fst, m.map Prod.snd)
  invFun p := of fun a b => (p.1 a b, p.2 a b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := Prod.ext (Matrix.map_mul (f := RingHom.fst A B)) (Matrix.map_mul (f := RingHom.snd A B))
  continuous_toFun := (continuous_id.matrix_map continuous_fst).prodMk (continuous_id.matrix_map continuous_snd)
  continuous_invFun := continuous_matrix fun a b =>
    (continuous_fst.matrix_elem a b).prodMk (continuous_snd.matrix_elem a b)
def matPi {I : Type} : Matrix ι ι (I → A) ≃ₜ* (I → Matrix ι ι A) where
  toFun m i := m.map fun x => x i
  invFun p := of fun a b i => p i a b
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := funext fun i => Matrix.map_mul (f := Pi.evalRingHom (fun _ => A) i)
  continuous_toFun := continuous_pi fun i => continuous_id.matrix_map (continuous_apply i)
  continuous_invFun := continuous_matrix fun a b => continuous_pi fun i =>
    (continuous_apply i).matrix_elem a b
def matMap (c : A ≃+* B) (h : Continuous c) (h' : Continuous c.symm) (e : ι ≃ κ) :
    Matrix ι ι A ≃ₜ* Matrix κ κ B where
  toFun m := of fun a b => c (m (e.symm a) (e.symm b))
  invFun m := of fun a b => c.symm (m (e a) (e b))
  left_inv m := by ext; simp
  right_inv m := by ext; simp
  map_mul' x y := by
    ext a b
    simp only [of_apply, mul_apply, map_sum, map_mul]
    exact (e.symm.sum_comp fun j => c (x (e.symm a) j) * c (y j (e.symm b))).symm
  continuous_toFun := continuous_matrix fun a b => h.comp (continuous_id.matrix_elem _ _)
  continuous_invFun := continuous_matrix fun a b => h'.comp (continuous_id.matrix_elem _ _)
def unitsProd {M N : Type} [Monoid M] [Monoid N] [TopologicalSpace M] [TopologicalSpace N] :
    (M × N)ˣ ≃ₜ* Mˣ × Nˣ where
  __ := MulEquiv.prodUnits
  continuous_toFun := Homeomorph.prodUnits.continuous
  continuous_invFun := Homeomorph.prodUnits.symm.continuous
def continuousMulEquivProd {M N M' N' : Type} [Monoid M] [Monoid N] [TopologicalSpace M] [TopologicalSpace N]
    [Monoid M'] [Monoid N'] [TopologicalSpace M'] [TopologicalSpace N'] (e : M ≃ₜ* M') (f : N ≃ₜ* N') :
    M × N ≃ₜ* M' × N' where
  __ := e.toMulEquiv.prodCongr f.toMulEquiv
  continuous_toFun := e.continuous.prodMap f.continuous
  continuous_invFun := e.symm.continuous.prodMap f.symm.continuous
def glProd : GL ι (A × B) ≃ₜ* GL ι A × GL ι B := (Units.mapContinuousMulEquiv matProd).trans unitsProd
def glPi {I : Type} : GL ι (I → A) ≃ₜ* (I → GL ι A) :=
  (Units.mapContinuousMulEquiv matPi).trans ContinuousMulEquiv.piUnits
end gl
variable {K : Type} [Field K] [NumberField K] [IsTotallyReal K] (S0 : Finset (Pl K))
theorem ev_cont' (v : Pl K) : Continuous (ev v) := RestrictedProduct.continuous_eval v
theorem continuous_finiteAdeles_of_components {X : Type*} [TopologicalSpace X] {f : X → FiniteAdeles₄ K} (T : Finset (Pl K))
    (hT : ∀ x, ∀ v ∉ T, ‖ev v (f x)‖ ≤ 1) (h : ∀ v, Continuous fun x => ev v (f x)) :
    Continuous f := by
  let g : X → Πʳ v : Pl K, [Fv K v, v.adicCompletionIntegers K]_[𝓟 ((T : Set (Pl K))ᶜ)] :=
    fun x => ⟨(f x).1, fun v hv => (SymplecticTransfer.mem_int_iff _).2 (hT x v hv)⟩
  have hg : Continuous g := RestrictedProduct.continuous_rng_of_principal_iff_forall.2 h
  exact (RestrictedProduct.continuous_inclusion
    (le_principal_iff.2 T.finite_toSet.compl_mem_cofinite)).comp hg
theorem isOpen_integral_finite_adeles : IsOpen {x : FiniteAdeles₄ K | ∀ v, ‖ev v x‖ ≤ 1} := by
  have := RestrictedProduct.isOpen_forall_mem (R := fun v : Pl K => Fv K v)
    (A := fun v => (v.adicCompletionIntegers K : Set (Fv K v))) fun v => Valued.isOpen_valuationSubring _
  have e : {x : FiniteAdeles₄ K | ∀ v, ‖ev v x‖ ≤ 1} = {x : FiniteAdeles₄ K | ∀ v, x.1 v ∈ v.adicCompletionIntegers K} :=
    Set.ext fun x : FiniteAdeles₄ K => forall_congr' fun v : Pl K => (SymplecticTransfer.mem_int_iff (ev v x)).symm
  rw [e]; exact this
theorem cont_of_open {A B : Type} [Ring A] [Ring B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalRing A] [IsTopologicalRing B] (f : A →+* B) {U : Set A} (hU : IsOpen U) (h0 : 0 ∈ U)
    (h : Continuous fun x : U => f x) : Continuous f :=
  continuous_of_continuousAt_zero f
    ((continuousOn_iff_continuous_restrict.2 h).continuousAt (hU.mem_nhds h0))
open Classical in
def finiteAdeleSplit : FiniteAdeles₄ K ≃+* ((v : S0) → Fv K v.1) × SymplecticTransfer.Af K S0 where
  toFun a := (fun v => ev v.1 a, ⟨fun v => ev v.1 a, Subtype.val_injective.tendsto_cofinite.eventually a.2⟩)
  invFun p := ⟨fun v => if h : v ∈ S0 then p.1 ⟨v, h⟩ else SymplecticTransfer.finiteAdeleEval ⟨v, h⟩ p.2, by
    have h1 := (eventually_cofinite.1 p.2.2).image Subtype.val
    refine eventually_cofinite.2 ((h1.union S0.finite_toSet).subset fun v hv => ?_)
    by_cases h : v ∈ S0
    · exact Or.inr h
    · simp only [Set.mem_setOf_eq, dif_neg h] at hv
      exact Or.inl ⟨⟨v, h⟩, hv, rfl⟩⟩
  left_inv a := ext_ev fun v => by
    show dite _ _ _ = _
    split_ifs <;> rfl
  right_inv p := Prod.ext (funext fun v => dif_pos v.2) (SymplecticTransfer.finiteAdelesAway_ext fun v => dif_neg v.2)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
theorem finiteAdeleSplit_symm_in (p) (v : S0) : ev v.1 ((finiteAdeleSplit S0).symm p) = p.1 v :=
  congrFun (congrArg Prod.fst ((finiteAdeleSplit S0).apply_symm_apply p)) v
theorem finiteAdeleSplit_symm_out (p) (v : SymplecticTransfer.Pf K S0) : ev v.1 ((finiteAdeleSplit S0).symm p) = SymplecticTransfer.finiteAdeleEval v p.2 :=
  congrArg (fun q => SymplecticTransfer.finiteAdeleEval v q.2) ((finiteAdeleSplit S0).apply_symm_apply p)
theorem finiteAdeleSplit_cont : Continuous (finiteAdeleSplit S0) :=
  cont_of_open (finiteAdeleSplit S0).toRingHom isOpen_integral_finite_adeles (fun v => by simp) <|
    (continuous_pi fun v => (ev_cont' v.1).comp continuous_subtype_val).prodMk
    (SymplecticTransfer.continuous_finiteAdeles_of_components₂ ∅ (fun x v _ => x.2 v.1) fun v => (ev_cont' v.1).comp continuous_subtype_val)
theorem finiteAdeleSplit_symm_cont : Continuous (finiteAdeleSplit S0).symm := by
  refine cont_of_open (finiteAdeleSplit S0).symm.toRingHom (SymplecticTransfer.isOpen_integralFiniteAdeles₃.preimage continuous_snd)
    (SymplecticTransfer.IntegralFiniteAdeles₃ K S0).zero_mem (continuous_finiteAdeles_of_components S0 (fun x v hv => ?_) fun v => ?_)
  · exact (congrArg norm (finiteAdeleSplit_symm_out S0 x.1 ⟨v, hv⟩)).le.trans (x.2 _)
  · by_cases h : v ∈ S0
    · exact ((continuous_apply (⟨v, h⟩ : S0)).comp (continuous_fst.comp continuous_subtype_val)).congr
        fun x => (finiteAdeleSplit_symm_in S0 x.1 ⟨v, h⟩).symm
    · exact ((SymplecticTransfer.continuous_finiteAdeleEval ⟨v, h⟩).comp (continuous_snd.comp continuous_subtype_val)).congr
        fun x => (finiteAdeleSplit_symm_out S0 x.1 ⟨v, h⟩).symm
instance : IsEmpty (CP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)⟩
def rp (w : InfinitePlace K) : RP K := ⟨w, IsTotallyReal.isReal w⟩
def adSplit : ((RP K → ℝ) × (CP K → ℂ)) × FiniteAdeles₄ K ≃+* SymplecticTransfer.RR K S0 × SymplecticTransfer.Af K S0 where
  toFun a := ((fun w => a.1.1 (rp w), (finiteAdeleSplit S0 a.2).1), (finiteAdeleSplit S0 a.2).2)
  invFun p := ((fun w => p.1.1 w.1, isEmptyElim), (finiteAdeleSplit S0).symm (p.1.2, p.2))
  left_inv a := Prod.ext (Prod.ext rfl (Subsingleton.elim _ _)) ((finiteAdeleSplit S0).symm_apply_apply _)
  right_inv p := by simp [rp]
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
theorem adSplit_cont : Continuous (adSplit S0) := by
  have := finiteAdeleSplit_cont S0
  exact ((continuous_pi fun w => (continuous_apply (rp w)).comp (continuous_fst.comp continuous_fst)).prodMk
    (this.comp continuous_snd).fst).prodMk (this.comp continuous_snd).snd
theorem adSplit_symm_cont : Continuous (adSplit S0).symm := by
  have := finiteAdeleSplit_symm_cont S0
  show Continuous fun p : SymplecticTransfer.RR K S0 × SymplecticTransfer.Af K S0 =>
    (((fun w => p.1.1 w.1, isEmptyElim), (finiteAdeleSplit S0).symm (p.1.2, p.2)) : ((RP K → ℝ) × (CP K → ℂ)) × FiniteAdeles₄ K)
  fun_prop
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι)
def E0 : GL (Fin n) (((RP K → ℝ) × (CP K → ℂ)) × FiniteAdeles₄ K) ≃ₜ* GA K (Fin n) :=
  glProd.trans (continuousMulEquivProd (glProd.trans (continuousMulEquivProd glPi glPi)) (.refl _))
def E1 : GL (Fin n) (((RP K → ℝ) × (CP K → ℂ)) × FiniteAdeles₄ K) ≃ₜ* GL ι (SymplecticTransfer.RR K S0 × SymplecticTransfer.Af K S0) :=
  Units.mapContinuousMulEquiv (matMap (adSplit S0) (adSplit_cont S0) (adSplit_symm_cont S0) e)
def E2 : GL ι (SymplecticTransfer.RR K S0 × SymplecticTransfer.Af K S0) ≃ₜ* SymplecticTransfer.AdelicGL K S0 ι := glProd
def AdelicGLEquiv : GA K (Fin n) ≃ₜ* SymplecticTransfer.AdelicGL K S0 ι := (E0.symm.trans (E1 S0 e)).trans (E2 S0)
theorem EE_fst_val_apply (g : GA K (Fin n)) (a b) : (AdelicGLEquiv S0 e g).1.val a b =
    (fun w => (g.1.1 (rp w)).val (e.symm a) (e.symm b), fun v : S0 => ev v.1 (g.2.val (e.symm a) (e.symm b))) := rfl
theorem evf_EE_snd_val_apply (g : GA K (Fin n)) (a b) (v : SymplecticTransfer.Pf K S0) : SymplecticTransfer.finiteAdeleEval v ((AdelicGLEquiv S0 e g).2.val a b) =
    ev v.1 (g.2.val (e.symm a) (e.symm b)) := rfl
end AutomorphicRepresentationsGL.CM
